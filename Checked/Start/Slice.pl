use strict;
use warnings;

# Dependency slicing for the trusted, flat Lean source dialect in Margin/bundle.py.
# The caller supplies raw UTF-8 bytes. Keep literals for proof generation, but
# hide them from the name scanner without changing byte offsets.
my $slice_name = qr/[A-Za-z_][A-Za-z_0-9'!?]*(?:\.[A-Za-z_][A-Za-z_0-9'!?]*)*/;
my $slice_string = qr/"(?:[^"\\\n]|\\.)*"/;

sub _slice_comment {
    my ($s) = @_;
    return $s if substr($s, 0, 1) eq '"';
    die "nested comment\n" if index($s, '/-', 2) >= 0;
    $s =~ s/[\x80-\xbf]//g;  # one space per code point, like the Python pass
    $s =~ s/[^\n]/ /g;
    return $s;
}

# Check the names of the type and its constructors or projections, or of
# both definitions in an implemented_by pair, against the unpruned context.
sub _slice_keep {
    my ($src, $start, $end, @names) = @_;
    my $block = substr($src, $start, $end - $start);
    my $other = substr($src, 0, $start) . substr($src, $end);
    push @names, $block =~ /^ +(?:\| )?(\w+)/mg;
    for my $name (@names) {
        return $block if defined($name) && $other =~ /\b\Q$name\E\b/;
    }
    return '';
}

sub slice {
    my ($raw, $queries) = @_;
    $queries =~ s/^import $slice_name *\n//mg;
    $raw =~ s{($slice_string|(?s:/-.*?-/)|--[^\n]*)}{_slice_comment($1)}ge;
    my $text = $raw;
    $text =~ s{$slice_string}{' ' x ($+[0] - $-[0])}ge;
    die "unsupported source\n" if $text =~ m{(?:/-|"|\b(?:axiom|sorry|admit|native_decide)\b)};
    my %impl = map { $_ => 1 } $text =~ /implemented_by +($slice_name)/g;
    my %override = map { $_ => 1 } $text =~ /\@\[implemented_by [^\]]+\]\s*def +($slice_name)/g;

    my (@blocks, @ns, %scope, %bodies, %tokens, %public, %methods);
    while ($text =~ /^(private +)?(def|namespace|end|inductive|structure) +($slice_name)/mg) {
        push @blocks, [$-[0], $1, $2, $3];
    }
    push @blocks, [length($text)];
    for my $i (0 .. $#blocks-1) {
        my ($start, $private, $kind, $name) = @{$blocks[$i]};
        if ($kind eq 'namespace') { push @ns, $name; next }
        if ($kind eq 'end') {
            die "unmatched end $name\n" unless @ns && pop(@ns) eq $name;
            next;
        }
        next unless $kind eq 'def';
        my $key = join('.', @ns, $name);
        die "duplicate $key\n" if exists $scope{$key};
        my $len = $blocks[$i+1][0] - $start;
        $scope{$key} = join('.', @ns);
        $public{$key} = $private ? 0 : 1;
        $bodies{$key} = substr($raw, $start, $len);
        $tokens{$key} = substr($text, $start, $len);
        push @{$methods{(split /\./, $key)[-1]}}, $key;
        $blocks[$i][4] = $key;
    }
    die "unclosed namespace\n" if @ns;

    my (@opens, @groups, %used);
    while ($queries =~ /^(?:open ($slice_name)|(?:#time )?theorem $slice_name *: *($slice_name)([^\n]*) := by decide \+kernel)$/mg) {
        if (defined $1) { push @opens, $1; next }
        my ($head, $tail) = ($2, $3);
        # Dependencies in nonliteral arguments may resolve to names outside
        # the head's dependency closure. Reject these instead of reslicing.
        die "only literal theorem arguments and results are supported\n"
          unless $tail =~ m{\A[ ()0-9^+*/%=-]* = (?:true|false|[ ()0-9^+*/%=-]+)\z};
        my %roots = map { $_ => 1 } grep { exists $scope{$_} } ($head, map { "$_.$head" } @opens);
        die "unknown or ambiguous query $head\n" unless keys(%roots) == 1;
        my ($root) = keys %roots;
        my (@todo, @seen, %selected, %body, %pub, %ns);
        push @todo, $root;
        # Breadth-first discovery in token order, including unique methods.
        for (my $i = 0; $i < @todo; ++$i) {
            my $key = $todo[$i];
            next if $selected{$key}++;
            push @seen, $key;
            $used{$key} = 1;
            $body{$key} = $bodies{$key};
            $pub{$key} = $public{$key};
            my $ns = $ns{$key} = $scope{$key};
            my $b = $tokens{$key};
            while ($b =~ /($slice_name)/g) {
                my ($word, $pos) = ($1, $-[0]);
                push @todo, grep { exists $scope{$_} } ($word, "$ns.$word");
                next unless index($word, '.') >= 0 || ($pos && substr($b, $pos-1, 1) eq '.');
                my $last = (split /\./, $word)[-1];
                my @matches = grep { index($_, "$ns.") == 0 } @{$methods{$last} // []};
                push @todo, $matches[0] if @matches == 1;
            }
        }
        push @groups, {root => $root, seen => \@seen, bodies => \%body,
                       public => \%pub, scope => \%ns, head => $head, tail => $tail};
    }
    my $count = () = $queries =~ /^(?:#time )?theorem /mg;
    die "unsupported theorem\n" unless @groups && @groups == $count;

    # Remove ranges from the end so earlier offsets remain valid. Attributes
    # and implementation pairs stay together until the whole-block pass.
    for my $i (reverse 0 .. $#blocks-1) {
        my ($start, undef, undef, $name, $key) = @{$blocks[$i]};
        next unless defined $key;
        my $last = (split /\./, $name)[-1];
        next if $used{$key} || $impl{$last} || index($tokens{$key}, '@[') >= 0;
        next if substr($text, 0, $start) =~ /\@\[.*\n\z/;
        substr($raw, $start, $blocks[$i+1][0] - $start) = '';
    }
    if (($raw . $queries) !~ /\b(?:repr\w*|instRepr\w*|instBEq\w*|default|inferInstance)\b/) {
        my $deriving = qr/(?:Repr|DecidableEq|BEq|Inhabited)/;
        $raw =~ s/^(structure \w+ where\n(?: +\w+ *: *UInt(?:8|16|32|64) *\n)+) +deriving $deriving(?:, *$deriving)* *$/$1/mg;
    }
    $raw =~ s{^(private )?def +($slice_name)(?:(?=[^\n]*\n +let rec )()|)}{
        $impl{$2} || $override{$2} ? substr($raw, $-[0], $+[0] - $-[0]) :
        ((!defined($1) && defined($3)) ? '@[expose] ' : '') . ($1 // '') . 'noncomputable def ' . $2
    }mge;
    my $context = $raw . "\n" . $queries;
    $raw =~ s{^(?:(?:structure|inductive) (\w+) where\n(?:[ \t]+[^\n]*\n)+|def (\w+) [^\n]*:= [^\n]+\n\s*\@\[implemented_by \2\]\ndef (\w+) [^\n]*:= [^\n]+\n)}{
        _slice_keep($context, $-[0], $+[0], $1, $2, $3)
    }mge;
    $raw =~ s/^namespace (\S+)\n\s*end \1\n//mg;
    $raw =~ s/^[ \t]*\n//mg;
    return ($raw, $queries, \@groups);
}

1;
