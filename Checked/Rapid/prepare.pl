#!/usr/bin/perl
# Syntax-directed frontend for trusted, self-contained Lean files. Raw UTF-8 throughout.
use strict;
use warnings;
(my $here=$0) =~ s{[^/]+$}{};
$here ||= './';
$here="./$here" unless $here =~ m{^/};
$here .= "../Start/";
require "$here/Slice.pl";

sub read_file {
    my ($f)=@_;
    open my $in, '<', $f or die "$f: $!";
    local $/;
    return scalar <$in>;
}
sub write_file {
    my ($f,$s)=@_;
    open my $out, '>', $f or die "$f: $!";
    print $out $s or die $!;
    close $out or die $!;
}
sub fill {
    my ($file,%vals)=@_;
    my $s=read_file($file eq "Tree" ? "$here/../Rapid/Tree.txt" : "$here/$file.txt");
    $s =~ s/\$(\w+)/$vals{$1} \/\/ die("missing field $1")/ge;
    return $s;
}
# Reuse a law only for a traversal, a membership check over the keys, and a
# negative probe outside the range. The kernel checks its instantiation.
sub tree {
    my ($raw,$g,$libs)=@_;
    for my $fn (@{$g->{seen}}) {
        my $b=$g->{bodies}{$fn};
        my ($make,$type)=$b =~ /let rec (\w+) : Nat → Nat → (\w+) → List Nat →/;
        my ($test)=$b =~ /\.all +\(\w+\.(\w+) +·\)/;
        my ($add)=$b =~ /\(\w+\.(\w+) [^()]+\) \(\S+ ::/;
        next unless $make && $test && $add;
        my $ns=$g->{scope}{$fn};
        my $t="$ns.$type";
        my ($leaf,$node)=$raw =~ /inductive \Q$type\E where\s*\| (\w+)\s*\| (\w+) /;
        next unless $node;
        my ($list,$order)=$b =~ /let +(\w+) *:= *\w+\.(\w+) *\[\]/;
        next unless $order;
        my ($sort)=$b =~ /\b(\w+) +\Q$list\E\s*&&/;
        my ($seed)=$b =~ /\b\Q$make\E +\w+ +(\d[\d_]*) +\.\Q$leaf\E *\[\]/;
        my ($probe)=$b =~ /!\s*\(\w+\.\Q$test\E +(\d[\d_]*)\)/;
        my ($mod)=$b =~ /%\s*(\d[\d_]*)\s*\n/;
        next unless $sort && defined $seed && defined $probe && defined $mod;
        next unless $g->{bodies}{"$t.$test"} && $g->{bodies}{"$t.$add"} &&
                    $g->{bodies}{"$t.$order"} && $g->{bodies}{"$ns.$sort"};
        next unless ($mod =~ s/_//gr)>0 && ($mod =~ s/_//gr)<=($probe =~ s/_//gr);
        my $space="Checked.Member.$fn.$make";
        push @$libs,fill('Tree',space=>$space,builder=>"$fn.$make",tree=>$t,
           leaf=>$leaf,node=>$node,insert=>"$t.$add",lookup=>"$t.$test",order=>"$t.$order",
           sorted=>"$ns.$sort",limit=>$mod,check=>$fn,seed=>$seed,missing=>$probe);
        return "$space.allInserted _";
    }
    return 'by decide +kernel';
}
sub tuple_rules {
    my ($g,$libs,$script)=@_;
    my %widths;
    for my $b (values %{$g->{bodies}}) {
        my @lines=split /\n/,$b;
        for my $i (0..$#lines) {
            next unless $lines[$i] =~ /^( *)for .+ do *$/;
            my $indent=length($1);
            my %writes;
            for my $j ($i+1..$#lines) {
                next unless $lines[$j] =~ /^( *)(\S.*)/;
                my ($n,$line)=(length($1),$2);
                last if $n <= $indent;
                next if $n > $indent+2;
                $writes{$1}=1 while $line =~ /(?:^|;) *(\w+) *:=/g;
            }
            $widths{scalar keys %writes}=1 if keys(%writes)>1;
        }
    }
    return $script unless %widths;
    my @rules;
    for my $n (sort {$a<=>$b} keys %widths) {
        my @fields=map { '(s'.('.2'x$_).($_<$n-1?'.1':'').')' } 0..$n-1;
        my $conv=sub { my ($op)=@_; return '('.join(', ',map { "$op $_" } @fields).')' };
        push @$libs,fill('Tuple',n=>$n,t=>join(' × ',('UInt32')x$n),u=>join(' × ',('Nat')x$n),
            encode=>$conv->('UInt32.toNat'),decode=>$conv->('UInt32.ofNat'));
        push @rules,map { "Checked.Tuple$n.$_" } qw(lower encode decode);
    }
    push @rules,grep { my $b=$g->{bodies}{$_}; $b =~ /private def / && $b =~ /: UInt32 :=/ && $b =~ /<<<|>>>/ } @{$g->{seen}};
    push @rules,qw(Prod.fst Prod.snd UInt32.toNat_xor UInt32.toNat_or UInt32.toNat_and
       UInt32.toNat_not UInt32.toNat_shiftRight UInt32.toNat_shiftLeft UInt32.toNat_add
       UInt32.toNat_ofNat' UInt32.toNat_ofNat Nat.mod_mod UInt32.reduceSub UInt32.reduceToNat Nat.reducePow Nat.reduceMod);
    my $r=join(', ',@rules);
    $script =~ s/get, atIdx\]/get, atIdx, $r]/;
    return $script;
}
sub qualify {
    my ($ns,$t)=@_;
    return $t if !$ns || $t =~ /[.]/ || $t =~ /^(?:Nat|UInt32|Bool|UInt64)$/;
    return "$ns.$t";
}
sub formatting {
    my ($g,$libs)=@_;
    my $b=$g->{bodies};
    my @ops=grep { $b->{$_} =~ /: String *:=/ } @{$g->{seen}};
    return () unless grep { $b->{$_} =~ /Array Char/ && $b->{$_} =~ /[.]push / } @ops;
    my @joins=grep { $b->{$_} =~ /\+\+/ } @ops;
    return () unless @joins==1;
    my $op=$joins[0];
    my ($t)=$b->{$op} =~ /\(\w+ *: *([\w.]+)\) *: String *:=/;
    return () unless $t;
    my ($ls,%seen,@ids);
    for my $n (@{$g->{seen}}) {
        while ($b->{$n} =~ /==\s*"([A-Za-z0-9]+)"/g) {
            my $lit=$1;
            next if $seen{$lit}++;
            my $id='literal'.scalar(@ids);
            my $chars=join(',',map {"'$_'"} split //,$lit);
            $ls.="theorem $id : \"$lit\" = String.ofList [$chars] := Eq.refl \"$lit\"\n";
            push @ids,$id;
        }
    }
    return () unless @ids;
    my $key='Checked.Format'.scalar(@$libs);
    push @$libs,fill('Format',key=>$key,ls=>$ls,op=>$op,typ=>qualify($g->{scope}{$op},$t),
                     formatters=>join(', ',@ops));
    return map { "$key.$_" } ('fmtEqDef',@ids);
}
sub outer_count {
    my ($b)=@_;
    my @lines=split /\n/,$b;
    for my $i (0..$#lines) {
        next unless $lines[$i] =~ /^  for \w+ in \[:(\w+)\] do *$/;
        my $bound=$1;
        my $sets=0;
        for my $j ($i+1..$#lines) {
            last if $lines[$j] =~ /\S/ && $lines[$j] !~ /^    /;
            $sets=1 if $lines[$j] =~ /[.]set!/;
        }
        next unless $sets;
        my %need=($bound=>1);
        my @ctx;
        for my $j (reverse 0..$i-1) {
            next unless $lines[$j] =~ /^  (let (\w+)(?: *: *Nat)? *:= *(.+?)) *$/;
            my ($line,$var,$expr)=($1,$2,$3);
            next unless delete $need{$var};
            unshift @ctx,$line;
            $need{$_}=1 for $expr =~ /(\w+)/g;
        }
        return join('; ',@ctx,$bound) if @ctx;
    }
    return;
}
sub share_loop {
    my ($g,$libs,$script,$hints)=@_;
    my @fmt=formatting($g,$libs);
    for my $fn (@{$g->{seen}}) {
        my $b=$g->{bodies}{$fn};
        next unless $b =~ /[.]set!/ && $b =~ /\((\w+) *: *ByteArray\) *: *([\w.]+) *:=/;
        my ($arg,$typ)=($1,qualify($g->{scope}{$fn},$2));
        my $count=outer_count($b);
        next unless $count;
        my $ns='Checked.Translate'.scalar(@$libs);
        my $guard="($arg : ByteArray) (h : ($count) = 1)";
        $script =~ s/\Q$hints\E, loop/$fn, loop/g;
        $script =~ s/disch := decide \+kernel/disch := assumption/g;
        $script =~ s/    decide \+kernel/    rfl/g;
        push @$libs,fill('Translate',ns=>$ns,guard=>$guard,typ=>$typ,fn=>$fn,arg=>$arg,small=>$script);
        $libs->[-1]=lowered_rules($g,$libs->[-1]);
        my @args=map { $_ eq $fn ? "$ns.translated" : $_ } split /, /,$hints;
        return "simp -implicitDefEqProofs (disch := decide +kernel) only [".join(', ',@args,@fmt)."]\n    decide +kernel";
    }
    my $extra=join(', ',@fmt);
    $script =~ s/count_eq, wordList\]/count_eq, wordList, $extra]/ if @fmt;
    return $script;
}
# Generate a lemma for a named parallel prefix operation. Its type is checked
# against the source definition, including all the intermediate shifts.
sub prefix_proof {
    my ($g,$src)=@_;
    for my $f (@{$g->{seen}}) {
        my $b=$g->{bodies}{$f};
        my ($w)=$b =~ /\(\w+ \w+ : BitVec (\d+)\) : BitVec \1 :=/;
        next unless $w && $w<=65536 && $b =~ /&&&/ && $b =~ /\|\|\|/;
        my $double='';
        for (my $shift=1; $shift<$w; $shift*=2) { $double.='.double' }
        my $add="theorem add (x y : BitVec $w) : $f x y = x + y := by\n".
           "  have h := (Prefix.start x y)$double.finish (by decide)\n".
           "  exact (congrArg (fun g : BitVec $w => x ^^^ y ^^^ (g <<< 1)) h.symm).trans (Prefix.emit x y)\n";
        $src =~ s/^theorem add \{w .*?^theorem fold_fst/${add}theorem fold_fst/ms;
        return ($src,$f);
    }
    return ($src,'');
}
# Apply the counting rule after lowering the state to Nat or a tuple of Nats.
sub lowered_rules {
    my ($g,$proof)=@_;
    my @r=('(@Checked.ColdBytes.count_eq Nat)');
    for my $n ($proof =~ /Checked\.Tuple(\d+)\.lower/g) {
        push @r,'(@Checked.ColdBytes.count_eq ('.join(' × ',('Nat')x$n).'))';
    }
    my $decls='';
    for my $f (@{$g->{seen}}) {
        my $b=$g->{bodies}{$f};
        if ($b =~ /def \w+\s*:\s*Array UInt32\s*:=\s*#\[/) {
            push @r,"(Checked.ColdBytes.wordList $f)";
        }
        if ($b =~ /def \w+ +\((\w+) *: *UInt32\) +\((\w+) *: *UInt32\) *: *UInt32 *:=\s*\(\1 >>> \2\) *\|\|\| *\(\1 <<< \((\d+) - \2\)\)/) {
            my $w=$3;
            my $lemma='rotateNat'.length($decls);
            $decls.="private theorem $lemma (x n : UInt32) :\n    ($f x n).toNat = (x.toNat >>> (n.toNat % 32)) |||\n      ((x.toNat <<< ((($w : UInt32) - n).toNat % 32)) % 2^32) := by\n  rw [$f, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft]\n";
            $proof =~ s/, \Q$f\E, /, $lemma, /g;
        }
    }
    my $rules=join(', ',@r);
    $proof =~ s/\]\n    simp -implicitDefEqProofs -failIfUnchanged only \[count_eq, wordList\]/, $rules]/;
    $proof =~ s/^(namespace [^\n]+\n)/$1$decls/;
    return $proof;
}
sub optimize {
    my ($defs,$g,$libs,$loaded,$expr)=@_;
    my $d=$g->{bodies};
    my $body=join("\n",map { $d->{$_} } @{$g->{seen}});
    my $lib;
    if ($body =~ /[.]set!/ && $body =~ /Array/) { $lib='ColdBytes' }
    elsif ($body =~ /UInt32/ && $body =~ /for /) { $lib='ColdWords' }
    elsif ($body =~ /BitVec/ && $body =~ /<<</ && $body =~ /&&&/) { $lib='Circuit' }
    elsif ($body =~ /[.]all / && $body =~ /let rec / && $expr =~ / = true$/) {
        return "$expr := ".tree($defs,$g,$libs);
    } elsif ($body =~ /termination_by/ && $body =~ /%/ && $g->{tail} =~ m{^[ ()0-9^+*/%=-]+$}) {
        my $tail=$g->{tail};
        my $expanded=$tail =~ s/([0-9]+)/($1 : Nat)/gr;
        $expr =~ s/\Q$tail\E$/$expanded/;
    } elsif (@{$g->{seen}}==1 && $body =~ /==/ && $expr =~ / = (true|false)$/) {
        return "$expr := Eq.refl $1";
    }
    return "$expr := by decide +kernel" unless $lib;
    my $special='';
    if (!exists $loaded->{$lib}) {
        my $dir=$lib eq 'ColdBytes' ? 'Focus' : 'Margin';
        my $src=read_file("$here/../$dir/$lib.lean");
        if ($lib eq 'Circuit') {
            require "$here/../Rapid/Prefix.pl";
            ($src,$special)=rapid_prefix($g,$src);
        }
        my ($prefix,$script)=split /^macro "/m,$src,2;
        $prefix =~ s/open (\S+) in\s*$/open $1\n/;
        $script =~ s/^.*?\(tactic\| \(\s*//s;
        $script =~ s/\s*\)\)\s*$//;
        push @$libs,$prefix;
        $loaded->{$lib}=$script;
    }
    my $script=$loaded->{$lib};
    my $hints=join(', ',grep { $_ ne $special && $g->{public}{$_} && !($lib eq 'ColdBytes' && $d->{$_} =~ /: String *:=/ && $d->{$_} !~ /Array/) } @{$g->{seen}});
    $script =~ s/\$\[\$hs:ident\],\*/$hints/g;
    if ($lib eq 'ColdWords') {
        $script =~ s/simp -implicitDefEqProofs/simp -implicitDefEqProofs -dsimp/g;
    }
    if ($lib eq 'ColdBytes') {
        $script=tuple_rules($g,$libs,$script);
        my $from=scalar @$libs;
        $script=share_loop($g,$libs,$script,$hints);
        # Skip the subsidiary definitional pass at dependent arguments
        # when simplifying a rewritten byte loop. Lean checks the result.
        for my $piece ($script, @$libs[$from..$#$libs]) {
            $piece =~ s/simp -implicitDefEqProofs/simp +implicitDefEqProofs -dsimp -iota/g;
        }
    }
    return "$expr := by\n    $script";
}
sub header {
    my ($body)=@_;
    my $start="module\nprelude\n";
    # Lower simple notation so a term proof can use the prelude alone.
    my $small=$body;
    if ($small =~ /== / && $small =~ /def /) {
        $small =~ s{:= \((\w+) ([+*]) (\w+)\) == (\w+)$}{
            ':= BEq.beq ('.($2 eq '+' ? 'HAdd.hAdd' : 'HMul.hMul')." $1 $3) $4"
        }mge;
        $small =~ s/:= (\w+) == (\w+)$/:= BEq.beq $1 $2/mg;
        $small =~ s/^(theorem \w+ : )([\w.]+(?: \w+)*) = (true|false) := /$1Eq ($2) $3 := /mg;
    }
    my $literal=$small =~ s/by decide \+kernel//gr;
    if ($small =~ /theorem / && $small !~ /^(?!(?:namespace |end |set_option |open |def |\@\[implemented_by |theorem ))./m &&
        $literal !~ /[^\w.:\@=()\[\] \n]|(?<!:)=/) {
        # Term-only proofs do not invoke the simp linter. Leave user settings
        # for the tactics themselves intact.
        $small =~ s/^set_option linter[.]unusedSimpArgs false\n//mg unless $small =~ /:= by /;
        my $lib = $small =~ /by decide \+kernel/ ? 'Tactics' : 'Prelude';
        return $start."public import Init.$lib\npublic section\n".$small;
    }
    my (@libs,%included);
    my $wide=($body =~ /\b(?:UInt\d+|ByteArray|Array|String|Char|Float)\b/);
    # Keep the original word instance environment for UInt, ByteArray and String.
    if ($wide) {
        @libs=qw(Data.String.Basic Data.Range.Lemmas Data.UInt.Bitwise Data.BitVec.Bitblast
          Data.BitVec.Package WFTactics WFComputable SimpLemmas Simproc Data.List.Nat.Range ByCases
          Omega NotationExtra Ext Data.BitVec.Bootstrap Data.Array.Bootstrap Data.List.Monadic
          Data.List.Range Data.Array.Lemmas Data.String.Lemmas.Basic Data.ByteArray.Lemmas
          Data.UInt.Lemmas Data.BitVec.Lemmas Data.Nat.Mod);
        @libs=grep { !/^(?:Data\.BitVec\.(?:Bitblast|Package)|WFTactics|WFComputable|Omega|Ext)$/ } @libs
          if $body !~ /BitVec |termination_by/;
    } else {
        @libs=('Tactics');
        push @libs,qw(Data.List.Basic Data.Nat.Basic) if $body =~ /\b(?:List|BitVec)\b|\[\]/;
        push @libs,qw(WF Data.Nat.Basic) if $body =~ /WellFounded\.Nat\.fix/;
        if ($body =~ /termination_by/) {
            my $wf=(()=$body =~ /^termination_by /mg)==(()=$body =~ /^set_option debug[.]rawDecreasingByGoal true in/mg) ? 'WF' : 'WFTactics';
            push @libs, $wf, 'Data.Nat.Basic';
        }
        if ($body =~ /BitVec/) {
            push @libs,qw(Data.BitVec.Bootstrap Data.BitVec.Bitblast Data.BitVec.Lemmas
                          Data.Range.Lemmas Data.List.Monadic SimpLemmas);
            push @libs,qw(Data.BitVec.Package Ext) unless $body =~ /namespace Checked[.]Circuit.*theorem invariant /s;
        }
    }
    $start.="public import Init.$_\n" for grep { !$included{$_}++ } @libs;
    $start.="import all Init.Data.Range.Basic\n" if $wide || $body =~ /for /;
    return $start."public section\n".$body;
}
# The index lists only module names from the stock distribution, never
# declarations or serialized environments. Keep import-all resolution in Lean.
sub setup {
    my ($root,$text)=@_;
    my @todo=($text =~ /^public import (Init\.[\w.]+)$/mg);
    my %skip=map { $_=>1 } ($text =~ /^import all (Init\.[\w.]+)$/mg);
    my %deps=('Init.Prelude'=>[]);
    # No index scan for a source that only imports the prelude.
    my $index=(@todo==1 && $todo[0] eq 'Init.Prelude')?'':read_file("$here/modules.txt");
    for my $line (split /\n/,$index) {
        my ($k,@more)=split / /,$line;
        $deps{$k}=\@more;
    }
    $root =~ s/([\\"])/\\$1/g;
    die "bad root" if $root =~ /[\x00-\x1f]/;
    my @arts;
    for (my $i=0; $i<@todo; ++$i) {
        my $k=$todo[$i];
        next if $skip{$k}++ || !exists $deps{$k};
        my $base=$root.'/lib/lean/'.($k =~ s{\.}{/}gr);
        push @arts,qq{"$k":[["$base.olean"],["$base.ir.sig","$base.ir"]]};
        push @todo,@{$deps{$k}};
    }
    return '{"name":"Proof","isModule":true,"importArts":{'.join(',',@arts).'},"plugins":[],"dynlibs":[],"options":{}}';
}
my ($mode,$root,$proofs,@files)=@ARGV;
die "expected MODE ROOT GOALS DEFINITIONS..." unless @files && $mode =~ /^(direct|cold)$/;
my ($defs,$queries,$groups)=slice(join("\n",map {read_file($_)} @files)."\n",read_file($proofs));
my (@libs,%loaded);
my $i=0;
if ($mode eq 'cold') {
    # Load a lowering pass only when the input contains its syntax.
    if ($defs =~ /^noncomputable def \w+ (?:\([^\n]*? : Nat\) : Nat|: Nat → )/m) {
        require "$here/../Scalar/Nat.pl";
        $defs=scalar_pass($defs);
        if ($defs =~ /^termination_by /m) {
            require "$here/../Rapid/Fix.pl";
            $defs=lower_fix($defs);
        }
    }
    $queries =~ s{^((?:\#time )?theorem [\w.'!?]+ *: *[^\n]*) := by decide \+kernel$}{
        optimize($defs,$groups->[$i++],\@libs,\%loaded,$1)
    }mge;
    die "goal count" unless $i==@$groups;
}
for (@libs) { s{^(private )?def }{($1 // "") . "noncomputable def "}mge }
my $body=$defs.join("\n",@libs)."\n".$queries;
$body =~ s/^[ \t]*\n//mg;
$body =~ s/^#time theorem /theorem /mg;
my $text=header($body);
if ($root eq '-') { print $text; exit 0 }
opendir my $cwd,'.' or die $!;
die "expected an empty directory" if grep { !/^\.\.?$/ } readdir $cwd;
closedir $cwd;
write_file('Proof.lean',$text);
my @args;
if ($text =~ /^import all Init\./m) {
    write_file('Proof.setup.json',setup($root,$text));
    push @args,'--setup=Proof.setup.json';
}
exec "$root/bin/lean",'-M4800','-j1','-DElab.async=false','-Dlinter.all=false',@args,'-o','Proof.olean','Proof.lean' or die $!;
