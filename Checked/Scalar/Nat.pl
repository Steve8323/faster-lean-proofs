# Lower a restricted first-order Nat grammar. Unknown forms keep the input.
# Expressions carry their type. In particular, never replace BEq with Nat.beq.
use strict;
use warnings;
my %priority=('&&'=>1,'=='=>2,'+'=>3,'-'=>3,'*'=>4,'/'=>4,'%'=>4,'^'=>5);
my %operation=('&&'=>'Bool.and','=='=>'BEq.beq','+'=>'Nat.add','-'=>'Nat.sub',
               '*'=>'Nat.mul','/'=>'Nat.div','%'=>'Nat.mod','^'=>'Nat.pow');
my $id=qr/[A-Za-z_][A-Za-z_0-9']*/;
sub nat_arg;
sub nat_expr;
sub nat_arg {
    my ($t,$v,$arity)=@_;
    my $x=shift @$t;
    die unless defined $x;
    if ($x eq '(') {
        my @r=nat_expr($t,$v,$arity,0);
        die unless @$t && shift(@$t) eq ')';
        return @r;
    }
    return ("(nat_lit $x)",'Nat') if $x =~ /^(?:0|[1-9][0-9]*)$/;
    return ($x,'Nat') if $v->{$x};
    die unless exists $arity->{$x};
    my ($count,$pred)=@{$arity->{$x}};
    my $fn=$x;
    if (defined $pred) {
        die unless @$t && shift(@$t) eq $pred;
        $fn='scalarPrev.1';
    }
    for (1..$count) {
        my ($a,$type)=nat_arg($t,$v,$arity);
        die unless $type eq 'Nat';
        $fn.=" $a";
    }
    return ("($fn)",'Nat');
}
sub nat_expr {
    my ($t,$v,$arity,$min)=@_;
    die unless @$t;
    if ($t->[0] eq 'if') {
        shift @$t;
        my ($c,$ct)=nat_expr($t,$v,$arity,0);
        die unless $ct eq 'Bool' && @$t && shift(@$t) eq 'then';
        my ($a,$at)=nat_expr($t,$v,$arity,0);
        die unless @$t && shift(@$t) eq 'else';
        my ($b,$bt)=nat_expr($t,$v,$arity,0);
        die unless $at eq $bt;
        return ("(if $c then $a else $b)",$at);
    }
    if ($t->[0] eq 'let') {
        shift @$t;
        my $var=shift @$t;
        die unless defined $var && $var =~ /^$id$/ && !$v->{$var} && !exists $arity->{$var};
        if (@$t && $t->[0] eq ':') { shift @$t; die unless @$t && shift(@$t) eq 'Nat' }
        die unless @$t && shift(@$t) eq ':=';
        my ($a,$at)=nat_expr($t,$v,$arity,0);
        die unless $at eq 'Nat' && @$t && shift(@$t) eq ';';
        my ($b,$bt)=nat_expr($t,{%$v,$var=>1},$arity,0);
        return ("(let $var := $a; $b)",$bt);
    }
    my ($s,$type)=nat_arg($t,$v,$arity);
    while (@$t && ($priority{$t->[0]} // -1) >= $min) {
        my $op=shift @$t;
        my ($b,$bt)=nat_expr($t,$v,$arity,$priority{$op}+($op eq '^'?0:1));
        die unless $type eq $bt && $bt eq ($op eq '&&'?'Bool':'Nat');
        $type='Bool' if $op eq '==';
        $s="($operation{$op} $s $b)";
    }
    return ($s,$type);
}
sub nat_term {
    my ($body,$type,$vars,$arity)=@_;
    $body =~ s/^( *let [^\n;]+)\n/$1;\n/mg;
    my @t;
    while ($body =~ /\G\s*($id|[0-9]+|==|:=|&&|[()+*%^:\/;-])/gc) { push @t,$1 }
    die unless $body =~ /\G\s*\z/;
    my ($v,$got)=nat_expr(\@t,{map {$_=>1} @$vars},$arity,0);
    die unless !@t && $got eq $type;
    return $v;
}
sub nat_decl {
    my ($decl,$env)=@_;
    return $decl if $decl =~ /\bscalar(?:Prev|Index|Below|Arg|Step)\b/;
    if ($decl =~ /^noncomputable def ($id) : ((?:Nat → )+Nat)\n  \| 0, ([^\n]+?) => ([^\n]+)\n  \| ($id) \+ 1, ([^\n]+?) =>\n((?:    [^\n]*\n)+)\z/) {
        my ($name,$ty,$base,$zero,$pred,$step,$next)=($1,$2,$3,$4,$5,$6,$7);
        my @args=split /, /,$step;
        my @first=split /, /,$base;
        my %distinct=map {$_=>1} ($pred,@args);
        my $n=scalar @args;
        return $decl unless $n && @first==$n && $ty eq join(' → ',('Nat')x($n+2)) &&
            keys(%distinct)==$n+1 && !(grep { !/^$id$/ || $_ eq '_' || $_ eq $name } keys %distinct);
        # The arguments move above both branches. Never capture a global
        # used in the zero branch or shadow a previously translated name.
        return $decl if grep {exists $env->{$_}} keys %distinct;
        for (0..$#first) {return $decl unless $first[$_] eq '_' || $first[$_] eq $args[$_]}
        my $z=nat_term($zero,'Nat',[grep {$_ ne '_'} @first],$env);
        my $s=nat_term($next,'Nat',[$pred,@args],{%$env,$name=>[$n,$pred]});
        die unless $s =~ /scalarPrev\.1 /;
        my $motive='(motive := fun _ => '.join(' → ',('Nat')x($n+1)).')';
        $env->{$name}=[$n+1];
        return "noncomputable def $name (scalarArg : Nat) : ".join(' → ',('Nat')x($n+1))." :=\n".
          "  Nat.brecOn $motive scalarArg\n".
          "    (fun scalarIndex scalarBelow @args =>\n".
          "      Nat.casesOn (motive := fun scalarStep => Nat.below $motive scalarStep → Nat)\n".
          "        scalarIndex (fun _ => $z)\n".
          "        (fun $pred scalarPrev => $s) scalarBelow)\n";
    }
    if ($decl =~ /^noncomputable def ($id)(?: \(([a-zA-Z_0-9 ]+) : Nat\))? : (Nat|Bool) :=\n((?:  [^\n]*\n)+)\z/) {
        my ($name,$args,$type,$expr)=($1,$2,$3,$4);
        my @args=defined $args ? split(/ /,$args) : ();
        my %distinct=map {$_=>1} @args;
        return $decl unless keys(%distinct)==@args;
        return $decl unless keys %$env && !grep { !/^$id$/ || $_ eq '_' } @args;
        my $v=nat_term($expr,$type,\@args,$env);
        $env->{$name}=[scalar @args] if $type eq 'Nat';
        return "noncomputable def $name".(defined $args?" ($args : Nat)":'')." : $type :=\n  $v\n";
    }
    # Nat-valued well-founded recursion with a direct modular decrease
    # certificate. Keep the supplied proof and every branch of the definition.
    if ($decl =~ /^noncomputable def $id \(([a-zA-Z_0-9 ]+) : Nat\) : Nat :=\n(?:  [^\n]*\n)+termination_by ($id)\ndecreasing_by exact Nat\.mod_lt ($id) \(Nat\.pos_of_ne_zero $id\)\n\z/) {
        my ($args,$measure,$value)=($1,$2,$3);
        my %bound=map {$_=>1} split / /,$args;
        return $decl unless $bound{$measure} && $bound{$value};
        return $decl if $decl =~ /\b(?:let|match|fun|do|have|where)\b/;
        my $v=$decl;
        return $decl unless $v =~ s/\(\Q$value\E % \Q$measure\E\)/(Nat.mod $value $measure)/g;
        return "set_option debug.rawDecreasingByGoal true in\n".$v;
    }
    return $decl;
}
sub scalar_pass {
    my ($src)=@_;
    my %env;
    my @chunks=split /(?=^[^ \n])/m,$src;
    # A termination clause is attached to its preceding declaration.
    my $out='';
    for (my $i=0;$i<@chunks;$i++) {
        my $s=$chunks[$i];
        if ($s =~ /^(?:namespace|end) /) {%env=()}
        if ($s =~ /^noncomputable def /) {
            if ($i+2<@chunks && $chunks[$i+1] =~ /^termination_by / && $chunks[$i+2] =~ /^decreasing_by /) {
                $s.=$chunks[$i+1].$chunks[$i+2];
                $i+=2;
            }
            $s=eval { nat_decl($s,\%env) } // $s;
        }
        $out.=$s;
    }
    return $out;
}
1;
