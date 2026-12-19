# Compile an elementary two-argument decreasing recursion directly into
# Lean's own PSigma / WellFounded.Nat.fix form. The zero result and next
# state can be arbitrary simple Nat expressions, parsed by Scalar/Nat.pl.
use strict;
use warnings;

sub fix_pair {
    my ($decl,$fn,$x,$y,$test,$base,$next)=@_;
    return $decl if $x eq $y || $test eq $x || $test eq $y || $x eq $fn || $y eq $fn;
    return $decl if grep { /^(?:_|rapid\w*|Nat|PSigma|WellFounded)$/ } ($x,$y,$test);
    my ($z,$v)=eval { map { nat_term($_,'Nat',[$x,$y],{}) } ($base,$next) };
    return $decl unless defined $v;
    return <<"LEAN";
noncomputable def $fn ($x $y : Nat) : Nat :=
  let rapidMeasure := fun rapidArg : PSigma (fun _ : Nat => Nat) =>
    PSigma.casesOn (motive := fun _ => Nat) rapidArg (fun _ rapidRight => rapidRight)
  WellFounded.Nat.fix (motive := fun _ => Nat) rapidMeasure
    (fun rapidArg => PSigma.casesOn
      (motive := fun rapidPair => (∀ rapidNext, rapidMeasure rapidNext < rapidMeasure rapidPair → Nat) → Nat) rapidArg
      (fun $x $y rapidRecur => if $test : $y = 0 then $z else
        rapidRecur ⟨$v, Nat.mod $x $y⟩ (Nat.mod_lt $x (Nat.pos_of_ne_zero $test))))
    ⟨$x, $y⟩
LEAN
}

sub lower_fix {
    my ($src)=@_;
    my $id=qr/[A-Za-z_][A-Za-z_0-9']*/;
    $src =~ s{^set_option debug\.rawDecreasingByGoal true in\nnoncomputable def ($id) \(($id) ($id) : Nat\) : Nat :=\n  if ($id) : \3 = 0 then ([^\n]+)\n  else \1 (\w+|\([^\n]+\)) \(Nat\.mod \2 \3\)\ntermination_by \3\ndecreasing_by exact Nat\.mod_lt \2 \(Nat\.pos_of_ne_zero \4\)\n}{fix_pair(substr($src,$-[0],$+[0]-$-[0]),$1,$2,$3,$4,$5,$6)}gme;
    return $src;
}
1;
