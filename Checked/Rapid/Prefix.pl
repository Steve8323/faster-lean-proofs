# Load alongside Scalar/prepare.pl, retaining prefix_proof for other shapes.
# Return the same (library text, operator to omit from unfold hints) pair.
use strict;
use warnings;

sub rapid_prefix {
    my ($g,$src)=@_;
    my ($check,$op)=@{$g->{seen}};
    return prefix_proof($g,$src) unless @{$g->{seen}} == 2
        && $g->{tail} =~ /^ +[0-9_]+ = true$/
        && $g->{bodies}{$check} =~ /\(\w+ : Nat\) *: *Bool *:= *Id\.run do/
        && $g->{bodies}{$check} =~ /for \w+ in \[:\w+\] do/
        && $g->{bodies}{$check} =~ /!= .*\+/;
    my $body=$g->{bodies}{$op};
    my ($w)=$body =~ /\(\w+ \w+ : BitVec (\d+)\) : BitVec \1 :=/;
    return prefix_proof($g,$src) unless $w && $w<=65536
        && $body =~ /&&&/ && $body =~ /\|\|\|/ && $body =~ /\^\^\^/;
    my $chain='';
    for (my $n=1; $n<$w; $n*=2) { $chain.='.double' }
    # Share one bitwise calculation between the initial transfer equation and
    # the reconstructed sum. Derive the number of stages from the operand width.
    my $lean=<<'LEAN';
namespace Checked.Circuit
namespace Prefix
open BitVec
variable {w : Nat}
def carries (x y : BitVec w) : BitVec w :=
  (x &&& y) ||| ((x ^^^ y) &&& (x ^^^ y ^^^ (x + y)))
theorem cancel : ∀ a b c : Bool, ((a ^^ b) ^^ (a ^^ (b ^^ c))) = c := by decide
theorem gate : ∀ a b c : Bool, Bool.atLeastTwo a b c = ((a && b) || ((a ^^ b) && c)) := by decide
theorem incoming (x y : BitVec w) :
    x ^^^ y ^^^ (x + y) = (carries x y <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_xor, getLsbD_xor, getLsbD_add hi, cancel, getLsbD_shiftLeft, decide_eq_true hi]
  cases i with
  | zero => exact carry_zero
  | succ k =>
    have hk := Nat.lt_of_succ_lt hi
    simp only [Nat.succ_lt_succ_iff, Nat.not_lt_zero, decide_false, Bool.not_false,
      Bool.true_and, Nat.succ_sub_one, carries, getLsbD_or, getLsbD_and, getLsbD_xor,
      getLsbD_add hk, cancel, carry_succ, gate]
def Summary (x y g p : BitVec w) (n : Nat) : Prop :=
  carries x y = g ||| (p &&& (carries x y <<< n))
theorem start (x y : BitVec w) :
    Summary x y (x &&& y) (x ^^^ y) 1 :=
  congrArg (fun t => (x &&& y) ||| ((x ^^^ y) &&& t)) (incoming x y)
theorem Summary.double {x y g p : BitVec w} {n : Nat} (h : Summary x y g p n) :
    Summary x y (g ||| (p &&& (g <<< n))) (p &&& (p <<< n)) (n + n) := by
  unfold Summary at *
  refine h.trans ?_
  have shift := congrArg (fun z : BitVec w => z <<< n) h
  rw [shift, shiftLeft_or_distrib, shiftLeft_and_distrib, and_or_distrib_left,
      BitVec.or_assoc, BitVec.and_assoc, shiftLeft_add]
theorem Summary.finish {x y g p : BitVec w} {n : Nat} (h : Summary x y g p n)
    (hn : w ≤ n) : x ^^^ y ^^^ (g <<< 1) = x + y := by
  have out : carries x y = g := by
    simpa only [Summary, shiftLeft_eq_zero hn, and_zero, or_zero] using h
  rw [← out, ← incoming, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
end Prefix
theorem add (x y : BitVec $w) : $op x y = x + y :=
  (Prefix.start x y)$chain.finish (by decide)
theorem fold_fst {α β γ : Type} (xs : List α) (f : β × γ → α → β × γ)
    (b : β) (c : γ) (step : ∀ s i, (f (b,s) i).1 = b) :
    (xs.foldl f (b,c)).1 = b := by
  induction xs generalizing c with
  | nil => rfl
  | cons i xs ih =>
    have he : f (b,c) i = (b, (f (b,c) i).2) := Prod.ext (step c i) rfl
    exact (congrArg (fun t => (xs.foldl f t).1) he).trans (ih _)
theorem invariant (n : Nat) : $check n = true := by
  first
  | simp -dsimp only [$check, add, bne_self_eq_false, Bool.false_eq_true, ite_false,
      Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      pure_bind, Id.run_bind, Id.run_pure, Prod.fst, Prod.snd]
    rw [fold_fst _ _ _ _ (by intros; rfl)]
    all_goals rfl
  | simp [$check, add]
    rw [fold_fst _ _ _ _ (by intros; rfl)]
    all_goals rfl
end Checked.Circuit
macro "reduce_circuit" "[" hs:ident,* "]" : tactic =>
  `(tactic| (exact Checked.Circuit.invariant _))
LEAN
    my %arg=(w=>$w,op=>$op,chain=>$chain,check=>$check);
    $lean =~ s/\$(\w+)/$arg{$1}/g;
    return ($lean,$op);
}
1;
