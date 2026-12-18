/-!
An algebraic certificate for parallel-prefix adders. The only bit-level
reasoning is the single full-adder truth table, independent of word width.
-/
namespace Checked.Circuit
namespace Prefix
open BitVec
variable {w : Nat}

/-- Each output bit either generates a carry or propagates the
carry coming from a position `distance` bits below. -/
def Summary (out g p : BitVec w) (distance : Nat) : Prop :=
  out = g ||| (p &&& (out <<< distance))

theorem Summary.double {out g p : BitVec w} {n : Nat} (h : Summary out g p n) :
    Summary out (g ||| (p &&& (g <<< n))) (p &&& (p <<< n)) (n + n) := by
  unfold Summary at *
  refine h.trans ?_
  have hshift := congrArg (fun x : BitVec w => x <<< n) h
  rw [hshift, shiftLeft_or_distrib, shiftLeft_and_distrib, and_or_distrib_left,
      BitVec.or_assoc, BitVec.and_assoc, shiftLeft_add]

theorem Summary.finish {out g p : BitVec w} {n : Nat} (h : Summary out g p n)
    (hn : w ≤ n) : out = g := by
  simpa only [Summary, shiftLeft_eq_zero hn, and_zero, or_zero] using h

def carries (x y : BitVec w) : BitVec w :=
  (x &&& y) ||| ((x ^^^ y) &&& (x ^^^ y ^^^ (x + y)))

theorem carries_bit (x y : BitVec w) (i : Nat) (hi : i < w) :
    (carries x y).getLsbD i = carry (i + 1) x y false := by
  simp only [carries, getLsbD_or, getLsbD_and, getLsbD_xor, getLsbD_add hi, carry_succ]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases carry i x y false <;> rfl

theorem carries_in (x y : BitVec w) : x ^^^ y ^^^ (x + y) = (carries x y <<< 1) := by
  apply eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_xor, getLsbD_xor, getLsbD_add hi,
    ← Bool.xor_assoc (x.getLsbD i) (y.getLsbD i) (carry i x y false),
    ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, getLsbD_shiftLeft]
  cases i with
  | zero => simp
  | succ k => simp [hi, carries_bit x y k (Nat.lt_of_succ_lt hi)]

theorem start (x y : BitVec w) :
    Summary (carries x y) (x &&& y) (x ^^^ y) 1 := by
  unfold Summary
  rw [← carries_in]
  rfl

theorem emit (x y : BitVec w) : x ^^^ y ^^^ (carries x y <<< 1) = x + y := by
  rw [← carries_in, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

end Prefix

/-- Recognize the expanded parallel prefix expression at any width up to 64.
The caller supplies no theorem or identifier for the implementation. -/
theorem add {w : Nat} (x y : BitVec w) (hw : w ≤ 64) :
    (let g0 := x &&& y
     let p0 := x ^^^ y
     let g1 := g0 ||| (p0 &&& (g0 <<< 1))
     let p1 := p0 &&& (p0 <<< 1)
     let g2 := g1 ||| (p1 &&& (g1 <<< 2))
     let p2 := p1 &&& (p1 <<< 2)
     let g3 := g2 ||| (p2 &&& (g2 <<< 4))
     let p3 := p2 &&& (p2 <<< 4)
     let g4 := g3 ||| (p3 &&& (g3 <<< 8))
     let p4 := p3 &&& (p3 <<< 8)
     let g5 := g4 ||| (p4 &&& (g4 <<< 16))
     let p5 := p4 &&& (p4 <<< 16)
     let g6 := g5 ||| (p5 &&& (g5 <<< 32))
     p0 ^^^ (g6 <<< 1)) = x + y := by
  have h := (Prefix.start x y).double.double.double.double.double.double.finish hw
  exact (congrArg (fun g : BitVec w => x ^^^ y ^^^ (g <<< 1)) h.symm).trans (Prefix.emit x y)

/-- Drop state evolution under a projection with a known constant value. -/
theorem fold_fst {α β γ : Type} (xs : List α) (f : β × γ → α → β × γ)
    (b : β) (c : γ) (step : ∀ s i, (f (b,s) i).1 = b) :
    (xs.foldl f (b,c)).1 = b := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have he : f (b,c) x = (b, (f (b,c) x).2) := Prod.ext (step c x) rfl
    rw [he]
    exact ih _

end Checked.Circuit

macro "reduce_circuit" "[" hs:ident,* "]" : tactic =>
  `(tactic| (
    simp -failIfUnchanged (disch := decide +kernel) [$[$hs:ident],*, Checked.Circuit.add]
    all_goals try rw [Checked.Circuit.fold_fst _ _ _ _ (by intros; rfl)]
    all_goals decide +kernel
  ))
