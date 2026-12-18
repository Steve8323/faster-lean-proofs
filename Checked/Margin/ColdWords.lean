namespace Checked.Reduce
theorem yieldIf {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then pure (ForInStep.yield a) else pure (ForInStep.yield b) : Id (ForInStep α)) =
      pure (ForInStep.yield (if p then a else b)) := by
  split <;> rfl
theorem range_loop {α : Type} (n : Nat) (z : α) (f : Nat → α → α) :
    (forIn [:n] z (fun i a => pure (ForInStep.yield (f i a))) : Id α) =
      pure ((List.range n).foldl (fun a i => f i a) z) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      List.range_eq_range']
  simp
theorem lookup {α : Type} [Inhabited α] (f : Nat → α) (n i : Nat) :
    ((List.range n).map f).toArray[i]! = if i < n then f i else default := by
  split
  next h =>
    rw [getElem!_pos _ _ (by simpa using h)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
  next h => rw [getElem!_neg _ _ (by simpa using h)]
def run {α : Type} (f : α → Nat → α) (z : α) (n : Nat) : α :=
  Nat.rec (motive := fun _ => α) z (fun i s => f s i) n
theorem fold {α : Type} (n : Nat) (f : α → Nat → α) (z : α) :
    (List.range n).foldl f z = run f z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl
end Checked.Reduce
namespace Checked.Words
theorem transport {α β γ : Type} (encode : α → β) (decode : β → α)
    (left : ∀ x, decode (encode x) = x) (f : α → γ → α) (z : α) (xs : List γ) :
    encode (xs.foldl f z) = xs.foldl (fun s i => encode (f (decode s) i)) (encode z) := by
  exact (List.foldl_hom encode (fun x y => by simp only [left])).symm
theorem wordFold {γ : Type} (f : UInt32 → γ → UInt32) (z : UInt32) (xs : List γ) :
    (xs.foldl f z).toNat =
      xs.foldl (fun s i => (f (UInt32.ofNat s) i).toNat) z.toNat :=
  transport UInt32.toNat UInt32.ofNat (fun _ => UInt32.ofNat_toNat) f z xs
theorem wordEq (x y : UInt32) : (x == y) = (x.toNat == y.toNat) :=
  Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq, UInt32.toNat_inj])
theorem cond (p : Prop) [Decidable p] (x y : UInt32) :
    (if p then x else y).toNat = if p then x.toNat else y.toNat := by split <;> rfl
theorem bytesFold {γ : Type} (f : ByteArray → γ → ByteArray) (z : ByteArray) (xs : List γ) :
    (xs.foldl f z).data =
      xs.foldl (fun s i => (f ⟨s⟩ i).data) z.data :=
  transport ByteArray.data ByteArray.mk (fun _ => rfl) f z xs
theorem byteSize (b : ByteArray) : b.size = b.data.size := rfl
theorem byteRead (b : ByteArray) (i : Nat) : b.get! i = b.data[i]! := rfl
theorem byteEmpty (n : Nat) : (ByteArray.emptyWithCapacity n).data = #[] := rfl
end Checked.Words
macro "cold_words" "[" hs:ident,* "]" : tactic =>
  `(tactic| (
    simp -implicitDefEqProofs -failIfUnchanged only [$[$hs:ident],*, Checked.Reduce.yieldIf,
      Checked.Reduce.range_loop, List.foldl_push_eq_append, Array.emptyWithCapacity_eq,
      Array.empty_append, pure_bind, Id.run_pure, Id.run_bind, List.foldl_map, Checked.Reduce.lookup]
    simp -implicitDefEqProofs -failIfUnchanged only [Checked.Words.wordFold, Checked.Words.cond,
      bne_eq, Checked.Words.wordEq, UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_or,
      UInt32.toNat_add, UInt32.toNat_sub, UInt32.toNat_mul, UInt32.toNat_mod,
      UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, UInt32.toNat_not,
      Nat.toUInt32, UInt32.toNat_ofNat', UInt32.toNat_ofNat, UInt8.toNat_toUInt32,
      Checked.Words.byteRead, Checked.Words.byteSize, Checked.Words.bytesFold,
      Checked.Words.byteEmpty, ByteArray.data_push, List.foldl_push_eq_append, Array.empty_append,
      List.size_toArray, List.length_map, List.length_range, Checked.Reduce.lookup, Id.run_pure,
      Nat.mod_mod, Nat.reducePow, Nat.reduceMod]
    simp -implicitDefEqProofs -failIfUnchanged only [Checked.Reduce.fold]
    decide +kernel))
