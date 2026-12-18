namespace Checked.ColdBytes
theorem loop {α : Type} (l n : Nat) (z : α) (f : Nat → α → α) :
    (forIn [l:n] z (fun i a => pure (ForInStep.yield (f i a))) : Id α) =
      pure ((List.range' l (n-l)).foldl (fun a i => f i a) z) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp [Std.Legacy.Range.size]
theorem once (l n : Nat) (h : n = 1) : List.range' l n = [l] := by subst n; rfl
def count {α : Type} (f : α → Nat → α) (z : α) (l n : Nat) : α :=
  Nat.rec (motive := fun _ => α) z (fun i a => f a (l+i)) n
theorem count_eq {α : Type} (n l : Nat) (f : α → Nat → α) (z : α) :
    (List.range' l n).foldl f z = count f z l n := by
  rw [List.range'_eq_map_range, List.foldl_map]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl
variable {α : Type}
def tab (n : Nat) (f : Nat → α) : Array α :=
  Array.ofFn (n := n) fun i => f i.val
theorem size (n : Nat) (f : Nat → α) : (tab n f).size = n := Array.size_ofFn
theorem atIdx (n : Nat) (f : Nat → α) (j : Nat) (h : j < (tab n f).size) :
    (tab n f)[j] = f j := Array.getElem_ofFn h
theorem get [Inhabited α] (n : Nat) (f : Nat → α) (j : Nat) :
    (tab n f)[j]! = if j < n then f j else default := by
  split
  next h => rw [getElem!_pos _ _ (by rwa [size]), atIdx]
  next h => rw [getElem!_neg _ _ (by rwa [size])]
theorem bytes (b : ByteArray) (i : Nat) : b.get! i = b.data[i]! := rfl
theorem byteSize (b : ByteArray) : b.size = b.data.size := rfl
theorem byteEmpty (n : Nat) : (ByteArray.emptyWithCapacity n).data = #[] := rfl
theorem adds (xs : List Nat) (b : ByteArray) (f : Nat → UInt8) :
    (xs.foldl (fun a i => a.push (f i)) b).data = b.data ++ (xs.map f).toArray := by
  rw [← List.foldl_push_eq_append]
  exact (List.foldl_hom ByteArray.data (fun _ _ => rfl)).symm
theorem append [Inhabited α] (a b : Array α) (i : Nat) :
    (a ++ b)[i]! = (if i < a.size then a[i]! else b[i - a.size]!) := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl
theorem push [Inhabited α] (a : Array α) (v : α) (i : Nat) :
    (a.push v)[i]! = (if i = a.size then v else a[i]!) := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl
theorem lookup [Inhabited α] (f : Nat → α) (l n i : Nat) :
    ((List.range' l n).map f).toArray[i]! = if i < n then f (l + i) else default := by
  split
  next h =>
    rw [getElem!_pos _ _ (by simpa using h)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.one_mul]
  next h => rw [getElem!_neg _ _ (by simpa using h)]
def lane (p i : Nat) : UInt32 := UInt32.ofNat (p >>> (32 * i))
def store (p i x : Nat) : Nat :=
  let k := 32 * i
  p ^^^ ((((p >>> k) ^^^ x) &&& (2^32 - 1)) <<< k)
private theorem lane_store (p i x j : Nat) :
    lane (store p i x) j = if i = j then UInt32.ofNat x else lane p j := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  split <;> simp only [lane, UInt32.toBitVec_ofNat', BitVec.getLsbD_ofNat,
    decide_eq_true hk, Bool.true_and]
  · rename_i hij
    subst j
    simp only [store, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft,
      Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.add_sub_cancel_left,
      Nat.le_add_right, decide_eq_true hk, decide_true, Bool.true_and, Bool.and_true,
      ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · rename_i hij
    simp only [store, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft,
      Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases h : 32 * j + k ≥ 32 * i
    · have a : 32 * j + k < 32 * (j+1) := Nat.add_lt_add_left hk _
      have b : i < j := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ
        (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h a))) hij
      have c : 32 * i + 32 ≤ 32 * j := Nat.mul_le_mul_left 32 b
      have ho : ¬ (32 * j + k - 32 * i < 32) :=
        Nat.not_lt_of_ge (Nat.le_sub_of_add_le' (Nat.le_trans c (Nat.le_add_right _ _)))
      simp [ho]
    · simp [h]

theorem startZero (n : Nat) : Array.replicate n (0 : UInt32) = tab n (lane 0) := by
  apply Array.ext (by rw [Array.size_replicate, size])
  intro j h h'
  rw [Array.getElem_replicate h, atIdx]
  simp [lane]

theorem set_lane (n p i : Nat) (x : UInt32) :
    (tab n (lane p)).set! i x = tab n (lane (store p i x.toNat)) := by
  rw [Array.set!_eq_setIfInBounds]
  apply Array.ext (by rw [Array.size_setIfInBounds, size, size])
  intro j hj _
  rw [Array.size_setIfInBounds] at hj
  rw [Array.getElem_setIfInBounds hj, atIdx, atIdx, lane_store, UInt32.ofNat_toNat]

theorem packedUpdate {β : Type} (xs : List β) (idx : Array UInt32 → β → Nat)
    (value : Array UInt32 → β → UInt32) (n p : Nat) :
    xs.foldl (fun a i => a.set! (idx a i) (value a i)) (tab n (lane p)) =
    tab n (lane (xs.foldl (fun s i => store s (idx (tab n (lane s)) i) (value (tab n (lane s)) i).toNat) p)) :=
  List.foldl_hom (fun q => tab n (lane q)) (fun _ _ => set_lane ..)
theorem wordList (a : Array UInt32) (i : Nat) : a[i]! = a.toList[i]! :=
  Array.getElem!_toList.symm

end Checked.ColdBytes
open Checked.ColdBytes in
macro "cold_bytes" "[" hs:ident,* "]" : tactic =>
  `(tactic| (
    simp -implicitDefEqProofs -failIfUnchanged only [$[$hs:ident],*, loop,
      pure_bind, Id.run_bind, Id.run_pure, Nat.sub_zero]
    simp -implicitDefEqProofs -failIfUnchanged (disch := decide +kernel) only [once, List.foldl_cons, List.foldl_nil, Prod.fst, Prod.snd]
    simp -implicitDefEqProofs -failIfUnchanged only [bytes, byteSize, byteEmpty, adds, ByteArray.data_append,
      ByteArray.data_push, Array.empty_append, Array.size_append, Array.size_push,
      List.size_toArray, List.length_map, List.length_range', lookup, append, push,
      startZero, packedUpdate, set_lane, size, Checked.ColdBytes.get, atIdx]
    simp -implicitDefEqProofs -failIfUnchanged only [count_eq, wordList]
    decide +kernel))
