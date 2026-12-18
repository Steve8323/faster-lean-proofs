module
prelude
public import Init.Data.String.Basic
public import Init.Data.Range.Lemmas
public import Init.Data.UInt.Bitwise
public import Init.Data.BitVec.Bitblast
public import Init.Data.BitVec.Package
public import Init.WFTactics
public import Init.WFComputable
public import Init.SimpLemmas
public import Init.Simproc
public import Init.Data.List.Nat.Range
public import Init.ByCases
public import Init.Omega
public import Init.NotationExtra
public import Init.Ext

public import Init.Data.BitVec.Bootstrap
public import Init.Data.Array.Bootstrap
public import Init.Data.List.Monadic
public import Init.Data.List.Range
public import Init.Data.Array.Lemmas
public import Init.Data.String.Lemmas.Basic
public import Init.Data.ByteArray.Lemmas
public import Init.Data.UInt.Lemmas
public import Init.Data.BitVec.Lemmas
public import Init.Data.Nat.Mod
import all Init.Data.Range.Basic
public section
                                                                           
                                                      
namespace TinyVM.DecideBench
def evilTrue (_n : Nat) : Bool := true

@[implemented_by evilTrue]
def trojanFalse (n : Nat) : Bool := (n + 1) == n
end TinyVM.DecideBench

   
                                                                      

                                                                                    
                                                                                           
                                                                                     
                                                                                                              
                                                                                                 
                                                                                           
                                                                                                   
  

namespace TinyVM.BroadAlg

                                                                                        

noncomputable def crc32ByteBitwise (crc : UInt32) (b : UInt8) : UInt32 := Id.run do
  let mut c := crc ^^^ b.toUInt32
  for _ in [:8] do
    if (c &&& 1) != 0 then
      c := (c >>> 1) ^^^ 0xEDB88320
    else
      c := c >>> 1
  return c

noncomputable def crc32Table : Array UInt32 := Id.run do
  let mut tbl : Array UInt32 := Array.emptyWithCapacity 256
  for i in [:256] do
    let mut c : UInt32 := i.toUInt32
    for _ in [:8] do
      if (c &&& 1) != 0 then
        c := (c >>> 1) ^^^ 0xEDB88320
      else
        c := c >>> 1
    tbl := tbl.push c
  return tbl

noncomputable def crc32Ref (data : ByteArray) : UInt32 := Id.run do
  let mut crc : UInt32 := 0xFFFFFFFF
  for i in [:data.size] do
    crc := crc32ByteBitwise crc (data.get! i)
  return crc ^^^ 0xFFFFFFFF

noncomputable def crc32Fast (data : ByteArray) : UInt32 := Id.run do
  let tbl := crc32Table
  let mut crc : UInt32 := 0xFFFFFFFF
  for i in [:data.size] do
    let b := data.get! i
    let idx := ((crc ^^^ b.toUInt32) &&& 0xFF).toNat
    crc := (crc >>> 8) ^^^ tbl[idx]!
  return crc ^^^ 0xFFFFFFFF

noncomputable def testPayload128 : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity 128
  for i in [:128] do
    ba := ba.push (((i * 73 + 19) % 256).toUInt8)
  return ba

noncomputable def checkCrc32Equiv : Bool :=
  let stdCheck := crc32Fast "123456789".toUTF8 == 0xCBF43926
  let eqCheck  := crc32Ref testPayload128 == crc32Fast testPayload128
  stdCheck && eqCheck

                                                                                

inductive BST where
  | leaf
  | node (k : Nat) (l r : BST)

noncomputable def BST.insert : BST → Nat → BST
  | .leaf, x => .node x .leaf .leaf
  | .node k l r, x =>
    if x < k then .node k (l.insert x) r
    else if k < x then .node k l (r.insert x)
    else .node k l r

noncomputable def BST.mem : BST → Nat → Bool
  | .leaf, _ => false
  | .node k l r, x =>
    if x == k then true
    else if x < k then l.mem x
    else r.mem x

noncomputable def BST.toInorder : BST → List Nat → List Nat
  | .leaf, acc => acc
  | .node k l r, acc => l.toInorder (k :: r.toInorder acc)

noncomputable def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x < y && isStrictlySorted (y :: rest)

@[expose] noncomputable def checkBst (n : Nat) : Bool :=
  let rec build : Nat → Nat → BST → List Nat → BST × List Nat
    | 0, _, t, ks => (t, ks)
    | m + 1, s, t, ks =>
      let s' := (s * 1103515245 + 12345) % 65536
      build m s' (t.insert s') (s' :: ks)
  let (t, ks) := build n 1337 .leaf []
  let inorder := t.toInorder []
  isStrictlySorted inorder &&
  ks.all (t.mem ·) &&
  !(t.mem 99999)

noncomputable def checkBst300 : Bool := checkBst 300

                                                                              

end TinyVM.BroadAlg


   
                                                                    

                                                   
                                                                                                  
                                                                          
                                                                                                             
                                                                                     
                                                               
                                                                                       
  

namespace TinyVM.Bench

                                                                                       

noncomputable def modPowAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, m, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      modPowAux fuel ((base * base) % m) (exp / 2) m acc'

noncomputable def modPow (base exp m : Nat) : Nat :=
  modPowAux 512 (base % m) exp m 1

                                                                                                         
noncomputable def checkMersenne127 : Bool :=
  let m127 : Nat := (2 ^ 127) - 1
  modPow 3 (m127 - 1) m127 == 1 &&
  modPow 5 (m127 - 1) m127 == 1 &&
  modPow 7 (m127 - 1) m127 == 1

                                                                                               
noncomputable def wfGcd (a b : Nat) : Nat :=
  if _h : b = 0 then a
  else wfGcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

noncomputable def koggeStoneAdd64 (a b : BitVec 64) : BitVec 64 :=
  let g0 := a &&& b
  let p0 := a ^^^ b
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
  p0 ^^^ (g6 <<< 1)

noncomputable def checkKoggeStone64 (rounds : Nat) : Bool := Id.run do
  let mut x : BitVec 64 := 0x0123456789abcdef#64
  let mut y : BitVec 64 := 0xfedcba9876543211#64
  for _ in [:rounds] do
    if koggeStoneAdd64 x y != x + y then
      return false
    x := (x * 6364136223846793005#64) + 1442695040888963407#64
    y := (y ^^^ (y >>> 17)) * 2862933555777941757#64 + 3037000493#64
  return true

                                                                

end TinyVM.Bench

   
                                                                            

                                                
                                                                                       
                                                                                       
  

namespace TinyVM.SHA256

private noncomputable def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private noncomputable def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

                                                                       
structure Digest where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64


private noncomputable def hexWord64 (x : UInt64) : String :=
  let hex : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  Id.run do
    let mut out := ""
    for i in [:16] do
      let nib := ((x >>> ((15 - i) * 4).toUInt64) &&& 0xf).toNat
      out := out.push hex[nib]!
    return out

noncomputable def Digest.toHex (d : Digest) : String :=
  hexWord64 d.w0 ++ hexWord64 d.w1 ++ hexWord64 d.w2 ++ hexWord64 d.w3

                                                            
noncomputable def hashBytes (data : ByteArray) : Digest := Id.run do
  let bitLen : UInt64 := data.size.toUInt64 * 8
                                                                                                
  let rem := (data.size + 1) % 64
  let padZeros := if rem <= 56 then 56 - rem else 120 - rem
  let totalLen := data.size + 1 + padZeros + 8
  let mut msg := ByteArray.emptyWithCapacity totalLen
  msg := msg ++ data
  msg := msg.push 0x80
  for _ in [:padZeros] do
    msg := msg.push 0x00
  for i in [:8] do
    let shift := ((7 - i) * 8).toUInt64
    msg := msg.push ((bitLen >>> shift) &&& 0xff).toUInt8

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := totalLen / 64
  let mut w : Array UInt32 := Array.replicate 64 0
  for blk in [:numBlocks] do
    let base := blk * 64
    for i in [:16] do
      let b0 := msg.get! (base + i * 4) |>.toUInt32
      let b1 := msg.get! (base + i * 4 + 1) |>.toUInt32
      let b2 := msg.get! (base + i * 4 + 2) |>.toUInt32
      let b3 := msg.get! (base + i * 4 + 3) |>.toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2  := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut hh := h7
    for i in [:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + s1 + ch + K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      hh := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + hh

  let pack (hi lo : UInt32) : UInt64 := (hi.toUInt64 <<< 32) ||| lo.toUInt64
  return { w0 := pack h0 h1, w1 := pack h2 h3, w2 := pack h4 h5, w3 := pack h6 h7 }

noncomputable def hashString (s : String) : Digest :=
  hashBytes s.toUTF8

                                                                                    
noncomputable def checkNistVectors : Bool :=
  (hashString "abc").toHex ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
  (hashString "").toHex ==
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

end TinyVM.SHA256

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
noncomputable def run {α : Type} (f : α → Nat → α) (z : α) (n : Nat) : α :=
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

namespace Checked.ColdBytes
theorem loop {α : Type} (l n : Nat) (z : α) (f : Nat → α → α) :
    (forIn [l:n] z (fun i a => pure (ForInStep.yield (f i a))) : Id α) =
      pure ((List.range' l (n-l)).foldl (fun a i => f i a) z) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp [Std.Legacy.Range.size]
theorem once (l n : Nat) (h : n = 1) : List.range' l n = [l] := by subst n; rfl
noncomputable def count {α : Type} (f : α → Nat → α) (z : α) (l n : Nat) : α :=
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
noncomputable def tab (n : Nat) (f : Nat → α) : Array α :=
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
noncomputable def lane (p i : Nat) : UInt32 := UInt32.ofNat (p >>> (32 * i))
noncomputable def store (p i x : Nat) : Nat :=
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
open Checked.ColdBytes

namespace Checked.Tuple8
noncomputable def encode (s : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat := (UInt32.toNat (s.1), UInt32.toNat (s.2.1), UInt32.toNat (s.2.2.1), UInt32.toNat (s.2.2.2.1), UInt32.toNat (s.2.2.2.2.1), UInt32.toNat (s.2.2.2.2.2.1), UInt32.toNat (s.2.2.2.2.2.2.1), UInt32.toNat (s.2.2.2.2.2.2.2))
noncomputable def decode (s : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 := (UInt32.ofNat (s.1), UInt32.ofNat (s.2.1), UInt32.ofNat (s.2.2.1), UInt32.ofNat (s.2.2.2.1), UInt32.ofNat (s.2.2.2.2.1), UInt32.ofNat (s.2.2.2.2.2.1), UInt32.ofNat (s.2.2.2.2.2.2.1), UInt32.ofNat (s.2.2.2.2.2.2.2))
theorem lower {β : Type} (xs : List β) (f : (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) → β → (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32)) (z : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) :
    xs.foldl f z = decode (xs.foldl (fun s i => encode (f (decode s) i)) (encode z)) := by
  have hinv (x : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) : decode (encode x) = x := by simp only [encode, decode, UInt32.ofNat_toNat]
  exact (hinv _).symm.trans (congrArg decode (List.foldl_hom encode (fun x y => by simp only [hinv])).symm)
end Checked.Tuple8

namespace Checked.Format3
theorem pushMap (xs : List Nat) (f : Nat → Char) (s : String) :
    xs.foldl (fun t i => t.push (f i)) s = s ++ String.ofList (xs.map f) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, String.ofList_cons, ← String.append_assoc, String.append_singleton]
theorem listEq (a b : List Char) : (String.ofList a == String.ofList b) = (a == b) := by
  exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (String.ofList_inj.trans beq_iff_eq.symm))
theorem charList (a : Array Char) (i : Nat) : a[i]! = a.toList[i]! := by
  exact Array.getElem!_toList.symm

theorem literal0 : "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" = String.ofList ['b','a','7','8','1','6','b','f','8','f','0','1','c','f','e','a','4','1','4','1','4','0','d','e','5','d','a','e','2','2','2','3','b','0','0','3','6','1','a','3','9','6','1','7','7','a','9','c','b','4','1','0','f','f','6','1','f','2','0','0','1','5','a','d'] := Eq.refl "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
theorem literal1 : "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" = String.ofList ['e','3','b','0','c','4','4','2','9','8','f','c','1','c','1','4','9','a','f','b','f','4','c','8','9','9','6','f','b','9','2','4','2','7','a','e','4','1','e','4','6','4','9','b','9','3','4','c','a','4','9','5','9','9','1','b','7','8','5','2','b','8','5','5'] := Eq.refl "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

noncomputable def formatted (x : TinyVM.SHA256.Digest) : {l : List Char // TinyVM.SHA256.Digest.toHex x = String.ofList l} := by
  refine' ⟨_, _⟩
  rotate_left
  simp -implicitDefEqProofs -failIfUnchanged only [TinyVM.SHA256.Digest.toHex, TinyVM.SHA256.hexWord64, pushMap,
    String.empty_append, ← String.ofList_append, charList, loop, pure_bind, Id.run_pure, Nat.sub_zero]
  rfl
theorem fmt (x : TinyVM.SHA256.Digest) : TinyVM.SHA256.Digest.toHex x = String.ofList (formatted x).val := (formatted x).property
noncomputable def fmtEq (x : TinyVM.SHA256.Digest) (l : List Char) : Bool := (formatted x).val == l
theorem fmtEqDef (x : TinyVM.SHA256.Digest) (l : List Char) : (TinyVM.SHA256.Digest.toHex x == String.ofList l) = fmtEq x l := by
  rw [fmt, listEq]
  rfl
end Checked.Format3

namespace Checked.Translate4
noncomputable def lowered (data : ByteArray) (h : (let rem := (data.size + 1) % 64; let padZeros := if rem <= 56 then 56 - rem else 120 - rem; let totalLen := data.size + 1 + padZeros + 8; let numBlocks := totalLen / 64; numBlocks) = 1) : { t : TinyVM.SHA256.Digest // TinyVM.SHA256.hashBytes data = t } := by
    refine' ⟨_, _⟩
    rotate_left
    simp -implicitDefEqProofs -failIfUnchanged only [TinyVM.SHA256.hashBytes, loop,
      pure_bind, Id.run_bind, Id.run_pure, Nat.sub_zero]
    simp -implicitDefEqProofs -failIfUnchanged (disch := assumption) only [once, List.foldl_cons, List.foldl_nil, Prod.fst, Prod.snd]
    simp -implicitDefEqProofs -failIfUnchanged only [bytes, byteSize, byteEmpty, adds, ByteArray.data_append,
      ByteArray.data_push, Array.empty_append, Array.size_append, Array.size_push,
      List.size_toArray, List.length_map, List.length_range', lookup, append, push,
      startZero, packedUpdate, set_lane, size, Checked.ColdBytes.get, atIdx, Checked.Tuple8.lower, Checked.Tuple8.encode, Checked.Tuple8.decode, TinyVM.SHA256.rotr32, Prod.fst, Prod.snd, UInt32.toNat_xor, UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_not, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat, Nat.mod_mod, Nat.reducePow, Nat.reduceMod]
    simp -implicitDefEqProofs -failIfUnchanged only [count_eq, wordList]
    rfl
theorem translated (data : ByteArray) (h : (let rem := (data.size + 1) % 64; let padZeros := if rem <= 56 then 56 - rem else 120 - rem; let totalLen := data.size + 1 + padZeros + 8; let numBlocks := totalLen / 64; numBlocks) = 1) : TinyVM.SHA256.hashBytes data = (lowered data h).val := (lowered data h).property
end Checked.Translate4

namespace Checked.Member.TinyVM.BroadAlg.checkBst.build
theorem branch {α : Type} {p : Prop} [d : Decidable p] {a b : α}
    (q : α → Prop) (l : p → q a) (r : ¬p → q b) : q (if p then a else b) :=
  Decidable.byCases (p := p)
    (fun h => Eq.subst (motive := q) (ite_eq_left h).symm (l h))
    (fun h => Eq.subst (motive := q) (ite_eq_right h).symm (r h))

theorem both {x y : Bool} (h : x = true) (g : y = true) : (x && y) = true :=
  congr (congrArg Bool.and h) g

noncomputable def Bound (t : TinyVM.BroadAlg.BST) : Nat → Nat → Prop :=
  TinyVM.BroadAlg.BST.rec (motive := fun _ => Nat → Nat → Prop)
    (fun lo hi => lo ≤ hi)
    (fun k _ _ left right lo hi => lo ≤ k ∧ k < hi ∧ left lo k ∧ right (k+1) hi) t

theorem inside {t : TinyVM.BroadAlg.BST} {lo hi x : Nat} (h : Bound t lo hi)
    (a : lo ≤ x) (b : x < hi) : Bound (TinyVM.BroadAlg.BST.insert t x) lo hi := by
  induction t generalizing lo hi with
  | leaf => exact ⟨a, b, a, b⟩
  | node k l r il ir =>
    exact branch (fun z => Bound z lo hi)
      (fun lt => ⟨h.1, h.2.1, il h.2.2.1 a lt, h.2.2.2⟩)
      (fun _ => branch (fun z => Bound z lo hi)
        (fun gt => ⟨h.1, h.2.1, h.2.2.1, ir h.2.2.2 gt b⟩)
        (fun _ => h))

noncomputable def Sorted (lo : Nat) (xs : List Nat) : Prop :=
  TinyVM.BroadAlg.isStrictlySorted xs = true ∧ ∀ x xs', xs = x :: xs' → lo ≤ x

theorem inorder {t : TinyVM.BroadAlg.BST} {lo hi : Nat} (h : Bound t lo hi)
    {acc : List Nat} (a : Sorted hi acc) : Sorted lo (TinyVM.BroadAlg.BST.toInorder t acc) := by
  induction t generalizing lo hi acc with
  | leaf => exact ⟨a.1, fun x xs e => Nat.le_trans h (a.2 x xs e)⟩
  | node k l r il ir =>
    have prepend (ys : List Nat) (h : Sorted (k+1) ys) : Sorted k (k :: ys) := by
      refine ⟨?_, by intro _ _ he; cases he; exact Nat.le_refl k⟩
      cases ys with
      | nil => rfl
      | cons x xs =>
        have lt : k < x := h.2 x xs rfl
        exact both (decide_eq_true lt) h.1
    exact il h.2.2.1 (prepend _ (ir h.2.2.2 a))

theorem absent {t : TinyVM.BroadAlg.BST} {lo hi x : Nat} (h : Bound t lo hi)
    (a : hi ≤ x) : TinyVM.BroadAlg.BST.mem t x = false := by
  induction t generalizing lo hi with
  | leaf => rfl
  | node k l r il ir =>
    have hlt := Nat.lt_of_lt_of_le h.2.1 a
    have hne : ¬(x == k) = true := fun e =>
      Nat.lt_irrefl k ((Nat.eq_of_beq_eq_true e) ▸ hlt)
    exact branch (· = false) (fun e => False.elim (hne e)) (fun _ =>
      branch (· = false) (fun lt => False.elim (Nat.lt_asymm hlt lt)) (fun _ => ir h.2.2.2 a))

theorem universal (n seed missing : Nat) (hmiss : 65536 ≤ missing) :
    (let (t, xs) := TinyVM.BroadAlg.checkBst.build n seed .leaf []
     TinyVM.BroadAlg.isStrictlySorted (TinyVM.BroadAlg.BST.toInorder t []) && xs.all (TinyVM.BroadAlg.BST.mem t) && !(TinyVM.BroadAlg.BST.mem t missing)) = true := by
  have same (x : Nat) : (x == x) = true :=
    Nat.rec (motive := fun x => (x == x) = true) rfl (fun _ h => h) x
  have add (t : TinyVM.BroadAlg.BST) (x y : Nat) :
      x = y ∨ TinyVM.BroadAlg.BST.mem t x = true → TinyVM.BroadAlg.BST.mem (TinyVM.BroadAlg.BST.insert t y) x = true := by
    induction t with
    | leaf =>
      intro h
      have e := h.resolve_right (by intro e; cases e)
      exact branch (· = true) (fun _ => rfl) (fun h => False.elim (h (e ▸ same x)))
    | node k l r ihl ihr =>
      intro h
      have path (u v : TinyVM.BroadAlg.BST)
          (le : x < k → x = y ∨ TinyVM.BroadAlg.BST.mem l x = true → TinyVM.BroadAlg.BST.mem u x = true)
          (ge : ¬x < k → x = y ∨ TinyVM.BroadAlg.BST.mem r x = true → TinyVM.BroadAlg.BST.mem v x = true) :
          TinyVM.BroadAlg.BST.mem (.node k u v) x = true :=
        branch (· = true) (fun _ => rfl) (fun ne =>
          have get := h.imp_right (fun e =>
            Eq.trans (ite_eq_right ne (t := true)
              (e := if x < k then TinyVM.BroadAlg.BST.mem l x else TinyVM.BroadAlg.BST.mem r x)).symm e)
          branch (· = true)
            (fun lt => le lt (get.imp_right (fun e => Eq.trans (ite_eq_left lt).symm e)))
            (fun gt => ge gt (get.imp_right (fun e => Eq.trans (ite_eq_right gt).symm e))))
      exact branch (fun z => TinyVM.BroadAlg.BST.mem z x = true)
        (fun hy => path _ r (fun _ => ihl)
          (fun gt h => h.resolve_left (fun e => gt (e.symm ▸ hy))))
        (fun ge => branch (fun z => TinyVM.BroadAlg.BST.mem z x = true)
          (fun hy => path l _ (fun lt h => h.resolve_left (fun e => Nat.lt_asymm hy (e ▸ lt)))
            (fun _ => ihr))
          (fun le => h.elim (fun e =>
            have eq : x = k := e.trans (Nat.le_antisymm (Nat.le_of_not_gt le) (Nat.le_of_not_gt ge))
            branch (· = true) (fun _ => rfl) (fun ne => False.elim (ne (eq ▸ same x))))
            id))
  have consMem {x y : Nat} {ys : List Nat} (h : x ∈ y :: ys) : x = y ∨ x ∈ ys := by
    cases h with
    | head => exact Or.inl rfl
    | tail _ hy => exact Or.inr hy
  have all (xs : List Nat) (f : Nat → Bool) (h : ∀ x ∈ xs, f x = true) : xs.all f = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      exact List.all_cons.trans (both (h x (.head _)) (ih (fun y hy => h y (.tail _ hy))))

  have run (fuel s : Nat) (t : TinyVM.BroadAlg.BST) (xs : List Nat)
      (h : Bound t 0 65536) (m : ∀ x ∈ xs, TinyVM.BroadAlg.BST.mem t x = true) :
      (let (t', ys) := TinyVM.BroadAlg.checkBst.build fuel s t xs
       TinyVM.BroadAlg.isStrictlySorted (TinyVM.BroadAlg.BST.toInorder t' []) && ys.all (TinyVM.BroadAlg.BST.mem t') && !(TinyVM.BroadAlg.BST.mem t' missing)) = true := by
    induction fuel generalizing s t xs with
    | zero =>
      have e : Sorted 65536 [] := ⟨rfl, by intro _ _ h; cases h⟩
      exact both (both (inorder h e).1 (all _ _ m)) (congrArg Bool.not (absent h hmiss))
    | succ fuel ih =>
      exact ih _ _ _ (inside h (Nat.zero_le _) (Nat.mod_lt _ (by decide)))
        (fun x hx => add _ _ _ ((consMem hx).imp_right (m x)))
  exact run n seed .leaf [] (Nat.zero_le _) (by intro _ h; cases h)

theorem allInserted (n : Nat) : TinyVM.BroadAlg.checkBst n = true :=
  universal n 1337 99999 (by decide)
end Checked.Member.TinyVM.BroadAlg.checkBst.build

namespace Checked.Circuit
namespace Prefix
open BitVec
variable {w : Nat}
noncomputable def Summary (out g p : BitVec w) (distance : Nat) : Prop :=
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
noncomputable def carries (x y : BitVec w) : BitVec w :=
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

namespace Item0
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.BroadAlg
#time theorem measured : checkCrc32Equiv = true := by
    simp -implicitDefEqProofs -failIfUnchanged only [TinyVM.BroadAlg.checkCrc32Equiv, TinyVM.BroadAlg.crc32Fast, TinyVM.BroadAlg.crc32Ref, TinyVM.BroadAlg.testPayload128, TinyVM.BroadAlg.crc32Table, TinyVM.BroadAlg.crc32ByteBitwise, Checked.Reduce.yieldIf,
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
    decide +kernel
end Item0
namespace Item1
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.SHA256
#time theorem measured : checkNistVectors = true := by
    simp -implicitDefEqProofs (disch := decide +kernel) only [TinyVM.SHA256.checkNistVectors, TinyVM.SHA256.hashString, Checked.Translate4.translated, Checked.Format3.fmtEqDef, Checked.Format3.literal0, Checked.Format3.literal1]
    decide +kernel
end Item1
namespace Item2
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.BroadAlg
#time theorem measured : checkBst300 = true := Checked.Member.TinyVM.BroadAlg.checkBst.build.allInserted _
end Item2
namespace Item3
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.Bench
#time theorem measured : checkKoggeStone64 500 = true := by
    simp -failIfUnchanged (disch := decide +kernel) [TinyVM.Bench.checkKoggeStone64, TinyVM.Bench.koggeStoneAdd64, Checked.Circuit.add]
    all_goals try rw [Checked.Circuit.fold_fst _ _ _ _ (by intros; rfl)]
    all_goals decide +kernel
end Item3
namespace Item4
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.Bench
#time theorem measured : checkMersenne127 = true := by decide +kernel
end Item4
namespace Item5
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.Bench
#time theorem measured : wfGcd (((2 : Nat) ^ (200 : Nat)) - (1 : Nat)) (((2 : Nat) ^ (150 : Nat)) - (1 : Nat)) = ((2 : Nat) ^ (50 : Nat)) - (1 : Nat) := by decide +kernel
end Item5
namespace Item6
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.DecideBench
#time theorem measured : trojanFalse 42 = false := Eq.refl false
end Item6
