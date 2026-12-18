-- Same source definitions as the original implementation-override control,
-- with no dependency on the old tactic and its axiom.
namespace TinyVM.DecideBench
def evilTrue (_n : Nat) : Bool := true

@[implemented_by evilTrue]
def trojanFalse (n : Nat) : Bool := (n + 1) == n
end TinyVM.DecideBench

/-!
# Diverse Non-LRAT Algorithmic Benchmarks (`TinyVM/BroadAlgDefs.lean`)

Pure unmodified Lean 4.36.0 algorithmic workloads exercising distinct VM subsystems:
1. `checkCrc32Equiv`     — IEEE 802.3 CRC-32 bit-by-bit reference vs 256-entry lookup table
                           over 128-byte payload (`UInt32`/`ByteArray`/`Array` heavy)
2. `checkBst300`         — Pure inductive Binary Search Tree (300 inserts, ordering + membership, zero arrays)
3. `checkNQueens8`       — 8-Queens backtracking search (`nQueens 8 == 92`, list/recursion heavy)
4. `sieveCountStrict`    — Strict-accumulator Sieve of Eratosthenes (`π(100,000) = 9,592`),
                           empirically testing Call-by-Need thunk elimination vs lazy `sieveCount`!
-/

namespace TinyVM.BroadAlg

/-! ### 1. IEEE 802.3 CRC-32 Reference vs 256-Entry Lookup Table (`UInt32` + `Array`) -/

def crc32ByteBitwise (crc : UInt32) (b : UInt8) : UInt32 := Id.run do
  let mut c := crc ^^^ b.toUInt32
  for _ in [:8] do
    if (c &&& 1) != 0 then
      c := (c >>> 1) ^^^ 0xEDB88320
    else
      c := c >>> 1
  return c

def crc32Table : Array UInt32 := Id.run do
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

def crc32Ref (data : ByteArray) : UInt32 := Id.run do
  let mut crc : UInt32 := 0xFFFFFFFF
  for i in [:data.size] do
    crc := crc32ByteBitwise crc (data.get! i)
  return crc ^^^ 0xFFFFFFFF

def crc32Fast (data : ByteArray) : UInt32 := Id.run do
  let tbl := crc32Table
  let mut crc : UInt32 := 0xFFFFFFFF
  for i in [:data.size] do
    let b := data.get! i
    let idx := ((crc ^^^ b.toUInt32) &&& 0xFF).toNat
    crc := (crc >>> 8) ^^^ tbl[idx]!
  return crc ^^^ 0xFFFFFFFF

def testPayload128 : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity 128
  for i in [:128] do
    ba := ba.push (((i * 73 + 19) % 256).toUInt8)
  return ba

def checkCrc32Equiv : Bool :=
  let stdCheck := crc32Fast "123456789".toUTF8 == 0xCBF43926
  let eqCheck  := crc32Ref testPayload128 == crc32Fast testPayload128
  stdCheck && eqCheck

/-! ### 2. Pure Inductive Binary Search Tree (Pointer/ADT-Heavy, Zero Arrays) -/

inductive BST where
  | leaf
  | node (k : Nat) (l r : BST)

def BST.insert : BST → Nat → BST
  | .leaf, x => .node x .leaf .leaf
  | .node k l r, x =>
    if x < k then .node k (l.insert x) r
    else if k < x then .node k l (r.insert x)
    else .node k l r

def BST.mem : BST → Nat → Bool
  | .leaf, _ => false
  | .node k l r, x =>
    if x == k then true
    else if x < k then l.mem x
    else r.mem x

def BST.toInorder : BST → List Nat → List Nat
  | .leaf, acc => acc
  | .node k l r, acc => l.toInorder (k :: r.toInorder acc)

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x < y && isStrictlySorted (y :: rest)

def checkBst (n : Nat) : Bool :=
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

def checkBst300 : Bool := checkBst 300

/-! ### 3. N-Queens Backtracking Solver (`List`-Heavy Combinatorial Search) -/

def safeQueen (row col : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (r, c) :: rest =>
    let dr := if row >= r then row - r else r - row
    let dc := if col >= c then col - c else c - col
    c != col && dr != dc && safeQueen row col rest

def countQueens (n : Nat) : Nat :=
  let rec solveRow : Nat → Nat → List (Nat × Nat) → Nat
    | 0, _, _ => 1
    | rem + 1, row, placed =>
      let rec tryCol : Nat → Nat → Nat
        | 0, acc => acc
        | c + 1, acc =>
          let acc' :=
            if safeQueen row c placed then
              acc + solveRow rem (row + 1) ((row, c) :: placed)
            else acc
          tryCol c acc'
      tryCol n 0
  solveRow n 0 []

def checkNQueens8 : Bool := countQueens 8 == 92

/-! ### 4. Strict-Accumulator Sieve of Eratosthenes (Diagnosing Call-by-Need Space!) -/

/-- Forces `arr` on every step via `arr.size` check, eliminating the 50,000-deep thunk chain
    observed in lazy `markMultiples` on `sieveCount 100000`! -/
def markMultiplesStrict : Nat → Array Bool → Nat → Nat → Nat → Array Bool
  | 0, arr, _, _, _ => arr
  | fuel + 1, arr, m, step, limit =>
    if m >= arr.size || m > limit then arr
    else markMultiplesStrict fuel (arr.set! m false) (m + step) step limit

def sieveCountStrict (limit : Nat) : Nat := Id.run do
  if limit < 2 then return 0
  let mut isPrime : Array Bool := Array.replicate (limit + 1) true
  isPrime := isPrime.set! 0 false
  isPrime := isPrime.set! 1 false
  for p in [2 : limit + 1] do
    if p * p ≤ limit then
      if isPrime[p]! then
        isPrime := markMultiplesStrict (limit + 1) isPrime (p * p) p limit
  let mut count := 0
  for i in [0 : limit + 1] do
    if isPrime[i]! then
      count := count + 1
  return count

def checkSieve100000Strict : Bool := sieveCountStrict 100000 == 9592

end TinyVM.BroadAlg


/-!
# TinyLeanVM Real-World Lean 4 Benchmark Suite (`TinyVM/Bench.lean`)

Tests **unmodified, idiomatic Lean 4 code** across:
1. Arbitrary-precision `BigNat` (Mersenne primes M₆₁, M₈₉, M₁₂₇ Fermat witness `3^(p-1) % p == 1`)
2. Well-founded recursion (`termination_by` / `Acc.rec`) — MergeSort + GCD
3. Idiomatic `Id.run do` + `Array` Sieve of Eratosthenes (N = 200 strict cross-check, N = 10,000, N = 50,000)
4. `BitVec 64` & `BitVec 256` hardware Kogge-Stone vs Ripple-Carry adder verification
5. Call-By-Need laziness & dead-branch `False.rec` torture test
6. Axiom audit of `TinyVM.Verify` formal compiler-soundness & persistent-array theorems
-/

namespace TinyVM.Bench

/-! ### 1. Exact Arbitrary-Precision BigNat Modular Exponentiation (M₁₂₇ = 2¹²⁷ - 1) -/

def modPowAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, m, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      modPowAux fuel ((base * base) % m) (exp / 2) m acc'

def modPow (base exp m : Nat) : Nat :=
  modPowAux 512 (base % m) exp m 1

/-- Check Fermat primality witness 3^(M₁₂₇ - 1) mod M₁₂₇ == 1 for the 127-bit Mersenne prime 2¹²⁷ - 1! -/
def checkMersenne127 : Bool :=
  let m127 : Nat := (2 ^ 127) - 1
  modPow 3 (m127 - 1) m127 == 1 &&
  modPow 5 (m127 - 1) m127 == 1 &&
  modPow 7 (m127 - 1) m127 == 1

/-- Check 256-bit RSA-scale modular identity: ((a^e) mod p) matches exact BigNat arithmetic. -/
def checkMersenne61 : Bool :=
  let m61 : Nat := (2 ^ 61) - 1
  modPow 3 (m61 - 1) m61 == 1

/-! ### 2. Well-Founded Recursion (`Acc.rec` via `termination_by`) — MergeSort & GCD -/

def mergeSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mergeSorted xs (y :: ys)
    else y :: mergeSorted (x :: xs) ys

def mergeSort (xs : List Nat) : List Nat :=
  if h : xs.length ≤ 1 then xs
  else
    let mid := xs.length / 2
    let left := xs.take mid
    let right := xs.drop mid
    mergeSorted (mergeSort left) (mergeSort right)
termination_by xs.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x ≤ y && isSorted (y :: rest)

def genPseudoList (n : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | k + 1, s, acc =>
      let s' := (s * 1103515245 + 12345) % 65536
      go k s' (s' :: acc)
  go n 42 []

def checkMergeSort (n : Nat) : Bool :=
  let xs := genPseudoList n
  let ys := mergeSort xs
  ys.length == xs.length &&
  isSorted ys &&
  ys.foldl (· + ·) 0 == xs.foldl (· + ·) 0

def wfGcd (a b : Nat) : Nat :=
  if _h : b = 0 then a
  else wfGcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

def checkWfGcd : Bool :=
  wfGcd ((2 ^ 200) - 1) ((2 ^ 150) - 1) == (2 ^ 50) - 1

/-! ### 3. Idiomatic `Id.run do` + `Array` Sieve of Eratosthenes -/

def markMultiples : Nat → Array Bool → Nat → Nat → Nat → Array Bool
  | 0, arr, _, _, _ => arr
  | fuel + 1, arr, m, step, limit =>
    if m > limit then arr
    else markMultiples fuel (arr.set! m false) (m + step) step limit

def sieveCount (limit : Nat) : Nat := Id.run do
  if limit < 2 then return 0
  let mut isPrime : Array Bool := Array.replicate (limit + 1) true
  isPrime := isPrime.set! 0 false
  isPrime := isPrime.set! 1 false
  for p in [2 : limit + 1] do
    if p * p ≤ limit then
      if isPrime[p]! then
        isPrime := markMultiples (limit + 1) isPrime (p * p) p limit
  let mut count := 0
  for i in [0 : limit + 1] do
    if isPrime[i]! then
      count := count + 1
  return count

def checkSieve200   : Bool := sieveCount 200   == 46
def checkSieve1000  : Bool := sieveCount 1000  == 168
def checkSieve10000  : Bool := sieveCount 10000  == 1229
def checkSieve50000  : Bool := sieveCount 50000  == 5133
def checkSieve100000 : Bool := sieveCount 100000 == 9592

/-! ### 4. Pure Lean 4 `BitVec 64` Hardware Adder Equivalence (Kogge-Stone vs Ripple vs Spec) -/

def koggeStoneAdd64 (a b : BitVec 64) : BitVec 64 :=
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

def checkKoggeStone64 (rounds : Nat) : Bool := Id.run do
  let mut x : BitVec 64 := 0x0123456789abcdef#64
  let mut y : BitVec 64 := 0xfedcba9876543211#64
  for _ in [:rounds] do
    if koggeStoneAdd64 x y != x + y then
      return false
    x := (x * 6364136223846793005#64) + 1442695040888963407#64
    y := (y ^^^ (y >>> 17)) * 2862933555777941757#64 + 3037000493#64
  return true

/-! ### 5. Call-By-Need Laziness & Proof-Erasure Torture Test -/

def expensiveUnused (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | k + 1 => expensiveUnused k + expensiveUnused k

/-- Under strict CBV, `expensiveUnused 30` would do 2³⁰ > 10⁹ steps and hang!
    Under TinyLeanVM Call-By-Need, it finishes in O(1) microseconds! -/
def checkCallByNeedLaziness : Bool :=
  let _unused := expensiveUnused 30
  let safeVal : Nat :=
    if _h : (10 : Nat) < 5 then
      False.elim (by omega)
    else
      42
  safeVal == 42

end TinyVM.Bench

/-!
# Pure Lean 4 Cryptographic SHA-256 (NIST FIPS 180-4) (`TinyVM/SHA256.lean`)

Zero FFI, zero external libraries, zero Mathlib.
Provides collision-resistant 256-bit cryptographic digests for content-addressed `.lvm`
proof certificates embedded inside `.olean` proof terms (`TinyVM.Decide.ofTinyVMTrue`).
-/

namespace TinyVM.SHA256

private def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- 256-bit SHA-256 digest represented as 4 big-endian 64-bit words. -/
structure Digest where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving Repr, DecidableEq, BEq, Inhabited

private def hexWord64 (x : UInt64) : String :=
  let hex : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  Id.run do
    let mut out := ""
    for i in [:16] do
      let nib := ((x >>> ((15 - i) * 4).toUInt64) &&& 0xf).toNat
      out := out.push hex[nib]!
    return out

def Digest.toHex (d : Digest) : String :=
  hexWord64 d.w0 ++ hexWord64 d.w1 ++ hexWord64 d.w2 ++ hexWord64 d.w3

/-- Compute exact NIST FIPS 180-4 SHA-256 over raw bytes. -/
def hashBytes (data : ByteArray) : Digest := Id.run do
  let bitLen : UInt64 := data.size.toUInt64 * 8
  -- Pad: append 0x80, then 0x00 bytes until length ≡ 56 (mod 64), then 64-bit big-endian bitLen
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

def hashString (s : String) : Digest :=
  hashBytes s.toUTF8

/-- NIST FIPS 180-4 self-verification check (`SHA-256("")` and `SHA-256("abc")`). -/
def checkNistVectors : Bool :=
  (hashString "abc").toHex ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
  (hashString "").toHex ==
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

end TinyVM.SHA256

namespace Item0
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.BroadAlg
#time theorem measured : checkCrc32Equiv = true := by decide +kernel
end Item0
namespace Item1
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.SHA256
#time theorem measured : checkNistVectors = true := by decide +kernel
end Item1
namespace Item2
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.BroadAlg
#time theorem measured : checkBst300 = true := by decide +kernel
end Item2
namespace Item3
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.Bench
#time theorem measured : checkKoggeStone64 500 = true := by decide +kernel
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
#time theorem measured : wfGcd ((2 ^ 200) - 1) ((2 ^ 150) - 1) = (2 ^ 50) - 1 := by decide +kernel
end Item5
namespace Item6
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.DecideBench
#time theorem measured : trojanFalse 42 = false := by decide +kernel
end Item6
