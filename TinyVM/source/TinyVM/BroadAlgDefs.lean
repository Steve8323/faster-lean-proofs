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
