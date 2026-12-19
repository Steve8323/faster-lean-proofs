module
prelude
public import Init.Prelude
public section
namespace TinyVM.Bench
noncomputable def modPowAux (scalarArg : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat → Nat → Nat → Nat) scalarArg
    (fun scalarIndex scalarBelow base exp m acc =>
      Nat.casesOn (motive := fun scalarStep => Nat.below (motive := fun _ => Nat → Nat → Nat → Nat → Nat) scalarStep → Nat)
        scalarIndex (fun _ => acc)
        (fun fuel scalarPrev => (ite (Eq (BEq.beq exp 0) true) acc (let acc' := (ite (Eq (BEq.beq (Nat.mod exp 2) 1) true) (Nat.mod (Nat.mul acc base) m) acc); (scalarPrev.1 (Nat.mod (Nat.mul base base) m) (Nat.div exp (2 : Nat)) m acc')))) scalarBelow)
noncomputable def modPow (base exp m : Nat) : Nat :=
  (modPowAux (512 : Nat) (Nat.mod base m) exp m (1 : Nat))
noncomputable def checkMersenne127 : Bool :=
  (let m127 := (Nat.sub (Nat.pow (2 : Nat) (127 : Nat)) (1 : Nat)); (Bool.and (Bool.and (BEq.beq (modPow (3 : Nat) (Nat.sub m127 (1 : Nat)) m127) (1 : Nat)) (BEq.beq (modPow (5 : Nat) (Nat.sub m127 (1 : Nat)) m127) (1 : Nat))) (BEq.beq (modPow (7 : Nat) (Nat.sub m127 (1 : Nat)) m127) (1 : Nat))))
end TinyVM.Bench
namespace Item4
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open TinyVM.Bench
set_option maxRecDepth 4096 in
theorem measured : Eq checkMersenne127 true := Eq.refl true
end Item4
