"""Use direct proof terms for the generated parallel-prefix circuit library."""
import re


_DOUBLE = """  have hs : (out <<< n) = (g <<< n) ||| ((p <<< n) &&& (out <<< (n + n))) :=
    (congrArg (fun z : BitVec w => z <<< n) h).trans
      ((shiftLeft_or_distrib g (p &&& (out <<< n)) n).trans
        (congrArg (fun z : BitVec w => (g <<< n) ||| z)
          ((shiftLeft_and_distrib p (out <<< n) n).trans
            (congrArg (fun z : BitVec w => (p <<< n) &&& z) (shiftLeft_add out n n).symm))))
  have hp : p &&& (out <<< n) =
      (p &&& (g <<< n)) ||| ((p &&& (p <<< n)) &&& (out <<< (n + n))) :=
    (congrArg (fun z : BitVec w => p &&& z) hs).trans
      (and_or_distrib_left.trans
        (congrArg (fun z : BitVec w => (p &&& (g <<< n)) ||| z)
          (BitVec.and_assoc p (p <<< n) (out <<< (n + n))).symm))
  Eq.trans h ((congrArg (fun z : BitVec w => g ||| z) hp).trans
    (BitVec.or_assoc g (p &&& (g <<< n)) ((p &&& (p <<< n)) &&& (out <<< (n + n)))).symm)
"""


_FINISH = """  have hp : p &&& (out <<< n) = 0#w :=
    (congrArg (fun z : BitVec w => p &&& z) (shiftLeft_eq_zero (x := out) hn)).trans and_zero
  Eq.trans h ((congrArg (fun z : BitVec w => g ||| z) hp).trans or_zero)
"""


_BITS = """theorem incoming_bit (x y : BitVec w) (i : Nat) (hi : i < w) :
    (x ^^^ y ^^^ (x + y)).getLsbD i = carry i x y false :=
  have cancel : ∀ a b c : Bool, ((a ^^ b) ^^ (a ^^ (b ^^ c))) = c := by decide +kernel
  Eq.trans getLsbD_xor
    ((congr (congrArg Bool.xor (getLsbD_xor (x := x) (y := y) (i := i)))
      (getLsbD_add hi x y)).trans (cancel _ _ _))
theorem carries_bit (x y : BitVec w) (i : Nat) (hi : i < w) :
    (carries x y).getLsbD i = carry (i + 1) x y false :=
  have major : ∀ a b c : Bool, ((a && b) || ((a ^^ b) && c)) = Bool.atLeastTwo a b c :=
    by decide +kernel
  have h : ((x ^^^ y) &&& (x ^^^ y ^^^ (x + y))).getLsbD i =
      ((x.getLsbD i ^^ y.getLsbD i) && carry i x y false) :=
    Eq.trans getLsbD_and (congr (congrArg Bool.and getLsbD_xor) (incoming_bit x y i hi))
  Eq.trans getLsbD_or ((congr (congrArg Bool.or (getLsbD_and (x := x) (y := y) (i := i))) h).trans
    ((major _ _ _).trans (carry_succ i x y false).symm))
theorem carries_in (x y : BitVec w) : x ^^^ y ^^^ (x + y) = (carries x y <<< 1) :=
  eq_of_getLsbD_eq (fun i hi =>
    have step : (true && !decide (i < 1) && (carries x y).getLsbD (i - 1)) = carry i x y false :=
      Nat.casesOn (motive := fun j => j < w →
        (true && !decide (j < 1) && (carries x y).getLsbD (j - 1)) = carry j x y false)
        i (fun _ => carry_zero.symm)
        (fun k hk => carries_bit x y k (Nat.lt_of_succ_lt hk)) hi
    have hs := congrArg (fun b : Bool => b && !decide (i < 1) && (carries x y).getLsbD (i - 1))
      (decide_eq_true hi)
    (incoming_bit x y i hi).trans
      (((getLsbD_shiftLeft (i := i) (carries x y) 1).trans (hs.trans step)).symm))
theorem start (x y : BitVec w) :
    Summary (carries x y) (x &&& y) (x ^^^ y) 1 :=
  congrArg (fun z : BitVec w => (x &&& y) ||| ((x ^^^ y) &&& z)) (carries_in x y)
theorem emit (x y : BitVec w) : x ^^^ y ^^^ (carries x y <<< 1) = x + y :=
  (congrArg (fun z : BitVec w => (x ^^^ y) ^^^ z) (carries_in x y).symm).trans
    ((BitVec.xor_assoc (x ^^^ y) (x ^^^ y) (x + y)).symm.trans
      ((congrArg (fun z : BitVec w => z ^^^ (x + y)) (BitVec.xor_self (x := x ^^^ y))).trans
        BitVec.zero_xor))
"""


_FOLD = """  List.rec (motive := fun l => ∀ d : γ, (l.foldl f (b,d)).1 = b)
    (fun _ => rfl)
    (fun x rest ih d =>
      have h : f (b,d) x = (b, (f (b,d) x).2) := Prod.ext (step d x) rfl
      (congrArg (fun z : β × γ => (rest.foldl f z).1) h).trans (ih _))
    xs c
"""


def transform(source):
    """Preserve operators, widths, rounds, imports, generated add lemma and query."""
    def rewrite(match):
        block = match[0]
        # Only target our own emitted rule with the invariant and fold signatures.
        if not all(key in block for key in (
            'theorem Summary.double ', 'theorem Summary.finish ', 'def carries ',
            'theorem carries_bit ', 'theorem carries_in ', 'theorem fold_fst ',
            'shiftLeft_or_distrib', 'getLsbD_add hi', 'List.foldl_cons'
        )):
            return block
        block = re.sub(r'(?ms)(^theorem Summary\.double .*? :=) by\n.*?(?=^theorem Summary\.finish )',
                       lambda m: m[1]+'\n'+_DOUBLE, block, count=1)
        block = re.sub(r'(?ms)(^theorem Summary\.finish .*? :=) by\n.*?(?=^(?:noncomputable )?def carries )',
                       lambda m: m[1]+'\n'+_FINISH, block, count=1)
        block = re.sub(r'(?ms)^theorem carries_bit .*?(?=^end Prefix$)', lambda _: _BITS, block, count=1)
        block = re.sub(r'(?ms)(^theorem fold_fst .*? :=) by\n.*?(?=^end Checked\.Circuit$)',
                       lambda m: m[1]+'\n'+_FOLD, block, count=1)
        return block
    return re.sub(r'(?ms)^namespace Checked\.Circuit\nnamespace Prefix\n.*?^end Checked\.Circuit$',
                  rewrite, source)
