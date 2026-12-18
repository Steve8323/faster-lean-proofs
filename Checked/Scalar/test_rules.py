"""Offline source regressions for Scalar/Nat.pl. Requires only Python and Perl."""
from pathlib import Path
import subprocess


def lower(source):
    rule = Path(__file__).resolve().with_name("Nat.pl")
    script = 'my $file = shift; require $file; local $/; print scalar_pass(scalar <STDIN>);'
    return subprocess.check_output(["perl", "-e", script, str(rule)], input=source.encode())


def main():
    loop = """noncomputable def advance : Nat → Nat → Nat → Nat
  | 0, total, _ => total
  | remaining + 1, total, stride =>
    advance remaining (total + stride * remaining - 1) stride
"""
    expected = """noncomputable def advance (scalarArg : Nat) : Nat → Nat → Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat → Nat) scalarArg
    (fun scalarIndex scalarBelow total stride =>
      Nat.casesOn (motive := fun scalarStep => Nat.below (motive := fun _ => Nat → Nat → Nat) scalarStep → Nat)
        scalarIndex (fun _ => total)
        (fun remaining scalarPrev => (scalarPrev.1 (Nat.sub (Nat.add total (Nat.mul stride remaining)) (nat_lit 1)) stride)) scalarBelow)
"""
    def rename(s):
        return (s.replace("advance", "walk").replace("remaining", "steps")
                .replace("total", "balance").replace("stride", "delta"))

    compare = """noncomputable def valid (x y : Nat) : Bool :=
  x + y * 2 == 8 && x - y - 1 == 0
"""
    comparison = """noncomputable def valid (x y : Nat) : Bool :=
  (Bool.and (BEq.beq (Nat.add x (Nat.mul y (nat_lit 2))) (nat_lit 8)) (BEq.beq (Nat.sub (Nat.sub x y) (nat_lit 1)) (nat_lit 0)))
"""
    # The zero branch refers to the global seed. Moving the step's seed
    # binder above both branches would silently change its meaning.
    seed = "noncomputable def seed : Nat :=\n  advance 1 5 0\n"
    lowered_seed = "noncomputable def seed : Nat :=\n  (advance (nat_lit 1) (nat_lit 5) (nat_lit 0))\n"
    capture = """noncomputable def repeatSeed : Nat → Nat → Nat
  | 0, _ => seed
  | n + 1, seed =>
    repeatSeed n (seed + 1)
"""
    cases = [
        ("three-argument loop", loop, expected),
        ("renamed loop", rename(loop), rename(expected)),
        ("operator precedence", loop + compare, expected + comparison),
        ("capture guard", loop + seed + capture, expected + lowered_seed + capture),
    ]
    # Test fallback with an active environment so an absent symbol table
    # cannot make a broken guard appear to pass.
    for name, source in [
        ("unsupported operator", compare.replace("&&", "||")),
        ("duplicate wrapper binder", compare.replace("y", "x")),
        ("duplicate loop binder", rename(loop).replace("delta", "balance")),
        ("reserved binder", rename(loop).replace("delta", "scalarPrev")),
    ]:
        cases.append((name, loop + source, expected + source))
    for name, source, wanted in cases:
        actual = lower(source)
        if actual != wanted.encode():
            raise AssertionError(f"{name} failed\nExpected\n{wanted}\nReceived\n{actual.decode()}")
    print(f"Passed {len(cases)} offline Nat.pl regression checks.")


if __name__ == "__main__":
    main()
