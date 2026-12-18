-- Same source definitions as the original implementation-override control,
-- with no dependency on the old tactic and its axiom.
namespace TinyVM.DecideBench
def evilTrue (_n : Nat) : Bool := true

@[implemented_by evilTrue]
def trojanFalse (n : Nat) : Bool := (n + 1) == n
end TinyVM.DecideBench
