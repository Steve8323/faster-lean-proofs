import Lean.Elab.Frontend
import Lean.Parser
import Lean.Meta.ExprDefEq
import Lean.Meta.LevelDefEq
import Lean.Meta.Match.MatchEqs
import Lean.Elab.PreDefinition
import Lean.Elab.Tactic.Decide
import Lean.Elab.Tactic.BuiltinTactic
import Lean.Elab.Tactic.Simp
import Lean.Elab.Tactic.Rewrite
import Lean.Elab.Tactic.Rfl
import Lean.Elab.Tactic.Induction
import Lean.Elab.Tactic.Unfold
import Lean.Elab.BuiltinTerm
import Lean.Elab.BuiltinCommand
import Lean.Elab.BuiltinNotation
import Lean.Elab.App
import Lean.Elab.Binders
import Lean.Elab.MutualDef
import Lean.Elab.Declaration
import Lean.Elab.LetRec
import Lean.Elab.Match
import Lean.Elab.Structure
import Lean.Elab.StructInst
import Lean.Elab.Inductive
import Lean.Elab.Do
import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.PatternVar
import Lean.Elab.RecAppSyntax
import Lean.Elab.Arg
import Lean.Meta.Tactic.Simp.BuiltinSimprocs
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.EmitC
import Lean.Compiler.ModPkgExt
import Lean.Elab.Extra
import Lean.Elab.BuiltinDo
import Lean.Elab.Tactic.Split
import Lean.Elab.Tactic.Simpa
import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Calc
import Lean.Elab.Tactic.Repeat
import Lean.Elab.Calc
import Lean.Elab.BinderPredicates
import Lean.Elab.Tactic.Change
import Lean.Elab.Tactic.FalseOrByContra
import Lean.Elab.StructInstHint
import Lean.Elab.Tactic.Location
import Lean.Elab.Tactic.Delta
import Lean.Elab.Tactic.Symm
import Lean.Elab.Tactic.Congr
import Lean.Elab.Deriving
import Lean.Elab.BuiltinEvalCommand
import Lean.Elab.MatchExpr
import Lean.Meta.Tactic.Grind.Attr

-- Minimal initialization follows imports, not the native linker. SizeOf
-- specification lemmas invoke the grind normalizer through an extern.
import Lean.Meta.Tactic.Grind.Normalizer
import Lean.Meta.Tactic.Grind.Core
import Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr
import Lean.Elab.Idbg
import Lean.Elab.Tactic.Rwa

open Lean

@[extern "lean_internal_set_max_memory"]
opaque setMem (bytes : USize) : BaseIO Unit

/-- The batch compiler accepts only the fixed flags supplied by the frontend.
Use the normal Lean source parser, elaborator, kernel and module writer. -/
def main (args : List String) : IO UInt32 := do
  let root ← IO.getEnv "LEAN_SYSROOT"
  let some path := root | throw (IO.userError "set LEAN_SYSROOT")
  setMem (4800 * 1024 * 1024)
  initSearchPath ⟨path⟩
  unsafe enableInitializersExecution
  let "-M4800" :: "-j1" :: "-DElab.async=false" :: "-Dlinter.all=false" :: rest := args
    | throw (IO.userError "unexpected compilation flags")
  let setup? ← match rest with
    | ["--setup=Proof.setup.json", "-o", "Proof.olean", "Proof.lean"] => do
      let s ← ModuleSetup.load "Proof.setup.json"
      -- Use only the artifact list. Do not accept flags, imports or plugins from JSON.
      pure (some ({ name := `Proof, importArts := s.importArts } : ModuleSetup))
    | ["-o", "Proof.olean", "Proof.lean"] => pure none
    | _ => throw (IO.userError "unexpected module arguments")
  let opts := ({} : Options).setBool `Elab.async false |>.setBool `linter.all false
  let res ← Elab.runFrontend (← IO.FS.readFile "Proof.lean") opts "Proof.lean" `Proof 0
    (some "Proof.olean") (setup? := setup?)
  return if res.isSome then 0 else 1
