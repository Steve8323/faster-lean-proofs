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

open Lean

@[extern "lean_internal_set_max_memory"]
opaque setMem (bytes : USize) : BaseIO Unit

def main (args : List String) : IO UInt32 := do
  let [root, modName, src, out] := args | throw (IO.userError "expected ROOT MODULE INPUT OUTPUT")
  setMem (4800 * 1024 * 1024)
  initSearchPath ⟨root⟩
  unsafe enableInitializersExecution
  let opts := ({} : Options).setBool `Elab.async false |>.setBool `linter.all false
  let res ← Elab.runFrontend (← IO.FS.readFile src) opts src modName.toName 0 (some ⟨out⟩)
  return if res.isSome then 0 else 1
