module

import all scripts.Inventory
meta import scripts.Inventory
import Lake.Check.Axioms

open Lean HeatAudit

/-- Check this diagnostic separately, outside both mathematical environments. -/
private def auditDriver (permitted : Array Name) : IO Unit := do
  let (env, mods, locals) ← withImporting do
    let (_, base) ← (importModulesCore #[]).run
    declarations base "scripts.Interface"
  unless mods == #[`scripts.Inventory, `scripts.Interface] && locals.contains `main do
    throw (IO.userError "Incomplete diagnostic module")
  auditAll "Interface" env locals permitted

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory] := args | throw (IO.userError "Expected config and module inventory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  auditDriver permitted
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[{module := `Mathlib}]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  auditAll "Solution" solution locals permitted
  unless defs.isEmpty && !names.isEmpty do throw (IO.userError "Unexpected holes")
  for goal in names do
    let some (.thmInfo question) := challenge.constMap[goal]?
      | throw (IO.userError s!"Missing independent statement {goal}")
    let slot := question.value.getLambdaBody.consumeMData
    unless question.levelParams.isEmpty && slot.isSorry && !slot.isSyntheticSorry do
      throw (IO.userError s!"Expected just a statement placeholder for {goal}")
    let some (.thmInfo target) := solution.constMap[goal]?
      | throw (IO.userError s!"Missing proof {goal}")
    unless target.levelParams.isEmpty && target.type == question.type do
      throw (IO.userError s!"Unexpected goal or additional parameters for {goal}")
    IO.println s!"Exact theorem type checked for {goal}."
  auditAll "Challenge model" challenge (challengeLocals.filter (fun n => !names.contains n)) permitted
  IO.println s!"{names.size} independent statement placeholders, outside the solution."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"{path} declarations and dependencies match for {names.size} targets"
