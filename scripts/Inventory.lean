module

public import Lean
public import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
Local preflight of two independently built trusted modules. Adapted from
the companion kagome-plateau-lean comparison diagnostic for the heat lattice.
Only the official comparator replays the exported proofs in both kernels.
-/

open Lean
namespace HeatAudit

public section

structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Fork from the same immutable Mathlib input. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Solution || mod == `Challenge || (`Heat).isPrefixOf mod ||
        mod == `scripts.Interface || mod == `scripts.Inventory then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      locals := locals ++ data.constNames
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Start the same Lake traversal at *every* local kernel declaration, including
lemmas, generated auxiliaries, constructors and recursors. -/
def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  let mut logical := #[]
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial || ci.isUnsafe then
      -- These six compiler helpers are never allowed in the logical dependency closure below.
      unless #[`PureHeat.Tree.val._unsafe_rec, `PureHeat.Tree.law._unsafe_rec,
          `PureHeat.Tree.all._unsafe_rec, `PureHeat.Tree.ctorIdx._impl,
          `PureHeat.Reply.forecast._unsafe_rec, `PureHeat.Reply.chain._unsafe_rec].contains n do
        throw (IO.userError s!"Unexpected implementation {n}")
      IO.println s!"{label} compiler helper {n}"
      continue
    logical := logical.push n
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := logical, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  IO.println s!"{label} checked all {logical.size} logical kernel declarations, including {proofs} theorems and {models} definitions."

end
end HeatAudit
