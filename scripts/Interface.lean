module

import Lean
import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
# Preflight of the public interfaces using the Lake comparison functions

This developer diagnostic uses the constant maps of the two independently
built modules before serialization. It must only read local builds whose
origin is known. The official comparison instead reads untrusted exports
and rechecks proofs with the kernels. This file is never imported by a proof.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Forks two independent environments from the same immutable Mathlib import state,
loading each project module tree separately together with all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Solution || mod == `Challenge || (`Kitaev).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      locals := locals ++ data.constNames
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Runs the Lake dependency traversal starting from every local kernel
declaration, including private lemmas, generated auxiliaries, constructors, and recursors. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Unexpected implementation {n}")
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := locals, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  IO.println s!"{label} checked all {locals.size} kernel declarations, including {proofs} theorems and {models} definitions."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory] := args | throw (IO.userError "Expected config and module inventory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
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
  for goal in names do
    let some (.thmInfo q) := challenge.constMap[goal]?
      | throw (IO.userError s!"Missing statement {goal}")
    let some (.thmInfo t) := solution.constMap[goal]?
      | throw (IO.userError s!"Missing proof {goal}")
    unless q.levelParams.isEmpty && t.levelParams.isEmpty &&
        q.value.getLambdaBody.isSorry && !q.value.getLambdaBody.isSyntheticSorry do
      throw (IO.userError s!"Unexpected shape of the statement or proof for {goal}")
  auditAll "Challenge model" challenge (challengeLocals.filter (fun n => !names.contains n)) permitted
  IO.println s!"{names.size} independent statement placeholders, outside the solution."
  let model := #[`Kitaev.Axis, `Kitaev.Triple, `Kitaev.Cell, `Kitaev.Site,
    `Kitaev.Spin, `Kitaev.Op, `Kitaev.Space, `Kitaev.bond,
    `Kitaev.ringDist, `Kitaev.separation, `Kitaev.turn, `Kitaev.phase,
    `Kitaev.σ, `Kitaev.pair, `Kitaev.H, `Kitaev.levels,
    `Kitaev.E, `Kitaev.Frame, `Kitaev.Diagonalizes, `Kitaev.pure,
    `Kitaev.band, `Kitaev.State, `Kitaev.InBand, `Kitaev.mean,
    `Kitaev.connected, `Kitaev.Local, `Kitaev.x, `Kitaev.y,
    `Kitaev.v, `Kitaev.j, `Kitaev.b, `Kitaev.u,
    `Kitaev.cost, `Kitaev.Region, `Kitaev.Stable, `Kitaev.hexagon,
    `Kitaev.penalty, `Kitaev.locked, `Kitaev.Hτ, `Kitaev.sumSingular,
    `Kitaev.twistEnergy, `Kitaev.signedShift, `Kitaev.negativeFaces, `Kitaev.interpolate]
  IO.ofExcept (Lake.Check.compareAt challenge solution permitted #[] (primitives ++ model))
  IO.println s!"{model.size} model declarations match, including their definition bodies."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"Verified types and dependencies for all {names.size} comparison targets."
  IO.println "Local interface check only. No export or kernel replay."
