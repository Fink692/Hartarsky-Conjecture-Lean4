import Lean.Replay
import Lean.Util.Path
import Lean.Util.CollectAxioms

/-!
Independent execution after the source build, never imported by any proof.
Use each module's direct imports as the starting environment. Replaying
unrelated modules into one namespace could merge private names. Drop code
generator artifacts, reject any local postulate, and replay every
logical declaration with Lean's own kernel replay function.
-/
open Lean

def main (args : List String) : IO Unit := do
  let [arg] := args | throw <| IO.userError "Pass a single module."
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData (← findOLean arg.toName)
  let env ← importModules data.imports {} (trustLevel := 0)
  let mut src : Std.HashMap Name ConstantInfo := {}
  let mut extras : NameSet := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      extras := extras.insert c.name
    else
      if c.isAxiom || src.contains c.name || env.contains c.name then
        throw <| IO.userError s!"Local postulate or duplicate declaration {c.name}"
      src := src.insert c.name c
  -- The library entry point only re-exports these three modules.
  if arg == "Hartarsky" then
    unless data.constants.isEmpty && env.contains `Hartarsky.conjecture14 &&
        env.contains `Hartarsky.snake_iff && env.contains `Hartarsky.Paper.greatest_iff do
      throw <| IO.userError "Unexpected library entry point"
  else if src.isEmpty then
    throw <| IO.userError s!"No logical declarations in {arg}"
  unless src.size + extras.size == data.constants.size do
    throw <| IO.userError s!"Bad inventory for {arg}"
  for (_,c) in src.toList do
    for n in c.getUsedConstantsAsSet do
      if extras.contains n then
        throw <| IO.userError s!"Logical dependency on {n}"
  let checked ← env.replay src
  for (name,_) in src.toList do
    unless checked.contains name do
      throw <| IO.userError s!"Missing declaration after kernel replay {name}"
  -- Walk the union of the dependencies of *all* local logical declarations.
  let collect : CollectAxioms.M Unit := do
    for (name,_) in src.toList do
      CollectAxioms.collect name
  let (_, audit) := (collect.run checked).run {}
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected dependency {a}"
  if arg == "Hartarsky.Main" then
    let some (.thmInfo _) := checked.find? `Hartarsky.conjecture14
      | throw <| IO.userError "Absent main theorem"
  IO.println s!"Replayed {arg} declarations={src.size} codegen={extras.size} axioms={audit.axioms}"
