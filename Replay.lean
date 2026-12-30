import Lean.Replay

/-! Kernel replay of the compiled project declarations in an environment initialized with
external dependencies. After building `StarProof`, run `lake env lean --run Replay.lean`. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `StarProof}] {}
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut skipped := 0
  let mut theorems := 0
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if Name.isPrefixOf `StarProof mod then
      count := count + 1
      for imp in data.imports do
        if !Name.isPrefixOf `StarProof imp.module && !(deps.any (·.module == imp.module)) then
          deps := deps.push imp
      for c in data.constants do
        if c.isUnsafe || c.isPartial then
          unless c.name.toString.endsWith "._cstage1" || c.name.toString.endsWith "._cstage2" do
            unless c.name.toString == "Finset.sum._at.StarProof.Cubic.energy._spec_1" ||
              c.name.toString == "Multiset.sum._at.StarProof.Cubic.energy._spec_2" do
              throw <| IO.userError s!"unexpected unsafe/partial declaration: {c.name}"
          skipped := skipped + 1
          continue
        if c.getUsedConstantsAsSet.contains `sorryAx then
          throw <| IO.userError s!"placeholder in {c.name}"
        if let .axiomInfo _ := c then
          throw <| IO.userError s!"local axiom: {c.name}"
        if let .thmInfo _ := c then theorems := theorems + 1
        decls := decls.insert c.name c
  unless count == 61 do throw <| IO.userError s!"unexpected module count: {count}"
  IO.println s!"Excluded compiler-generated helpers: {skipped}. Modules: {count}. Declarations: {decls.size}. Theorem declarations including generated helpers: {theorems}."
  let base ← importModules deps {}
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"already imported: {name}"
  let checked ← base.replay decls
  for (name, _) in decls do
    unless checked.contains name do throw <| IO.userError s!"not replayed: {name}"
  IO.println "PASS. Kernel replay checked all safe logical declarations in StarProof. No local axioms or placeholders."
