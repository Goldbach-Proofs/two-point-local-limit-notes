import Lean
open Lean

unsafe def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "module order required"
  initSearchPath (← findSysroot)
  let mut skipped : NameSet := {}
  let mut decls : Array ConstantInfo := #[]
  for str in (← IO.FS.readFile file).splitOn "\n" do
    let str := str.trimAscii.toString
    if str.isEmpty then continue
    let parts ← readModuleDataParts #[← findOLean str.toName]
    let some (d, _) := parts[0]? | throw <| IO.userError "Empty module"
    for ci in d.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped.insert ci.name
        IO.println s!"SKIP {str} {ci.name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
      else
        decls := decls.push ci
  let mut refs := 0
  for ci in decls do
    for n in ci.type.getUsedConstants do
      if skipped.contains n then
        refs := refs + 1
        IO.println s!"TYPE {ci.name} {n}"
    if let some v := ci.value? (allowOpaque := true) then
      for n in v.getUsedConstants do
        if skipped.contains n then
          refs := refs + 1
          IO.println s!"TERM {ci.name} {n}"
  IO.println s!"SAFE {decls.size} referencesToSkipped={refs}"
  if refs != 0 then throw <| IO.userError "reference to excluded declaration"
