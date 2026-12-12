import Lean
import Lean.Replay

/- Replay all locally built safe declarations against Mathlib alone, in dependency
   order. Input is a newline-separated list of plain (non-module-system) modules.
   No frontend plugins or imported declarations from those files are preinstalled. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "need an ordered module list")
  initSearchPath (← findSysroot)
  let names := (← IO.FS.readFile file).splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let base := #[{module := `Mathlib : Import}]
  Lean.withImportModules base {} fun env => do
    let mut k := env.toKernelEnv
    let mut total := 0
    let mut skipped := 0
    let mut dup := 0
    for str in names do
      let m := str.toName
      let path ← findOLean m
      let parts ← readModuleDataParts #[path]
      if parts.size != 1 then throw (IO.userError s!"unexpected .olean layout for {str}")
      let some (d, _) := parts[0]? | throw (IO.userError "no declarations")
      let mut decls : Std.HashMap Name ConstantInfo := {}
      for ci in d.constants do
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped + 1
        else if let some old := k.find? ci.name then
          if old != ci then throw (IO.userError s!"conflicting duplicate {ci.name}")
          dup := dup + 1
        else
          if let .axiomInfo _ := ci then throw (IO.userError s!"axiom: {ci.name}")
          decls := decls.insert ci.name ci
      k ← k.replay decls
      total := total + decls.size
      IO.println s!"replayed {str} {decls.size}"
      (← IO.getStdout).flush
    for t in [`AllScalesEPSElliott.Community.proved_mod_five_theta_input,
              `AllScalesEPSElliott.Community.proved_coleman_vk_input,
              `AllScalesEPSElliott.Community.proved_mrt_short_exp_input,
              `AllScalesEPSElliott.Community.proved_oai007_input,
              `ElliottItem1.adjacent_divisor_ratio_unconditional,
              `ElliottItem1.adjacent_divisor_ratio_central_unconditional,
              `TwoPoint.RecheckItem1.expanded_adjacent_divisor_ratio,
              `TwoPoint.RecheckItem1.expanded_adjacent_divisor_ratio_central,
              `ElliottItem4.moving_shift_joint_erdos_kac_unconditional,
              `ElliottItem4.moving_shift_joint_erdos_kac_relative_unconditional,
              `TwoPoint.RecheckItem4.expanded_moving_shift_joint_erdos_kac,
              `TwoPoint.RecheckItem4.expanded_moving_shift_joint_erdos_kac_relative,
              `ElliottItem1.ratio_density_model,
              `ElliottItem1.adjacent_divisor_ratio_with_probability] do
      unless (k.find? t).isSome do throw (IO.userError s!"not in kernel: {t}")
    IO.println s!"OK modules={names.length} safe={total} unsafeOrPartial={skipped} identical={dup}"
