/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Lean.Elab.Import

open Lean

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let files : Array String ← IO.ofExcept (Json.parse input >>= fromJson?)
  let imports ← files.mapM fun (file : String) => do
    let context := Parser.mkInputContext (← IO.FS.readFile ⟨file⟩) file
    let (header, _, messages) ← Parser.parseHeader context
    if messages.hasErrors then
      let errors ← messages.toList.mapM (fun message => liftM message.toString)
      throw <| IO.userError (String.join errors)
    pure <| (Elab.headerToImports header false).map (·.module.toString)
  IO.println (toJson imports).compress
