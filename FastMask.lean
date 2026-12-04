-- Build tool for a numeric-only Init module of literal bit masks.
import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut env := (← importModules #[{module := `Init}] {}).setMainModule `Masks
  let all := (1 <<< (20*16384)) - 1
  let ones := all / ((1 <<< 20)-1)
  let mut table := #[("ones14",ones),("full14",all)]
  for i in [:14] do
    let m := all / ((1 <<< (20*2^i))+1)
    table := table.push (s!"low{i}",m)
  for (key,v) in table do
    let decl := Declaration.defnDecl {
      name := Name.mkSimple key
      levelParams := []
      type := mkConst `Nat
      value := mkNatLit v
      hints := .abbrev
      safety := .safe }
    match env.addDeclCore 0 10000 decl none with
    | .ok e => env := e
    | .error _ => throw (IO.userError "mask declaration rejected")
  writeModule env "kernel/Masks.olean"
