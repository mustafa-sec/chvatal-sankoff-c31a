-- Untrusted orchestration. Each output contains only closed equality theorems
-- with Eq.refl proofs, in an environment importing numeric rows and Fast.
import Lean
open Lean
def deps (i : Nat) : List Nat :=
  let x := i/4
  let y := i%4
  let key := fun u v => if u < 8192 then 4*u+v else 4*(16383-u)+(3-v)
  [i,key (x/2) y,key (8192+x/2) y,key x (y/2),key x (2+y/2)]

def main (args : List String) : IO Unit := do
  let [directory,first,count] := args | throw (IO.userError "directory first-group count")
  initSearchPath (← findSysroot)
  for idx in [first.toNat!:first.toNat!+count.toNat!] do
    let name := Name.mkSimple s!"Checked{idx}"
    let rows := (List.range 64).map (fun j => 64*idx+j)
    let modules := (rows.flatMap deps |>.map (·/64)).eraseDups
    let names := `Fast :: modules.map (fun m => Name.mkSimple s!"Rows{m}")
    let imports := names.toArray.map (fun m => ({module := m} : Import))
    let mut env := (← importModules imports {}).setMainModule name
    for row in rows do
      let eq := if row%2 == 0 then 16383-row/4 else row/4
      let expression := mkAppN (mkConst `Fast.check)
        (#[mkNatLit eq] ++ (deps row).toArray.map fun k => mkConst (Name.mkSimple s!"r{k}"))
      let target := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) expression (mkConst `Bool.true)
      let proof := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.true)
      let decl := Declaration.thmDecl {
        name := Name.mkSimple s!"bellman{row}"
        levelParams := []
        type := target
        value := proof }
      match env.addDeclCore 0 100000 decl none with
      | .ok e => env := e
      | .error _ => throw (IO.userError s!"kernel refused row {row}")
    let dest := System.FilePath.mk directory / s!"{name}.olean"
    writeModule env (dest.withExtension "partial")
    IO.FS.rename (dest.withExtension "partial") dest
    IO.println s!"PASS {idx} rows=64 states=1048576"
