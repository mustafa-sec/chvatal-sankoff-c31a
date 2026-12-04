-- Assemble ordinary proof terms without re-elaborating large tactic scripts.
import Lean
open Lean
def branch (start : Nat) : Nat → Expr
  | 0 => mkApp3 (mkConst `Cover.one) (mkConst `passed) (mkNatLit start)
      (mkConst (Name.mkSimple s!"bellman{start}"))
  | d+1 => mkAppN (mkConst `Cover.join) #[mkConst `passed,mkNatLit start,mkNatLit d,
       branch start d,branch (start+2^d) d]

def main (args : List String) : IO Unit := do
  let [directory,id] := args | throw (IO.userError "directory group")
  let idx := id.toNat!
  initSearchPath (← findSysroot)
  let imports := (#[`Table] ++ (Array.range 16).map (fun k =>
      Name.mkSimple s!"Checked{16*idx+k}")).map (fun m => ({module := m} : Import))
  let modName := Name.mkSimple s!"Group{idx}"
  let mut env := (← importModules imports {}).setMainModule modName
  for k in [16*idx:16*(idx+1)] do
    let decl := Declaration.thmDecl {
      name := Name.mkSimple s!"chunk{k}"
      levelParams := []
      type := mkApp3 (mkConst `Cover) (mkConst `passed) (mkNatLit (64*k)) (mkNatLit 6)
      value := branch (64*k) 6 }
    match env.addDeclCore 0 100000 decl none with
    | .ok e => env := e
    | .error _ => throw (IO.userError s!"kernel refused group {idx} chunk {k}")
  let dest := System.FilePath.mk directory / s!"{modName}.olean"
  writeModule env (dest.withExtension "partial")
  IO.FS.rename (dest.withExtension "partial") dest
