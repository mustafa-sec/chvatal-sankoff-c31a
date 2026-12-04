-- Build-time numeral encoder. Generated data modules depend only on Init.
-- Each generated declaration is a closed Nat literal checked by the kernel.
import Lean
open Lean

def readRow (bytes : ByteArray) (offset : Nat) (w : Nat) (extra : Array Nat) : Nat := Id.run do
  let mut words := Array.emptyWithCapacity (2^w)
  for s in [:2^w] do
    let lo := bytes[offset + 2*s]!.toNat
    let hi := bytes[offset + 2*s+1]!.toNat ^^^ 128
    words := words.push (256*hi + lo + extra[s]!)
  let mut shift := 20
  for _ in [:w] do
    let mut next := Array.emptyWithCapacity (words.size/2)
    for i in [:words.size/2] do
      next := next.push (words[2*i]! ||| (words[2*i+1]! <<< shift))
    words := next
    shift := shift*2
  return words[0]!

def main (args : List String) : IO Unit := do
  let [input, outdir, start, count] := args | throw (IO.userError "table dest start count")
  initSearchPath (← findSysroot)
  let start := start.toNat!
  let count := count.toNat!
  let file ← IO.FS.Handle.mk input .read
  let w := 14
  let extra := (List.range (2^w)).toArray.map fun s => (List.range w |>.countP fun j => s.testBit j)*4096
  let rowBytes := 2 * 2^w
  let rowsPerModule := 64
  let firstEnv ← importModules #[{module := `Init}] {}
  for _ in [:start] do
    let _ ← file.read (rowBytes*rowsPerModule).toUSize
  for idx in [start:start+count] do
    let modName := Name.mkSimple s!"Rows{idx}"
    let mut env := firstEnv.setMainModule modName
    let data ← file.read (rowBytes*rowsPerModule).toUSize
    if data.size != rowBytes*rowsPerModule then throw (IO.userError "short certificate")
    for row in [:rowsPerModule] do
      let num := readRow data (row*rowBytes) w extra
      let decl := Declaration.defnDecl {
        name := Name.mkSimple s!"r{idx*rowsPerModule+row}"
        levelParams := []
        type := mkConst `Nat
        value := mkNatLit num
        hints := .abbrev
        safety := .safe }
      match env.addDeclCore 0 10000 decl none with
      | .ok checked => env := checked
      | .error _ => throw (IO.userError "numeric declaration rejected")
    let dest := System.FilePath.mk outdir / s!"{modName}.olean"
    let temporary := dest.withExtension "partial"
    writeModule env temporary
    IO.FS.rename temporary dest
