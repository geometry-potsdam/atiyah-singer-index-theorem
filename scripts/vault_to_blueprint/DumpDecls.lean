/-
Dump every declaration of Rudolf Zeidler's `IndexTheory` library, with its module and docstring,
to `decls.jsonl` and every module docstring to `moddocs.jsonl` (in the working directory).
See `README.md` next to this file.
-/
import IndexTheory
open Lean Meta

def esc (s : String) : String :=
  s.foldl (fun acc c => acc ++ (match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => " " | c => c.toString)) ""

#eval show MetaM Unit from do
  let env ← getEnv
  let h ← IO.FS.Handle.mk "decls.jsonl" .write
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`IndexTheory).isPrefixOf mod do continue
    let doc ← findDocString? env n
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | _ => "other"
    h.putStrLn s!"\{\"name\":\"{esc n.toString}\",\"module\":\"{mod}\",\"kind\":\"{kind}\",\"doc\":\"{esc (doc.getD "")}\"}"
  -- module docs
  let h2 ← IO.FS.Handle.mk "moddocs.jsonl" .write
  for mod in env.header.moduleNames do
    unless (`IndexTheory).isPrefixOf mod do continue
    let docs := getModuleDoc? env mod
    let txt := match docs with
      | some ds => ds.foldl (fun acc d => acc ++ d.doc ++ "\n") ""
      | none => ""
    h2.putStrLn s!"\{\"module\":\"{mod}\",\"doc\":\"{esc txt}\"}"
