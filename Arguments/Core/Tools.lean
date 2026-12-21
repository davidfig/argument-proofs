import Lean

/-! The tags that hold the library together, and commands that report on it.

* `@[phrase "word"]`: a shared idea and the everyday word it sits behind.
* `@[clear_case]`, `@[open_case]`: situations everything is tested on.
* `@[claim]`, `@[contested]`, `@[clash]`: what the library accepts, what it turned away, and why.
* `@[open_question]`: a claim that must stay answerable both ways.
* `@[meaning]`: the library's own answer to something in dispute, for each way of settling the open questions.
* `@[knob]`: one open question, settled by a `Settings` (`Core/Settings.lean`).
* `@[area]`, `@[argument]`, `@[correction]`, `@[challenge]`, `@[table]`: records, in the forms `Record.lean` gives.
* `#phrases`, `#crossrefs`: reports. The checks are in `Check.lean`. -/

open Lean Elab Command Meta

syntax (name := phraseAttr) "phrase" str : attr

initialize phraseExt : ParametricAttribute String ← registerParametricAttribute {
  name := `phraseAttr
  descr := "a shared idea, and the everyday word it sits behind"
  getParam := fun _ stx => match stx with
    | `(attr| phrase $s:str) => return s.getString
    | _ => throwError "write @[phrase \"word\"]" }

initialize claimExt : TagAttribute ← registerTagAttribute `claim "a claim the library accepts"
initialize contestedExt : TagAttribute ← registerTagAttribute `contested "a claim that clashed"
initialize clashExt : TagAttribute ← registerTagAttribute `clash "a proof that claims can't all be held"
initialize clearCaseExt : TagAttribute ← registerTagAttribute `clear_case "a case nearly everyone judges alike"
initialize openCaseExt : TagAttribute ← registerTagAttribute `open_case "a case people disagree about"
initialize openQuestionExt : TagAttribute ← registerTagAttribute `open_question "a claim that must stay answerable both ways"
initialize meaningExt : TagAttribute ← registerTagAttribute `meaning "the library's answer to something in dispute, given how the open questions are settled"
initialize knobExt : TagAttribute ← registerTagAttribute `knob "one open question"
initialize areaExt : TagAttribute ← registerTagAttribute `area "a subject with its own world"
initialize argumentExt : TagAttribute ← registerTagAttribute `argument "the record of an argument"
initialize correctionExt : TagAttribute ← registerTagAttribute `correction "something the library had to change"
initialize challengeExt : TagAttribute ← registerTagAttribute `challenge "an objection to something in the library"
initialize tableExt : TagAttribute ← registerTagAttribute `table "which phrases hold in which cases"

namespace LibraryTools

/-- Declarations written in this project, with the file each is in (tools left out). -/
def declarations (env : Environment) : Array (Name × ConstantInfo × Name) := Id.run do
  let mut out := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless m.getRoot == `Arguments do continue
    if (`Arguments.Core).isPrefixOf m then continue
    for info in data.constants do
      if info.name.isInternalDetail || isPrivateName info.name then continue
      out := out.push (info.name, info, m)
  return out.qsort fun a b => a.1.toString < b.1.toString

def uses (info : ConstantInfo) : NameSet :=
  let v := (info.value? (allowOpaque := true)).map (·.getUsedConstantsAsSet) |>.getD {}
  info.type.getUsedConstants.foldl (·.insert ·) v

def file (m : Name) : String := ((m.toString.splitOn "Arguments.").getLast!).replace "." "/"
def last (n : Name) : String := match n with | .str _ s => s | _ => n.toString
def commas (l : List String) : String := ", ".intercalate l
def firstLine (env : Environment) (n : Name) : CommandElabM String := do
  let d := (← findDocString? env n).getD ""
  let one := " ".intercalate ((d.splitOn "\n").map fun l => l.trimAscii.toString)
  return ((one.splitOn ": ").head!.splitOn ". ").head!

end LibraryTools
open LibraryTools

elab "#phrases" : command => do
  let env ← getEnv
  let ds := declarations env
  let mut words : List (String × List Name) := []
  for (n, _, _) in ds do
    if let some w := phraseExt.getParam? env n then
      words := match words.lookup w with
        | some ns => (w, ns ++ [n]) :: words.filter (·.1 != w)
        | none => (w, [n]) :: words
  let mut out := ""
  for (w, ns) in words.reverse do
    out := out ++ s!"\n\"{w}\" could mean:"
    for n in ns do
      let users := (ds.filter fun (_, i, m) =>
        !(`Arguments.Areas).isPrefixOf m && (uses i).contains n).toList.map (file ·.2.2) |>.eraseDups
      out := out ++ s!"\n  • {last n}: {← firstLine env n}\n      used in: {if users.isEmpty then "nothing yet" else commas users}"
  logInfo out

elab "#crossrefs" : command => do
  let env ← getEnv
  let ds := declarations env
  let home : NameMap Name := ds.foldl (fun h (n, i, m) => match i with
    | .thmInfo _ => h.insert n m | _ => h) {}
  let mut links : List (Name × Name × Name) := []
  for (_, i, m) in ds do
    for u in (uses i).toList do
      if let some m' := home.find? u then
        if m' != m && !links.contains (m, m', u) then links := links ++ [(m, m', u)]
  let mut out := ""
  let mods := (links.map (·.1)).eraseDups
  for m in mods do
    out := out ++ s!"\n{file m} builds on:"
    let mine := links.filter (·.1 == m)
    for m' in (mine.map (·.2.1)).eraseDups do
      out := out ++ s!"\n  • {file m'}: {commas ((mine.filter (·.2.1 == m')).map fun (_, _, u) => last u)}"
  let all := (ds.toList.map (·.2.2)).eraseDups
  let alone := all.filter fun m => !links.any fun (a, b, _) => a == m || b == m
  logInfo s!"{out}\nNot connected to any other file by a proof: {commas (alone.map file)}"
