#!/usr/bin/env python3
"""Breaks a copy of the library in every way the checks are meant to catch, and makes sure each is
caught and named. A check that has never failed hasn't been tested."""
import json, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

BAD_FILE = '''import Arguments.Areas.Power.Claims
import Arguments.Core.Record
namespace Broken
open Phrases Cases Ideas.Wanting
/-- Accepted and unproved. -/
@[claim] def Unproved (c : Power.World) : Prop := ¬ c.complaintAboutPower happyPuppet 0
/-- Contested and nothing clashes. -/
@[contested] def Peaceful (c : Power.World) : Prop := c.bearable = c.bearable
/-- Open and not shown both ways. -/
@[open_question] def Settled (c : Power.World) : Prop := c.bearable = 0
@[clash] theorem not_a_clash (c : Power.World) (h : Power.KindOwnersSlave c) (x : c.bearable < 0) : False := absurd x (by omega)
/-- Another meaning. -/
def Society : Prop := True
@[argument] def record : Argument where
  title := "Broken"
  area := `Areas.nowhere
  partOf := some `Nobody.record
  question := ""
  says := ""
  steps := [{ verdict := .follows, by_ := `Broken.missing }, { verdict := .breaks, by_ := `Broken.not_a_clash }]
  adds := [`Phrases.NotThere]
  stage := .challenged
@[challenge] def c : Challenge where
  to := `Nothing.here
  date := ""
  says := ""
  outcome := .rejected
@[correction] def fix : Correction where
  date := ""
  was := ""
  now := ""
  brokenBy := `Watching.record
  by_ := `Broken.not_a_clash
end Broken
'''
def edit(path, a, b):
    def go(root):
        full = os.path.join(root, path); s = open(full).read()
        assert a in s, f"{path} no longer has: {a}"
        open(full, "w").write(s.replace(a, b, 1))
    return go
def bad_file(root):
    open(os.path.join(root, "Arguments/Broken.lean"), "w").write(BAD_FILE)
    edit("Arguments.lean", "import ", "import Arguments.Broken\nimport ")(root)
def unlisted(root): open(os.path.join(root, "Arguments/Loose.lean"), "w").write("-- nothing\n")

def exploit(body):
    def go(root):
        open(os.path.join(root, "Arguments/Areas/Evidence/Exploit.lean"), "w").write(
            "import Arguments.Areas.Evidence.Enough.Claims\nnamespace Evidence\nopen Phrases Cases\n" + body + "\nend Evidence\n")
    return go
def badname(root): open(os.path.join(root, "Arguments/My Notes.lean"), "w").write("-- nothing\n")

LEDGER = "Arguments/Areas/Power/Ledger.lean"
TESTS = [
  ("many mistakes in one new file", bad_file, [
    "Broken.Unproved is accepted, but nothing shows it", "Broken.Peaceful is contested, but nothing proves",
    "Broken.Settled is an open question, but it isn't shown",
    "Broken.not_a_clash is tagged as a clash, but it also assumes", '"Society" is defined in more than one file',
    "Areas.nowhere, which isn't an area", "Nobody.record, which isn't an argument", "Broken.missing, which isn't a result",
    "Corrections.lean doesn't say what", "Phrases.NotThere, which isn't", "missing its steps, its opponent's reply",
    "there's no challenge to it", "Nothing.here, which isn't in the library", "was decided without a reply",
    "Watching.record has no step where Broken.not_a_clash"]),
  ("a case no claim answers", edit("Arguments/Watching/NothingToHide.lean", "/-- A friend who'd frown at something", "/-- Nobody says anything about it. -/\n@[clear_case] def ignored : Life 2 Unit := ⟨watched true 2 1, raised⟩\n\n/-- A friend who'd frown at something"),
    ["No accepted claim says anything about the case Watching.ignored"]),
  ("accepting a claim that clashes", edit("Arguments/Areas/Power/Claims.lean", "@[contested] def AnyUnstoppablePower", "@[claim] def AnyUnstoppablePower"),
    ["AnyUnstoppablePower is accepted, but nothing shows it holds", "clashes with Watching.FriendsFrown"]),
  ("a world that quietly settles an open question", edit(LEDGER, "l.situation (k.guard + 3)", "l.situation (0 * k.guard + 3)"), ["Ledger.lean"]),
  ("forgetting to show a question is open", edit(LEDGER, "theorem three_open", "example"), ["ThreeCouldTakeOver is an open question, but it isn't shown"]),
  ("changing a shared idea", edit("Arguments/Areas/Power/Phrases.lean", "s.rule w i ≠ w s.me i → t ≤ against", "s.rule w i ≠ w s.me i → t < against"), ["Arguments/"]),
  ("changing a case", edit("Arguments/Areas/Power/Cases.lean", "kindMaster : Situation 3 Issue := ⟨fun w i => w 0 i", "kindMaster : Situation 3 Issue := ⟨fun w i => w 2 i"), ["Arguments/"]),
  ("an unfinished proof", edit("Arguments/Watching/NothingToHide.lean", "GetsTheirWayInTheirOwnAffairs (watched sees price worth) := fun _ _ => rfl", "GetsTheirWayInTheirOwnAffairs (watched sees price worth) := sorry"), ["rests on an unfinished proof"]),
  ("an open question settled where it's answered", edit("Arguments/Areas/Governing/Say/Claims.lean", ".tooYoung => (s.yes youthIsAReason)", ".tooYoung => true"), ["Say/Claims.lean"]),
  ("an open question shown only one way", edit("Arguments/Areas/Governing/Say/Claims.lean", "theorem young_open", "example"), ["Governing.TooYoungToVote is an open question, but it isn't shown"]),
  ("a claim shown for one setting only", edit("Arguments/Areas/Governing/Say/Claims.lean", "theorem tourist (s : Settings) : Tourist (sayComplaints s)", "example (s : Settings) : Tourist (sayComplaints s)"), ["Governing.Tourist is accepted, but nothing shows"]),
  ("an open question under another's name", edit("Arguments/Areas/Evidence/Enough/Claims.lean", "@[knob] def strict : Knob := ⟨decl_name%⟩", "@[knob] def strict : Knob := ⟨`Evidence.goesByWhatYouCanTell⟩"), ["Evidence.strict is an open question named"]),
  ("a meaning no setting reaches", exploit("@[claim] def XFalse (e : MoreReason) : Prop := False\n@[meaning] def xVoid (v : Empty) : MoreReason := nomatch v\ntheorem x_false : ∀ v : Empty, XFalse (xVoid v) := fun v => nomatch v"),
    ["xVoid is a meaning, but it has to take all of Settings", "Evidence.XFalse is accepted, but nothing shows"]),
  ("a second meaning for one dispute", exploit("@[meaning] def xLax (s : Settings) : MoreReason := ⟨fun _ => True⟩\n@[claim] def XLiarCounts (e : MoreReason) : Prop := e.moreReason knownLiar\ntheorem x_liar (s : Settings) : XLiarCounts (xLax s) := trivial"),
    ["both answer Evidence.MoreReason"]),
  ("an open question shown with two meanings", exploit("def xLax (s : Settings) : MoreReason := ⟨fun _ => True⟩\n@[open_question] def XClockOpen (e : MoreReason) : Prop := e.moreReason stoppedClock\ntheorem x_clock_open : (∃ s, XClockOpen (xLax s)) ∧ ∃ s, ¬ XClockOpen (moreReasons s) :=\n  ⟨⟨Settings.none, trivial⟩, ⟨Settings.none, clock Settings.none⟩⟩"),
    ["Evidence.XClockOpen is an open question, but it isn't shown"]),
  ("an open question read by name", exploit("def xPeek (s : Settings) : Bool := s `hidden != 0"), ["xPeek reads an open question by name"]),
  ("a file that can't be imported", badname, ["can't be imported", "My Notes.lean"]),
  ("two phrases behind one word that no case tells apart", edit("Arguments/Areas/Voting/Phrases.lean", "end Phrases", "/-- Most aren't made worse off. -/\n@[phrase \"majority\"]\ndef MostArentWorseOff (m : Measure) : Bool := (m.filter fun e => decide (0 ≤ e)).length * 2 > m.length\n\nend Phrases"),
    ["Phrases.MostArentHurt and Phrases.MostArentWorseOff both stand behind \"majority\", and no case tells them apart"]),
  ("one idea under two words", edit("Arguments/Areas/Voting/Phrases.lean", "end Phrases", "/-- More than half gain. -/\n@[phrase \"popular\"]\ndef MostAreBetterOff (m : Measure) : Bool := 2 * (m.filter fun e => decide (0 < e)).length > m.length\n\nend Phrases"),
    ["Phrases.MostAreBetterOff and Phrases.MostGain are defined the same way"]),
  ("a table answer typed in by hand", edit("Arguments/Areas/Voting/Table.lean", "(``MostGain, measures.map fun m => some (MostGain m.2))", "(``MostGain, measures.map fun _ => some true)"),
    ["Voting.majorityTable's answers for Phrases.MostGain aren't worked out from Phrases.MostGain"]),
  ("a table answer from a neighbouring phrase", edit("Arguments/Areas/Voting/Table.lean", "(``MostGain, measures.map fun m => some (MostGain m.2))", "(``MostGain, measures.map fun m => some (MostArentHurt m.2))"),
    ["Voting.majorityTable's answers for Phrases.MostGain aren't worked out from Phrases.MostGain"]),
  ("a file with no record", edit("Arguments/Government/Conflict.lean", "@[argument] def", "def"), ["Government/Conflict has 0 records"]),
]

def run(test):
    name, change, wanted = test
    with tempfile.TemporaryDirectory() as tmp:
        copy = os.path.join(tmp, "library")
        subprocess.check_call(["cp", "-Rc" if sys.platform == "darwin" else "-R", ROOT, copy])
        shutil.rmtree(os.path.join(copy, ".lake/checking"), ignore_errors=True)
        change(copy)
        r = subprocess.run([os.path.join(copy, "scripts/watch.sh"), "--once"], cwd=copy, capture_output=True, text=True)
        out = r.stdout + open(os.path.join(copy, "check.log")).read()
    missed = [w for w in wanted if w not in out]
    return name, r.returncode != 0 and not missed, missed, out

def references():
    """Every id in library.json points at something in it."""
    lib = json.load(open(os.path.join(ROOT, "library.json")))
    ids = {x["id"] for k, v in lib.items() if isinstance(v, list) for x in v}
    loose = set()
    def want(where, *names): loose.update((where, n) for n in names if n is not None and n not in ids)
    for k, v in lib.items():
        for x in v if isinstance(v, list) else []:
            for key in ("area", "partOf", "madeBy", "argument", "to", "by", "brokenBy"): want(x["id"], x.get(key))
            for key in ("phrases", "cases", "claims", "usedBy", "uses", "proofs", "clashesWith", "clashProofs", "reuses", "adds"): want(x["id"], *x.get(key) or [])
            for s in x.get("steps", []): want(x["id"], s["by"])
            if "line" in x and not (x["file"] and x["line"]): loose.add((x["id"], "no place in a file"))
    return sorted(loose)

bad = 0
with ThreadPoolExecutor(3) as pool:
    for name, ok, missed, out in pool.map(run, TESTS):
        print(("caught  " if ok else "MISSED  ") + name)
        if not ok: bad += 1; print("   wanted:", missed, "\n" + out[:1500])
loose = references()
print("every id in library.json leads somewhere" if not loose else f"LOOSE   {loose[:20]}")
sys.exit(1 if bad or loose else 0)
