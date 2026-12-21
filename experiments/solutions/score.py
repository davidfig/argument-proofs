"""Scores the library's solutions on cases it hasn't seen.

    python3 experiments/solutions/score.py <cases.json> <verdicts.json> <translation.json>...

Lean works out each answer at every setting of the open questions: yes, no, or "depends".
"""
import itertools, json, os, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEEDS = ["nothing", "spokeOut", "tookFromOthers", "riskedOthers", "keptBackTheirShare", "foughtBack"]
b = lambda x: "true" if x else "false"
people = lambda l: "(fun p => [" + ", ".join(map(str, l)) + "].contains p.val)"

def justice(j):
    rows = " ".join(f"| .{d}, false => {b(j[d][0])} | .{d}, true => {b(j[d][1])}" for d in DEEDS)
    return f"(fun d c => match d, c with {rows})"

def lean(e):
    q = e["id"][0]
    if q == "J":
        return f"answer fun k => decide ((ruleComplaints k).complaintAboutRule ⟨jailing {justice(e.get('jails') or e)}, stoppedByMost, 4⟩)"
    if q == "R":
        t = e.get("through"); t = t and (t.get("jails") or t)
        act = (f"{{ takesOwn := fun p => p == 4 && {b(e['takesOwn'])}, returnsOwn := nobody, costs := justTheFifth, binds := everyone, "
               f"through := {'some ' + justice(t) if t else 'none'}, endangers := fun p => p == 4 && {b(e['endangers'])}, "
               f"shared := {e['shared']}, keptFrom := fun p => if p = 4 then {e['keptFrom']} else 0 }}")
        stops = "courtNobodyCanOverride" if e["couldStop"] else "stoppedByMost"
        return f"answer fun k => decide ((ruleComplaints k).complaintAboutRule ⟨{act}, {stops}, 4⟩)"
    ways = " || ".join("(" + " && ".join([f"k {p}" for p in w] or ["true"]) + ")" for w in e["freeBy"]) or "false"
    return (f"answer fun k => decide ((escapeWrongs k).wrongInGettingFree (⟨{people(e['holding'])}, {people(e['killed'])}, "
            f"{b(e['heldFairly'])}, fun k => {ways}⟩ : Escape 5))")

HEAD = """import Arguments
open Governing Phrases Cases
instance (s : Settings) (r : Ruled 5) : Decidable ((ruleComplaints s).complaintAboutRule r) := by
  unfold ruleComplaints; infer_instance
instance (s : Settings) (e : Escape 5) : Decidable ((escapeWrongs s).wrongInGettingFree e) := by
  unfold escapeWrongs; infer_instance
def settings : List Settings :=
  let bools := [0, 1]
  [0, 1, 2, 5, 8].flatMap fun t => [0, 1, 2, 3].flatMap fun m => bools.flatMap fun a => bools.flatMap fun b =>
    bools.flatMap fun c => bools.map fun d => ((((((Settings.none.set tooLittle t).set dangerIsEnough a).set mayKillMore m).set
      mustKillFewest b).set noHopeIsExcused c).set notPayingIsAWrong d)
def answer (f : Settings → Bool) : String :=
  let l := settings.map f
  if l.all id then "yes" else if l.any id then "depends" else "no"
"""

def answers(entries):
    body = HEAD + "".join(f'#eval IO.println ("{e["id"]} " ++ {lean(e)})\n' for e in entries)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f: f.write(body)
    r = subprocess.run(["lake", "env", "lean", f.name], cwd=ROOT, capture_output=True, text=True)
    os.unlink(f.name)
    out = dict(l.split() for l in r.stdout.splitlines() if len(l.split()) == 2 and l.split()[1] in ("yes", "no", "depends"))
    if len(out) != len(entries): sys.exit(r.stdout[:3000] + r.stderr[:2000])
    return out

if __name__ == "__main__":
    cases = {c["id"]: c for c in json.load(open(sys.argv[1]))}
    verdicts = {v["id"]: v for v in json.load(open(sys.argv[2]))}
    trs = [{e["id"]: e for e in json.load(open(p))} for p in sys.argv[3:]]
    outs = [answers(list(t.values())) for t in trs]
    for i, c in cases.items():
        v = verdicts[i]
        print(f"\n{i}  writer: {v['verdict']}   ours: " + " / ".join(f"{o[i]} (fits {t[i]['fits']})" for o, t in zip(outs, trs)))
        print("  " + c["text"]); print("  writer: " + v["why"])
        for t in trs:
            if t[i].get("missing"): print("  missing: " + t[i]["missing"])
    print()
    for n, o in enumerate(outs):
        for q in "RJF":
            clear = [i for i in cases if i[0] == q and verdicts[i]["verdict"] != "disputed"]
            dis = [i for i in cases if i[0] == q and verdicts[i]["verdict"] == "disputed"]
            print(f"translation {n+1} {q}: right {sum(o[i] == verdicts[i]['verdict'] for i in clear)}, "
                  f"opposite {sum(o[i] != 'depends' and o[i] != verdicts[i]['verdict'] for i in clear)}, "
                  f"undecided {sum(o[i] == 'depends' for i in clear)} of {len(clear)} clear; "
                  f"left open {sum(o[i] == 'depends' for i in dis)} of {len(dis)} disputed")
    if len(outs) == 2: print("same answer from both translations:", sum(outs[0][i] == outs[1][i] for i in cases), "of", len(cases))
