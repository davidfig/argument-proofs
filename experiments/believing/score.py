"""Scores what the library says about being told things, on cases it hasn't seen.

    python3 experiments/believing/score.py <round folder> [--quiet]

Reads cases.json, verdicts.json, translation*.json and plain*.json there. Lean works out each answer from the
library's own definitions, at every setting of the open questions, and gives "depends" if they differ. Fixed
before the cases were written:
  N: yes if `moreReasons` holds. B: yes if `enoughReasons` holds. W: full, less or more by the `Weight` phrases.
  A clear case is right if the answer matches, undecided if it depends, and opposite otherwise.
  The plain judge is scored the same way, with "disputed" counted as undecided.
"""
import glob, json, os, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ANS = {"yes": ".saysSo", "no": ".deniesIt", "silent": ".saysNothing"}
heard = lambda l: "#[" + ", ".join("none" if x is None else "some " + ANS[x] for x in l) + "]"

def problem(e):
    n = len(e["people"]); rows = e["rows"]
    if not 1 <= n <= 6 or len(e["before"]) != n or len(e["now"]) != n: return "wrong number of people"
    if any(len(r["says"]) != n or len(r.get("seems") or r["says"]) != n for r in rows): return "a row has the wrong number of people"
    if any(type(r["weight"]) is not int or r["weight"] < 1 for r in rows) or sum(r["weight"] for r in rows) > 200: return "bad weights"
    if len({bool(r.get("seems")) for r in rows}) > 1: return "seems is in some rows only"
    if len({r["so"] for r in rows}) < 2: return "the claim is so in every row, or in none"
    for k in ("says", "seems"):
        if not any(all(x is None or x == a for h in (e["before"], e["now"]) for x, a in zip(h, r.get(k) or r["says"])) for r in rows):
            return f"what was heard is impossible by {k}"

def lean(e):
    n = len(e["people"]); full = [r for r in e["rows"] for _ in range(r["weight"])]; w = len(full)
    table = lambda k: "#[" + ", ".join("#[" + ", ".join(ANS[a] for a in (r.get(k) or r["says"])) + "]" for r in full) + "]"
    so = "#[" + ", ".join("true" if r["so"] else "false" for r in full) + "]"
    i = e["id"]
    return f"""def so{i} : Array Bool := {so}
def says{i} : Array (Array Answer) := {table('says')}
def seems{i} : Array (Array Answer) := {table('seems')}
def before{i} : Array (Option Answer) := {heard(e['before'])}
def now{i} : Array (Option Answer) := {heard(e['now'])}
def h{i} : Hearing {n} {w} where
  isSo w := so{i}[w.val]!
  says p w := (says{i}[w.val]!)[p.val]!
  before p := before{i}[p.val]!
  now p := now{i}[p.val]!
  actual := ⟨0, by decide⟩
  seems p w := (seems{i}[w.val]!)[p.val]!
#eval IO.println ("{i} " ++ {dict(N='news', W='weight', B='enough')[i[0]]} h{i})
"""

HEAD = """import Arguments
open Evidence Phrases Cases
instance : Inhabited Answer := ⟨.saysNothing⟩
instance {p w : Nat} (s : Settings) (h : Hearing p w) : Decidable ((moreReasons s).moreReason h) := by
  unfold moreReasons SeemsMoreLikelyThanBefore MoreLikelyThanBefore; infer_instance
instance {p w : Nat} (s : Settings) (h : Hearing p w) : Decidable ((enoughReasons s).enoughReason h) := by
  unfold enoughReasons TimesLikelierThanNot; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (AddsItsFullWeight h) := by unfold AddsItsFullWeight; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (AddsLessThanAlone h) := by unfold AddsLessThanAlone; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (AddsMoreThanAlone h) := by unfold AddsMoreThanAlone; infer_instance
def settings : List Settings := [0, 1].flatMap fun a => [0, 1].map fun b =>
  (Settings.none.set goesByWhatYouCanTell a).set strict b
def all (f : Settings → Bool) : String :=
  let l := settings.map f
  if l.all id then "yes" else if l.any id then "depends" else "no"
def news {p w : Nat} (h : Hearing p w) : String := all fun s => decide ((moreReasons s).moreReason h)
def enough {p w : Nat} (h : Hearing p w) : String := all fun s => decide ((enoughReasons s).enoughReason h)
def weight {p w : Nat} (h : Hearing p w) : String :=
  if AddsLessThanAlone h then "less" else if AddsMoreThanAlone h then "more" else if AddsItsFullWeight h then "full" else "none"
"""

def answers(entries):
    bad = {e["id"]: problem(e) for e in entries if problem(e)}
    good = [e for e in entries if e["id"] not in bad]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f: f.write(HEAD + "".join(map(lean, good)))
    r = subprocess.run(["lake", "env", "lean", f.name], cwd=ROOT, capture_output=True, text=True)
    os.unlink(f.name)
    out = dict(l.split() for l in r.stdout.splitlines() if len(l.split()) == 2 and l.split()[0] in {e["id"] for e in good})
    if len(out) != len(good): sys.exit(r.stdout[:3000] + r.stderr[:2000])
    return out, bad

if __name__ == "__main__":
    d = sys.argv[1]; load = lambda p: {x["id"]: x for x in json.load(open(p))}
    cases, verdicts = load(f"{d}/cases.json"), load(f"{d}/verdicts.json")
    trs = {os.path.basename(p)[:-5]: load(p) for p in sorted(glob.glob(f"{d}/translation*.json"))}
    outs = {}
    for name, t in trs.items():
        o, bad = answers(list(t.values()))
        outs[name] = {**o, **{i: "unusable" for i in bad}}
        for i, why in bad.items(): print(f"{name} {i} can't be used: {why}")
    for p in sorted(glob.glob(f"{d}/plain*.json")):
        outs[os.path.basename(p)[:-5]] = {i: v["verdict"] for i, v in load(p).items()}
    if "--quiet" not in sys.argv:
        for i, c in cases.items():
            v = verdicts[i]
            print(f"\n{i}  writer: {v['verdict']}   " + "   ".join(f"{n}: {o.get(i)}" + (f" (fits {trs[n][i]['fits']})" if n in trs else "") for n, o in outs.items()))
            print("  " + c["text"] + "  CLAIM: " + c["claim"]); print("  writer: " + v["why"])
            for n, t in trs.items():
                print(f"  {n}: {t[i]['note']}" + (f" MISSING: {t[i]['missing']}" if t[i].get("missing") else ""))
    print()
    open_ = ("depends", "disputed", "unusable")
    for n, o in outs.items():
        for q in "NWB":
            clear = [i for i in cases if i[0] == q and verdicts[i]["verdict"] != "disputed"]
            dis = [i for i in cases if i[0] == q and verdicts[i]["verdict"] == "disputed"]
            right = [i for i in clear if o[i] == verdicts[i]["verdict"]]
            und = [i for i in clear if o[i] in open_]
            print(f"{n} {q}: right {len(right)}, opposite {len(clear) - len(right) - len(und)}, undecided {len(und)} of {len(clear)} clear; "
                  f"left open {sum(o[i] in open_ for i in dis)} of {len(dis)} disputed")
    names = list(outs)
    for a in range(len(names)):
        for b in range(a + 1, len(names)):
            print(f"same answer, {names[a]} and {names[b]}:", sum(outs[names[a]][i] == outs[names[b]][i] for i in cases), "of", len(cases))
