"""Scores the evidence definitions on round 2's cases, which come with real probabilities.

    python3 experiments/believing/score2.py <round folder> [--quiet]
    python3 experiments/believing/score2.py --against-lean       check this file's arithmetic against Lean

Lean counts ways, and a chance of one in a million would need a million of them. So this does the same sums on
exact fractions, and `--against-lean` checks that both give the same answers wherever Lean can count.

Fixed before the cases were written:
  N  `noticeableReasons`: multiplies the odds by more than t, for every t from 1.06 to 3.99, and by what sources
     really say or by what they seem to. "depends" if those differ.
  W  the `Weight` phrases: less, more or full. A difference under 1.06 times counts as none.
  M  `MovesYouMoreThanAlone` and `MovesYouLessThanAlone`. A difference under one point in a hundred counts as none.
  B  `enoughReasons`: more likely than not, and more than nine times likelier. "depends" if those differ.
  old N  round 1's rule, any gain at all, on the same cases.
A clear case is right if the answer matches, undecided if it depends, and opposite otherwise.
PASS MARK for "how much": no N case comes out opposite with either translator, and at least three quarters of the
clear ones come out right.
"""
import glob, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
LOW, HIGH = F(106, 100), F(399, 100)

def problem(e):
    n = len(e["people"]); rows = e["rows"]
    if not 1 <= n <= 6 or len(e["before"]) != n or len(e["now"]) != n: return "wrong number of people"
    if any(len(r["says"]) != n or len(r.get("seems") or r["says"]) != n for r in rows): return "a row has the wrong number of people"
    if any(not set(r["says"]) | set(r.get("seems") or []) <= {"yes", "no", "silent"} for r in rows): return "an unknown answer"
    if any(r["chance"] < 0 for r in rows) or abs(sum(r["chance"] for r in rows) - 1) > 0.01: return "chances don't come to 1"
    if len({bool(r.get("seems")) for r in rows}) > 1: return "seems is in some rows only"
    if len({r["so"] for r in rows}) < 2: return "the claim is so in every row, or in none"
    for k in ("says", "seems"):
        if sum(sizes(e, k, "before", "now")) == 0: return f"what was heard is impossible by {k}"

def sizes(e, k, *heard):
    """How likely it is that it's so, and that it isn't, along with everything heard."""
    out = [F(0), F(0)]
    for r in e["rows"]:
        s = r.get(k) or r["says"]
        if all(x is None or x == a for h in heard for x, a in zip(e[h], s)): out[0 if r["so"] else 1] += F(str(r["chance"]))
    return out

def stronger(t, e, k):
    (bT, bF), (aT, aF) = sizes(e, k, "before"), sizes(e, k, "before", "now")
    return t * (aF * bT) < aT * bF

def settle(l): return "yes" if all(l) else "depends" if any(l) else "no"
def news(e): return settle([stronger(t, e, k) for t in (LOW, HIGH) for k in ("says", "seems")])
def any_gain(e): return settle([stronger(1, e, k) for k in ("says", "seems")])
def enough(e):
    t, f = sizes(e, "says", "before", "now")
    return settle([m * f < t for m in (1, 9)])

def weight(e, slack=LOW):
    (nT, nF), (bT, bF), (mT, mF), (aT, aF) = [sizes(e, "says", *h) for h in ((), ("before",), ("now",), ("before", "now"))]
    given, alone = (aT * bF, bT * aF), (mT * nF, nT * mF)
    a, b = given[0] * alone[1], given[1] * alone[0]
    return "less" if a * slack < b else "more" if b * slack < a else "full"

def chance(s): return s[0] / (s[0] + s[1])
def moves(e, slack=F(1, 100)):
    n, b, m, a = [chance(sizes(e, "says", *h)) for h in ((), ("before",), ("now",), ("before", "now"))]
    given, alone = abs(a - b), abs(m - n)
    return "less" if given + slack < alone else "more" if alone + slack < given else "same"

ASK = dict(N=news, W=weight, M=moves, B=enough)

def against_lean():
    import score, subprocess, tempfile
    es = [dict(e, id=f"{e['id'][0]}{e['id'][1:]}t{k}") for k in (1, 2)
          for e in json.load(open(f"{os.path.dirname(os.path.abspath(__file__))}/round1/translation{k}.json"))]
    # Round 1 never used `seems`, so add some where what's expected is the reverse of what's so.
    turn = {"yes": "no", "no": "yes", "silent": "silent"}
    es += [dict(e, id=e["id"] + "s", rows=[dict(r, seems=[turn[a] if i % 3 else a for a in r["says"]]) for i, r in enumerate(e["rows"])])
           for e in es]
    es = [e for e in es if not score.problem(e)]
    head = score.HEAD.split("def news")[0] + """instance {p w : Nat} (s : Settings) (h : Hearing p w) : Decidable ((noticeableReasons s).noticeableReason h) := by
  unfold noticeableReasons; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (MovesYouMoreThanAlone h) := by unfold MovesYouMoreThanAlone; infer_instance
instance {p w : Nat} (h : Hearing p w) : Decidable (MovesYouLessThanAlone h) := by unfold MovesYouLessThanAlone; infer_instance
def lines : List Settings := settings.flatMap fun s => [0, 293].map fun t => s.set howStrong t
def over (l : List Settings) (f : Settings → Bool) : String :=
  let l := l.map f
  if l.all id then "yes" else if l.any id then "depends" else "no"
def everything {p w : Nat} (h : Hearing p w) : String := String.intercalate "," [
  over lines fun s => decide ((noticeableReasons s).noticeableReason h),
  over settings fun s => decide ((moreReasons s).moreReason h),
  over settings fun s => decide ((enoughReasons s).enoughReason h),
  if AddsLessThanAlone h then "less" else if AddsMoreThanAlone h then "more" else "full",
  if MovesYouLessThanAlone h then "less" else if MovesYouMoreThanAlone h then "more" else "same"]
"""
    body = "".join(score.lean(e).rsplit("#eval", 1)[0] + f'#eval IO.println ("{e["id"]} " ++ everything h{e["id"]})\n' for e in es)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f: f.write(head + body)
    r = subprocess.run(["lake", "env", "lean", f.name], cwd=score.ROOT, capture_output=True, text=True); os.unlink(f.name)
    lean = dict(l.split() for l in r.stdout.splitlines() if len(l.split()) == 2 and l.count(",") == 4)
    if len(lean) != len(es): sys.exit(r.stdout[:3000] + r.stderr[:1000])
    wrong = 0
    for e in es:
        total = sum(x["weight"] for x in e["rows"])
        m = dict(e, rows=[dict(x, chance=F(x["weight"], total)) for x in e["rows"]])
        here = ",".join([news(m), any_gain(m), enough(m), weight(m, F(1)), moves(m, F(0))])
        if here != lean[e["id"]]: wrong += 1; print(e["id"], "here", here, "Lean", lean[e["id"]])
    kinds = [sorted({v.split(",")[i] for v in lean.values()}) for i in range(5)]
    print(f"{len(es)} entries, {5 * len(es)} answers, {wrong} entries differ. Answers seen: {kinds}")
    sys.exit(wrong > 0)

if __name__ == "__main__":
    if "--against-lean" in sys.argv: against_lean()
    d = sys.argv[1]; load = lambda p: {x["id"]: x for x in json.load(open(p))}
    cases, verdicts = load(f"{d}/cases.json"), load(f"{d}/verdicts.json")
    trs = {os.path.basename(p)[:-5]: load(p) for p in sorted(glob.glob(f"{d}/translation*.json"))}
    outs = {}
    for name, t in trs.items():
        outs[name] = {}
        for i in cases:
            why = problem(t[i])
            if why: print(f"{name} {i} can't be used: {why}")
            outs[name][i] = "unusable" if why else ASK[i[0]](t[i])
    for p in sorted(glob.glob(f"{d}/plain*.json")): outs[os.path.basename(p)[:-5]] = {i: v["verdict"] for i, v in load(p).items()}
    if "--quiet" not in sys.argv:
        for i, c in cases.items():
            v = verdicts[i]
            print(f"\n{i}  writer: {v['verdict']}   " + "   ".join(f"{n}: {o[i]}" for n, o in outs.items()))
            print("  " + c["text"] + "  CLAIM: " + c["claim"]); print("  writer: " + v["why"])
            for n, t in trs.items():
                e = t[i]
                if outs[n][i] == "unusable": continue
                p = [f"{float(chance(sizes(e, 'says', *h))):.3g}" if sum(sizes(e, "says", *h)) else "-" for h in ((), ("before",), ("before", "now"), ("now",))]
                print(f"  {n} ({e['fits']}): start {p[0]}, before {p[1]}, after {p[2]}, last alone {p[3]}. {e['note']}" + (f" MISSING: {e['missing']}" if e.get("missing") else ""))
    print()
    open_ = ("depends", "disputed", "unusable")
    def tally(label, o, q):
        clear = [i for i in cases if i[0] == q and verdicts[i]["verdict"] != "disputed"]
        dis = [i for i in cases if i[0] == q and verdicts[i]["verdict"] == "disputed"]
        right = [i for i in clear if o[i] == verdicts[i]["verdict"]]; und = [i for i in clear if o[i] in open_]
        opp = [i for i in clear if i not in right and i not in und]
        print(f"{label}: right {len(right)}, opposite {len(opp)} {opp or ''}, undecided {len(und)} {und or ''} of {len(clear)} clear; "
              f"left open {sum(o[i] in open_ for i in dis)} of {len(dis)} disputed")
        return len(right), len(opp), len(clear)
    marks = []
    for n, o in outs.items():
        for q in "NWMB":
            m = tally(f"{n} {q}", o, q)
            if q == "N" and n in trs: marks.append(m)
        if n in trs: tally(f"{n} old N", {i: "unusable" if o[i] == "unusable" else any_gain(trs[n][i]) for i in cases if i[0] == "N"}, "N")
    print("PASS MARK for how much:", "met" if all(o == 0 and 4 * r >= 3 * c for r, o, c in marks) else "not met")
    names = list(outs)
    for a in range(len(names)):
        for b in range(a + 1, len(names)):
            print(f"same answer, {names[a]} and {names[b]}:", sum(outs[names[a]][i] == outs[names[b]][i] for i in cases), "of", len(cases))
