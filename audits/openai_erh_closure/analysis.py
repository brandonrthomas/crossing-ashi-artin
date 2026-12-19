#!/usr/bin/env python3
"""Reading of the replay outputs: opaque targets, duplicates, and what eight theorems reach.
Usage: python3 -I -B analysis.py REPLAY_DIR"""
import collections, re, sys
R = sys.argv[1]
kind, fwd, tgt, partial = {}, {}, set(), set()
for line in open(R + "/r.graph.tsv", encoding="utf-8"):
    n, k, u, p, t, e = line.rstrip("\n").split("\t", 5)
    kind[n] = k; fwd[n] = e.split("\x1f") if e else []
    if t == "T": tgt.add(n)
    if p == "true": partial.add(n)
mod = {}
for line in open(R + "/r.inventory.tsv", encoding="utf-8"):
    n, k, u, p, m = line.rstrip("\n").split("\t"); mod[n] = m
summary = open(R + "/r.summary.txt", encoding="utf-8").read()
for key in ("TARGET_CONSTANTS", "CLASHES_WITH_BASE", "SAFE", "REPLAY_OK", "POST_REPLAY", "GRAPH"):
    m = re.search(r"^%s[^\n]{0,60}" % key, summary, re.M); print(m.group(0) if m else key + " ABSENT")
print("modules listed:", len(re.findall(r"^MODULE ", summary, re.M)), "| parts histogram:",
      collections.Counter(re.findall(r"^MODULE \S+ parts=(\d+)", summary, re.M)).most_common())
dm = re.search(r"DUPLICATES (\d+) \[(.*)\]$", summary, re.M)
dupes = [x.strip() for x in dm.group(2).split(",")] if dm else []
print("duplicate names:", len(dupes), "| distinct:", len(set(dupes)), "| last components:",
      collections.Counter(d.rsplit(".", 1)[-1] for d in dupes).most_common(), "| kinds:",
      collections.Counter(kind.get(d, "?") for d in set(dupes)).most_common())
cm = re.search(r"CLASHES_WITH_BASE (\d+) \[(.*)\]$", summary, re.M)
clashes = [x.strip() for x in cm.group(2).split(",")] if cm and cm.group(2) else []
print("clashes with base:", [(c, kind.get(c, "?")) for c in clashes])
op = sorted(n for n in tgt if kind[n] == "opaque")
print("opaque targets:", len(op))
for m, c in sorted(collections.Counter(mod[n] for n in op).items()): print("  ", c, m)
print("partial targets:", len(tgt & partial), "| by last component:",
      collections.Counter(n.rsplit(".", 1)[-1] for n in tgt & partial).most_common(5))
def reach(s):
    seen, st = {s}, [s]
    while st:
        x = st.pop()
        for y in fwd.get(x, []):
            if y not in seen: seen.add(y); st.append(y)
    return seen
P = "OAI.NumberTheory.ExtendedRiemannHypothesis."
keys = [P + "ColdPrice.exists_pf", P + "Price.localProductFormula", P + "dedekindZeta_criticalLine",
        P + "riemannHypothesis", "OAI.NumberTheory.GRH.generalized_riemann_hypothesis",
        "OAI.NumberTheory.ERH.extended_riemann_hypothesis",
        P + "exists_heckeLFunction", P + "exists_artinLFunction"]
for k in keys:
    if k not in kind: print("ABSENT", k); continue
    r = reach(k); tg = [n for n in r if n in tgt]
    print(k, "| kind", kind[k], "| constants reached", len(r), "| of the library", len(tg), "in",
          len({mod[n] for n in tg}), "modules | axioms", sorted(n for n in r if kind[n] == "axiom"),
          "| library opaque reached", sorted(n for n in r if kind[n] == "opaque" and n in tgt),
          "| base opaque reached", sum(1 for n in r if kind[n] == "opaque" and n not in tgt),
          "| partial reached", len(r & partial), "| missing", sum(1 for n in r if kind[n] == "MISSING"))
