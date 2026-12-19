#!/usr/bin/env python3
"""Axiom closure of a library from the constant graph written by Replay.lean.

Usage: python3 -B axiom_closure.py GRAPH_TSV [AUDITS_DIR]

Computes, by reverse reachability from every axiom in the graph, the set of axioms each
constant of the listed modules depends on, and reports the histogram, any constant with an
axiom outside {propext, Classical.choice, Quot.sound}, and any safe constant that reaches an
unsafe or partial one. With AUDITS_DIR, every row of every `*_axioms.log` transcript there is
compared with this closure. Exit status 0 only if every check passes.
"""
import collections
import pathlib
import re
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ROW = re.compile(r"^'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", re.M)


def reach(rev, sources):
    seen, stack = set(sources), list(sources)
    while stack:
        x = stack.pop()
        for y in rev[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def main() -> int:
    graph = sys.argv[1]
    audits = pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else None
    kind, unsafe, partial, target, rev = {}, set(), set(), set(), collections.defaultdict(list)
    with open(graph, encoding="utf-8") as f:
        for line in f:
            name, k, u, p, t, edges = line.rstrip("\n").split("\t", 5)
            kind[name] = k
            if u == "true":
                unsafe.add(name)
            if p == "true":
                partial.add(name)
            if t == "T":
                target.add(name)
            for e in edges.split("\x1f") if edges else []:
                rev[e].append(name)
    axioms = sorted(n for n, k in kind.items() if k == "axiom")
    missing = [n for n, k in kind.items() if k == "MISSING"]
    has = collections.defaultdict(set)
    for a in axioms:
        for y in reach(rev, [a]):
            has[y].add(a)
    ok = True
    print(f"nodes={len(kind)} targets={len(target)} missing_refs={len(missing)} axioms_in_graph={axioms}")
    hist = collections.Counter(frozenset(has[t]) for t in target)
    for s, c in hist.most_common():
        print(f"  {c}: {sorted(s) if s else 'no axioms'}")
    bad = sorted(t for t in target if not has[t] <= STANDARD)
    print(f"NONSTANDARD_TARGETS {len(bad)} {bad[:20]}")
    kinds = collections.Counter(kind[t] for t in target)
    print(f"target kinds: {kinds.most_common()}")
    forbidden_kinds = sorted(t for t in target if kind[t] in ("axiom", "opaque", "quot"))
    print(f"targets of kind axiom/opaque/quot: {len(forbidden_kinds)} {forbidden_kinds[:20]}")
    print(f"unsafe targets: {sorted(target & unsafe)}")
    print(f"partial targets: {sorted(target & partial)}")
    tainted = reach(rev, unsafe | partial)
    leak = sorted(t for t in target if t in tainted and t not in unsafe and t not in partial)
    print(f"safe targets reaching an unsafe or partial constant: {len(leak)} {leak[:20]}")
    ok = ok and not missing and not bad and not forbidden_kinds and not leak and set(axioms) <= STANDARD
    if audits is not None:
        total, names, mismatched, absent = 0, collections.Counter(), 0, 0
        for path in sorted(audits.glob("*_axioms.log")):
            n = good = gone = 0
            for m in ROW.finditer(path.read_text(encoding="utf-8")):
                n += 1
                names[m.group(1)] += 1
                want = frozenset(x.strip() for x in m.group(2).split(",")) if m.group(2) else frozenset()
                if m.group(1) not in kind:
                    gone += 1
                elif m.group(1) in target and frozenset(has[m.group(1)]) == want:
                    good += 1
            total += n
            absent += gone
            mismatched += n - good - gone
            print(f"{path.name}: rows={n} match={good} absent={gone}")
        repeats = {k: v for k, v in names.items() if v > 1}
        print(
            f"TOTAL rows={total} distinct={len(names)} mismatched={mismatched} absent={absent} "
            f"repeated_names={len(repeats)} extra_rows={sum(v - 1 for v in repeats.values())}"
        )
        ok = ok and total > 0 and mismatched == 0 and absent == 0
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
