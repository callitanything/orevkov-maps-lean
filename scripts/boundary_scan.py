"""The boundary tree of domain_boundary_from_splice.py on every solution with N <= N_MAX (default 120),
with the counts of paper IV that come from it, and an exploratory search for fibre-shaped divisors in the tree.

Paper IV is "A pencil at infinity for Orevkov maps"; paper I is hexagon:2612.00809. In the names of this
script (those of domain_boundary_from_splice.py), tD1, tQ2, tD2, a, S2inf, S1inf, x = a + n, S2, S1 are
paper IV's d~_D, d~_Q, d~_2, d_H, d_Lambda, d~_1', -d_inf, d^0_A, d~^0_1.

(a) For each solution of Orevkov's equations (8)-(15) with topological degree N <= N_MAX: is the tree of Fig. 6
    of Orevkov's paper realisable (the tool's construction and all its checks pass), and if not, which condition
    fails. The three gcd conditions of Theorem 1.1 of paper IV are also counted one by one, from the numerical
    data alone: the tool stops at the first congruence that is not solvable, so its reasons do not give the
    number of solutions violating each condition.
(b) For each realisable solution with m = 1: every connected subtree S of the boundary on which the intersection
    form is negative semidefinite and degenerate. Such an S carries a unique primitive divisor G > 0 with
    G.E = 0 for all E in S. Recorded: G.K, the curves outside S meeting G, G.P_Q, G.P_P, and whether P_Q (P_P)
    restricted to S is a multiple kappa G. Marks per solution:
      E  (the polar divisor of P or Q near S has the form lambda G + U of Proposition 6.4 of paper IV):
         some S, G, integer kappa >= 1 with G.K >= 0, P|_S = kappa G (P = P_Q or P_P), exactly one curve O
         outside S meeting S with nonzero coefficient in P, that coefficient 1 and G.O = 1, the curve C of S
         meeting O of multiplicity 1 in G and self-intersection -1, and C the only fibre location (Z.E != 0)
         in S, with Z.C = 1;
      W  (weak): some S, G with G.K >= 0 and G.P_Q = 1 or G.P_P = 1.
    The solutions of the family of Corollary 1.5 of paper IV with d_2 = 3 (here a = 3, N = 7k) are checked to
    carry mark E (Section 6.2 of paper IV).
(c) For each realisable solution: the canonical divisor K = sum k(E) E supported on the boundary (K.E = -2 - E^2
    for every boundary curve; integral and unique, the intersection matrix being unimodular), and
      1. k(lt) = -3;  2. k(Dt) = n - 1;  3. k(end of A) = -n1 d1 - 1 when A is not empty and P_Q vanishes there;
      4. S0 = the tree minus A, Dt, H: det(S0), and when it is 0 the primitive positive G0 of its radical
         (multiplicities at L1t and lt, G0.K, G0.w1 with w1 the vertex of A next to L1t, G0.Dt), compared with
         det(S0) = (q_A S1inf - x)/tD1 and, when det(S0) = 0, with L1t^2 = -1, G0(L1t) = 1, G0(lt) = tD2 (2a + n),
         G0.w1 = 1, G0.Dt = tD2, G0.K = tD2 (n - 1) - n1 d1 x - k1 - 1, P_Q(w1) = k1, P_P(w1) = n1 d1 x.

Connected subtrees are enumerated by ESU (each connected vertex set once, grown from its least vertex), pruned at
the first set that is not negative definite: a degenerate semidefinite connected set has all proper subsets
negative definite (a singular irreducible M-matrix has positive proper principal minors), so nothing is lost.

Checks (exit code 1 if one fails), for N_MAX = 120: the numbers that paper IV prints from part (a), namely
857 solutions, of which 270 violate the conditions of Theorem 1.1 and 587 satisfy them (the text after
Theorem 1.1, and Table 4); 156, 117 and 7 solutions violating gcd(d~_2, d^0_A) = 1, gcd(d~_D, d~^0_1) = 1 and
gcd(d_H, n) = 1, and ten violating two of them (Table 4 and its caption; with 270 in all, none violates all
three); d^0_A and d~^0_1 integers for all 857 (Section 6.5). Also, for every N_MAX: the solutions violating a
gcd condition are exactly those without a boundary tree, and every member of the family above carries mark E.
The listing of the solutions that pass three further sieves (an exploratory triage that is not part of these
scripts) is printed only when main() is called with them.

Run:  uv run python -I scripts/boundary_scan.py [N_MAX]   (about 50 s for N_MAX = 120)
"""

import sys
import time
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import domain_boundary_from_splice as dbs  # noqa: E402
from lib.checklog import Checks  # noqa: E402
from orevkov_splice_solutions import solutions  # noqa: E402

TIME_LIMIT = 60.0  # seconds per solution for the subtree search


class Timeout(Exception):
    pass


def fibre_like(t: dbs.Tree, deadline: float) -> list[tuple[frozenset, dict]]:
    names = sorted(t.names())
    idx = {v: i for i, v in enumerate(names)}
    out = []

    def grow(sub: set, ext: list, v0: str) -> None:
        if time.monotonic() > deadline:
            raise Timeout
        status, g = t.classify(sub)
        if status == "psd":
            out.append((frozenset(sub), g))
            return
        if status == "no":
            return
        near = set(sub)
        for v in sub:
            near.update(t.adj[v])
        ext = list(ext)
        while ext:
            w = ext.pop()
            new = ext + [u for u in t.adj[w] if idx[u] > idx[v0] and u not in near]
            grow(sub | {w}, new, v0)

    for v in names:
        grow({v}, [u for u in t.adj[v] if idx[u] > idx[v]], v)
    return out


def proportional(coeff: dict, g: dict, S) -> Fraction | None:
    v0 = next(iter(S))
    kappa = Fraction(coeff[v0]) / g[v0]
    return kappa if all(coeff[v] == kappa * g[v] for v in S) else None


def examine_subtree(t: dbs.Tree, S, g: dict, poles: dict) -> dict:
    gk = sum(g[v] * (-2 - t.selfint[v]) for v in S)
    outside: dict[str, Fraction] = {}
    for v in S:
        for u in t.adj[v]:
            if u not in S:
                outside[u] = outside.get(u, 0) + g[v]
    rec = {"S": S, "g": g, "GK": gk, "outside": outside, "named": sorted(v for v in S if v in dbs.NAMED)}
    for tag, coeff, z in (("Q", poles["PQ"], poles["zQ"]), ("P", poles["PP"], poles["zP"])):
        rec["G.P" + tag] = sum(g[v] * z.get(v, 0) for v in S)
        rec["kappa" + tag] = proportional(coeff, g, S)
        rec["markE" + tag] = mark_e(t, S, g, gk, coeff, z, outside, rec["kappa" + tag])
    rec["markW"] = gk >= 0 and (rec["G.PQ"] == 1 or rec["G.PP"] == 1)
    return rec


def mark_e(t, S, g, gk, coeff, z, outside, kappa) -> bool:
    if gk < 0 or kappa is None or kappa.denominator != 1 or kappa < 1:
        return False
    nonzero = [u for u in outside if coeff[u] != 0]
    if len(nonzero) != 1:
        return False
    o = nonzero[0]
    if coeff[o] != 1 or outside[o] != 1:
        return False
    c = next(v for v in t.adj[o] if v in S)
    if g[c] != 1 or t.selfint[c] != -1:
        return False
    locations = {v for v in S if z.get(v, 0) != 0}
    return locations == {c} and z[c] == 1


def canonical_data(r: dict) -> dict:
    """Items 1-4 of (c) for a realisable solution."""
    t, d, info = r["tree"], r["data"], r["info"]
    names = t.names()
    kk = t.solve({v: -2 - t.selfint[v] for v in names}, "lt")
    out: dict = {"K": kk, "integral": all(c.denominator == 1 for c in kk.values())}
    out["c1"] = kk["lt"] == -3
    out["c2"] = kk["Dt"] == d["n"] - 1
    end = dbs.a_end(t)
    out["c3"] = None
    if end != "L1t" and r["poles"] is not None and r["poles"]["PQ"][end] == 0:
        out["c3"] = kk[end] == -d["n1"] * d["d1"] - 1
    beyond = t.branches_avoiding("Dt", ("lt",))
    a_side = t.branches_avoiding("L1t", ("L2t",))
    s0 = [v for v in names if v not in beyond and v not in a_side and v != "Dt"]
    det0 = t.det(s0)
    out["det"] = det0
    mismatch = []
    if end != "L1t":
        want = Fraction(info["q"]["A"] * d["S1inf"] - d["x"], d["tD1"])
        if det0 != want:
            mismatch.append(f"det(S0) = {det0} != (qA S1inf - x)/tD1 = {fmt_frac(want)}")
    out["G0"] = None
    if det0 == 0:
        status, g = t.classify(s0, "lt")
        if status != "psd":
            out["G0"] = "radical not positive"
            mismatch.append("S0 not semidefinite with a positive radical")
        else:
            gk = sum(g[v] * (-2 - t.selfint[v]) for v in s0)

            def meet(c: str) -> Fraction:
                return sum((g[v] for v in t.adj[c] if v in g), Fraction(0))
            w1 = "A0" if end != "L1t" else None
            g0 = {"L1t": g["L1t"], "lt": g["lt"], "GK": gk, "w1": meet(w1) if w1 else None, "Dt": meet("Dt")}
            out["G0"] = g0
            n, n1, d1, x, k1, td2, a = d["n"], d["n1"], d["d1"], d["x"], d["k1"], d["tD2"], d["a"]
            closed = {
                "L1t^2 = -1": t.selfint["L1t"] == -1,
                "G0(L1t) = 1": g0["L1t"] == 1,
                "G0(lt) = tD2 (2a + n)": g0["lt"] == td2 * (2 * a + n),
                "G0.w1 = 1": g0["w1"] == 1,
                "G0.Dt = tD2": g0["Dt"] == td2,
                "G0.K = tD2 (n - 1) - n1 d1 x - k1 - 1": gk == td2 * (n - 1) - n1 * d1 * x - k1 - 1,
            }
            if r["poles"] is not None and w1:
                closed["P_Q(w1) = k1"] = r["poles"]["PQ"][w1] == k1
                closed["P_P(w1) = n1 d1 x"] = r["poles"]["PP"][w1] == n1 * d1 * x
            mismatch += [k for k, ok in closed.items() if not ok]
    out["mismatch"] = mismatch
    return out


def key(s: dict) -> tuple:
    return tuple(sorted(s.items()))


def head(s: dict) -> str:
    return (f"N={s['N']:3d} n={s['n']:2d} n1={s['n1']} n2={s['n2']} a={s['a']:2d} R1={s['R1']} D1={s['D1']} "
            f"D2={s['D2']} deg=({s['degP']},{s['degQ']})")


def fmt_frac(x) -> str:
    return str(x) if not isinstance(x, Fraction) or x.denominator != 1 else str(int(x))


def describe_rec(t: dbs.Tree, rec: dict) -> str:
    order = sorted(rec["S"], key=lambda v: (v not in dbs.NAMED, v[0], int(v[1:]) if v[1:].isdigit() else 0, v))
    mult = " ".join(f"{v}:{fmt_frac(rec['g'][v])}" for v in order)
    out = " ".join(f"{u}({t.selfint[u]})x{fmt_frac(k)}" for u, k in sorted(rec["outside"].items()))
    return (f"G.K={fmt_frac(rec['GK'])} G.PQ={fmt_frac(rec['G.PQ'])} G.PP={fmt_frac(rec['G.PP'])} "
            f"kappaQ={fmt_frac(rec['kappaQ'])} kappaP={fmt_frac(rec['kappaP'])} "
            f"E(Q)={rec['markEQ']} E(P)={rec['markEP']} W={rec['markW']} | G = {mult} | meets outside: {out}")


def yn(v) -> str:
    return "-" if v is None else ("y" if v else "N")


def report_canonical(rows: list) -> None:
    real = [r for r in rows if r["canon"] is not None]
    print(f"\n== (c) the canonical divisor on the boundary ({len(real)} realisable solutions) ==")
    print(f"K integral for all: {all(r['canon']['integral'] for r in real)}")
    for item, label in (("c1", "1. k(lt) = -3"), ("c2", "2. k(Dt) = n - 1"),
                        ("c3", "3. k(end of A) = -n1 d1 - 1 (A not empty, P_Q = 0 there)")):
        rel = [r for r in real if r["canon"][item] is not None]
        bad = sorted((r for r in rel if not r["canon"][item]), key=lambda r: r["solution"]["N"])
        print(f"{label}: holds {len(rel) - len(bad)}, fails {len(bad)}, not applicable {len(real) - len(rel)}")
        by: dict[tuple, Counter] = {}
        for r in rel:
            s = r["solution"]
            by.setdefault((s["n"], s["n1"], s["n2"]), Counter())[r["canon"][item]] += 1
        print("   (n, n1, n2): holds / fails  " + "  ".join(f"{k}: {v[True]}/{v[False]}" for k, v in sorted(by.items())))
        for r in bad[:30]:
            kk = r["canon"]["K"]
            extra = {"c1": f"k(lt)={fmt_frac(kk['lt'])}", "c2": f"k(Dt)={fmt_frac(kk['Dt'])}",
                     "c3": f"k(end of A)={fmt_frac(kk[dbs.a_end(r['tree'])])} d1={r['data']['d1']}"}[item]
            print(f"   fails: {head(r['solution'])}  {extra}")
    zero = [r for r in real if r["canon"]["det"] == 0]
    print(f"4. det(S0) = 0 for {len(zero)} solutions; (n, n1, n2): "
          + ", ".join(f"{k}: {v}" for k, v in sorted(Counter((r['solution']['n'], r['solution']['n1'],
                                                                r['solution']['n2']) for r in zero).items())))
    dets = Counter(r["canon"]["det"] for r in real)
    print("   values of det(S0) (value: count), the 15 most frequent:", dict(dets.most_common(15)))
    mism = sorted((r for r in real if r["canon"]["mismatch"]), key=lambda r: r["solution"]["N"])
    print(f"   solutions where a closed form does not hold: {len(mism)}")
    for r in mism:
        print(f"   {head(r['solution'])}  {r['canon']['mismatch']}")
    table = Counter((fmt_frac(r["canon"]["G0"]["GK"]), r["data"]["k1"]) for r in zero if isinstance(r["canon"]["G0"], dict))
    print("   det(S0) = 0, count by (G0.K, k1):")
    for (gk, k1), c in sorted(table.items(), key=lambda kv: (int(kv[0][0]), kv[0][1])):
        print(f"     G0.K={gk:>5} k1={k1}: {c}")
    cand = [r for r in zero if isinstance(r["canon"]["G0"], dict) and r["data"]["k1"] == 1 and r["canon"]["G0"]["GK"] >= 0]
    print(f"   det(S0) = 0, k1 = 1, G0.K >= 0: {len(cand)} solutions")
    for r in sorted(cand, key=lambda r: r["solution"]["N"]):
        print(f"     {head(r['solution'])}  G0.K={fmt_frac(r['canon']['G0']['GK'])}  mark E={r['E']}")
    marked = {key(r["solution"]) for r in rows if r["E"]}
    cset = {key(r["solution"]) for r in cand}
    print(f"   the same set as the solutions with mark E: {marked == cset}  "
          f"(mark E only: {len(marked - cset)}, this list only: {len(cset - marked)})")
    for r in rows:
        if key(r["solution"]) in marked ^ cset:
            print(f"     differs: {head(r['solution'])}  mark E={r['E']}")


COPRIMALITY = ("gcd(tD2, S2) != 1", "gcd(tD1, S1) != 1", "gcd(a, n) != 1")


def coprimality_violations(d: dict) -> list[str] | None:
    """The gcd conditions of Theorem 1.1 of paper IV violated by the data d (S2 = (S2inf - a tD2)/(a + n),
    S1 = tD1 tD2 S2 - tQ2); None when S2 is not an integer. Not the tool's congruences: computed here from the
    numbers."""
    num, x = d["S2inf"] - d["a"] * d["tD2"], d["a"] + d["n"]
    if num % x:
        return None
    s2 = num // x
    s1 = d["tD1"] * d["tD2"] * s2 - d["tQ2"]
    flags = (gcd(d["tD2"], s2) != 1, gcd(d["tD1"], s1) != 1, gcd(d["a"], d["n"]) != 1)
    return [c for c, on in zip(COPRIMALITY, flags) if on]


def report_coprimality(rows: list) -> tuple[bool, dict]:
    """Counts per condition. Returns whether the solutions violating a condition are exactly the unrealisable
    ones, and the counts: 'undefined', each condition, and the number of solutions by number of violations."""
    print("the coprimality conditions of Theorem 1.1, each tested on its own:")
    viol = {}
    for r in rows:
        v = coprimality_violations(r["data"]) if r.get("data") is not None else None
        viol[key(r["solution"])] = v
    undefined = sum(v is None for v in viol.values())
    print(f"  S2 not an integer, or the data not derivable: {undefined}")
    for c in COPRIMALITY:
        print(f"  {sum(1 for v in viol.values() if v and c in v):4d}  {c}")
    by_number = Counter(len(v) for v in viol.values() if v is not None)
    print("  number of violated conditions (number: solutions):", dict(sorted(by_number.items())))
    some = {k for k, v in viol.items() if v}
    print(f"  violating at least one: {len(some)}; satisfying all three: {by_number[0]}")
    pairs = Counter(tuple(v) for v in viol.values() if v and len(v) >= 2)
    for combo, c in sorted(pairs.items()):
        print(f"  {c:4d}  violate both {' and '.join(combo)}")
    for r in sorted(rows, key=lambda r: r["solution"]["N"]):
        v = viol[key(r["solution"])]
        if v and len(v) >= 2:
            print(f"    {head(r['solution'])}")
    unreal = {key(r["solution"]) for r in rows if r["status"] != "realisable"}
    same = some == unreal and undefined == 0
    print(f"  the same set as the unrealisable solutions: {same}"
          + ("" if same else f"  (violating only: {len(some - unreal)}, unrealisable only: {len(unreal - some)})"))
    counts = {"undefined": undefined, "by number": dict(by_number)}
    counts.update({c: sum(1 for v in viol.values() if v and c in v) for c in COPRIMALITY})
    return same, counts


def report_sieves(rows: list, label: str, survivors: set) -> None:
    """The sections on the solutions that pass the three sieves (see main)."""
    print(f"\nthe {len(survivors)} solutions passing the three sieves {label}:")
    surv = sorted((r for r in rows if key(r["solution"]) in survivors),
                  key=lambda r: (r["solution"]["n"], r["solution"]["n1"], r["solution"]["n2"], r["solution"]["a"],
                                 r["solution"]["D2"], r["solution"]["N"]))
    for r in surv:
        gk = sorted(Counter((fmt_frac(x["GK"]), fmt_frac(x["G.PQ"]), fmt_frac(x["G.PP"]))
                            for x in (r["subtrees"] or []) if x["GK"] >= 0).items())
        gk_txt = ", ".join(f"({a}, {b}, {c})" + (f"x{n}" if n > 1 else "") for (a, b, c), n in gk) or "-"
        real = "realisable" if r["status"] == "realisable" else f"NOT ({', '.join(r['reasons'])})"
        c = r["canon"]
        ktxt = "-" if c is None else (
            f"K: 1.{yn(c['c1'])} 2.{yn(c['c2'])} 3.{yn(c['c3'])} det(S0)={c['det']}"
            + (f" G0.K={fmt_frac(c['G0']['GK'])} k1={r['data']['k1']}" if isinstance(c["G0"], dict) else ""))
        print(f"  {head(r['solution'])}  {real}  E={r['E']} W={r['W']}  {ktxt}  "
              f"G with G.K >= 0, (G.K, G.PQ, G.PP): {gk_txt}")

    print("\nsolutions outside the 43 with mark E or W:")
    others = [r for r in rows if (r["E"] or r["W"]) and key(r["solution"]) not in survivors]
    for r in sorted(others, key=lambda r: r["solution"]["N"]):
        print(f"  {head(r['solution'])}  E={r['E']} W={r['W']}")
        for x in r["subtrees"]:
            if x["markEQ"] or x["markEP"] or x["markW"]:
                print(f"      {describe_rec(r['tree'], x)}")
    if not others:
        print("  none")

    print("\nmarked subtrees of the 43:")
    for r in surv:
        for x in r["subtrees"] or []:
            if x["markEQ"] or x["markEP"] or x["markW"]:
                print(f"  {head(r['solution'])}\n      {describe_rec(r['tree'], x)}")

    print("\nthe five of the 43 with the smallest N: the whole tree, P_Q, P_P, and every subtree found")
    for r in sorted(surv, key=lambda r: r["solution"]["N"])[:5]:
        print(f"  {head(r['solution'])}")
        if r["tree"] is None:
            print(f"    no tree: {r['status']} {r['reasons']}")
            continue
        t = r["tree"]
        print(f"    {dbs.describe(t, r['info'])}")
        far_h = [v for v in t.names() if v.startswith("H")]
        path = t.path(dbs.a_end(t), max(far_h, key=lambda v: int(v[1:])) if far_h else "Dt")
        cs = sorted((v for v in t.names() if v.startswith("C")), key=lambda v: int(v[1:]))
        if r["poles"] is not None:
            pq, pp = r["poles"]["PQ"], r["poles"]["PP"]
            print("    main path (self, P_P, P_Q): " + " ".join(f"{v}({t.selfint[v]},{pp[v]},{pq[v]})" for v in path))
            print("    C from L2t (self, P_P, P_Q): " + " ".join(f"{v}({t.selfint[v]},{pp[v]},{pq[v]})" for v in cs))
        for x in r["subtrees"] or []:
            print(f"      {describe_rec(t, x)}")


def main(n_max: int = 120, sieves: tuple[str, set] | None = None) -> int:
    """sieves: (label, keys of solutions) for the listing of the solutions that pass the three sieves of an
    exploratory triage (domain side counts, not part of this script); None skips those sections."""
    t_start = time.monotonic()
    rows = []
    for n_top in range(2, n_max + 1):
        for s in solutions(n_top):
            r = dbs.analyse(s)
            r["subtrees"], r["skipped"] = None, False
            if r["status"] == "realisable" and r["poles"] is not None:
                try:
                    found = fibre_like(r["tree"], time.monotonic() + TIME_LIMIT)
                    r["subtrees"] = [examine_subtree(r["tree"], S, g, r["poles"]) for S, g in found]
                except Timeout:
                    r["skipped"] = True
            r["canon"] = canonical_data(r) if r["status"] == "realisable" else None
            r["E"] = bool(r["subtrees"]) and any(x["markEQ"] or x["markEP"] for x in r["subtrees"])
            r["W"] = bool(r["subtrees"]) and any(x["markW"] for x in r["subtrees"])
            rows.append(r)
    t_scan = time.monotonic() - t_start
    print(f"solutions with N <= {n_max}: {len(rows)}  (scan {t_scan:.1f} s)")

    # ------------------------------------------------------------ (a)
    print("\n== (a) realisability of the tree of Fig. 6 ==")
    status = Counter(r["status"] for r in rows)
    print("status:", dict(sorted(status.items())))
    reasons = Counter(reason for r in rows if r["status"] != "realisable" for reason in r["reasons"])
    print("reasons (a solution can fail several verification conditions):")
    for reason, c in reasons.most_common():
        print(f"  {c:4d}  {reason}")
    first = Counter(r["reasons"][0] for r in rows if r["status"] != "realisable")
    print("first reason per unrealisable solution:", dict(first.most_common()))
    coprime_ok, coprime_counts = report_coprimality(rows)
    by_type: dict[tuple, Counter] = {}
    for r in rows:
        s = r["solution"]
        by_type.setdefault((s["n"], s["n1"], s["n2"]), Counter())[r["status"] == "realisable"] += 1
    print("(n, n1, n2): realisable / not")
    for k in sorted(by_type):
        print(f"  {k}: {by_type[k][True]} / {by_type[k][False]}")
    m_counts = Counter((r.get("data") or {}).get("m") for r in rows if r["status"] == "realisable")
    print("realisable solutions by m:", dict(sorted(m_counts.items(), key=lambda kv: str(kv[0]))))
    bad = sorted((r for r in rows if r["status"] != "realisable"), key=lambda r: r["solution"]["N"])
    print(f"unrealisable: {len(bad)}; the first 30 by N:")
    for r in bad[:30]:
        print(f"  {head(r['solution'])}  {r['status']}: {', '.join(r['reasons'])}")
    ones = [r for r in rows if r["solution"]["n1"] == 1 and r["solution"]["n2"] == 1]
    print(f"n1 = n2 = 1: {len(ones)} solutions, realisable {sum(r['status'] == 'realisable' for r in ones)}")
    pole_bad = [r for r in rows if r["status"] == "realisable" and r["poles"] is not None and r["pole_failures"]]
    # "P_Q at the end of A not 0" is not an obstruction: it happens when D1 < R1, or when the end of A
    # is not the curve over E_D.
    only_end = sum(1 for r in pole_bad if r["pole_failures"] == ["P_Q at the end of A not 0"])
    print(f"realisable with m = 1 where a pole check is flagged: {len(pole_bad)} "
          f"(only 'P_Q at the end of A not 0', which is not an obstruction: {only_end})")
    for r in pole_bad[:30]:
        print(f"  {head(r['solution'])}  {r['pole_failures']}")

    # ------------------------------------------------------------ (b)
    print("\n== (b) fibre-shaped divisors (connected subtrees, semidefinite and degenerate) ==")
    skipped = [r for r in rows if r["skipped"]]
    print(f"subtree search run on {sum(r['subtrees'] is not None for r in rows)} solutions; "
          f"skipped after {TIME_LIMIT:.0f} s: {len(skipped)}")
    for r in skipped:
        print(f"  skipped: {head(r['solution'])}")
    n_sub = Counter(len(r["subtrees"]) for r in rows if r["subtrees"] is not None)
    print("number of such subtrees per solution:", dict(sorted(n_sub.items())))
    print(f"mark E: {sum(r['E'] for r in rows)}, mark W: {sum(r['W'] for r in rows)}")
    marks: dict[tuple, Counter] = {}
    for r in rows:
        if r["E"] or r["W"]:
            s = r["solution"]
            marks.setdefault((s["n"], s["n1"], s["n2"], s["a"]), Counter()).update(
                [m for m, on in (("E", r["E"]), ("W", r["W"])) if on])
    print("(n, n1, n2, a): marks")
    for k in sorted(marks):
        print(f"  {k}: E {marks[k]['E']}, W {marks[k]['W']}")
    fam = [r for r in rows if (r["solution"]["n"], r["solution"]["a"]) == (4, 3)
           and r["solution"]["N"] % 7 == 0 and r["solution"]["R1"] == r["solution"]["N"] // 7
           and r["solution"]["D1"] == r["solution"]["N"] - 1 and r["solution"]["D2"] == 3]
    fam_ok = all(r["E"] for r in fam)
    print(f"a = 3 family (N = 7k, R1 = k, D1 = 7k - 1, D2 = 3): {len(fam)} solutions (k = "
          f"{sorted(r['solution']['R1'] for r in fam)}), all with mark E: {fam_ok}"
          + ("" if fam_ok else f"  FAILED for k = {[r['solution']['R1'] for r in fam if not r['E']]}"))

    if sieves is not None:
        report_sieves(rows, *sieves)
    report_canonical(rows)
    print(f"\ntotal time {time.monotonic() - t_start:.1f} s")

    check = Checks()
    check("the solutions violating a gcd condition of Theorem 1.1 are exactly those without a boundary tree",
          coprime_ok)
    check(f"the family of Corollary 1.5 with d_2 = 3 ({len(fam)} members): all with mark E", fam_ok)
    if n_max == 120:
        status = Counter(r["status"] for r in rows)
        got = (len(rows), status["realisable"], len(rows) - status["realisable"], coprime_counts["undefined"],
               *(coprime_counts[c] for c in COPRIMALITY), coprime_counts["by number"])
        want = (857, 587, 270, 0, 156, 117, 7, {0: 587, 1: 260, 2: 10})
        check("N <= 120, the numbers of paper IV (Table 4, its caption, and the text after Theorem 1.1 and in "
              "Section 6.5): 857 solutions, 587 satisfying Theorem 1.1 and 270 violating it; d^0_A, d~^0_1 "
              "integral for all; 156 / 117 / 7 violating each gcd condition; ten violating two, none three", got == want)
    else:
        print(f"N <= {n_max}: the numbers of paper IV are for N <= 120 and are not compared")
    return check.summary()


if __name__ == "__main__":
    sys.exit(main(int(sys.argv[1]) if len(sys.argv) > 1 else 120))
