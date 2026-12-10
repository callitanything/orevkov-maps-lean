"""The pencil of Theorems 4.9 and 4.11 of paper IV on the boundary trees with N <= N_max (default 120), and the
condition of Theorem 1.3 (c) on the solutions it covers, with the counts of paper IV that come from it.

Paper IV is "A pencil at infinity for Orevkov maps". In the names of this script (those of
domain_boundary_from_splice.py), tD1, tD2, a, S2inf, S1inf, x = a + n, k0, k1, R1, D1, D2 are paper IV's
d~_D, d~_2, d_H, d_Lambda, d~_1', -d_inf, k_R, k_D, d_R, d_D, d_2; A is the chain gamma~^0_D, with
w1, w2, ... its vertices from the side of L~1.

For every solution of Orevkov's equations with N <= N_max whose boundary tree exists
(domain_boundary_from_splice.py), with m = 1, S1inf = 1 and a + n < tD1 (the hypotheses (1a), (1b) of
Theorem 4.9), this script checks on the tree, with alpha = S2inf and beta = tD2:

  - G = w1^* + tD2 * Dt^* is supported off A, Dt, H and is positive elsewhere      (Theorem 4.9 (b));
  - G.K = (alpha - 1)(beta - 1) - 2                                                (Theorem 4.9 (d));
  - the multiplicity of G at L~2 is M = alpha * beta, and the multiplicities m1, m2, m3 of the three
    neighbours (towards L~1, on C, towards l~) have gcd(M, m1) = 1, gcd(M, m2) = alpha,
    gcd(M, m3) = beta; gcd(alpha, beta) = 1                                        (Lemma 5.1).

It then applies the condition of Theorem 1.3 (c): for every k, the number of elements of the semigroup
<k0, k1> in [1, k] is at most the number of elements of <alpha, beta> in [1, k]. For genus >= 1 this
contains min(k0, k1) >= min(alpha, beta) (Corollary 1.4).

Second part (Theorem 4.11): the solutions with S1inf = 2 whose chain A starts with a (-2)-curve w1 and has
det[w3, ..., ws] = a + n (the hypotheses (2a), (2b)). There G = w2^* + tD2 * Dt^* is checked to be supported
on S and w1, with multiplicity 2 at L~1 and 1 at w1 and at the first vertex towards L~2, L~1 is a
(-1)-curve, P and Q have poles of order 2 k0 and 2 k1 along w2, and the condition is applied to
(2 k0, 2 k1).

Lemma 4.10: for every solution with a boundary tree, m = 1 and S1inf = 2, the numbers x = a + n and tD1
are odd, and x < tD1 holds exactly when the chain A has the shape required above.

Checks (exit code 1 if one fails): the identities above on every solution. For N_max = 120, also the numbers
that paper IV prints from this computation (Section 6.5, Table 4 and the text after it, Section 7 (c)):
  - the column d~_1' = 2 of Table 4: 66 solutions, 41 with a + n < tD1, 32 of genus 0, 9 of genus >= 1,
    8 excluded by Corollary 1.4, 1 satisfying the condition of Theorem 1.3 (c); and 66 - 41 = 25 with
    a + n >= tD1 (Section 7 (c)). The table counts every m; no solution with m >= 2 and S1inf = 2 has a
    boundary tree, which is checked here, so the column is the same for m = 1;
  - the four solutions of the table after Table 4 (N = 99, 100, 110 with S1inf = 1, N = 80 with S1inf = 2):
    (n, n1, n2), d_H, (d_R, d_D, d_2), g, the pole orders, (d_Lambda, d~_2), (deg P, deg Q), all with m = 1;
  - the four solutions with S1inf = 1 excluded by Corollary 1.4 with k1 = 2: (n, n1, n2) = (8, 1, 4),
    N = 66, 90, 110, 114, (k0, k1) = (22, 2), (30, 2), (22, 2), (38, 2), (alpha, beta) = (4, 5), (4, 7),
    (4, 5), (4, 9); and the 8 solutions with S1inf = 2 excluded by Corollary 1.4, all with
    (n, n1, n2) = (8, 2, 4) and k1 = 1;
  - with S1inf = 1 and genus >= 1, the counting condition of Theorem 1.3 (c) fails exactly when the
    inequality of Corollary 1.4 fails.
The column d~_1' = 1 of Table 4 counts six solutions with m >= 2, which this script leaves out
(domain_boundary_from_splice.py checks that column for every m).

Run:  uv run python -I scripts/limit_curve_check.py [N_max]     (about 50 s for N_max = 120)
"""

from __future__ import annotations

import pathlib
import sys
from collections import Counter
from math import gcd

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import boundary_scan as scan  # noqa: E402
import domain_boundary_from_splice as dom  # noqa: E402
from lib.checklog import Checks  # noqa: E402
from orevkov_splice_solutions import solutions  # noqa: E402


def in_semigroup(gens: tuple[int, ...], kmax: int) -> list[bool]:
    ok = [False] * (kmax + 1)
    ok[0] = True
    for k in range(1, kmax + 1):
        ok[k] = any(k >= g and ok[k - g] for g in gens)
    return ok


def first_violation(k0: int, k1: int, alpha: int, beta: int) -> int | None:
    """Smallest k with #(<k0, k1> in [1, k]) > #(<alpha, beta> in [1, k]), or None."""
    kmax = 2 * alpha * beta + 2 * k0 * k1
    lim, gen = in_semigroup((alpha, beta), kmax), in_semigroup((k0, k1), kmax)
    n_lim = n_gen = 0
    for k in range(1, kmax + 1):
        n_lim += lim[k]
        n_gen += gen[k]
        if n_gen > n_lim:
            return k
    return None


def chain_det(bs: list[int]) -> int:
    a, b = 1, 0
    for x in reversed(bs):
        a, b = x * a - b, a
    return a


def second_part(r: dict, failures: list[str]) -> str | None:
    """Theorem 4.11. Returns a verdict, or None if the solution is not of this kind."""
    d, t, chain_a = r["data"], r["tree"], r["info"]["chains"]["A"]
    if not (d["m"] == 1 and d["S1inf"] == 2 and len(chain_a) >= 2 and chain_a[0] == 2
            and chain_det(chain_a[2:]) == d["x"]):
        return None
    alpha, beta = d["S2inf"], d["tD2"]
    g_div = {v: int(c) for v, c in t.solve({"A1": 1, "Dt": beta}, "lt").items()}
    outside = [v for v in g_div if v.startswith("H") or v == "Dt" or (v.startswith("A") and v != "A0")]
    kdot = dom.canonical_dot(t)
    to_b = t.path("L1t", "L2t")[1]
    pq, pp = r["poles"]["PQ"], r["poles"]["PP"]
    facts = {
        "Theorem 4.11: G vanishes on A except w1, on Dt, H": all(g_div[v] == 0 for v in outside),
        "Theorem 4.11: G positive elsewhere": all(c > 0 for v, c in g_div.items() if v not in outside),
        "Theorem 4.11: multiplicities 2, 1, 1 at L~1, w1, next towards L~2": (g_div["L1t"], g_div["A0"], g_div[to_b]) == (2, 1, 1),
        "Theorem 4.11: L~1 is a (-1)-curve": t.selfint["L1t"] == -1,
        "Theorem 4.11: G.K = (alpha-1)(beta-1) - 2": sum(g_div[v] * kdot[v] for v in g_div) == (alpha - 1) * (beta - 1) - 2,
        "Theorem 4.11: M = alpha beta": g_div["L2t"] == alpha * beta,
        "Theorem 4.11: poles (2 k0, 2 k1) along w2": (pp["A1"], pq["A1"]) == (2 * d["k0"], 2 * d["k1"]),
    }
    for label, ok in facts.items():
        if not ok:
            failures.append(f"{head(d)}: {label}")
    genus = ((alpha - 1) * (beta - 1)) // 2
    if genus == 0:
        return "S1inf = 2: genus 0 (no condition)"
    bad = first_violation(2 * d["k0"], 2 * d["k1"], alpha, beta)
    return ("S1inf = 2: satisfies Theorem 1.3 (c)" if bad is None else "S1inf = 2: excluded (Theorem 1.3 (c))") + \
        f" genus={genus} poles=({2 * d['k0']}, {2 * d['k1']}) (alpha, beta)=({alpha}, {beta})"


def head(d: dict) -> str:
    return (f"N={d['N']:3d} n={d['n']:2d} n1={d['n1']} n2={d['n2']} a={d['a']:2d} R1={d['R1']} D1={d['D1']} "
            f"D2={d['D2']} deg=({d['degP']},{d['degQ']})")


# The numbers printed in paper IV for N <= 120 (Section 6.5): the four solutions of the table after Table 4,
# (N, (n, n1, n2), d_H, (d_R, d_D, d_2), g, pole orders, (d_Lambda, d~_2), (deg P, deg Q)), and the four
# solutions with S1inf = 1 excluded with k1 = 2, (N, (n, n1, n2), (k0, k1), (d_Lambda, d~_2)).
PRINTED_REMAINING = {
    (99, (6, 1, 3), 5, (9, 14, 5), 4, (11, 7), (3, 5), (1120, 720)),
    (100, (4, 1, 2), 1, (20, 9, 7), 3, (5, 11), (2, 7), (378, 840)),
    (110, (4, 1, 2), 1, (11, 18, 7), 3, (10, 6), (2, 7), (756, 462)),
    (80, (4, 2, 2), 1, (8, 13, 7), 3, (10, 6), (2, 7), (546, 336)),
}
PRINTED_EXCLUDED_K1_2 = {
    (66, (8, 1, 4), (22, 2), (4, 5)),
    (90, (8, 1, 4), (30, 2), (4, 7)),
    (110, (8, 1, 4), (22, 2), (4, 5)),
    (114, (8, 1, 4), (38, 2), (4, 9)),
}


def row(d: dict, genus: int, poles: tuple[int, int]) -> tuple:
    return (d["N"], (d["n"], d["n1"], d["n2"]), d["a"], (d["R1"], d["D1"], d["D2"]), genus, poles,
            (d["S2inf"], d["tD2"]), (d["degP"], d["degQ"]))


def report_sieves(n_max: int, verdict: dict, label: str, survivors: set) -> None:
    """The tally of the solutions that pass the three sieves (see main)."""
    tally: Counter = Counter()
    rows = []
    for n_top in range(2, n_max + 1):
        for s in solutions(n_top):
            if scan.key(s) in survivors:
                tally[verdict[scan.key(s)]] += 1
                rows.append(f"  {head(s)}  {verdict[scan.key(s)]}")
    print(f"the {len(rows)} solutions passing the three sieves {label}:")
    for k, v in sorted(tally.items()):
        print(f"  {v:3d}  {k}")
    for line in rows:
        if "excluded (k1 = 1)" not in line:
            print(line)


def main(n_max: int = 120, sieves: tuple[str, set] | None = None) -> int:
    """sieves: (label, keys of solutions) for the tally of the solutions that pass the three sieves of an
    exploratory triage (not part of this script); None skips it."""
    failures: list[str] = []
    classes: Counter = Counter()
    verdict: dict[tuple, str] = {}
    positive_genus: list[str] = []
    second_rows: list[str] = []
    second_classes: Counter = Counter()
    n_all = n_real = n_two = n_two_small = 0
    remaining: set[tuple] = set()
    excluded_k1_2: set[tuple] = set()
    excluded_two: list[tuple] = []
    two_with_m: Counter = Counter()
    for n_top in range(2, n_max + 1):
        for s in solutions(n_top):
            n_all += 1
            r = dom.analyse(s)
            if r["status"] != "realisable":
                verdict[scan.key(s)] = "no tree (Theorem 1.1)"
                continue
            n_real += 1
            d = r["data"]
            if d["S1inf"] == 2:
                two_with_m["m = 1" if d["m"] == 1 else "m >= 2"] += 1
            if d["m"] == 1 and d["S1inf"] == 2:
                n_two += 1
                n_two_small += d["x"] < d["tD1"]
                chain_a = r["info"]["chains"]["A"]
                shape = len(chain_a) >= 2 and chain_a[0] == 2 and chain_det(chain_a[2:]) == d["x"]
                if not (d["x"] % 2 == 1 and d["tD1"] % 2 == 1 and shape == (d["x"] < d["tD1"])):
                    failures.append(f"{head(d)}: Lemma 4.10 (parities, x < tD1 iff shape of A)")
            if not (d["m"] == 1 and d["S1inf"] == 1 and d["x"] < d["tD1"]):
                second = second_part(r, failures)
                verdict[scan.key(s)] = second if second else "outside Theorems 4.9 and 4.11"
                if second:
                    second_rows.append(f"  {head(d)}  {second}")
                    second_classes[second.split(" genus=")[0]] += 1
                    genus2 = ((d["S2inf"] - 1) * (d["tD2"] - 1)) // 2
                    if "satisfies" in second:
                        remaining.add(row(d, genus2, (2 * d["k0"], 2 * d["k1"])))
                    elif "excluded" in second:
                        excluded_two.append(((d["n"], d["n1"], d["n2"]), d["k1"]))
                continue
            t = r["tree"]
            alpha, beta = d["S2inf"], d["tD2"]
            g_div = {v: int(c) for v, c in t.solve({"A0": 1, "Dt": beta}, "lt").items()}
            outside = [v for v in g_div if v.startswith(("A", "H")) or v == "Dt"]
            kdot = dom.canonical_dot(t)
            gk = sum(g_div[v] * kdot[v] for v in g_div)
            to_l1, to_lt = t.path("L2t", "L1t")[1], t.path("L2t", "lt")[1]
            on_c = [w for w in t.adj["L2t"] if w not in (to_l1, to_lt)]
            big_m = g_div["L2t"]
            facts = {
                "G vanishes on A, Dt, H": all(g_div[v] == 0 for v in outside),
                "G positive elsewhere": all(c > 0 for v, c in g_div.items() if v not in outside),
                "G.K = (alpha-1)(beta-1) - 2": gk == (alpha - 1) * (beta - 1) - 2,
                "G.K = tD2 (n-1) - k0 - k1 - 1": gk == beta * (d["n"] - 1) - d["k0"] - d["k1"] - 1,
                "M = alpha beta": big_m == alpha * beta,
                "gcd(M, m1) = 1": gcd(big_m, g_div[to_l1]) == 1,
                "gcd(M, m3) = beta": gcd(big_m, g_div[to_lt]) == beta,
                "gcd(M, m2) = alpha": (len(on_c) == 1 and gcd(big_m, g_div[on_c[0]]) == alpha) or (not on_c and beta == 1),
                "gcd(alpha, beta) = 1": gcd(alpha, beta) == 1,
            }
            for label, ok in facts.items():
                if not ok:
                    failures.append(f"{head(d)}: {label}")
            genus = ((alpha - 1) * (beta - 1)) // 2
            if genus == 0:
                classes["genus 0"] += 1
                verdict[scan.key(s)] = "genus 0 (no condition)"
                continue
            bad = first_violation(d["k0"], d["k1"], alpha, beta)
            min_ok = min(d["k0"], d["k1"]) >= min(alpha, beta)
            if (bad is None) != min_ok:
                classes["counting condition and minimum condition differ"] += 1
            if bad is None:
                cls = "genus >= 1, condition holds"
                verdict[scan.key(s)] = "satisfies Theorem 1.3 (c)"
                remaining.add(row(d, genus, (d["k0"], d["k1"])))
            elif d["k1"] == 1:
                cls = "genus >= 1, k1 = 1, excluded (already by the last statement of Corollary 1.4)"
                verdict[scan.key(s)] = "excluded (k1 = 1)"
            else:
                cls = "genus >= 1, k1 >= 2, excluded by Theorem 1.3 (c)"
                verdict[scan.key(s)] = "excluded (Theorem 1.3 (c))"
                if d["k1"] == 2:
                    excluded_k1_2.add((d["N"], (d["n"], d["n1"], d["n2"]), (d["k0"], d["k1"]), (alpha, beta)))
            classes[cls] += 1
            if d["k1"] > 1:
                positive_genus.append(f"  {head(d)}  genus={genus} (k0, k1)=({d['k0']}, {d['k1']}) "
                                      f"(alpha, beta)=({alpha}, {beta})  {verdict[scan.key(s)]}"
                                      + (f", first k with too many non-gaps: {bad}" if bad else ""))
    print(f"solutions with N <= {n_max}: {n_all}; with a boundary tree: {n_real}")
    covered = sum(v for k, v in classes.items() if k.startswith("genus"))
    print(f"covered by Theorem 4.9 (m = 1, S1inf = 1, a + n < tD1, tree exists): {covered}")
    for k, v in sorted(classes.items()):
        print(f"  {v:4d}  {k}")
    print("solutions with genus >= 1 and k1 >= 2:")
    for line in positive_genus:
        print(line)

    print(f"S1inf = 2, m = 1, tree exists: {n_two} solutions; with a + n < tD1: {n_two_small} (Lemma 4.10 checked on all)")
    print(f"second part, S1inf = 2 with w1 a (-2)-curve and det[w3..] = a + n: {len(second_rows)} solutions")
    for k, v in sorted(second_classes.items()):
        print(f"  {v:4d}  {k}")
    for line in second_rows:
        if "genus 0" not in line:
            print(line)

    if sieves is not None:
        report_sieves(n_max, verdict, *sieves)

    for line in failures:
        print("FAILED", line)
    print("all identities hold" if not failures else f"{len(failures)} identities failed")

    check = Checks()
    check("the identities of Theorems 4.9 and 4.11, Lemmas 4.10 and 5.1 hold on every solution covered", not failures)
    check("S1inf = 1, genus >= 1: the counting condition of Theorem 1.3 (c) fails exactly when the inequality of "
          "Corollary 1.4 fails", classes["counting condition and minimum condition differ"] == 0)
    if n_max == 120:
        g0, excl, sat = (second_classes[f"S1inf = 2: {k}"] for k in
                         ("genus 0 (no condition)", "excluded (Theorem 1.3 (c))", "satisfies Theorem 1.3 (c)"))
        got = (two_with_m["m = 1"], two_with_m["m >= 2"], n_two_small, g0, excl + sat, excl, sat, n_two - n_two_small)
        check("N <= 120, the column d~_1' = 2 of Table 4 of paper IV: 66 solutions (none with m >= 2), 41 with "
              "a + n < tD1, 32 of genus 0, 9 of genus >= 1, 8 excluded, 1 satisfying Theorem 1.3 (c); 25 with "
              "a + n >= tD1 (Section 7 (c))", got == (66, 0, 41, 32, 9, 8, 1, 25))
        check("N <= 120, the four solutions of the table after Table 4 (N = 99, 100, 110, 80), with their data",
              remaining == PRINTED_REMAINING)
        check("N <= 120, S1inf = 1, excluded with k1 = 2: N = 66, 90, 110, 114, (n, n1, n2) = (8, 1, 4), "
              "(k0, k1) and (alpha, beta) as printed in Section 6.5", excluded_k1_2 == PRINTED_EXCLUDED_K1_2
              and classes["genus >= 1, k1 >= 2, excluded by Theorem 1.3 (c)"] == len(PRINTED_EXCLUDED_K1_2))
        check("N <= 120, S1inf = 2: the 8 excluded solutions all have (n, n1, n2) = (8, 2, 4) and k1 = 1",
              len(excluded_two) == 8 and set(excluded_two) == {((8, 2, 4), 1)})
    else:
        print(f"N <= {n_max}: the numbers of paper IV are for N <= 120 and are not compared")
    return check.summary()


if __name__ == "__main__":
    sys.exit(main(int(sys.argv[1]) if len(sys.argv) > 1 else 120))
