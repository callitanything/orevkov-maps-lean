"""Local models of a Keller map over the singular points of its branch curve.

Setting (Orevkov 2001, Section 2.4). A hypothetical plane counterexample of
topological degree N with one dicritical component: T is the normalisation of the
target plane in the function field of the source, R = T minus the source is a curve
homeomorphic to C, the map T -> C^2 is finite of degree N, ramified exactly along R
with index n, and D = image of R is the branch curve. The Euler characteristic
gives  sum over x in R of (mu_x - n) = N - 1 - n  (mu_x = local degree at x).

Local model at a point x of R. The germ (T, x) -> (C^2, y) is finite of degree
mu_x and unramified off R, so it is a covering of the complement of the branch
B_x = image of the germ (R, x). If B_x is smooth the covering is cyclic and
mu_x = n. If B_x is a cusp u^alpha = v^beta, restrict to small spheres: the link of
(T, x) covers S^3, branched along the torus knot. The knot exterior is Seifert
fibred over the disc with cone points alpha, beta, the covering preserves fibres,
and the filled-in total space is again Seifert fibred. With d_b the degree on the
base, d_f the degree on regular fibres and n_b the base index at R:

  * mu = d_b * d_f, and n_b divides n with n_b > 1; the fibre R has multiplicity
    y = n / n_b upstairs and maps onto the knot with degree d_f / y;
  * Riemann-Hurwitz on the base: (points over alpha) + (points over beta) = n_b + 1;
  * a point over a cone point of order c with base index e (e | c) is a fibre of
    multiplicity c / e upstairs, and gcd(c / e, d_f) = 1;
  * (T, x) is a cyclic quotient singularity or smooth, so its link is a lens space:
    at most two exceptional fibres, and the order of its first homology is
    p = d_b * (product of multiplicities) / (d_f * alpha * beta), an integer.

Global constraints in Orevkov's class with data (N, n, a, m = 1):

  (G1) R -> D is birational (m = 1), so d_f / y = 1 at every point;
  (G2) the curves contracted onto R form one chain of determinant a, attached by
       its end (Orevkov 1986, Lemma 2.1; Fig. 6 of the 2001 paper). Hence T has
       exactly one singular point on R, of order a (none if a = 1), and R is smooth
       elsewhere; in both cases the exterior of R in the link is a solid torus,
       which means at most one exceptional fibre besides R;
  (G3) the jumps mu_x - n add up to N - 1 - n;
  (G4) the delta-invariants of the singular branches add up to at most the number
       of double points of D, which is the number of gaps of the semigroup
       <D1 D2, R1 D2, R2> of D at infinity.

All conditions are necessary ones: a numerical model listed here need not exist.
Branches with two characteristic pairs are not classified by this script; it only
lists which of them fit into (G4). Their exclusion in the case of degrees (72, 108)
rests on the cable lemma, Lemma 7.2 of paper III ("Local models of Orevkov maps over
the singular points of the branch curve"), which bounds their local degree by 12.

Checked against the paper: for n = 4 over the cusp (2,3) the model has base degree
6, fibre degree 1, three points of index 2 and two of index 3, local degree 6; over
the cusp (2,5) it has local degree 6 and a singular point of order 3 = a. These are
the marks (6,1), 4:1, 2:1, 3:1, 5:1, 1:1 of Fig. 7 and the count
21 - (4 + 8 (6 - 4)) = 1 of Section 3.5.

Run:  python -I scripts/local_models_over_cusps.py
"""

from __future__ import annotations

import pathlib
import sys
from itertools import combinations_with_replacement
from math import gcd
from typing import NamedTuple

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from lib.checklog import Checks
from orevkov_splice_solutions import solutions


class Model(NamedTuple):
    mu: int  # local degree
    p: int  # order of the singular point of T (1 = smooth)
    d_b: int
    d_f: int
    n_b: int
    others: tuple[int, ...]  # multiplicities of the exceptional fibres other than R

    def r_degree(self, n: int) -> int:
        return self.d_f * self.n_b // n


def models(alpha: int, beta: int, n: int) -> list[Model]:
    """Numerical local models over the cusp u^alpha = v^beta for ramification index n."""
    found = set()
    special_points = [(c, e) for c in (alpha, beta) for e in range(1, c) if c % e == 0]
    for n_b in range(2, n + 1):
        if n % n_b:
            continue
        y = n // n_b
        room = 2 - (1 if y > 1 else 0)
        for size in range(room + 1):
            for special in combinations_with_replacement(special_points, size):
                others = tuple(sorted(c // e for c, e in special))
                over_a = sum(e for c, e in special if c == alpha)
                over_b = sum(e for c, e in special if c == beta)
                numerator = (n_b + 1 - size) * alpha * beta + over_a * beta + over_b * alpha
                if numerator % (alpha + beta):
                    continue
                d_b = numerator // (alpha + beta)
                if d_b < max(n_b, over_a, over_b):
                    continue
                if (d_b - over_a) % alpha or (d_b - over_b) % beta:
                    continue
                top = d_b * y
                for mult in others:
                    top *= mult
                if top % (alpha * beta):
                    continue
                top //= alpha * beta
                for d_f in range(1, top + 1):
                    if top % d_f or d_f % y or any(gcd(mult, d_f) != 1 for mult in others):
                        continue
                    found.add(Model(d_b * d_f, top // d_f, d_b, d_f, n_b, others))
    return sorted(found)


def gaps(generators: tuple[int, ...]) -> int:
    """Number of gaps of the numerical semigroup with the given generators."""
    bound = 2 * max(generators) * min(generators)
    reachable = [True] + [False] * bound
    for value in range(1, bound + 1):
        reachable[value] = any(value >= g and reachable[value - g] for g in generators)
    return reachable.count(False)


def cusps(delta_max: int):
    for alpha in range(2, 2 * delta_max + 2):
        for beta in range(alpha + 1, 2 * delta_max + 3):
            delta = (alpha - 1) * (beta - 1) // 2
            if delta > delta_max:
                break
            if gcd(alpha, beta) == 1:
                yield alpha, beta, delta


def two_pair_branches(delta_max: int) -> list[tuple[tuple[int, int, int], int]]:
    """Semigroups <a1 a2, b1 a2, g> of branches with two characteristic pairs and delta <= delta_max."""
    out = []
    for a1 in range(2, 8):
        for b1 in range(a1 + 1, 30):
            if gcd(a1, b1) != 1:
                continue
            for a2 in range(2, 8):
                g = a1 * b1 * a2 + 1
                while True:
                    if gcd(g, a2) == 1:
                        delta = ((a1 - 1) * b1 * a2 + (a2 - 1) * g - a1 * a2 + 1) // 2
                        if delta > delta_max:
                            break
                        out.append(((a1 * a2, b1 * a2, g), delta))
                    g += 1
    return sorted(out, key=lambda item: item[1])


def admissible(n: int, a: int, delta_max: int, level: int = 2) -> list[tuple[tuple[int, int], int, Model]]:
    """Models over cusps with at most delta_max double points, allowed by (G1) and by part of (G2):
    level 0 uses (G1) only, level 1 adds the orders of the singular points, level 2 adds the solid torus."""
    out = []
    for alpha, beta, delta in cusps(delta_max):
        for model in models(alpha, beta, n):
            if model.r_degree(n) != 1:
                continue
            if level >= 1 and model.p not in (1, a):
                continue
            if level >= 2 and len(model.others) > 1:
                continue
            out.append(((alpha, beta), delta, model))
    return out


def configurations(n: int, a: int, budget: int, delta_max: int, level: int = 2, cap: int = 500) -> list[tuple]:
    """Multisets of admissible models meeting (G3), (G4) and the chosen part of (G2); stops at cap."""
    options = admissible(n, a, delta_max, level)
    jumping = [o for o in options if 0 < o[2].mu - n <= budget]
    flat_singular = [o for o in options if o[2].mu == n and o[2].p > 1]
    found: list[tuple] = []

    def record(chosen: list) -> None:
        found.append(tuple((cusp, model.mu, model.p) for cusp, _, model in chosen))

    def extend(start: int, budget_left: int, delta_left: int, chosen: list) -> None:
        if len(found) >= cap:
            return
        if budget_left == 0:
            singular = sum(1 for _, _, model in chosen if model.p > 1)
            if level == 0 or singular == (1 if a > 1 else 0):
                record(chosen)
            elif a > 1 and singular == 0:
                for option in flat_singular:
                    if option[1] <= delta_left:
                        record(chosen + [option])
            return
        for i in range(start, len(jumping)):
            _, delta, model = jumping[i]
            if model.mu - n <= budget_left and delta <= delta_left:
                extend(i, budget_left - (model.mu - n), delta_left - delta, chosen + [jumping[i]])

    extend(0, budget, delta_max, [])
    return found


def main() -> int:
    check = Checks()

    def has(alpha: int, beta: int, n: int, **want: object) -> bool:
        return any(all(getattr(model, key) == value for key, value in want.items())
                   for model in models(alpha, beta, n))

    check("n = 2 over (2,3): local degree 3 at a smooth point (the Whitney cusp)",
          has(2, 3, 2, mu=3, p=1, d_f=1, others=(2,)))
    check("n = 2 over (2,3): the double cover, an A2 point where R is not an end curvette",
          has(2, 3, 2, mu=2, p=3, others=(3, 3)))
    check("n = 3 over (2,3): local degree 8 at a smooth point", has(2, 3, 3, mu=8, p=1))
    check("n = 4 over (2,3): base degree 6, fibre degree 1, smooth (Fig. 7 of the paper)",
          has(2, 3, 4, mu=6, p=1, d_b=6, d_f=1, others=()))
    check("n = 4 over (2,5): local degree 6 at a singular point of order 3 (Fig. 7, a = 3)",
          has(2, 5, 4, mu=6, p=3, d_f=1, others=(5,)))
    check("n = 5 over (2,3): only the icosahedral model (local degree 6, order 4), which fails (G2)",
          models(2, 3, 5) == [Model(6, 4, 6, 1, 5, (2, 2))])
    for k in (2, 3, 4):
        check(f"n = 5 over ({k},{4 * k + 1}): the corank one normal form, local degree {4 * k + 1}",
              has(k, 4 * k + 1, 5, mu=4 * k + 1, p=1, d_f=1, others=(k,)))

    print()
    print("admissible models for n = 5 with at most 13 double points, under (G1) and (G2) with a = 2:")
    for cusp, delta, model in admissible(5, 2, 13):
        print(f"   cusp {cusp}, delta {delta}: local degree {model.mu}, jump {model.mu - 5}, "
              f"order {model.p}, other exceptional fibres {model.others}")

    cases = {}
    for top_degree in range(2, 61):
        for s in solutions(top_degree):
            degrees = (max(s["degP"], s["degQ"]), min(s["degP"], s["degQ"]))
            if degrees[0] < 126 or degrees == (600, 90):
                cases[degrees] = s
    print()
    print("Orevkov-class solutions (m = 1 in all of them), tested against (G1)-(G4):")
    summary = {}
    for degrees in sorted(cases):
        s = cases[degrees]
        # m = degree of the dicritical component onto D: n2 = m S2 and n = (k2 + 1) S2
        k2 = (s["m2"] - s["D2"] // s["tD2"]) // s["D2"]
        m = s["n2"] * (k2 + 1) // s["n"]
        if m != 1:
            print(f"   degrees {degrees}: m = {m}, not treated")
            continue
        semigroup = (s["D1"] * s["D2"], s["R1"] * s["D2"], s["R2"])
        delta = gaps(semigroup)
        budget = s["N"] - 1 - s["n"]
        ways = configurations(s["n"], s["a"], budget, delta)
        two_pair = two_pair_branches(delta)
        summary[degrees] = (ways, two_pair, delta, budget)
        count = f"{len(ways)}" if len(ways) < 500 else "500 or more"
        print(f"   degrees {degrees}: N = {s['N']}, n = {s['n']}, a = {s['a']}, branch curve of degrees "
              f"{semigroup[:2]} with {delta} double points, budget {budget}: "
              f"configurations with one-pair cusps: {count}; "
              f"two-pair branches that fit: {len(two_pair)}")
        for way in ways[:3]:
            print("        e.g.", way)

    print()
    example = summary[(600, 90)][0]
    check("the paper's example passes: seven cusps (2,3) and one cusp (2,5) of order 3",
          any(sorted(c[0] for c in way) == [(2, 3)] * 7 + [(2, 5)] for way in example))
    check("degrees (99, 66): no configuration, and no two-pair branch fits (7 double points)",
          summary[(99, 66)][0] == [] and summary[(99, 66)][1] == [])
    print()
    print("which part of (G2) is used (number of configurations with one-pair cusps):")
    for degrees in ((72, 48), (99, 66), (108, 72)):
        case = cases[degrees]
        delta, budget = summary[degrees][2], summary[degrees][3]
        counts = [len(configurations(case["n"], case["a"], budget, delta, level)) for level in (0, 1, 2)]
        print(f"   degrees {degrees}: (G1) only: {counts[0]}; with the orders of the singular points: "
              f"{counts[1]}; with the solid torus as well: {counts[2]}")
    print()
    ways, two_pair, delta, budget = summary[(108, 72)]
    check("degrees (108, 72): no configuration with one-pair cusps", ways == [])
    check("degrees (108, 72): the two-pair branches that fit are <4, 6, g> with g = 13, 15, ..., 23",
          [semigroup for semigroup, _ in two_pair] == [(4, 6, g) for g in range(13, 24, 2)])
    # Next to a two-pair branch (at least 8 double points) the other singular branches share what is left.
    rest = delta - min(d for _, d in two_pair)
    for level, label in ((2, "under (G1) and (G2)"), (0, "under (G1) alone")):
        best = [0] * (rest + 1)
        for room in range(1, rest + 1):
            best[room] = best[room - 1]
            for _, d, model in admissible(5, 2, room, level):
                best[room] = max(best[room], best[room - d] + model.mu - 5)
        need = 5 + budget - best[rest]
        check(f"degrees (108, 72), {label}: the cusps beside a two-pair branch give a jump of at most "
              f"{best[rest]}, so that branch needs local degree at least {need} (Lemma 7.2 of paper III shows at most 12)",
              need > 12)
    return check.summary()


if __name__ == "__main__":
    sys.exit(main())
