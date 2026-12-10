"""Enumerate the integer solutions of Orevkov's splice-diagram equations.

Source: S. Yu. Orevkov, "Counter-examples to the 'Jacobian conjecture at infinity'"
(Proc. Steklov Inst. Math. 235, 2001), Section 2.4, equations (8)-(16). The equations
describe the numerical data of a hypothetical plane counterexample in the simplest
class: one dicritical component, whose image has two characteristic pairs at
infinity. Notation as in the paper (tD = D-tilde, S1 = S-tilde_1^infinity, and so on):

    (8)   gcd(D1, R1) = gcd(D2, R2) = 1
    (9)   -Q2 = R2 - R1 D1 D2
    (10)  -x tQ2 = S1 - S2 tD1 tD2
    (11)  D1 = d1 tD1,  D2 = d2 tD2,  tQ2/Q2 = n1/m2 = n2/m1',  S2 = n2/m = n/m2'
    (12)  k0 R1 = d1 + k1 D1 = m1' + k1' = m1,   d2 + k2 D2 = m2
    (13)  m1' = k1 + k0,   m2' = k2 + 1
    (14)  tD1 S1 / x = (n1/m1) R1 D1,   tD2 tQ2 S2 / S1 = (n2/m2) Q2 D2
    (15)  x = a + n
    (16)  deg P = k0 tD1 tD2 + a D1 D2,   deg Q = k1 tD1 tD2 + tD2 + a R1 D2

with all quantities positive integers and R1, R2 > 1. Paper I (R. Adachi, "Orevkov maps: the
boundary of a possible counterexample to the plane Jacobian conjecture", hexagon:2612.00809) proves (8)-(15) as its
relations (Or8)-(Or15) and gives the papers' names of these numbers in its Table 3 (R1 = d_R,
D1 = d_D, D2 = d_2, Q2 = d_Q, d1 = iota_D, a = d_H, x = -d_inf, ...). The topological degree is
N = m1 n1. Orevkov reports: no solution for N < 9, exactly one for N = 9 (degrees
48 and 64), an example with N = 21 (degrees 600 and 90), and exactly four solutions
with max(deg P, deg Q) < 100, matching the four hard cases of Moh.

What this script reproduces, and what it does not. Reproduced from the equations as
printed: no solution below N = 9, the unique solution at N = 9, the N = 21 example,
and the count of four solutions with maximal degree below 100. Not reproduced: the
identification of those four with Moh's degree pairs. This enumeration gives
(64, 48), (72, 48), (96, 72), (99, 66); Moh's pairs are (64, 48), (75, 50), (84, 56),
(99, 66). Section 1 of Orevkov's paper adds no numerical condition beyond (8)-(15), so the
difference is unexplained.
Searching N up to 3000 (about three minutes) finds no further solution with maximal
degree below 126; the complete list there is the seven pairs printed by default.

Run:  python -I scripts/orevkov_splice_solutions.py [N_max]
"""

from __future__ import annotations

import pathlib
import sys
from math import gcd

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from lib.checklog import Checks


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def solutions(n_top: int) -> list[dict[str, int]]:
    """All solutions with topological degree N = m1 * n1 = n_top."""
    found = []
    for m1 in divisors(n_top):
        n1 = n_top // m1
        for r1 in divisors(m1):
            if r1 == 1:
                continue
            k0 = m1 // r1
            for d1 in divisors(m1):
                c = m1 // d1  # c = 1 + k1 * tD1
                if c < 2:
                    continue
                for k1 in divisors(c - 1):
                    td1 = (c - 1) // k1
                    big_d1 = d1 * td1
                    if gcd(big_d1, r1) != 1:
                        continue
                    m1p = k1 + k0
                    k1p = m1 - m1p
                    if k1p < 1:
                        continue
                    # (14a) and Prop 2.5: x = k0 / (m d1 d2), S1 = n1 / (m d2)
                    for m in divisors(n1):
                        for d2 in divisors(n1 // m):
                            if k0 % (m * d1 * d2):
                                continue
                            x = k0 // (m * d1 * d2)
                            s1 = n1 // (m * d2)
                            # n2 = m S2 and n1 m1' = n2 m2
                            for s2 in divisors(n1 * m1p):
                                if (n1 * m1p) % (m * s2):
                                    continue
                                n2 = m * s2
                                m2 = n1 * m1p // n2
                                if m2 % d2:
                                    continue
                                c2 = m2 // d2  # c2 = 1 + k2 * tD2
                                if c2 < 2:
                                    continue
                                for k2 in divisors(c2 - 1):
                                    td2 = (c2 - 1) // k2
                                    big_d2 = d2 * td2
                                    numerator = s2 * td1 * td2 - s1  # (10)
                                    if numerator <= 0 or numerator % x:
                                        continue
                                    tq2 = numerator // x
                                    if (tq2 * m2) % n1:
                                        continue
                                    q2 = tq2 * m2 // n1
                                    r2 = r1 * big_d1 * big_d2 - q2  # (9)
                                    if r2 <= 1 or gcd(big_d2, r2) != 1:
                                        continue
                                    n = (k2 + 1) * s2
                                    a = x - n  # (15)
                                    if a < 1:
                                        continue
                                    deg_p = k0 * td1 * td2 + a * big_d1 * big_d2
                                    deg_q = k1 * td1 * td2 + td2 + a * r1 * big_d2
                                    found.append({
                                        "N": n_top, "m1": m1, "n1": n1, "R1": r1, "D1": big_d1,
                                        "tD1": td1, "R2": r2, "D2": big_d2, "tD2": td2,
                                        "m2": m2, "n2": n2, "Q2": q2, "tQ2": tq2, "n": n, "a": a,
                                        "degP": deg_p, "degQ": deg_q,
                                    })
    return found


def main() -> int:
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    everything = []
    for n_top in range(2, n_max + 1):
        everything.extend(solutions(n_top))
    everything.sort(key=lambda s: (max(s["degP"], s["degQ"]), s["N"]))
    print(f"solutions with topological degree N <= {n_max}: {len(everything)}")
    print("  N  n  a   R1  D1   R2  D2   degP  degQ  gcd")
    for s in everything:
        if max(s["degP"], s["degQ"]) >= 200:
            continue
        g = gcd(s["degP"], s["degQ"])
        print(f"{s['N']:3d} {s['n']:2d} {s['a']:2d}  {s['R1']:3d} {s['D1']:3d}  {s['R2']:3d} {s['D2']:3d}"
              f"   {s['degP']:4d}  {s['degQ']:4d}  {g:3d}")

    smallest_n = min(s["N"] for s in everything)
    at_nine = [s for s in everything if s["N"] == 9]
    example = [s for s in solutions(21) if (s["degP"], s["degQ"]) == (600, 90)]
    below_100 = sorted({(max(s["degP"], s["degQ"]), min(s["degP"], s["degQ"]))
                        for s in everything if max(s["degP"], s["degQ"]) < 100})
    checks = {
        "no solution below N = 9": smallest_n == 9,
        "unique solution at N = 9, with degrees 48 and 64":
            len(at_nine) == 1 and {at_nine[0]["degP"], at_nine[0]["degQ"]} == {48, 64},
        "the N = 21 example of the paper, with degrees 600 and 90": len(example) == 1,
    }
    check = Checks()
    for label, ok in checks.items():
        check(label, ok)
    moh = [(64, 48), (75, 50), (84, 56), (99, 66)]
    # Possible degree pairs below 125 from Guccione-Guccione-Horruitiner (arXiv 2204.14178, Section 2).
    ggh = {(64, 48), (75, 50), (84, 56), (96, 64), (99, 66), (108, 72), (112, 80), (120, 80)}
    below_126 = sorted({(max(s["degP"], s["degQ"]), min(s["degP"], s["degQ"]))
                        for s in everything if max(s["degP"], s["degQ"]) < 126})
    print("degree pairs with maximum below 100 found here:", below_100)
    print("Moh's four cases:                              ", moh)
    print("count agrees with the paper (four):", len(below_100) == 4,
          "| pairs agree with Moh's:", below_100 == moh, "(unexplained, F003)")
    print("found here below 126 and also in the Guccione et al. list:",
          [pair for pair in below_126 if pair in ggh])
    print("found here below 126 but not in that list:              ",
          [pair for pair in below_126 if pair not in ggh])
    print("in that list but not found here:                        ", sorted(ggh - set(below_126)))
    open_case = [s for s in everything if {s["degP"], s["degQ"]} == {72, 108}]
    for s in open_case:
        print("data of the open case (72, 108):", {k: s[k] for k in ("N", "n", "a", "R1", "D1", "R2", "D2", "m1", "n1", "m2", "n2")})
    return check.exit_code()


if __name__ == "__main__":
    sys.exit(main())
