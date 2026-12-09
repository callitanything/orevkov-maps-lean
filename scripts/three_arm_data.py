"""Which of Orevkov's numerical solutions look like the topological-degree-9 case?

For each solution of the splice-diagram equations (scripts/orevkov_splice_solutions.py)
this prints the data of the first-stage covering (passport R1^k0 | D1^k1, d1 | m1', 1^..):

  m      = m1' - 1 = k0 + k1 - 1, the order of the critical point of the homogeneous model;
  simple = whether m = (n - 1) D2.  Only then does the homogeneous model at infinity of
           period_polynomials.py apply as it stands (all critical points of the homogeneous
           model sit over one point of the central component, and the ramification curve
           meets it there D2 times);
  K      = Q2 m / (D2 m1'), the height of the Newton polygon of the critical curve at
           that point (read off from the cable exponent Q2 / D2; checked against the two
           cases worked out by hand, N = 9 and (72, 108));
  forced = number of weights k >= 1 with k < 2K/m, at which the unknowns of the expansion
           at that point (weights as in genus_one_family.py) vanish without computation;
  arms   = number of branch points of the cyclic cover, for either choice of the pencil:
           k1 + 1 if the pencil has weight R1, k0 + 1 if it has weight D1.

For three arms the weight-zero condition is one polynomial equation Pi_0(y0) = 0 with
Pi_0 the period polynomial of (Y - y0)^m (Y^2 - 1)^alpha dY (scripts/period_polynomials.py).
Pi_0 is even or odd in y0; the script reports whether Pi_0, written in z = y0^2 (after
removing a factor y0 when m is odd), is irreducible over Q.  Irreducibility is certified
by factor-degree patterns modulo primes; "?" means no certificate was found (the
polynomial may or may not be reducible).

The names are Orevkov's (orevkov_splice_solutions.py; paper I, Table 3 gives the papers' names).
Nothing here is a proof about the Jacobian conjecture; it is bookkeeping for choosing which data
to work out next. genus_one_family.py imports in_z and irreducible_certificate from here.

Run: python -I scripts/three_arm_data.py [N_max]
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from lib.checklog import Checks
from lib.modp import factor_degrees, is_prime
from orevkov_splice_solutions import solutions
from period_polynomials import period_polynomial, primitive, show

PRIMES = [q for q in range(5, 200) if is_prime(q)]


def irreducible_certificate(f_int: list[int]) -> str:
    """'yes' if factor-degree patterns modulo primes rule out every proper factor degree, else '?'."""
    n = len(f_int) - 1
    if n <= 1:
        return "yes"
    possible = set(range(1, n))
    for p in PRIMES:
        degs = factor_degrees(f_int, p)
        if degs is None:
            continue
        sums = {0}
        for d in degs:
            sums |= {s + d for s in sums}
        possible &= sums
        if not possible:
            return "yes"
    return "? (factor degrees not excluded: " + ",".join(map(str, sorted(possible))) + ")"


def in_z(poly: list[Fraction]) -> list[int]:
    """Pi_0 is even or odd in y; return it as an integer polynomial in z = y^2 (dropping a factor y)."""
    ints = primitive(poly)
    parity = (len(ints) - 1) % 2
    assert all(c == 0 for i, c in enumerate(ints) if i % 2 != parity), "not even/odd"
    return ints[parity::2]


def main() -> int:
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rows = []
    for n_top in range(2, n_max + 1):
        rows.extend(solutions(n_top))
    rows.sort(key=lambda s: (max(s["degP"], s["degQ"]), s["N"]))
    seen = set()
    print("  N   n  a  R1  D1  k0  k1  d1    m  D2  simple      K  forced  arms(R1) arms(D1)   degrees")
    three_arm = []
    for s in rows:
        d1 = s["D1"] // s["tD1"]
        k0 = s["m1"] // s["R1"]
        k1 = (s["m1"] - d1) // s["D1"]
        m = k0 + k1 - 1
        # Two solutions can share all of N, n, a, R1, D1, R2, D2 and the degrees and still differ
        # in the first-stage covering (m1, n1, d1), so those have to be part of the key.
        key = (s["N"], s["n"], s["a"], s["R1"], s["D1"], s["R2"], s["D2"], s["degP"], s["degQ"],
               s["m1"], s["n1"], s["tD1"], s["m2"], s["n2"])
        if key in seen:
            continue
        seen.add(key)
        simple = s["n1"] == 1 and m == (s["n"] - 1) * s["D2"]
        big_k = Fraction(s["Q2"] * m, s["D2"] * (m + 1))
        forced = sum(1 for k in range(1, 200) if Fraction(k) < 2 * big_k / m)
        arms_r = k1 + 1
        arms_d = k0 + (0 if d1 == s["D1"] else 1)
        print(f"{s['N']:3d} {s['n']:3d} {s['a']:2d} {s['R1']:3d} {s['D1']:3d} {k0:3d} {k1:3d} {d1:3d}  {m:3d} {s['D2']:3d}"
              f"  {'yes' if simple else 'no ':>5}  {str(big_k):>6}  {forced:5d}  {arms_r:7d} {arms_d:8d}   ({s['degP']}, {s['degQ']})")
        if simple and (arms_r == 3 or arms_d == 3):
            three_arm.append((s, k0, k1, d1, m, big_k, forced, arms_r == 3))

    print()
    print("three-arm data with the simple structure (pencil weight mu; exponent alpha; Pi_0 in z = y0^2):")
    for s, _k0, _k1, _d1, m, big_k, forced, by_r in three_arm:
        mu, nu = (s["R1"], s["D1"]) if by_r else (s["D1"], s["R1"])
        alpha = Fraction(-nu, mu) - 1
        pi0 = period_polynomial(m, alpha, alpha)
        fz = in_z(pi0)
        print(f"  N = {s['N']}, degrees ({s['degP']}, {s['degQ']}), n = {s['n']}, a = {s['a']}: mu = {mu}, nu = {nu}, m = {m}, "
              f"K = {big_k}, forced weights = {forced}, alpha = {alpha}")
        print(f"      Pi_0 = {show(pi0)}")
        print(f"      degree in z: {len(fz) - 1}; irreducible over Q: {irreducible_certificate(fz)}")
    nine = [t for t in three_arm if t[0]["N"] == 9]
    ok = len(nine) == 1 and primitive(period_polynomial(4, Fraction(-7, 3), Fraction(-7, 3))) == [-27, 0, -18, 0, 5]
    check = Checks()
    check("the N = 9 solution is three-arm, simple, with Pi_0 = 5 y^4 - 18 y^2 - 27", ok)

    # The two families continue beyond the table: check the closed forms against the equations.
    fam1 = all(any((s["R1"], s["D1"], s["n"], s["a"], s["D2"], s["R2"], s["Q2"], s["degP"], s["degQ"])
                   == (2 * j + 1, 3 * j + 1, 2, 1, 4, 24 * j * j - 1, 5 * (4 * j + 1), 16 * (3 * j + 1), 16 * (2 * j + 1))
                   for s in solutions(6 * j + 3)) for j in range(1, 17))
    fam2 = all(any((s["R1"], s["D1"], s["n"], s["a"], s["D2"], s["degP"], s["degQ"])
                   == (2 * j + 1, 5 * j + 2, 3, 2, 3, 21 * (5 * j + 2), 21 * (2 * j + 1))
                   for s in solutions(10 * j + 5)) for j in range(1, 10))
    check("family I (N = 6j + 3, degrees (16(3j+1), 16(2j+1)), R2 = 24j^2 - 1) solves the equations for j = 1..16", fam1)
    check("family II (N = 10j + 5, degrees (21(5j+2), 21(2j+1))) solves the equations for j = 1..9", fam2)
    return check.exit_code()


if __name__ == "__main__":
    raise SystemExit(main())
