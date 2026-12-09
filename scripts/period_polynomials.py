"""Period polynomials of the homogeneous model at infinity.

On the cyclic cover X^mu = (Y - 1)^.. (Y + 1)^.. of the Y-line, a form

    (Y - y)^c (Y - 1)^alpha (Y + 1)^beta dY        (alpha, beta rational, not integers)

lies in a one-dimensional eigenspace of the de Rham cohomology of the cover minus the
points over Y = 1, -1, infinity.  Modulo exact forms d[Y^j (Y-1)^(alpha+1) (Y+1)^(beta+1)]
it is Pi_c(y) times the class of (Y-1)^alpha (Y+1)^beta dY, where Pi_c is a polynomial of
degree c in y with rational coefficients.  The form is exact exactly when Pi_c(y) = 0.

For alpha = beta = b, Pi_c(y) is the polynomial Pi_c(y; b) = L_b((Y - y)^c) of Section 6.1 of
paper II (R. Adachi, "An elliptic obstruction for Orevkov maps with the data S(e), e = 1 (mod 3)"):
both take the value 1 at the class of (Y^2 - 1)^b dY and satisfy the same moment recursion.

The script computes Pi_c in two independent ways (moment recursion; undetermined
coefficients for a primitive) and checks the two polynomials of topological degree 9 (e = 1):

  weight 0:  c = 4, alpha = beta = -7/3   ->   5 y^4 - 18 y^2 - 27
  weight 3:  c = 2, alpha = beta = -4/3   ->   y^2 + 3

The first is Pi_(d_2)(y; b_0) of paper II, Lemma 6.4, for e = 1 (d_2 = 4, b_0 = -7/3). The second
is Pi_2(y; b_0 + 1), a constant multiple of the polynomial Pi'_(d_2 - 2) of paper II, Lemma 6.3 (c),
that the proof of Proposition 6.8 uses. The weights are those of paper II, Section 6: the
equations come from the leading form of g (weight 0) and from its part of degree d_D - 3 (weight 3).

It also checks that the first polynomial is irreducible over Q, which is what makes the
lower-degree conditions transversal without further computation.

Why two methods: the recursion is the definition; the primitive is what the geometric
argument actually needs (a function with the prescribed differential), and agreeing on
both guards against an index slip in either.

Pi_c is a classical object: up to a constant it is the Jacobi polynomial
P_c^(-c-alpha-1, -c-beta-1), with negative rational parameters. The script
checks this against the explicit sum for the Jacobi polynomial, so that results about
Jacobi polynomials can be quoted for Pi_c.

Run: python -I scripts/period_polynomials.py
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction
from itertools import product
from math import comb, gcd

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from lib.checklog import Checks

Poly = list[Fraction]  # coefficients, lowest degree first


def trim(p: Poly) -> Poly:
    q = list(p)
    while q and q[-1] == 0:
        q.pop()
    return q


def add(p: Poly, q: Poly) -> Poly:
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def scale(p: Poly, c: Fraction) -> Poly:
    return trim([c * a for a in p])


def mul(p: Poly, q: Poly) -> Poly:
    if not p or not q:
        return []
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return trim(r)


def divmod_poly(p: Poly, q: Poly) -> tuple[Poly, Poly]:
    p, q = trim(p), trim(q)
    assert q
    quo = [Fraction(0)] * max(len(p) - len(q) + 1, 0)
    rem = list(p)
    while len(rem) >= len(q) and rem:
        k = len(rem) - len(q)
        c = rem[-1] / q[-1]
        quo[k] = c
        for i, b in enumerate(q):
            rem[i + k] -= c * b
        rem = trim(rem)
    return trim(quo), rem


def poly_gcd(p: Poly, q: Poly) -> Poly:
    p, q = trim(p), trim(q)
    while q:
        p, q = q, divmod_poly(p, q)[1]
    return scale(p, 1 / p[-1]) if p else []


def primitive(p: Poly) -> list[int]:
    """Integer multiple with coprime coefficients and positive leading coefficient."""
    den = 1
    for a in p:
        den = den * a.denominator // gcd(den, a.denominator)
    ints = [int(a * den) for a in p]
    g = 0
    for a in ints:
        g = gcd(g, abs(a))
    sign = -1 if ints[-1] < 0 else 1
    return [sign * a // g for a in ints]


def show(p: Poly) -> str:
    ints = primitive(p)
    parts = []
    for k in range(len(ints) - 1, -1, -1):
        a = ints[k]
        if a == 0:
            continue
        mono = "" if k == 0 else ("y" if k == 1 else f"y^{k}")
        coef = str(abs(a)) if (abs(a) != 1 or k == 0) else ""
        parts.append(("- " if a < 0 else "+ ") + coef + (" " if coef and mono else "") + mono)
    s = " ".join(parts)
    return s[2:] if s.startswith("+ ") else s


# ---------------------------------------------------------------- method 1: moments

def moments(alpha: Fraction, beta: Fraction, n: int) -> list[Fraction]:
    """M_j = class of Y^j w dY in units of the class of w dY, w = (Y-1)^alpha (Y+1)^beta.

    d[Y^j (Y-1)^(alpha+1) (Y+1)^(beta+1)] = [(j+alpha+beta+2) Y^(j+1) + (alpha-beta) Y^j - j Y^(j-1)] w dY.
    """
    m = [Fraction(1)]
    for j in range(n):
        lead = j + alpha + beta + 2
        assert lead != 0, "recursion degenerates: the eigenspace is not spanned by w dY"
        prev = m[j - 1] if j >= 1 else Fraction(0)
        m.append((-(alpha - beta) * m[j] + j * prev) / lead)
    return m


def period_polynomial(c: int, alpha: Fraction, beta: Fraction) -> Poly:
    """Pi_c(y): the class of (Y - y)^c w dY, as a polynomial in y."""
    m = moments(alpha, beta, c)
    coeffs = [Fraction(0)] * (c + 1)
    for i in range(c + 1):
        coeffs[c - i] += comb(c, i) * m[i] * (-1) ** (c - i)
    return trim(coeffs)


def generalized_binomial(a: Fraction, k: int) -> Fraction:
    """C(a, k) = a (a - 1) ... (a - k + 1) / k! for rational a."""
    out = Fraction(1)
    for i in range(k):
        out = out * (a - i) / (i + 1)
    return out


def jacobi_polynomial(n: int, a: Fraction, b: Fraction) -> Poly:
    """P_n^(a, b)(y) = sum_s C(n + a, n - s) C(n + b, s) ((y - 1) / 2)^s ((y + 1) / 2)^(n - s).

    The sum makes sense for every rational a, b; it is not the recursion used for Pi_c.
    """
    out: Poly = []
    for s in range(n + 1):
        term: Poly = [generalized_binomial(n + a, n - s) * generalized_binomial(n + b, s)]
        for _ in range(s):
            term = mul(term, [Fraction(-1, 2), Fraction(1, 2)])
        for _ in range(n - s):
            term = mul(term, [Fraction(1, 2), Fraction(1, 2)])
        out = add(out, term)
    return trim(out)


# ---------------------------------------------------------------- method 2: a primitive

def obstruction_by_primitive(c: int, a: Fraction) -> Poly:
    """Symmetric case alpha = beta = a.  Look for Q(Y) of degree c - 1 with

        d[Q (Y^2 - 1)^(a+1)] = (Y - y)^c (Y^2 - 1)^a dY,   i.e.   Q'(Y^2 - 1) + 2(a+1) Y Q = (Y - y)^c.

    The coefficients of Y^c, ..., Y^1 determine Q from the top down (as polynomials in y);
    the constant coefficient is the one compatibility condition, returned as a polynomial in y.
    """
    target = [[Fraction(0)] * (c - i) + [Fraction(comb(c, i) * (-1) ** (c - i))] for i in range(c + 1)]
    # target[i] = coefficient of Y^i in (Y - y)^c, a polynomial in y (here a monomial of degree c - i)
    q: list[Poly] = [[] for _ in range(c + 2)]  # q[i] = coefficient of Y^i in Q, polynomial in y
    for i in range(c, 0, -1):
        # coefficient of Y^i:  (i - 1) q[i-1] - (i + 1) q[i+1] + 2(a+1) q[i-1] = target[i]
        lead = (i - 1) + 2 * (a + 1)
        assert lead != 0
        rhs = add(trim(target[i]), scale(q[i + 1], Fraction(i + 1)))
        q[i - 1] = scale(rhs, 1 / lead)
    # coefficient of Y^0:  - q[1] = target[0]
    return add(trim(target[0]), q[1])


# ---------------------------------------------------------------- irreducibility (small degree)

def divisors(n: int) -> list[int]:
    n = abs(n)
    ds = [d for d in range(1, n + 1) if n % d == 0]
    return ds + [-d for d in ds]


def has_factor_of_degree(p: Poly, d: int) -> bool:
    """Kronecker's method: an integer factor of degree d is determined by its values at d + 1 points."""
    ints = primitive(p)
    pts = []
    x = 0
    while len(pts) < d + 1:
        val = sum(a * x**k for k, a in enumerate(ints))
        if val == 0:
            return True  # rational root
        pts.append((x, val))
        x = -x if x > 0 else -x + 1
    xs = [Fraction(x) for x, _ in pts]
    for values in product(*[divisors(v) for _, v in pts]):
        cand: Poly = []
        for i, vi in enumerate(values):  # Lagrange interpolation
            term: Poly = [Fraction(vi)]
            for j, xj in enumerate(xs):
                if j != i:
                    term = mul(term, [-xj / (xs[i] - xj), 1 / (xs[i] - xj)])
            cand = add(cand, term)
        if len(cand) != d + 1:
            continue
        if not divmod_poly([Fraction(a) for a in ints], cand)[1]:
            return True
    return False


def is_irreducible(p: Poly) -> bool:
    n = len(trim(p)) - 1
    return not any(has_factor_of_degree(p, d) for d in range(1, n // 2 + 1))


# ---------------------------------------------------------------- checks

check = Checks(ok="[ok]  ", fail="[FAIL]", stop=True)


def proportional(p: Poly, q: Poly) -> bool:
    return primitive(p) == primitive(q)


def main() -> None:
    F = Fraction
    pi0 = period_polynomial(4, F(-7, 3), F(-7, 3))
    pi3 = period_polynomial(2, F(-4, 3), F(-4, 3))
    print("weight 0:", show(pi0))
    print("weight 3:", show(pi3))
    check("weight 0 polynomial is 5 y^4 - 18 y^2 - 27", primitive(pi0) == [-27, 0, -18, 0, 5])
    check("weight 3 polynomial is y^2 + 3", primitive(pi3) == [3, 0, 1])
    check("the primitive method gives the same weight 0 polynomial",
          proportional(obstruction_by_primitive(4, F(-7, 3)), pi0))
    check("the primitive method gives the same weight 3 polynomial",
          proportional(obstruction_by_primitive(2, F(-4, 3)), pi3))
    for c in range(1, 9):
        for a in (F(-7, 3), F(-4, 3), F(-5, 2), F(-1, 2)):
            if any((i - 1) + 2 * (a + 1) == 0 for i in range(1, c + 1)):
                continue
            assert proportional(obstruction_by_primitive(c, a), period_polynomial(c, a, a)), (c, a)
    check("both methods agree for c = 1..8 and four further exponents", True)
    pairs = ((F(-7, 3), F(-7, 3)), (F(-10, 3), F(-10, 3)), (F(-4, 3), F(-7, 3)), (F(-5, 2), F(-1, 3)), (F(-1, 2), F(-9, 4)))
    check("Pi_c(alpha, beta) is a multiple of the Jacobi polynomial P_c^(-c-alpha-1, -c-beta-1) for c = 1..8 and five pairs of exponents",
          all(proportional(period_polynomial(c, al, be), jacobi_polynomial(c, -c - al - 1, -c - be - 1))
              for c in range(1, 9) for al, be in pairs))
    check("5 y^4 - 18 y^2 - 27 is irreducible over Q", is_irreducible(pi0))
    check("it has no common root with y^2 + 3", poly_gcd(pi0, pi3) == [F(1)])
    check("it has no common root with y^2 + 4", poly_gcd(pi0, [F(4), F(0), F(1)]) == [F(1)])
    # asymmetric weights: only the recursion is implemented; one value is printed for later use.
    # (alpha + beta must not be an integer <= -2: then the exponent at infinity is an integer,
    # the recursion divides by zero, and the class of w dY no longer spans the eigenspace.)
    print("example with alpha != beta (c = 3, alpha = -4/3, beta = -7/3):",
          show(period_polynomial(3, F(-4, 3), F(-7, 3))))
    print("all checks passed")


if __name__ == "__main__":
    main()
