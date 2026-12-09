"""The critical curve h = 0 near the point r_0, in the plane coordinates of paper II.

Paper II is R. Adachi, "An elliptic obstruction for Orevkov maps with the data S(e), e = 1 (mod 3)"
(S is a Fraktur S there); section and statement numbers below are those of paper II. The script
tests identities of Sections 5 and 6 of paper II. Names in the code (and in the printed lines)
and in paper II:

    code          paper II                         code          paper II
    nu = 4e       d_D                              m = 3e + 1    d_2
    K = 4e + 1    d_D + 1 (the degree of h)        H             h, the equation of the critical curve R_0
    (u, v)        (zeta_1, zeta_2) (Prop. 5.2)     lam           lambda
    beta          alpha_0 (Section 5.2)            rho           rho
    xi            alpha (equation (5.2))           q0            phi_0 (Section 5.2)
    delta         q_2 - q_1                        th, eta       vartheta, beta (equation (5.3))
    a1 .. a4      beta_1, beta_2, beta_3, beta     N, P, c       Psi, psi, c_0 (Prop. 5.7)
    a             the coefficient of alpha^(d_2) rho^e in h, that is epsilon (Part 7 takes a = 1)
    Q0, A2, T     the polynomials Q, A_2 and the operator D of step (3) of the proof of Prop. 6.6
    l_a0, a0      the functional L_(b_0) and b_0 (Section 6.1)
    l_(a0+1)      the functional L' of Lemma 6.3 (c) for b = b_0 (it is L_(b_0 + 1) up to a factor)
    D1 (Part 8)   the determinant I_+(0) I_-(1) - I_+(1) I_-(0) of Proposition 6.9 (b)

On the plane model (plane_model.py; t is paper II's equation (5.1))

    t = u v (u - v) / 2 - lam u v - q1 u / 2 + q2 v / 2,     H = -J_(u,v)(g, t),   g = sum x_ijd t^d B_ij,

with the basis B_ij of plane_model.py. Coordinates near the line at infinity:

    beta = (u + v) / 2,  rho = (u - v) / 2 - lam,  xi = beta - y0 rho - c1,
    delta = q2 - q1,  s = q1 + q2,  mu3 = (q1 - q2) / 2.

Part 1 (identities, with pseudo-random y0, c1, lam, q1, q2, mu2 modulo a prime near 2^61):

  1.1  t = rho xi^2 + xi (2 y0 rho^2 + 2 c1 rho + delta / 2) + q0(rho),
       q0(rho) = rho (y0 rho + c1)^2 + delta (y0 rho + c1) / 2 - rho (rho + lam)^2 - s (rho + lam) / 2
       (Lemma 5.5 (a)).
  1.2  J_(u,v)(a, b) = -(1/2) J_(xi,rho)(a, b)  (Lemma 5.5 (b); the constant is read off and printed).
  1.3  chart B: xi = 1/th, rho = th^3 eta + mu2 th^2 + mu3 th (Lemma 5.6 (a)). t is a polynomial in
       (th, eta) with mu3 = (q1 - q2)/2 and has a term th^(-1) for another mu3; t(th = 0) =
       mu2 + 2 c1 mu3 + q0(0); the coefficient of th is eta - eta*,
       eta* = -(2 c1 mu2 + 2 y0 mu3^2 + q0'(0) mu3).
  1.4  J_(xi,rho)(a, b) = -(1/th) J_(th,eta)(a, b) on functions polynomial in both charts;
       a2 = xi rho, a3 = xi^2 rho - mu3 xi, a4 = xi^3 rho - mu3 xi^2 - mu2 xi are
       th^2 eta + mu2 th + mu3, th eta + mu2, eta in chart B (the proof of Lemma 5.6 (b)).
  1.5  N = xi P(a4) - c (P monic of degree e = 1..4): N = (P(eta) - c th) / th in chart B, N(0, rho) = -c,
       top form xi^(3e+1) rho^e, and every monomial xi^i rho^j of N has e i >= (3e + 1) j
       (the normal form of Proposition 5.7 and its leading form).

Part 2 (modulo a prime p, at a nonzero root y0 of Pi_0, as genus_one_family.part_b): an earlier
computation, the expansion of genus_one_family.py, is compared with the normal form. The shape
branch of genus_one_family.Solver is followed through weight w_max (4 for e = 2 mod 3, 3 for
e = 1 mod 3; the kernel at the first weight k1 is normalised as the Solver does it). From the
unknowns of weight <= w_max (the rest set to 0) the honest polynomial g(u, v) is assembled with
the B_ij of plane_model.py (P5 there matches them with genus_one_family.Model; the Solver's values
are the unknowns themselves, the stretching by sigma^weight is only how Model expands h). Then
H = -J_(u,v)(g, t) is rewritten in (xi, rho) and its coefficients h_ij of xi^i rho^j of weight
K - i - j <= w_max are compared with the normal form (the parts of Psi after equation (6.1)):

  (a) weight 0: only h_(m,e) =: a, and a != 0;
  (b) weight 1: nothing (and in the unshifted xi0 = beta - y0 (u - v)/2, rho0 = (u - v)/2 the
      shifts read off the weight-1 terms are c1 - y0 lam and lam);
  (c) weight 2: only h_(m-1,e-1) = -a e mu3;
  (d) weight 3: only h_(m-2,e-1) =: -a e mu2 (mu2 printed);
  (e) weight 4 (w_max = 4): only h_(m-3,e-1) =: a P1 and h_(m-2,e-2) = a C(e,2) mu3^2
      (P1 / (-e eta*) printed, not checked).

Also checked: the truncated solution meets the conditions of genus_one_family.Model at the point
through w_max (printed as "the conditions of Lemma 6", a label of the earlier computation); H in (xi, rho) equals (1/2) J_(xi,rho)(g, t); and adding pseudo-random unknowns of
the next weight above w_max leaves the coefficients of weight <= w_max unchanged (so the
truncation is harmless; for e = 1 no unknown has weight above 3, and g is the whole partner).

Part 3 (y0 = 0, even e, the two primes of part_b): the tau-odd sector of the Solver (Solver.tau,
built as in Solver.tau_check (b)) is injective on the even rows at weights 1 and 2, so c1 = 0 and
q1 = q2; the weights k < nu where it is not injective are printed. Also: with y0 = c1 = 0 and
q1 = q2, t(xi, rho) is even in xi. (Paper II treats y_0 = 0 for every e by another argument,
Propositions 6.5-6.7.)

Part 4 (exact over Q): for n <= 60 and even c <= n + 1, 3 (y^2 - 1) A' - 2 n y A = y^c has no
polynomial solution of degree <= n + 1 (all coefficients a_0 .. a_(n+1) unknown), which is
Lemma 6.1 with k = n and j = c in that range; and
J_(xi,rho)(rho^n A(xi/rho), rho (xi^2 - rho^2)) = rho^(n+1) [3 (y^2 - 1) A' - 2 n y A](xi/rho)
(Lemma 6.2 (a) with y_0 = 0).

Part 5 (exact over Q): l_a0 by the moment recursion (l_a0(1) = 1, a0 = -nu/3 - 1) and
l_(a0+1)(f) := l_a0((Y^2 - 1) f); Pi_c(y; a) = l_a((Y - y)^c). Checked for e = 1, 2, 4, 5, 7, 8, 10:
l_(a0+1) kills its own exact forms, (m-1) Pi_(m-2)(y; a0+1) = -2(a0+1) [Pi_m(y; a0) + y Pi_(m-1)(y; a0)]
(Lemma 6.3 (c)), the three-term relation at a0 and c = m - 1 (Lemma 6.3 (a)), and Pi_m(y; a0) ~ Pi_0,
the polynomial of genus_one_family.py (Lemma 6.4). Against the Solver (e = 4, 10): M_3 has a
one-dimensional kernel at y0 = 0 and none at the nonzero roots of part_b, matching the vanishing of
Pi_(m-2)(y0; a0+1) modulo p.

Part 6 (Part 1 parameters; an identity of an earlier argument, not used in paper II):
Phi = th F(chart B), M = -int_0^th Phi, Cl(F) = coefficient of xi^(-1) in
M(1/xi, -mu3 xi^2 - mu2 xi) (-2 mu3 xi - mu2). Cl(J(g, t)) = 0 for g, t polynomials in a1..a4;
Cl(1) = mu3 and Cl(xi P(a4) - c) = mu2 P(0) - c mu3 (one common sign, printed); for
t = xi^5 rho + xi only what happens is printed.

Part 7 (exact over Q, even e <= 100): at y0 = 0 the equation for the part of degree d_D - 2 in
step (3) of the proof of Proposition 6.6, with epsilon = 1, has right-hand side -mu3 E,
E = 2 e y^(m-1) + nu Q0 - y Q0'. E = T(Q0')/2 - (e + 1) y^(m-1), and the recursion for T(A) = E
ends with (e + 1)/(3m) != 0.

Part 8 (exact over Q, e = 1 mod 3, e <= 31): the determinant D1 of the residues at y = 1, -1 of
(y - y0)^m y^j (y^2 - 1)^(-(4e+5)/3) dy (j = 0, 1) is a nonzero constant times (y0^2 - 1)^((5e+1)/3)
(Proposition 6.9 (b)).

Modulo p: evidence about one reduction, not a proof over Q(y0).

Run: python -I scripts/critical_curve_normal_form.py [e ...]
     default: Part 2 for e = 1 2 4 5, Part 3 for e = 2 4 8 10 14 16 (about 10 s in all). With
     arguments, Parts 2 and 3 run for the given e (Part 3 only the even ones); Parts 1, 4, 5, 6, 7, 8 always.
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction
from math import comb

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from genus_one_family import Model, Solver, unknowns_by_weight
from lib.checklog import Checks
from lib.exactlinalg import row_reduce
from lib.modp import is_prime, roots_mod_p, solve_mod
from period_polynomials import period_polynomial, primitive, proportional

check = Checks()

Monomial = tuple[int, int]


# ============================================================ Laurent polynomials in two variables over F_p

class LPoly:
    """Sparse Laurent polynomial in two variables over F_p (exponents may be negative)."""

    __slots__ = ("p", "terms")

    def __init__(self, p: int, terms: dict[Monomial, int] | None = None) -> None:
        self.p = p
        self.terms: dict[Monomial, int] = {}
        for m, c in (terms or {}).items():
            c %= p
            if c:
                self.terms[m] = c

    @classmethod
    def const(cls, p: int, c: int) -> LPoly:
        return cls(p, {(0, 0): c})

    @classmethod
    def mono(cls, p: int, i: int, j: int, c: int = 1) -> LPoly:
        return cls(p, {(i, j): c})

    def _lift(self, other: LPoly | int) -> LPoly:
        return other if isinstance(other, LPoly) else LPoly.const(self.p, other)

    def __add__(self, other: LPoly | int) -> LPoly:
        other = self._lift(other)
        terms = dict(self.terms)
        for m, c in other.terms.items():
            terms[m] = terms.get(m, 0) + c
        return LPoly(self.p, terms)

    __radd__ = __add__

    def __neg__(self) -> LPoly:
        return LPoly(self.p, {m: -c for m, c in self.terms.items()})

    def __sub__(self, other: LPoly | int) -> LPoly:
        return self + (-self._lift(other))

    def __rsub__(self, other: LPoly | int) -> LPoly:
        return self._lift(other) - self

    def __mul__(self, other: LPoly | int) -> LPoly:
        if not isinstance(other, LPoly):
            return LPoly(self.p, {m: c * other for m, c in self.terms.items()})
        terms: dict[Monomial, int] = {}
        for (a1, b1), c1 in self.terms.items():
            for (a2, b2), c2 in other.terms.items():
                key = (a1 + a2, b1 + b2)
                terms[key] = terms.get(key, 0) + c1 * c2
        return LPoly(self.p, terms)

    __rmul__ = __mul__

    def __pow__(self, k: int) -> LPoly:
        out = LPoly.const(self.p, 1)
        for _ in range(k):
            out = out * self
        return out

    def __eq__(self, other: object) -> bool:
        return isinstance(other, LPoly) and self.p == other.p and self.terms == other.terms

    __hash__ = None  # type: ignore[assignment]

    def is_zero(self) -> bool:
        return not self.terms

    def diff(self, index: int) -> LPoly:
        terms = {}
        for m, c in self.terms.items():
            if m[index]:
                terms[(m[0] - 1, m[1]) if index == 0 else (m[0], m[1] - 1)] = c * m[index]
        return LPoly(self.p, terms)

    def subs(self, x: LPoly, y: LPoly) -> LPoly:
        """Replace the first variable by x and the second by y (exponents of self must be >= 0)."""
        p = self.p
        xs, ys = [LPoly.const(p, 1)], [LPoly.const(p, 1)]
        groups: dict[int, dict[Monomial, int]] = {}
        for (a, b), c in self.terms.items():
            assert a >= 0 and b >= 0, "subs needs a polynomial"
            while len(ys) <= b:
                ys.append(ys[-1] * y)
            inner = groups.setdefault(a, {})
            for m, cc in ys[b].terms.items():
                inner[m] = inner.get(m, 0) + c * cc
        out = LPoly(p)
        for a in sorted(groups):
            while len(xs) <= a:
                xs.append(xs[-1] * x)
            out = out + LPoly(p, groups[a]) * xs[a]
        return out

    def slice0(self, k: int) -> LPoly:
        """Coefficient of (first variable)^k, as a polynomial in the second variable (kept in slot 1)."""
        return LPoly(self.p, {(0, b): c for (a, b), c in self.terms.items() if a == k})


def jac(a: LPoly, b: LPoly) -> LPoly:
    """J(a, b) = a_1 b_2 - a_2 b_1 in the two variables of the ring."""
    return a.diff(0) * b.diff(1) - a.diff(1) * b.diff(0)


class Draw:
    """Pseudo-random residues modulo p (a fixed linear congruential sequence, so runs repeat)."""

    def __init__(self, p: int, seed: int) -> None:
        self.p, self.seed = p, seed

    def __call__(self) -> int:
        self.seed = (self.seed * 6364136223846793005 + 1442695040888963407) % (2**64)
        return (self.seed >> 3) % self.p


def next_prime(n: int) -> int:
    while not is_prime(n):
        n += 1
    return n


def ratrec(a: int, p: int) -> str:
    """The rational number with small numerator and denominator congruent to a modulo p, if there is one."""
    bound = int((p // 2) ** 0.5)
    r0, r1, s0, s1 = p, a % p, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        return "?"
    f = Fraction(r1, s1)
    # Why so small a bound: modulo p ~ 2e9 almost every residue has some fraction with terms up to
    # sqrt(p / 2) ~ 3e4, so only a fraction far below that says anything.
    return str(f) if abs(f.numerator) <= 1000 and f.denominator <= 1000 else "?"


def sym(a: int, p: int) -> int:
    a %= p
    return a if a <= p // 2 else a - p


# ============================================================ Part 1: identities for the charts

def part1() -> None:
    p = next_prime(2**61)
    draw = Draw(p, 20261202)
    y0, c1, lam, q1, q2, mu2 = (draw() for _ in range(6))
    half = pow(2, -1, p)
    delta, s = (q2 - q1) % p, (q1 + q2) % p
    mu3 = (q1 - q2) * half % p
    print(f"Part 1: identities modulo p = {p}, pseudo-random y0, c1, lam, q1, q2, mu2")

    def const(c: int) -> LPoly:
        return LPoly.const(p, c)

    # (xi, rho) and (u, v) both live in slots (0, 1).
    xi, rho = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    uu, vv = xi + rho * (y0 + 1) + (c1 + lam), xi + rho * (y0 - 1) + (c1 - lam)
    big_u, big_v = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    t_uv = big_u * big_v * (big_u - big_v) * half - big_u * big_v * lam - big_u * (q1 * half) + big_v * (q2 * half)
    t = t_uv.subs(uu, vv)
    lin = rho * y0 + c1
    q0 = rho * lin * lin + lin * (delta * half) - rho * (rho + lam) ** 2 - (rho + lam) * (s * half)
    check("1.1 t = rho xi^2 + xi (2 y0 rho^2 + 2 c1 rho + delta/2) + q0(rho)",
          t == rho * xi * xi + xi * (rho * rho * (2 * y0) + rho * (2 * c1) + delta * half) + q0)
    q0_0 = (delta * half * c1 - s * half * lam) % p
    dq0_0 = (c1 * c1 + delta * half * y0 - lam * lam - s * half) % p
    check("1.1 q0(0) = delta c1 / 2 - s lam / 2 and q0'(0) = c1^2 + delta y0 / 2 - lam^2 - s / 2",
          q0.terms.get((0, 0), 0) == q0_0 and q0.terms.get((0, 1), 0) == dq0_0)

    # 1.2 the Jacobian constant
    ratios, same = set(), True
    for _ in range(3):
        a = LPoly(p, {(i, j): draw() for i in range(5) for j in range(5 - i)})
        b = LPoly(p, {(i, j): draw() for i in range(4) for j in range(4 - i)})
        lhs = jac(a, b).subs(uu, vv)  # J_(u,v)(a, b), rewritten in (xi, rho)
        rhs = jac(a.subs(uu, vv), b.subs(uu, vv))  # J_(xi,rho)
        mono = next(iter(rhs.terms))
        r = lhs.terms.get(mono, 0) * pow(rhs.terms[mono], -1, p) % p
        ratios.add(r)
        same = same and lhs == rhs * r
    (r,) = ratios if len(ratios) == 1 else (None,)
    print(f"     J_(u,v)(a, b) / J_(xi,rho)(a, b) on three random pairs: {sorted(ratrec(x, p) for x in ratios)}")
    check("1.2 J_(u,v)(a, b) = c J_(xi,rho)(a, b) with one constant c for all pairs, and c = -1/2",
          same and r is not None and r == (-half) % p)

    # 1.3 chart B
    th, eta = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    inv_th = LPoly.mono(p, -1, 0)

    def chart_b(f: LPoly, m3: int) -> LPoly:
        return f.subs(inv_th, th ** 3 * eta + th * th * mu2 + th * m3)

    t_b = chart_b(t, mu3)
    check("1.3 with mu3 = (q1 - q2)/2, t is a polynomial in (th, eta)", min(a for a, _ in t_b.terms) >= 0)
    t_bad = chart_b(t, mu3 + 1)
    low = min(a for a, _ in t_bad.terms)
    check("1.3 with mu3 + 1 instead, t has a term th^(-1) (coefficient mu3' - (q1 - q2)/2 = 1) and nothing lower",
          low == -1 and t_bad.slice0(-1) == const(1))
    check("1.3 t(th = 0) = mu2 + 2 c1 mu3 + q0(0)", t_b.slice0(0) == const(mu2 + 2 * c1 * mu3 + q0_0))
    eta_star = -(2 * c1 * mu2 + 2 * y0 * mu3 * mu3 + dq0_0 * mu3) % p
    check("1.3 the coefficient of th is eta - eta*, eta* = -(2 c1 mu2 + 2 y0 mu3^2 + q0'(0) mu3)",
          t_b.slice0(1) == eta - eta_star)

    # 1.4 the 2-form
    a1 = rho
    a2 = xi * rho
    a3 = xi * xi * rho - xi * mu3
    a4 = xi ** 3 * rho - xi * xi * mu3 - xi * mu2
    images = [chart_b(f, mu3) for f in (a1, a2, a3, a4)]
    check("1.4 in chart B: a2 = th^2 eta + mu2 th + mu3, a3 = th eta + mu2, a4 = eta",
          images[1] == th * th * eta + th * mu2 + mu3 and images[2] == th * eta + mu2 and images[3] == eta)
    pairs = [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3), (0, 2)]
    fs = (a1, a2, a3, a4)
    ok = all(chart_b(jac(fs[i], fs[j]), mu3) == -(inv_th * jac(images[i], images[j])) for i, j in pairs)
    check("1.4 J_(xi,rho)(a_i, a_j) = -(1/th) J_(th,eta)(a_i, a_j) for the six pairs of a1 = rho, a2, a3, a4"
          " (d xi ^ d rho = -th d th ^ d eta)", ok)

    # 1.5 the polynomials N
    for e in range(1, 5):
        coeffs = [draw() for _ in range(e)] + [1]
        c = draw()

        def poly_at(z: LPoly, cs: list[int] = coeffs) -> LPoly:
            out = LPoly(p)
            for k in reversed(cs):
                out = out * z + k
            return out

        big_n = xi * poly_at(a4) - c
        top = max(i + j for i, j in big_n.terms)
        check(f"1.5 e = {e}: N = xi P(a4) - c is (P(eta) - c th) / th in chart B; N(0, rho) = -c; "
              f"top form xi^{3 * e + 1} rho^{e}; e i >= (3e+1) j on every monomial",
              chart_b(big_n, mu3) == (poly_at(eta) - th * c) * inv_th
              and LPoly(p, {m: v for m, v in big_n.terms.items() if m[0] == 0}) == const(-c)
              and top == 4 * e + 1
              and {m: v for m, v in big_n.terms.items() if m[0] + m[1] == top} == {(3 * e + 1, e): 1}
              and all(e * i >= (3 * e + 1) * j for i, j in big_n.terms))


# ============================================================ Part 2: the shape branch against the normal form

def roots_for(e: int, primes: int, with_zero: bool = False) -> list:
    """(p, y0) as genus_one_family.part_b takes them: the first primes above 2e9 with a nonzero root.
    With with_zero, (p, y0, whether 0 is a root)."""
    alpha = Fraction(-4 * e, 3) - 1
    ints = primitive(period_polynomial(3 * e + 1, alpha, alpha))
    out, p = [], 2_000_000_000
    while len(out) < primes:
        p += 1
        if not is_prime(p):
            continue
        roots = roots_mod_p(ints, p)
        nonzero = [r for r in roots if r and r < p - r]
        if nonzero:
            out.append((p, nonzero[0], 0 in roots) if with_zero else (p, nonzero[0]))
    return out


def truncated_shape_branch(solver: Solver, w_max: int) -> tuple[dict | None, int | None, list[str]]:
    """The Solver's shape branch (same linear algebra as Solver.shape_branch), stopped after weight w_max."""
    p, values, trail, k1 = solver.p, dict(solver.lead), [], None
    for k in range(1, w_max + 1):
        theta = Model(solver.ring, solver.e, solver.y0, values).h(values).a[k] if k1 else [0] * (solver.m + 1)
        names = solver.unknowns.get(k, [])
        rows = solver.conditions(k)
        matrix = [[solver.columns[name][i] for name in names] for i in range(rows)]
        consistent, rank, particular, kernel = solve_mod(matrix, [-theta[i] % p for i in range(rows)], p)
        trail.append(f"k={k}: {len(names)} unknowns, {rows} conditions, rank {rank}, kernel {len(kernel)}")
        if not consistent or (kernel and (k1 or len(kernel) > 1)):
            return None, k1, trail
        for name, v in zip(names, particular):
            if v:
                values[name] = v
        if kernel:
            for name, v in zip(names, kernel[0]):
                if v:
                    values[name] = (values.get(name, 0) + v) % p
            k1 = k
    return values, k1, trail


def plane_g_t(e: int, p: int, values: dict) -> tuple[LPoly, LPoly]:
    """g = sum x_ijd t^d B_ij and t as polynomials in (u, v) modulo p (B_ij as in plane_model.py)."""
    half = pow(2, -1, p)
    lam, q1, q2 = (values.get(k, 0) for k in ("lam", "q1", "q2"))
    u, v = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    big_x = u * v
    big_y = (big_x * (u + v) - u * q1 - v * q2) * half
    t = big_x * (u - v) * half - big_x * lam - u * (q1 * half) + v * (q2 * half)
    a2 = lam * lam - q1 - q2
    phi = {1: u - lam, 2: v + lam}
    xs = {1: phi[1] * phi[1] - a2 - big_x - q1, 2: phi[2] * phi[2] - a2 - big_x - q2}
    ys = {1: (t + lam * q1) - phi[1] * (xs[1] - q1), 2: -(t + lam * q2) - phi[2] * (xs[2] - q2)}
    powers: dict[tuple, list[LPoly]] = {}

    def basis(kind: str, i: int, j: int) -> LPoly:
        if j == 1:
            return phi[i]
        x, y = (xs[i], ys[i]) if kind == "P" else (big_x, big_y)
        key = (kind, i)
        a, b = (j // 2, 0) if j % 2 == 0 else ((j - 3) // 2, 1)
        pw = powers.setdefault(key, [LPoly.const(p, 1)])
        while len(pw) <= a:
            pw.append(pw[-1] * x)
        return pw[a] * y if b else pw[a]

    t_powers = [LPoly.const(p, 1)]
    g = LPoly(p)
    for name, value in values.items():
        if not (isinstance(name, tuple) and isinstance(name[0], tuple)) or not value:
            continue
        (kind, i, j), d = name
        while len(t_powers) <= d:
            t_powers.append(t_powers[-1] * t)
        g = g + t_powers[d] * basis(kind, i, j) * value
    return g, t


def part2_one(e: int, p: int, y0: int) -> None:
    nu, m, big_k = 4 * e, 3 * e + 1, 4 * e + 1
    w_max = 4 if e % 3 == 2 else 3
    print(f"  e = {e}, p = {p}, y0 = {y0}: shape branch through weight {w_max}")
    solver = Solver(e, p, y0, w_max)
    check(f"e = {e}, p = {p}: the weight-0 system has a one-dimensional kernel with h_m0 != 0",
          solver.lead_kernel == 1 and bool(solver.lead))
    values, k1, trail = truncated_shape_branch(solver, w_max)
    for line in trail:
        print("      " + line)
    k1_expected = 2 if e % 3 == 1 else 1
    check(f"e = {e}, p = {p}: the branch has its one free parameter at k1 = {k1_expected} and a unique solution "
          f"at the other weights <= {w_max}", values is not None and k1 == k1_expected)
    if values is None:
        return
    h_model = Model(solver.ring, e, y0, values).h(values)
    check(f"e = {e}, p = {p}: in Model, h^(0) = w^m and the conditions of Lemma 6 hold at every weight <= {w_max}",
          h_model.a[0] == [0] * m + [1]
          and all(not any(h_model.a[k][:solver.conditions(k)]) for k in range(1, w_max + 1)))
    lam, c1, q1, q2 = (values.get(k, 0) for k in ("lam", "c1", "q1", "q2"))
    print(f"      solution: lam = {sym(lam, p)}, c1 = {sym(c1, p)}, q1 = {sym(q1, p)}, q2 = {sym(q2, p)}  (mod p)")
    used = sorted((nu - n[0][2] - 3 * n[1], n) for n in values if isinstance(n, tuple) and values[n])
    print("      nonzero x_ijd by weight: " + ", ".join(
        f"{k}: {sum(1 for w, _ in used if w == k)}" for k in range(w_max + 1)))

    g, t = plane_g_t(e, p, values)
    big_h = -jac(g, t)
    xi, rho = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    uu, vv = xi + rho * (y0 + 1) + (c1 + lam), xi + rho * (y0 - 1) + (c1 - lam)
    hs = big_h.subs(uu, vv)
    half = pow(2, -1, p)
    check(f"e = {e}, p = {p}: H has degree K = {big_k} in (u, v), and in (xi, rho) H = (1/2) J_(xi,rho)(g, t)",
          max(i + j for i, j in big_h.terms) == big_k and hs == jac(g.subs(uu, vv), t.subs(uu, vv)) * half)

    # Truncation: unknowns of weight w_max + 1 change only coefficients of weight >= w_max + 1.
    later = [k for k, names in unknowns_by_weight(e).items() if k > w_max and names]
    if not later:
        check(f"e = {e}, p = {p}: no unknown has weight > {w_max}, so g above is the whole partner (nothing truncated)", True)
    else:
        k_next = min(later)
        draw = Draw(p, 31415 + e)
        extra = dict(values)
        for name in unknowns_by_weight(e)[k_next]:
            extra[name] = draw()
        g2, t2 = plane_g_t(e, p, extra)
        diff = (-jac(g2, t2)).subs(uu, vv) - hs
        check(f"e = {e}, p = {p}: pseudo-random unknowns of weight {k_next} change no coefficient of weight <= {w_max}"
              f" (and do change one of weight {k_next})",
              all(big_k - i - j > w_max for i, j in diff.terms) and any(big_k - i - j == k_next for i, j in diff.terms))

    def coef(i: int, j: int) -> int:
        return hs.terms.get((i, j), 0)

    by_weight = {k: sorted((i, j) for i, j in hs.terms if big_k - i - j == k) for k in range(w_max + 1)}
    for k in range(w_max + 1):
        print(f"      weight {k}: nonzero h_ij at (i, j) = {by_weight[k]}")
    a = coef(m, e)
    inv_a = pow(a, -1, p) if a else 0
    mu3 = (q1 - q2) * half % p
    print(f"      a = h_(m,e) = {sym(a, p)}; mu3 = (q1 - q2)/2 = {sym(mu3, p)}")
    check(f"(a) e = {e}, p = {p}: a = h_({m},{e}) != 0 is the only nonzero coefficient with i + j = K",
          a != 0 and by_weight[0] == [(m, e)])

    check(f"(b) e = {e}, p = {p}: every coefficient of weight 1 (i + j = K - 1) is 0", by_weight[1] == [])
    xi0, rho0 = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    h0 = big_h.subs(xi0 + rho0 * (y0 + 1), xi0 + rho0 * (y0 - 1))
    a0 = h0.terms.get((m, e), 0)
    if a0:
        s1 = -h0.terms.get((m - 1, e), 0) * pow(m * a0, -1, p) % p
        s2 = -h0.terms.get((m, e - 1), 0) * pow(e * a0, -1, p) % p
        want1 = (c1 - y0 * lam) % p
        print(f"      unshifted (xi0, rho0): s1 = {sym(s1, p)}, c1 - y0 lam = {sym(want1, p)}; s2 = {sym(s2, p)}, lam = {sym(lam, p)}")
        check(f"(b') e = {e}, p = {p}: in the unshifted coordinates the weight-1 terms are the shifts s1 = c1 - y0 lam, "
              "s2 = lam", s1 == want1 and s2 == lam % p and a0 == a)
    else:
        check(f"(b') e = {e}, p = {p}: h0_(m,e) != 0 in the unshifted coordinates", False)

    h22 = coef(m - 1, e - 1)
    check(f"(c) e = {e}, p = {p}: weight 2 has only h_({m - 1},{e - 1}), and it equals -a e mu3"
          f" (mu3 {'!=' if mu3 else '='} 0)",
          set(by_weight[2]) <= {(m - 1, e - 1)} and h22 == (-a * e * mu3) % p)

    h3 = coef(m - 2, e - 1)
    mu2 = -h3 * pow(a * e, -1, p) % p if a else 0
    check(f"(d) e = {e}, p = {p}: weight 3 has only h_({m - 2},{e - 1}); mu2 := -h/(a e) = {sym(mu2, p)}"
          f" ({'nonzero' if mu2 else 'zero'})", set(by_weight[3]) <= {(m - 2, e - 1)})

    if w_max >= 4:
        p1 = coef(m - 3, e - 1) * inv_a % p
        h42 = coef(m - 2, e - 2) if e >= 2 else 0
        check(f"(e) e = {e}, p = {p}: weight 4 has only h_({m - 3},{e - 1}) and h_({m - 2},{e - 2}), "
              f"and h_({m - 2},{e - 2}) = a C(e,2) mu3^2",
              set(by_weight[4]) <= {(m - 3, e - 1), (m - 2, e - 2)} and h42 == a * comb(e, 2) * mu3 * mu3 % p)
        delta, s = (q2 - q1) % p, (q1 + q2) % p
        dq0_0 = (c1 * c1 + delta * half * y0 - lam * lam - s * half) % p
        eta_star = -(2 * c1 * mu2 + 2 * y0 * mu3 * mu3 + dq0_0 * mu3) % p
        den = -e * eta_star % p
        ratio = p1 * pow(den, -1, p) % p if den else None
        print(f"      P1 = h_({m - 3},{e - 1}) / a = {sym(p1, p)}; eta* = {sym(eta_star, p)}; "
              "P1 / (-e eta*) = " + ("undefined (eta* = 0)" if ratio is None
                                     else f"{sym(ratio, p)} (as a small rational: {ratrec(ratio, p)})"))


def part2(es: list[int], primes: int) -> None:
    print("Part 2: the shape branch of genus_one_family.Solver against the predicted normal form of H")
    for e in es:
        for p, y0 in roots_for(e, primes):
            part2_one(e, p, y0)


# ============================================================ Part 3: the symmetric root y0 = 0

def odd_sector(solver: Solver, k: int) -> tuple[int, int, int, bool]:
    """(tau-odd columns, even rows, rank, odd columns vanish on the odd rows) at weight k,
    built exactly as in Solver.tau_check, part (b)."""
    p = solver.p
    odd_columns, seen = [], set()
    for name in solver.unknowns.get(k, []):
        if name in seen:
            continue
        image, sign = solver.tau(name)
        seen |= {name, image}
        if image == name:
            if sign == -1:
                odd_columns.append(solver.columns[name])
        else:
            odd_columns.append([(x - sign * y) % p for x, y in zip(solver.columns[name], solver.columns[image])])
    rows = [i for i in range(solver.conditions(k)) if i % 2 == 0]
    clean = all(col[i] == 0 for col in odd_columns for i in range(1, solver.m, 2))
    rank = solve_mod([[col[i] for col in odd_columns] for i in rows], [0] * len(rows), p)[1] if odd_columns else 0
    return len(odd_columns), len(rows), rank, clean


def part3(es: list[int]) -> None:
    print("Part 3: the symmetric root y0 = 0 (even e): the tau-odd unknowns of weights 1 and 2")
    p = next_prime(2**61)
    draw = Draw(p, 777)
    lam, s = draw(), draw()
    half = pow(2, -1, p)
    xi, rho = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    big_u, big_v = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    q1 = q2 = s * half % p
    t_uv = big_u * big_v * (big_u - big_v) * half - big_u * big_v * lam - big_u * (q1 * half) + big_v * (q2 * half)
    t = t_uv.subs(xi + rho + lam, xi - rho - lam)  # y0 = c1 = 0
    check("3.0 with y0 = c1 = 0 and q1 = q2 (delta = 0), lam and s pseudo-random, t(xi, rho) is even in xi",
          all(i % 2 == 0 for i, _ in t.terms))
    for e in es:
        nu = 4 * e
        for p, _y0, zero_root in roots_for(e, 2, with_zero=True):
            if not zero_root:
                check(f"e = {e}, p = {p}: y0 = 0 is a root of Pi_0", False)
                continue
            solver = Solver(e, p, 0, 2)
            if not solver.lead:
                check(f"e = {e}, p = {p}, y0 = 0: the weight-0 system has a one-dimensional kernel with h_m0 != 0", False)
                continue
            cells, bad = [], []
            for k in range(1, nu):
                n_odd, n_rows, rank, clean = odd_sector(solver, k)
                if k <= 2:
                    cells.append(f"k={k}: {n_odd} odd columns, {n_rows} even rows, rank {rank}, "
                                 f"odd columns zero on odd rows: {clean}")
                if rank < n_odd or not clean:
                    bad.append(k)
            print(f"  e = {e}, p = {p}, y0 = 0: " + "; ".join(cells))
            print(f"      weights k < nu = {nu} where the odd sector is not injective on the even rows (or not clean): {bad}")
            ok = all(r == n and c for n, _rows, r, c in (odd_sector(solver, 1), odd_sector(solver, 2)))
            check(f"e = {e}, p = {p}, y0 = 0: the odd sector is injective at k = 1 and k = 2 (so c1 = 0 and q1 = q2)", ok)


# ============================================================ Part 4: a recursion lemma

def part4(top: int) -> None:
    print(f"Part 4: 3 (y^2 - 1) A' - 2 n y A = y^c has no polynomial solution of degree <= n + 1 (n <= {top}, c even)")
    failures = []
    for n in range(1, top + 1):
        size = n + 2  # a_0 .. a_(n+1)
        evens = list(range(0, n + 2, 2))
        # rows: coefficients of y^0 .. y^(n+2); columns: a_0 .. a_(n+1), then the right-hand sides y^c
        matrix = [[Fraction(0)] * (size + len(evens)) for _ in range(n + 3)]
        for ell in range(size):
            matrix[ell + 1][ell] += 3 * ell - 2 * n  # L(y^l) = (3l - 2n) y^(l+1) - 3l y^(l-1)
            if ell:
                matrix[ell - 1][ell] -= 3 * ell
        for idx, c in enumerate(evens):
            matrix[c][size + idx] = Fraction(1)
        rows, pivots = row_reduce(matrix)
        rank = sum(1 for col in pivots if col < size)
        for idx, c in enumerate(evens):
            # y^c is in the image iff its column vanishes on the rows whose L-part reduced to 0
            if all(rows[r][size + idx] == 0 for r in range(rank, n + 3)):
                failures.append((n, c))
    check(f"4.1 for every n <= {top} and every even c <= n + 1, the equation has no solution (exact linear algebra over Q)"
          + (f"; solvable for (n, c) = {failures[:6]}" if failures else ""), not failures)
    p = next_prime(2**61)
    draw = Draw(p, 4242)
    xi, rho = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    t3 = rho * (xi * xi - rho * rho)
    ok = True
    for n in (1, 2, 5, 9):
        a = [draw() for _ in range(n + 2)]
        g = LPoly(p, {(ell, n - ell): c for ell, c in enumerate(a)})  # rho^n A(xi / rho), a Laurent form if deg A = n + 1
        b = [0] * (n + 3)
        for ell, c in enumerate(a):
            b[ell + 1] += (3 * ell - 2 * n) * c
            if ell:
                b[ell - 1] -= 3 * ell * c
        ok = ok and jac(g, t3) == LPoly(p, {(k, n + 1 - k): c for k, c in enumerate(b)})
    check("4.2 J_(xi,rho)(rho^n A(xi/rho), rho^3 ((xi/rho)^2 - 1)) = rho^(n+1) [3 (y^2 - 1) A' - 2 n y A](xi/rho), "
          "random A of degree n + 1, n = 1, 2, 5, 9", ok)


# ============================================================ Part 5: period polynomials

PolyQ = list[Fraction]


def moments_with_base(a0: Fraction, top: int) -> tuple[list[Fraction], list[Fraction]]:
    """l_(a0)(Y^j) (l_(a0)(1) = 1, kernel of (Y^2-1) G' + 2(a0+1) Y G) and l_(a0+1)(Y^j) := l_(a0)((Y^2-1) Y^j)."""
    mom = [Fraction(1), Fraction(0)]
    for j in range(1, top + 2):
        den = j + 2 * a0 + 2
        assert den != 0, "the moment recursion breaks"
        mom.append(j * mom[j - 1] / den)
    upper = [mom[j + 2] - mom[j] for j in range(top + 1)]
    return mom[:top + 1], upper


def pi_poly(c: int, mom: list[Fraction]) -> PolyQ:
    """Pi_c(y) = l((Y - y)^c) as coefficients in y, lowest first."""
    return [Fraction(comb(c, i)) * (-1) ** (c - i) * mom[i] for i in range(c + 1)][::-1]


def padd(*ps: PolyQ) -> PolyQ:
    out = [Fraction(0)] * max(len(q) for q in ps)
    for q in ps:
        for i, x in enumerate(q):
            out[i] += x
    return out


def pscale(q: PolyQ, c: Fraction | int) -> PolyQ:
    return [x * c for x in q]


def pshift(q: PolyQ, k: int = 1) -> PolyQ:
    return [Fraction(0)] * k + q


def pzero(q: PolyQ) -> bool:
    return all(x == 0 for x in q)


def peval_mod(q: PolyQ, y: int, p: int) -> int:
    return sum(x.numerator * pow(x.denominator, -1, p) * pow(y, i, p) for i, x in enumerate(q)) % p


def weight3_kernel(e: int, p: int, y0: int) -> int:
    solver = Solver(e, p, y0, 3)
    names = solver.unknowns.get(3, [])
    rows = solver.conditions(3)
    matrix = [[solver.columns[name][i] for name in names] for i in range(rows)]
    return len(names) - solve_mod(matrix, [0] * rows, p)[1]


def part5(es: list[int], solver_es: list[int]) -> None:
    print("Part 5: identities between period polynomials (exact over Q)")
    for e in es:
        nu, m = 4 * e, 3 * e + 1
        a0 = Fraction(-nu, 3) - 1
        a = a0 + 1
        mom0, mom1 = moments_with_base(a0, m + 2)
        # l_(a0+1) must kill (Y^2-1) G' + 2(a+1) Y G, i.e. (j + 2a + 2) Y^(j+1) - j Y^(j-1)
        kills = all((j + 2 * a + 2) * mom1[j + 1] - j * (mom1[j - 1] if j else 0) == 0 for j in range(m + 1))
        pm_a0, pm1_a0 = pi_poly(m, mom0), pi_poly(m - 1, mom0)
        pm2_a = pi_poly(m - 2, mom1)
        lhs = pscale(pm2_a, m - 1)
        rhs = pscale(padd(pm_a0, pshift(pm1_a0)), -2 * a)
        c = m - 1
        three = padd(pscale(pi_poly(c + 1, mom0), c + 2 * a0 + 2), pscale(pshift(pi_poly(c, mom0)), 2 * (c + a0 + 1)),
                     pscale(padd(pshift(pi_poly(c - 1, mom0), 2), pscale(pi_poly(c - 1, mom0), -1)), c))
        print(f"  e = {e}: a0 = {a0}, a = a0 + 1 = {a}; l_a(1) = l_a0(Y^2 - 1) = {mom1[0]}")
        check(f"5 e = {e}: l_(a0+1) defined by l_(a0+1)(f) = l_a0((Y^2-1) f) kills (Y^2-1) G' + 2(a+1) Y G (deg G <= {m}), "
              "and l_(a0+1)(1) != 0", kills and mom1[0] != 0)
        check(f"5 e = {e}: (m-1) Pi_(m-2)(y; a) = -2a [Pi_m(y; a-1) + y Pi_(m-1)(y; a-1)]", pzero(padd(lhs, pscale(rhs, -1))))
        check(f"5 e = {e}: (c + 2a0 + 2) Pi_(c+1) + 2y (c + a0 + 1) Pi_c + c (y^2 - 1) Pi_(c-1) = 0 at a0, c = m - 1",
              pzero(three))
        check(f"5 e = {e}: Pi_m(y; a0) is proportional to the Pi_0 of genus_one_family (period_polynomial(m, a0, a0))",
              proportional(trim_q(pm_a0), period_polynomial(m, a0, a0)))
    for e in solver_es:
        nu, m = 4 * e, 3 * e + 1
        a0 = Fraction(-nu, 3) - 1
        mom0, mom1 = moments_with_base(a0, m + 2)
        pm2_a, pm1_a0 = pi_poly(m - 2, mom1), pi_poly(m - 1, mom0)
        for p, y0, zero_root in roots_for(e, 2, with_zero=True):
            points = ([0] if zero_root else []) + [y0]
            for y in points:
                dim = weight3_kernel(e, p, y)
                v = peval_mod(pm2_a, y, p)
                w = (-2 * (a0 + 1) / (m - 1))
                w_mod = w.numerator * pow(w.denominator, -1, p) % p
                rel = (v - w_mod * y * peval_mod(pm1_a0, y, p)) % p == 0
                want = 1 if y == 0 else 0
                print(f"  e = {e}, p = {p}, y0 = {y}: kernel of M_3 = {dim}; Pi_(m-2)(y0; a0+1) = {sym(v, p)} (mod p)")
                check(f"5 e = {e}, p = {p}, y0 = {y}: M_3 has kernel {want}; kernel != 0 exactly when Pi_(m-2)(y0; a0+1) = 0; "
                      "Pi_(m-2)(y0; a0+1) = -(2a/(m-1)) y0 Pi_(m-1)(y0; a0)",
                      dim == want and (dim > 0) == (v == 0) and rel)


def trim_q(q: PolyQ) -> PolyQ:
    q = list(q)
    while q and q[-1] == 0:
        q.pop()
    return q


# ============================================================ Part 6: the class of a 2-form (an earlier argument)

def part6() -> None:
    p = next_prime(2**61)
    draw = Draw(p, 20261202)
    _y0, _c1, _lam, q1, q2, mu2 = (draw() for _ in range(6))
    mu3 = (q1 - q2) * pow(2, -1, p) % p
    print("Part 6: Cl(F) = res_xi [ M(1/xi, -mu3 xi^2 - mu2 xi) (-2 mu3 xi - mu2) ], M = -int_0^th th F(chart B) (Part 1 parameters)")
    xi, rho = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1)
    th, eta, inv_th = LPoly.mono(p, 1, 0), LPoly.mono(p, 0, 1), LPoly.mono(p, -1, 0)
    a1 = rho
    a2 = xi * rho
    a3 = xi * (a2 - mu3)
    a4 = xi * (a3 - mu2)
    one = LPoly.const(p, 1)

    def chart_b(f: LPoly) -> LPoly:
        return f.subs(inv_th, th ** 3 * eta + th * th * mu2 + th * mu3)

    def cl(f: LPoly) -> tuple[int | None, LPoly]:
        phi = th * chart_b(f)
        if any(i < 0 or j < 0 for i, j in phi.terms):
            return None, phi
        big_m = LPoly(p, {(i + 1, j): -c * pow(i + 1, -1, p) for (i, j), c in phi.terms.items()})
        on_line = big_m.subs(inv_th, xi * xi * (-mu3) - xi * mu2)  # slot 0 is xi here
        return (on_line * (xi * (-2 * mu3) - mu2)).terms.get((-1, 0), 0), phi

    def random_in_a(degree: int) -> LPoly:
        out = LPoly(p)
        powers = [[one] for _ in range(4)]
        gens = (a1, a2, a3, a4)
        for i in range(degree + 1):
            for j in range(degree + 1 - i):
                for k in range(degree + 1 - i - j):
                    for ell in range(degree + 1 - i - j - k):
                        term = one * draw()
                        for idx, ex in enumerate((i, j, k, ell)):
                            while len(powers[idx]) <= ex:
                                powers[idx].append(powers[idx][-1] * gens[idx])
                            term = term * powers[idx][ex]
                        out = out + term
        return out

    results = []
    for _ in range(6):
        g, t = random_in_a(3), random_in_a(3)
        value, _phi = cl(jac(g, t))
        results.append(value)
    print(f"     Cl(J(g, t)) for six random pairs g, t of degree <= 3 in a1..a4: {results}")
    check("6(i) for six random pairs g, t in a1..a4 (degree <= 3), Phi of F = J_(xi,rho)(g, t) is a polynomial and Cl(F) = 0",
          all(v == 0 for v in results))

    c_one, _ = cl(one)
    sign = 1 if c_one == mu3 else -1 if c_one == (-mu3) % p else 0
    print(f"     Cl(1) = {sym(c_one, p) if c_one is not None else 'Phi not polynomial'}; mu3 = {sym(mu3, p)}; "
          f"sign {'+' if sign == 1 else '-' if sign == -1 else '? (neither +mu3 nor -mu3)'}")
    ok = sign != 0
    for e in range(1, 5):
        coeffs = [draw() for _ in range(e)] + [1]
        c = draw()
        pa = LPoly(p)
        for k in reversed(coeffs):
            pa = pa * a4 + k
        value, _ = cl(xi * pa - c)
        want = sign * (mu2 * coeffs[0] - c * mu3) % p
        print(f"     e = {e}: Cl(xi P(a4) - c) = {sym(value, p) if value is not None else 'Phi not polynomial'}; "
              f"mu2 P(0) - c mu3 = {sym(mu2 * coeffs[0] - c * mu3, p)}")
        ok = ok and value is not None and value == want
    check("6(ii) Cl(1) = s mu3 and Cl(xi P(a4) - c) = s (mu2 P(0) - c mu3) with one sign s, P monic of degree 1..4", ok)

    t_bad = xi ** 5 * rho + xi
    for trial in range(2):
        g = random_in_a(2)
        value, phi = cl(jac(g, t_bad))
        low = min(i for i, _ in phi.terms)
        print(f"     6(iii) trial {trial + 1}: F = J(g, xi^5 rho + xi), g of degree <= 2 in the a's: "
              + (f"Phi is not a polynomial (lowest power of th: {low})" if value is None else f"Phi polynomial, Cl(F) = {sym(value, p)}"))
    value, phi = cl(jac(a4, t_bad))
    print("     6(iii) g = a4: " + (f"Phi is not a polynomial (lowest power of th: {min(i for i, _ in phi.terms)})"
                                   if value is None else f"Phi polynomial, Cl(F) = {sym(value, p)}"))


# ============================================================ Part 7: the symmetric root, weight 2 (Proposition 6.6, step (3))

def t_op(a: PolyQ, n: int) -> PolyQ:
    """3 (y^2 - 1) A' - 2 n y A, coefficients lowest first."""
    out = [Fraction(0)] * (len(a) + 1)
    for ell, c in enumerate(a):
        out[ell + 1] += (3 * ell - 2 * n) * c
        if ell:
            out[ell - 1] -= 3 * ell * c
    return out


def part7(top: int) -> None:
    """At y0 = 0 (e even, m odd), with a = 1: Q0 is the even polynomial with 3 (y^2 - 1) Q0' - 2 nu y Q0 = 2 y^m.

    The weight-2 equation (step (3) of the proof of Proposition 6.6) is T(A2) = -mu3 E, T = 3 (y^2 - 1) d/dy - 2 (nu - 2) y,
    E = 2 e y^(m-1) + nu Q0 - y Q0'. Checked: E = T(Q0') / 2 - (e + 1) y^(m-1). So E is in the image of T
    only up to the even power y^(m-1), which is not in the image (Part 4): the coefficient e + 1 is the obstruction.
    Not a mirror of the proof: the obstruction is also computed by the upward recursion on the odd coefficients
    of A (a_1 = -eps_0 / 3, a_(l+1) = ((3 (l - 1) - 2 n) a_(l-1) - eps_l) / (3 (l + 1))), which must end with a_m = 0.
    """
    print(f"Part 7: y0 = 0, weight 2: E = 2 e y^(m-1) + nu Q0 - y Q0' is T(Q0')/2 - (e + 1) y^(m-1) (exact, even e <= {top})")
    bad_identity, bad_obstruction = [], []
    for e in range(2, top + 1, 2):
        if e % 3 == 0:
            continue
        nu, m = 4 * e, 3 * e + 1
        q0 = [Fraction(0)] * m  # degrees 0 .. 3e
        q0[3 * e] = Fraction(2, e)
        for i in range(3 * e - 2, -1, -2):
            q0[i] = 3 * (i + 2) * q0[i + 2] / (3 * i - 2 * nu)
        ode = t_op(q0, nu)
        ok = all(c == (2 if ell == m else 0) for ell, c in enumerate(ode))
        dq0 = [ell * c for ell, c in enumerate(q0)][1:]
        big_e = padd(pscale(q0, nu), pscale(pshift(dq0), -1))  # nu Q0 - y Q0'
        big_e[m - 1] += 2 * e
        rhs = pscale(t_op(dq0, nu - 2), Fraction(1, 2))
        rhs[m - 1] -= e + 1
        if not ok or not pzero(padd(big_e, pscale(rhs, -1))):
            bad_identity.append(e)
        n, a_prev = nu - 2, -big_e[0] / 3  # a_1
        for ell in range(2, m, 2):
            a_prev = ((3 * (ell - 1) - 2 * n) * a_prev - big_e[ell]) / (3 * (ell + 1))  # a_(ell+1)
        if a_prev != Fraction(e + 1, 3 * m):
            bad_obstruction.append(e)
    check("7.1 Q0 solves its equation and E = T(Q0')/2 - (e + 1) y^(m-1)"
          + (f"; fails for e = {bad_identity[:6]}" if bad_identity else ""), not bad_identity)
    check("7.2 the upward recursion for T(A) = E ends with a_m = (e + 1)/(3 m) != 0, so E is not in the image"
          + (f"; fails for e = {bad_obstruction[:6]}" if bad_obstruction else ""), not bad_obstruction)


# ============================================================ Part 8: the weight-1 residues for e = 1 mod 3 (Proposition 6.9)

def residue_poly(m: int, n: int, j: int, sign: int) -> PolyQ:
    """Res_{y = sign} (y - y0)^m y^j (y^2 - 1)^(-n-2) dy as a polynomial in y0 (lowest first).

    With s = y - sign it is the coefficient of s^(n+1) in (sign - y0 + s)^m (sign + s)^j (2 sign + s)^(-n-2).
    """
    out = [Fraction(0)] * (m + 1)
    for k in range(n + 2):
        ck = Fraction((-1) ** k * comb(n + 1 + k, k)) * Fraction(2 * sign) ** (-(n + 2) - k)  # C(-n-2, k) (2 sign)^(-n-2-k)
        for i in range(min(j, n + 1 - k) + 1):
            t = n + 1 - k - i
            if t > m:
                continue
            c = ck * comb(j, i) * sign ** (j - i) * comb(m, t)
            for q in range(m - t + 1):  # (sign - y0)^(m - t)
                out[q] += c * comb(m - t, q) * (-1) ** q * Fraction(sign) ** (m - t - q)
    return out


def pmul(a: PolyQ, b: PolyQ) -> PolyQ:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def part8(top: int) -> None:
    """D1 = I_+(0) I_-(1) - I_+(1) I_-(0) is a nonzero constant times (y0^2 - 1)^((5e+1)/3), for e = 1 mod 3.

    Not a mirror of the proof (divisibility plus a degree count): D1 is expanded as a polynomial over Q and compared
    coefficient by coefficient with the binomial expansion of the power.
    """
    print(f"Part 8: e = 1 mod 3, weight 1: D1(y0) = kappa (y0^2 - 1)^((5e+1)/3), kappa != 0 (exact, e <= {top})")
    bad = []
    for e in range(1, top + 1, 3):
        m, n = 3 * e + 1, (4 * e - 1) // 3
        ip0, ip1 = residue_poly(m, n, 0, 1), residue_poly(m, n, 1, 1)
        im0, im1 = residue_poly(m, n, 0, -1), residue_poly(m, n, 1, -1)
        d1 = trim_q(padd(pmul(ip0, im1), pscale(pmul(ip1, im0), -1)))
        power = (5 * e + 1) // 3
        kappa = d1[-1] if d1 else Fraction(0)
        want = [Fraction(0)] * (2 * power + 1)
        for i in range(power + 1):
            want[2 * i] = kappa * comb(power, i) * (-1) ** (power - i)
        if kappa == 0 or len(d1) != 2 * power + 1 or d1 != want:
            bad.append(e)
    check("8 D1 equals kappa (y0^2 - 1)^((5e+1)/3) with kappa != 0" + (f"; fails for e = {bad[:6]}" if bad else ""), not bad)


PART3_DEFAULT = [2, 4, 8, 10, 14, 16]


def main() -> int:
    es = [int(x) for x in sys.argv[1:]]
    assert all(e % 3 for e in es), "e must not be divisible by 3"
    part1()
    part2(es or [1, 2, 4, 5], primes=2)
    part3([e for e in es if e % 2 == 0] if es else PART3_DEFAULT)
    part4(60)
    part5([1, 2, 4, 5, 7, 8, 10], [4, 10])
    part6()
    part7(100)
    part8(31)
    return check.summary()


if __name__ == "__main__":
    raise SystemExit(main())
