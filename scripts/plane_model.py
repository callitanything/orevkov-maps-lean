"""A Weierstrass model of the elliptic surface of paper II and its coordinates on the plane.

Paper II is R. Adachi, "An elliptic obstruction for Orevkov maps with the data S(e), e = 1 (mod 3)"
(S is a Fraktur S there). This script checks a model that paper II does not use; it does not check
the identities of paper II, Proposition 5.2, which are proved there without it. The rational
elliptic surface S_0 with the fibration t (paper II, Definition 4.1, (Cf1))

    Y^2 = F(X, t) := (t + lam X)^2 + X (X - q1)(X - q2),    P1 = (q1, t + lam q1),  P2 = (q2, -(t + lam q2))

minus the fiber at infinity and the three sections P1, P2 and O (the zero of the group law, at
infinity) is the plane, with coordinates u = phi1 + lam, v = phi2 - lam:

    X = u v,   Y = (u v (u + v) - q1 u - q2 v) / 2,   t = u v (u - v) / 2 - lam u v - q1 u / 2 + q2 v / 2.

The sections P1, P2, O are Sigma_1, Sigma_2, O of paper II, Definition 4.1; (u, v) are the
coordinates (zeta_1, zeta_2) of paper II, Proposition 5.2 (b), t is its equation (5.1), and lam is
lambda. The operator D = -J(., t) gives h = D g as in paper II, Definition 5.3.

Checked here, as identities of polynomials in Q[u, v, lam, q1, q2] (exact rational arithmetic):

  P1  the point lies on the surface; Y - t - lam X = v (u v - q2), Y + t + lam X = u (u v - q1);
      phi1 = (Y + T1) / (X - q1) = u - lam and phi2 = (Y - T2) / (X - q2) = v + lam
      (T_i = t + lam q_i; checked with the denominators cleared); X_u t_v - X_v t_u = -Y.
  P2  D = -J(., t), J(a, b) = a_u b_v - a_v b_u: -J(X, t) = Y and -J(Y, t) = F_X(X, t) / 2.
  P3  a basis B_ij, over C[t] and without the constant 1, of the functions with poles of order at
      most nu = d_D = 4e along P1 and P2 and e along O (the bound of paper II, (Cf3)), built with
      the addition formulas: the translates (X_i, Y_i) lie on the surface (and D X_i = Y_i,
      D Y_i = F_X(X_i) / 2); B_ij has total degree exactly j in (u, v) and is homogeneous of
      weight j for the weights u, v, lam: 1 and q1, q2: 2; for e = 4 and 5 and each n <= nu, the
      leading forms (lam = q1 = q2 = 0) of { t^d B_ij : j + 3d = n } are linearly independent.
  P4  with t3 = u v (u - v) / 2, u = rho (y + 1), v = rho (y - 1) and G^(y) = G(y + 1, y - 1),
      J(G, t3) = -(3/2) rho^(n+1) [(y^2 - 1) G^'(y) - (2n/3) y G^(y)] for every monomial G of
      degree n <= 16 (an identity in Q[rho, y]). This is paper II, Lemma 6.2 (a) with y_0 = 0,
      written in (zeta_1, zeta_2) by Lemma 5.5 (b).

  P5  (modulo a prime) agreement with the machinery of genus_one_family.py. Its Model does not
      evaluate at a point: it expands D B_ij as power series in (w, sigma) at the point
      (X, Y, t) = (u, y u, u), y = y0 + w + c1 sigma, of the surface with parameters
      (lam sigma, q1 sigma^2, q2 sigma^2). Here lam, q1, q2, c1, y0 are pseudo-random modulo p;
      the plane coordinates of that point are computed as series, u = (Y + t + lam X) / (X - q1),
      v = (Y - t - lam X) / (X - q2), and the polynomials X, Y, t and -J(B_ij, t) of P3 are
      evaluated there and compared with the series of the script, for e = 1, 2, 4 and every
      basis element. The script never forms B_ij itself (only D B_ij), so B_ij is compared only
      through D B_ij, that is, up to adding a function of t.

P5 is evidence about one reduction and the code, not a proof over Q; P1 to P4 are exact. In the
printed lines, "the proof draft" is the earlier write-up in which the basis B_ij was introduced;
paper II does not use it.

Run: python -I scripts/plane_model.py
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from genus_one_family import Model, Ring, Ser, basis_elements
from lib.checklog import Checks
from lib.exactlinalg import row_reduce
from lib.exactpoly import Poly
from lib.modp import is_prime

check = Checks()

NV = 5
IU, IV, ILAM, IQ1, IQ2 = range(NV)
U, V, LAM, Q1, Q2 = (Poly.var(NV, i) for i in range(NV))
WEIGHTS = (1, 1, 1, 2, 2)
HALF = Fraction(1, 2)

X = U * V
Y = (X * (U + V) - Q1 * U - Q2 * V) * HALF
T = X * (U - V) * HALF - LAM * X - Q1 * U * HALF + Q2 * V * HALF
T3 = X * (U - V) * HALF


def jac(a: Poly, b: Poly) -> Poly:
    return a.diff(IU) * b.diff(IV) - a.diff(IV) * b.diff(IU)


def d_op(a: Poly) -> Poly:
    """D = -J(., t)."""
    return -jac(a, T)


def f_rhs(z: Poly) -> Poly:
    """F(z, t) = (t + lam z)^2 + z (z - q1)(z - q2)."""
    return (T + LAM * z) ** 2 + z * (z - Q1) * (z - Q2)


def f_x(z: Poly) -> Poly:
    """dF/dX at X = z, t fixed."""
    return 2 * LAM * (T + LAM * z) + 3 * z * z - 2 * (Q1 + Q2) * z + Q1 * Q2


# ============================================================ P1, P2

def p1_p2() -> None:
    print("P1: the plane model")
    check("Y^2 = (t + lam X)^2 + X (X - q1)(X - q2)", Y * Y == f_rhs(X))
    check("Y - t - lam X = v (u v - q2)", Y - T - LAM * X == V * (X - Q2))
    check("Y + t + lam X = u (u v - q1)", Y + T + LAM * X == U * (X - Q1))
    t1, t2 = T + LAM * Q1, T + LAM * Q2
    check("phi1 = (Y + T1) / (X - q1) = u - lam:  (u - lam)(X - q1) = Y + T1", (U - LAM) * (X - Q1) == Y + t1)
    check("phi2 = (Y - T2) / (X - q2) = v + lam:  (v + lam)(X - q2) = Y - T2", (V + LAM) * (X - Q2) == Y - t2)
    check("X_u t_v - X_v t_u = -Y  (dX ^ dt = -Y du ^ dv)", jac(X, T) == -Y)
    print("P2: D = -J(., t)")
    check("-J(X, t) = Y", d_op(X) == Y)
    check("-J(Y, t) = F_X(X, t) / 2", d_op(Y) == f_x(X) * HALF)


# ============================================================ P3: the basis

def translates() -> tuple[dict[int, Poly], dict[int, Poly], dict[int, Poly]]:
    """phi_i, X_i, Y_i: the translates of (X, Y) by -P_i (addition formulas; phi_i from P1)."""
    a2 = LAM * LAM - Q1 - Q2
    t1, t2 = T + LAM * Q1, T + LAM * Q2
    phi = {1: U - LAM, 2: V + LAM}
    xs = {1: phi[1] * phi[1] - a2 - X - Q1, 2: phi[2] * phi[2] - a2 - X - Q2}
    ys = {1: t1 - phi[1] * (xs[1] - Q1), 2: -t2 - phi[2] * (xs[2] - Q2)}
    return phi, xs, ys


def pole_functions(x: Poly, y: Poly, top: int) -> dict[int, Poly]:
    """j -> X^a Y^b for 2 <= j <= top: (a, b) = (j/2, 0) for even j, ((j-3)/2, 1) for odd j."""
    powers = [Poly.const(NV, 1)]
    while len(powers) <= top // 2:
        powers.append(powers[-1] * x)
    return {j: (powers[j // 2] if j % 2 == 0 else powers[(j - 3) // 2] * y) for j in range(2, top + 1)}


def build_basis(nu: int, e: int) -> dict[tuple, Poly]:
    """B_ij keyed as in genus_one_family.basis_elements: ("P", i, j) for 1 <= j <= nu, ("O", 0, j) for 2 <= j <= e."""
    phi, xs, ys = translates()
    out: dict[tuple, Poly] = {}
    for i in (1, 2):
        out[("P", i, 1)] = phi[i]
        for j, b in pole_functions(xs[i], ys[i], nu).items():
            out[("P", i, j)] = b
    for j, b in pole_functions(X, Y, e).items():
        out[("O", 0, j)] = b
    return out


def uv_degree(p: Poly) -> int:
    return max(m[IU] + m[IV] for m in p.terms)


def weighted_homogeneous(p: Poly, weight: int) -> bool:
    return bool(p.terms) and all(sum(w * k for w, k in zip(WEIGHTS, m)) == weight for m in p.terms)


def leading(p: Poly) -> Poly:
    """lam = q1 = q2 = 0."""
    return Poly(NV, {m: c for m, c in p.terms.items() if m[ILAM] == m[IQ1] == m[IQ2] == 0})


def form_vector(p: Poly, n: int) -> list[Fraction] | None:
    """Coefficients of u^a v^(n-a), a = 0..n, of a form of degree n in (u, v); None if p is not such a form."""
    vec = [Fraction(0)] * (n + 1)
    for m, c in p.terms.items():
        if m[IU] + m[IV] != n or any(m[ILAM:]):
            return None
        vec[m[IU]] = c
    return vec


def rank(rows: list[list[Fraction]]) -> int:
    return len(row_reduce(rows)[1]) if rows else 0


def p3(basis: dict[tuple, Poly], es: tuple[int, ...]) -> None:
    print("P3: the basis B_ij (addition formulas of the proof draft, section 1)")
    _, xs, ys = translates()
    for i in (1, 2):
        check(f"the translate by -P{i} lies on the surface: Y{i}^2 = F(X{i}, t)", ys[i] * ys[i] == f_rhs(xs[i]))
        check(f"D X{i} = Y{i} and D Y{i} = F_X(X{i}, t) / 2", d_op(xs[i]) == ys[i] and d_op(ys[i]) == f_x(xs[i]) * HALF)
    nu = max(j for (_, _, j) in basis)
    names = sorted(basis)
    check(f"each of the {len(names)} B_ij (i = 1, 2: j <= {nu}; i = 0: j <= {max(j for k, _, j in names if k == 'O')}) "
          "has total degree exactly j in (u, v)",
          all(uv_degree(basis[name]) == name[2] for name in names))
    check("each B_ij is homogeneous of weight j (u, v, lam: 1; q1, q2: 2)",
          all(weighted_homogeneous(basis[name], name[2]) for name in names))
    check("t is homogeneous of weight 3 and t3 is its leading form", weighted_homogeneous(T, 3) and leading(T) == T3)
    t3_powers = [Poly.const(NV, 1)]
    for e in es:
        nu_e = 4 * e
        members = [name for name, _weight in basis_elements(e)]
        counts, ok, ok_with_one = [], True, True
        for n in range(1, nu_e + 1):
            vectors = []
            for kind, i, j in members:
                if j <= n and (n - j) % 3 == 0:
                    d = (n - j) // 3
                    while len(t3_powers) <= d:
                        t3_powers.append(t3_powers[-1] * T3)
                    vec = form_vector(t3_powers[d] * leading(basis[(kind, i, j)]), n)
                    ok = ok and vec is not None
                    if vec is not None:
                        vectors.append(vec)
            r = rank(vectors)
            ok = ok and r == len(vectors)
            if n % 3 == 0:  # also with the basis element 1 (t^(n/3)); g is only defined up to C[t]
                while len(t3_powers) <= n // 3:
                    t3_powers.append(t3_powers[-1] * T3)
                with_one = vectors + [form_vector(t3_powers[n // 3], n)]
                ok_with_one = ok_with_one and rank(with_one) == len(with_one)
            counts.append(f"{n}:{len(vectors)}/{n + 1}")
        print(f"     e = {e}: forms by degree n (count / dimension n + 1): " + " ".join(counts))
        check(f"e = {e} (nu = {nu_e}): for each n <= {nu_e} the leading forms of t^d B_ij, j + 3d = n, are linearly independent",
              ok)
        check(f"e = {e}: they stay independent with t^(n/3) added for 3 | n (the basis element 1)", ok_with_one)


# ============================================================ P4: the bracket with t3

def p4(top: int) -> None:
    print("P4: the bracket {G, t3} on forms of degree n")
    uv = [Poly.var(2, 0), Poly.var(2, 1)]
    rho, y = Poly.var(2, 0), Poly.var(2, 1)
    t3 = uv[0] * uv[1] * (uv[0] - uv[1]) * HALF
    to_rho_y = [rho * (y + 1), rho * (y - 1)]
    to_y = [y + 1, y - 1]
    check("t3 = rho^3 (y^2 - 1)", t3.subs(to_rho_y) == rho**3 * (y * y - 1))
    bad, total = [], 0
    for n in range(top + 1):
        for a in range(n + 1):
            g = uv[0] ** a * uv[1] ** (n - a)
            bracket = g.diff(0) * t3.diff(1) - g.diff(1) * t3.diff(0)
            hat = g.subs(to_y)
            rhs = rho ** (n + 1) * ((y * y - 1) * hat.diff(1) - y * hat * Fraction(2 * n, 3)) * Fraction(-3, 2)
            total += 1
            if bracket.subs(to_rho_y) != rhs:
                bad.append((a, n - a))
    check(f"J(G, t3) = -(3/2) rho^(n+1) [(y^2 - 1) G^' - (2n/3) y G^] for all {total} monomials u^a v^b, a + b <= {top}"
          + (f"; fails for {bad[:5]}" if bad else ""), not bad)


# ============================================================ P5: against genus_one_family.Model

def to_mod(c: Fraction, p: int) -> int:
    return c.numerator * pow(c.denominator, -1, p) % p


class PlaneAtPoint:
    """Values of polynomials in (u, v, lam, q1, q2) at the series point of a Model, modulo p.

    lam, q1, q2 enter as lam sigma, q1 sigma^2, q2 sigma^2 (the scaling by the weights, as in Model).
    """

    def __init__(self, ring: Ring, u: Ser, v: Ser, params: tuple[int, int, int]) -> None:
        self.ring, self.params = ring, params
        self.u_powers, self.v_powers = [ring.const(1)], [ring.const(1)]
        self.u, self.v = u, v
        self.products: dict[tuple[int, int], Ser] = {}

    def uv(self, a: int, b: int) -> Ser:
        if (a, b) not in self.products:
            while len(self.u_powers) <= a:
                self.u_powers.append(self.u_powers[-1] * self.u)
            while len(self.v_powers) <= b:
                self.v_powers.append(self.v_powers[-1] * self.v)
            self.products[(a, b)] = self.u_powers[a] * self.v_powers[b]
        return self.products[(a, b)]

    def value(self, poly: Poly) -> Ser:
        ring, p = self.ring, self.ring.p
        lam, q1, q2 = self.params
        groups: dict[tuple[int, int, int], int] = {}
        for (a, b, kl, k1, k2), c in poly.terms.items():
            s = kl + 2 * k1 + 2 * k2
            if s <= ring.S:
                value = to_mod(c, p) * pow(lam, kl, p) * pow(q1, k1, p) * pow(q2, k2, p) % p
                groups[(a, b, s)] = (groups.get((a, b, s), 0) + value) % p
        rows = [[0] * (ring.W + 1) for _ in range(ring.S + 1)]
        for (a, b, s), c in groups.items():
            if not c:
                continue
            source = self.uv(a, b).a
            for j in range(ring.S + 1 - s):
                src, dst = source[j], rows[j + s]
                for i in range(ring.W + 1):
                    dst[i] = (dst[i] + c * src[i]) % p
        return Ser(ring, rows)


def p5(es: tuple[int, ...], smax: int) -> None:
    print("P5: against genus_one_family.Model (modulo p, power series in (w, sigma))")
    p = 2_000_000_000
    while not is_prime(p):
        p += 1
    seed = 20261202

    def draw() -> int:
        nonlocal seed
        seed = (seed * 1103515245 + 12345) % (2**31)
        return seed % p

    for e in es:
        nu, m = 4 * e, 3 * e + 1
        values = {name: draw() for name in ("lam", "q1", "q2", "c1")}
        y0 = draw()
        assert (y0 * y0 - 1) % p, "y0 = +-1 is not a point of the central component away from the arms"
        ring = Ring(p, m, smax)
        model = Model(ring, e, y0, values)
        w, s = ring.monomial(1, 0), ring.monomial(0, 1)
        # The Model's point: X = t = u_model, Y = y u_model with y = y0 + w + c1 sigma (Model.__init__).
        big_x = big_t = model.t
        big_y = (w + y0 + s * values["c1"]) * model.t
        lam_s = s * values["lam"]
        q1_s, q2_s = ring.monomial(0, 2, values["q1"]), ring.monomial(0, 2, values["q2"])
        u = (big_y + big_t + lam_s * big_x) * (big_x - q1_s).inv()
        v = (big_y - big_t - lam_s * big_x) * (big_x - q2_s).inv()
        plane = PlaneAtPoint(ring, u, v, (values["lam"], values["q1"], values["q2"]))
        print(f"  e = {e}, p = {p}, y0 = {y0}, lam, q1, q2, c1 = {values['lam']}, {values['q1']}, {values['q2']}, {values['c1']}; "
              f"series to w^{m}, sigma^{smax}")
        check(f"e = {e}: at u = (Y + t + lam X) / (X - q1), v = (Y - t - lam X) / (X - q2) the polynomials X, Y, t "
              "give the Model's point", all((plane.value(poly) - series).is_zero()
                                            for poly, series in ((X, big_x), (Y, big_y), (T, big_t))))
        basis = build_basis(nu, e)
        check(f"e = {e}: the Model has D B_ij for exactly the {len(basis)} basis elements of P3",
              set(model.d) == set(basis) == {name for name, _ in basis_elements(e)})
        mismatched = [name for name in sorted(basis) if not (plane.value(d_op(basis[name])) - model.d[name]).is_zero()]
        nonzero = all(not model.d[name].is_zero() for name in basis)
        check(f"e = {e}: -J(B_ij, t) at that point equals the Model's D B_ij for all {len(basis)} basis elements (and is not 0)"
              + (f"; differ: {mismatched[:4]}" if mismatched else ""), not mismatched and nonzero)


def main() -> int:
    p1_p2()
    basis = build_basis(20, 5)  # covers e = 4 (nu = 16) and e = 5 (nu = 20)
    p3(basis, (4, 5))
    p4(16)
    p5((1, 2, 4), smax=6)
    return check.summary()


if __name__ == "__main__":
    raise SystemExit(main())
