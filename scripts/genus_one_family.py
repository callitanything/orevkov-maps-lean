"""The genus-one data of Orevkov's equations as one family: an expansion at the point r_0.

This is a computation that preceded paper II (R. Adachi, "An elliptic obstruction for Orevkov maps
with the data S(e), e = 1 (mod 3)"; S is a Fraktur S there). Paper II proves its results by another
argument (its Sections 5 and 6) and does not depend on this script. plane_model.py and
critical_curve_normal_form.py import Model, Ring, Ser, Solver, basis_elements and
unknowns_by_weight from here, to compare that argument with this computation.

Data. For e >= 1 not divisible by 3, Orevkov's splice equations have the solution

    N = 9e,  (R1, D1) = (3, 4e),  n = 2,  a = 1,  D2 = 3e + 1,  degrees (16e(3e+1), 12(3e+1)),

the data S(e) of paper II, Definition 3.1, in Orevkov's names (paper I, Table 3: R1 = d_R,
D1 = d_D, D2 = d_2, a = d_H; paper I is R. Adachi, "Orevkov maps: the boundary of a possible
counterexample to the plane Jacobian conjecture"). Below, nu = d_D = 4e, m = d_2 = 3e + 1 and
K = d_D + 1 = 4e + 1.

e = 1 is topological degree 9, e = 2 and 4 are the degree pairs (224, 84) and (832, 156).
The special pencil f = t has genus one for every e. Its partner g (the function g of paper II,
Definition 4.1) has poles of order (nu, nu, e) along three sections P1, P2, O (Sigma_1, Sigma_2, O
of paper II) of the rational elliptic surface

    Y^2 = (t + lam X)^2 + X (X - q1)(X - q2)             (fibre of type IV* over t = infinity),

with P1 = (q1, t + lam q1), P2 = (q2, -(t + lam q2)) and O at infinity (plane_model.py). The curve
R = { D g = 0 } (D dual to dX / Y; R is the critical curve R_0 of paper II) must meet the fibre at
infinity in one point q (r_0 in paper II) of the central component, where it has a cusp of type
(m, K) = (3e+1, 4e+1) transverse to that component (paper II, (Cf5)).

Part A checks the numerical type: the eleven boundary curves form a unimodular lattice of
signature (1, 10), the canonical class has the coefficients forced by dx ^ dy = dg ^ df,
and after resolving the cusp the boundary reduces to the boundary of the affine plane.

Part B solves the cusp conditions weight by weight. With weights X 2, Y 3, t 3, lam 1,
q_i 2, the coefficient of w^i sigma^j of h = sigma^(nu+1) D g in the coordinates
(w, sigma) = (Y/t - y0, X/t) at q is homogeneous of weight j in the unknowns, and the
unknowns of weight k enter the weight-k part linearly. So each weight is a linear system
over the field Q(y0) whose right-hand side is fixed by the lower weights. Three arguments
close the cases:

  shape branch   The first weight with a kernel (1 or 2) carries one free parameter, the
                 deformation that changes the shape of the triangle of critical values. If
                 it is not zero, the torus action sets it to 1 and the script follows the
                 unique solution until a weight where the system is inconsistent.
  zero branch    If it is zero, everything of weight 1 and 2 is zero, provided the linear
                 systems of weights 1 and 2 have a one-dimensional kernel at the first
                 weight k1 and are injective at the other: lam = c1 = 0 at weight 1 and
                 q1 = q2 = 0 at weight 2. But h = sum x * sigma^(weight of x) * D(t^d B) is
                 linear in the coefficients x of g, so with lam = q1 = q2 = c1 = 0 it is a
                 polynomial in sigma of degree <= nu < K, and h_0K = 0: R is not a cusp of
                 type (m, K), whatever K is. The script reads the premise off the ranks it
                 computes, and checks the two facts used (the coefficient of sigma^K is 0
                 when lam = q1 = q2 = c1 = 0; h is linear in x).
  symmetric root For even e the weight-zero equation has the root y0 = 0, where the
                 involution tau: Y -> -Y acts on the whole problem. If the tau-odd unknowns
                 are forced to vanish, h is odd in w and R would contain { w = 0 }.

Why modular arithmetic: the field Q(y0) has degree up to 2 * 12 for the default cases and
exact fractions are too slow. The script works modulo a prime p at a root y0 of the
weight-zero equation in F_p. A system that has full column rank and is inconsistent modulo
p is inconsistent over Q(y0), and a matrix of full column rank modulo p has full column
rank, so "no solution" and "the solution is unique" are proved by one prime. A kernel seen
modulo p need not exist over Q(y0); the script uses kernels only in the safe direction
(the zero branch needs injectivity at the weight 1 or 2 other than k1, which one prime
proves; if the kernel at k1 is not there over Q(y0), z_k1 = 0 anyway).

The weight-zero polynomial Pi_0 (without its factor y) is irreducible in y^2 for the
default cases, so one nonzero root modulo one prime covers every nonzero root, up to tau.
Pi_0 is a Jacobi polynomial with negative rational parameters (checked for each e); it also
occurs in the literature on Belyi maps. It is the polynomial Pi_(d_2)(y; b_0) of paper II,
Lemma 6.4 (b_0 = alpha in part_b).

Part C treats the remaining genus-one datum with N <= 40: topological degree 15, where
n = 3. There D g vanishes doubly along R, so the condition at q is h = unit * r^2 with r
a cusp of type (3, 4), and the coefficients of r become local unknowns. The boundary has
one more curve (a = 2). The shape branch and the weight-support form of the zero branch
(K is not a sum of the weights with a kernel; Solver.reachable) close it.

The dimensions of the kernels of the linear systems are compared with a formula
(predicted_kernel, from a polynomial model of the linear systems), which also says for which e
the older weight-support test of the zero branch passes (printed, no longer used for the
verdict of Part B).

What is not checked here: that the configurations follow from Orevkov's boundary data
(Parts A and C only check consistency), and the conditions at the point of multiplicity e
where R meets O (they are not needed for the cases that close).

Run: python -I scripts/genus_one_family.py [e ...]        (default: 1 2 4 5 7, then Part C)
     python -I scripts/genus_one_family.py 8 11 13         (no partner g either; about 25 s on its
                                                            own, so not in the default run)
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from boundary_graph_degree9 import Graph, reduce_chain
from lib.checklog import Checks
from lib.exactlinalg import signature, solve
from lib.modp import is_prime, roots_mod_p, solve_mod, truncated_product
from orevkov_splice_solutions import solutions
from period_polynomials import jacobi_polynomial, period_polynomial, primitive, proportional, show
from three_arm_data import in_z, irreducible_certificate

check = Checks(ok="  [ok]", fail="  [FAIL]")


# ============================================================ Part A: the numerical type

def toric_chain(target: tuple[int, int]) -> list[tuple[int, int]]:
    """Rays of the minimal regular fan between (0, 1) and (1, 0) that contains the ray `target`."""
    rays = [(0, 1), (1, 0)]
    while target not in rays:
        for i in range(len(rays) - 1):
            (a, b), (c, d) = rays[i], rays[i + 1]
            # target lies strictly between rays[i] and rays[i + 1]
            if a * target[1] - b * target[0] < 0 < c * target[1] - d * target[0]:
                rays.insert(i + 1, (a + c, b + d))
                break
        else:
            raise AssertionError("target ray not found")
    return rays


def part_a(e: int) -> None:
    nu, m, big_k = 4 * e, 3 * e + 1, 4 * e + 1
    print(f"Part A (e = {e}): the boundary of the plane in the surface with the fibre IV*")
    # Q2 / D2 is the second Puiseux exponent of the image of R; with D2 = m it gives K = Q2 / (m + 1).
    want = {"R1": 3, "D1": nu, "n": 2, "a": 1, "D2": m, "Q2": big_k * (m + 1),
            "degP": 16 * e * m, "degQ": 12 * m}
    check(f"Orevkov's equations have the solution N = {9 * e}, (R1, D1) = (3, {nu}), n = 2, a = 1, D2 = {m}, "
          f"Q2 = {big_k * (m + 1)}, degrees ({16 * e * m}, {12 * m})",
          any(all(sol[k] == v for k, v in want.items()) for sol in solutions(9 * e)))
    names = ["T0"] + [f"T{i}{s}" for i in (1, 2, 3) for s in ("b", "a")] + ["s1", "s2", "s3", "R"]
    idx = {name: i for i, name in enumerate(names)}
    size = len(names)
    r_square = 12 * e * e + 8 * e + 1
    gram = [[Fraction(0)] * size for _ in range(size)]
    for name in names:
        gram[idx[name]][idx[name]] = Fraction(-2)
    gram[idx["s1"]][idx["s1"]] = gram[idx["s2"]][idx["s2"]] = Fraction(-1)
    gram[idx["R"]][idx["R"]] = Fraction(r_square)

    def meet(a: str, b: str, value: int = 1) -> None:
        gram[idx[a]][idx[b]] = gram[idx[b]][idx[a]] = Fraction(value)

    for i in (1, 2, 3):
        meet("T0", f"T{i}b")
        meet(f"T{i}b", f"T{i}a")
        meet(f"T{i}a", f"s{i}")
    meet("T0", "R", m)
    det, pos, neg = signature(gram)
    check(f"the 11 curves span a unimodular lattice of signature (1, 10): det = {det}", abs(det) == 1 and (pos, neg) == (1, 10))
    genus_r = 6 * e * e  # delta invariant of a cusp of type (3e+1, 4e+1)
    rhs = [Fraction(-2) - gram[i][i] for i in range(size)]
    rhs[idx["R"]] = Fraction(2 * genus_r - 2 - r_square)
    canon = solve(gram, rhs)
    check("the canonical class is integral", all(c.denominator == 1 for c in canon))
    want = {"R": 1, "s1": -(nu + 1), "s2": -(nu + 1), "s3": -(e + 1), "T0": -(nu + 4)}
    check(f"its coefficients are R: 1, sections: -(nu+1), -(nu+1), -(e+1), central component: -(nu+mu+1) = {-(nu + 4)}",
          all(canon[idx[k]] == v for k, v in want.items()))
    k_square = sum(canon[i] * canon[j] * gram[i][j] for i in range(size) for j in range(size))
    check(f"K^2 = {k_square} = 10 - 11 (one blow-up of a rational elliptic surface)", k_square == -1)

    rays = toric_chain((big_k, m))
    graph = Graph()
    graph.add("T0", -2 - 1)  # the first blow-up is on the central component; the later centres are not
    check("the cusp is transverse to the central component (its neighbour in the fan is (1, 1))", rays[1] == (1, 1))
    for i in (1, 2, 3):
        graph.add(f"T{i}b", -2)
        graph.add(f"T{i}a", -2)
        graph.add(f"s{i}", -2 if i == 3 else -1)
        graph.join("T0", f"T{i}b", f"T{i}a", f"s{i}")
    previous = "T0"
    for i in range(1, len(rays) - 1):
        (a, b), (c, d), (x, y) = rays[i - 1], rays[i + 1], rays[i]
        weight = -((a + c) // x) if x else -((b + d) // y)
        assert (a + c, b + d) == (-weight * x, -weight * y)
        name = f"E{rays[i][0]}_{rays[i][1]}"
        graph.add(name, weight)
        graph.join(previous, name)
        previous = name
    graph.add("R", r_square - m * big_k)
    graph.join(f"E{big_k}_{m}", "R")
    check(f"after resolving the cusp ({len(rays) - 2} exceptional curves) the boundary is unimodular, R^2 = {r_square - m * big_k}",
          abs(graph.determinant()) == 1)
    graph.minimise()
    chain = graph.chain()
    reduced = reduce_chain(chain) if chain is not None else None
    print(f"     minimal normal-crossing boundary: {chain}; reduced: {reduced}")
    check("it reduces to the boundary of the plane, [1] or [0, n]",
          reduced is not None and (reduced == [1] or (len(reduced) == 2 and 0 in reduced)))


# ============================================================ power series modulo p

class Ring:
    """Power series in (w, sigma) over F_p, truncated at w^W and sigma^S.

    Products go through one big-integer multiplication (Kronecker substitution), which is
    what makes plain Python fast enough here.
    """

    def __init__(self, p: int, wmax: int, smax: int) -> None:
        self.p, self.W, self.S = p, wmax, smax
        self.stride = 2 * wmax + 1
        self.bits = 2 * p.bit_length() + ((wmax + 1) * (smax + 1)).bit_length() + 2
        self.mask = (1 << self.bits) - 1
        self.rowbits = self.bits * self.stride
        self.rowmask = (1 << self.rowbits) - 1

    def zero(self) -> "Ser":
        return Ser(self, [[0] * (self.W + 1) for _ in range(self.S + 1)])

    def const(self, c: int) -> "Ser":
        out = self.zero()
        out.a[0][0] = c % self.p
        return out

    def monomial(self, i: int, j: int, c: int = 1) -> "Ser":
        out = self.zero()
        if i <= self.W and j <= self.S:
            out.a[j][i] = c % self.p
        return out


class Ser:
    __slots__ = ("ring", "a", "_packed")

    def __init__(self, ring: Ring, rows: list[list[int]]) -> None:
        self.ring, self.a, self._packed = ring, rows, None

    def _lift(self, other) -> "Ser":
        return other if isinstance(other, Ser) else self.ring.const(other)

    def __add__(self, other) -> "Ser":
        other, p = self._lift(other), self.ring.p
        return Ser(self.ring, [[(x + y) % p for x, y in zip(r1, r2)] for r1, r2 in zip(self.a, other.a)])

    __radd__ = __add__

    def __neg__(self) -> "Ser":
        p = self.ring.p
        return Ser(self.ring, [[-x % p for x in row] for row in self.a])

    def __sub__(self, other) -> "Ser":
        other, p = self._lift(other), self.ring.p
        return Ser(self.ring, [[(x - y) % p for x, y in zip(r1, r2)] for r1, r2 in zip(self.a, other.a)])

    def __rsub__(self, other) -> "Ser":
        return self._lift(other) - self

    def packed(self) -> int:
        if self._packed is None:
            ring, total = self.ring, 0
            for row in reversed(self.a):
                value = 0
                for x in reversed(row):
                    value = (value << ring.bits) | x
                total = (total << ring.rowbits) | value
            self._packed = total
        return self._packed

    def __mul__(self, other) -> "Ser":
        ring = self.ring
        if not isinstance(other, Ser):
            c = other % ring.p
            return Ser(ring, [[x * c % ring.p for x in row] for row in self.a])
        prod = self.packed() * other.packed()
        rows = []
        for j in range(ring.S + 1):
            value = (prod >> (ring.rowbits * j)) & ring.rowmask
            rows.append([((value >> (ring.bits * i)) & ring.mask) % ring.p for i in range(ring.W + 1)])
        return Ser(ring, rows)

    __rmul__ = __mul__

    def is_zero(self) -> bool:
        return not any(any(row) for row in self.a)

    def inv(self) -> "Ser":
        ring = self.ring
        a0 = self.a[0][0]
        assert a0, "series not invertible"
        y = ring.const(pow(a0, -1, ring.p))
        steps = 1
        while steps <= ring.W + ring.S:  # Newton: the error ideal squares at each step
            y = y * (2 - self * y)
            steps *= 2
        return y


# ============================================================ Part B: the expansion at q

def basis_elements(e: int, nu: int | None = None) -> list[tuple[tuple, int]]:
    """Names and weights of the C[t]-basis of H^0(O(nu P1 + nu P2 + e O)), without the constant 1.

    nu = 4e in the family with n = 2; the case n = 3 passes its own nu.
    """
    nu = 4 * e if nu is None else nu
    out: list[tuple[tuple, int]] = []
    for i in (1, 2):
        for j in range(1, nu + 1):
            out.append((("P", i, j), j))
    for j in range(2, e + 1):
        out.append((("O", 0, j), j))
    return out


def unknowns_by_weight(e: int, nu: int | None = None) -> dict[int, list[tuple]]:
    nu = 4 * e if nu is None else nu
    table: dict[int, list[tuple]] = {}
    for name, weight in basis_elements(e, nu):
        for j in range((nu - weight) // 3 + 1):
            table.setdefault(nu - weight - 3 * j, []).append((name, j))
    table.setdefault(1, []).extend(["lam", "c1"])
    table.setdefault(2, []).extend(["q1", "q2"])
    return table


class Model:
    """h = sigma^(nu+1) D g at the point (X, Y, t) = (u, (y0 + w + c1 sigma) u, u) of the rescaled surface."""

    def __init__(self, ring: Ring, e: int, y0: int, values: dict, verify: str = "", nu: int | None = None) -> None:
        self.ring, self.e = ring, e
        p = ring.p
        nu = self.nu = 4 * e if nu is None else nu
        half = pow(2, -1, p)
        w, s = ring.monomial(1, 0), ring.monomial(0, 1)
        lam = s * values.get("lam", 0)
        q1 = ring.monomial(0, 2, values.get("q1", 0))
        q2 = ring.monomial(0, 2, values.get("q2", 0))
        yy = w + y0 + s * values.get("c1", 0)
        e1, e2 = q1 + q2, q1 * q2
        big_d = yy * yy - (lam + 1) * (lam + 1) + e1
        u = big_d
        if not e2.is_zero():
            for _ in range(ring.S // 4 + 2):  # u = big_d - e2 / u; e2 has order 4 in sigma
                u = big_d - e2 * u.inv()
        x, t, y = u, u, yy * u

        def f_x(z: Ser) -> Ser:
            return lam * (t + lam * z) * 2 + z * z * 3 - e1 * z * 2 + e2

        def f(z: Ser) -> Ser:
            return (t + lam * z) * (t + lam * z) + z * (z - q1) * (z - q2)

        a2 = lam * lam - e1
        self.t = t
        self.d: dict[tuple, Ser] = {}
        if verify:
            check(f"{verify}: the point lies on the surface", (y * y - f(x)).is_zero())
        for i, q, sign in ((1, q1, 1), (2, q2, -1)):
            ti = (t + lam * q) * sign
            den = (x - q).inv()
            phi = (y + ti) * den
            dphi = (f_x(x) * (x - q) * half - (y + ti) * y) * den * den
            xi = phi * phi - a2 - x - q
            yi = ti - phi * (xi - q)
            if verify:
                # D by the quotient rule against the translation invariance of dX / Y
                check(f"{verify}: the translate by -P{i} lies on the surface, D X{i} = Y{i}, D Y{i} = F_X(X{i}) / 2",
                      (yi * yi - f(xi)).is_zero() and (phi * dphi * 2 - y - yi).is_zero()
                      and (dphi * (xi - q) + phi * yi + f_x(xi) * half).is_zero())
            self.d[("P", i, 1)] = dphi
            self._powers(("P", i), xi, yi, f_x(xi) * half, nu)
        self._powers(("O", 0), x, y, f_x(x) * half, e)

    def _powers(self, key: tuple, x: Ser, y: Ser, dy: Ser, top: int) -> None:
        """D of the function with a pole of order j: X^(j/2) for even j, X^((j-3)/2) Y for odd j."""
        y_sq = y * y
        power = self.ring.const(1)  # X^(a-1)
        a = 1
        while 2 * a <= top or 2 * a + 1 <= top:
            if 2 * a <= top:
                self.d[key + (2 * a,)] = power * y * a  # D X^a = a X^(a-1) Y
            if 2 * a + 3 <= top:
                self.d[key + (2 * a + 3,)] = power * y_sq * a + power * x * dy  # D (X^a Y)
            power = power * x
            a += 1
        if 3 <= top:
            self.d[key + (3,)] = dy  # D Y

    def h(self, values: dict) -> Ser:
        ring, nu = self.ring, self.nu
        t_powers = [ring.const(1)]
        total = ring.zero()
        for name, weight in basis_elements(self.e, nu):
            coefficient = ring.zero()
            used = False
            for j in range((nu - weight) // 3 + 1):
                value = values.get((name, j), 0)
                if value:
                    while len(t_powers) <= j:
                        t_powers.append(t_powers[-1] * self.t)
                    coefficient = coefficient + t_powers[j] * ring.monomial(0, nu - weight - 3 * j, value)
                    used = True
            if used:
                total = total + coefficient * self.d[name]
        return total


class Solver:
    """Solve the cusp conditions at q weight by weight, for one prime and one root y0."""

    def __init__(self, e: int, p: int, y0: int, smax: int, verify: bool = False) -> None:
        self.e, self.p, self.y0 = e, p, y0
        self.nu, self.m, self.K = 4 * e, 3 * e + 1, 4 * e + 1
        self.smax = min(smax, self.K)
        self.ring = Ring(p, self.m, self.smax)
        self.unknowns = unknowns_by_weight(e)
        small = Ring(p, self.m, 2)
        base = Model(small, e, y0, {}, verify="homogeneous model" if verify else "")
        if verify:
            seed, sample = 2024, {}
            for name in ("lam", "q1", "q2", "c1"):
                seed = (seed * 1103515245 + 12345) % (2**31)
                sample[name] = seed % p
            Model(Ring(p, self.m, 6), e, y0, sample, verify="pseudo-random lam, q1, q2, c1 up to weight 6")
        self.t0 = base.t.a[0]
        self.d0 = {name: series.a[0] for name, series in base.d.items()}
        self.columns: dict = {}
        for names in self.unknowns.values():
            for name in names:
                if isinstance(name, tuple) and isinstance(name[0], tuple):
                    basis, j = name
                    col = self.d0[basis]
                    for _ in range(j):
                        col = truncated_product(col, self.t0, self.m + 1, p)
                    self.columns[name] = col
        # weight 0
        lead_names = self.unknowns[0]
        matrix = [[self.columns[name][i] for name in lead_names] for i in range(self.m)]
        _, rank, _, kernel = solve_mod(matrix, [0] * self.m, p)
        self.lead_kernel = len(kernel)
        self.lead: dict = {}
        if len(kernel) == 1:
            top = sum(v * self.columns[name][self.m] for v, name in zip(kernel[0], lead_names)) % p
            self.h_m0 = top
            if top:
                scale = pow(top, -1, p)
                self.lead = {name: v * scale % p for name, v in zip(lead_names, kernel[0]) if v}
        if self.lead:
            h0 = [sum(v * self.columns[name][i] for name, v in self.lead.items()) % p for i in range(self.m + 1)]
            self.columns["c1"] = [(i + 1) * h0[i + 1] % p for i in range(self.m)] + [0]
            for name, order in (("lam", 1), ("q1", 2), ("q2", 2)):
                values = dict(self.lead)
                values[name] = 1
                self.columns[name] = Model(small, e, y0, values).h(values).a[order]

    def conditions(self, k: int) -> int:
        return -((-self.m * (self.K - k)) // self.K)

    def shape_branch(self) -> tuple[list[str], str, bool]:
        """Follow the branch on which the first free parameter is not zero.

        The torus C* scales an unknown of weight k by c^k, so the first nonzero parameter can
        be set to 1. Returns the log, the outcome, and whether the outcome proves that the
        branch is empty (an inconsistent system of full column rank modulo p).
        """
        p, values, trail, normalised = self.p, dict(self.lead), [], False
        for k in range(1, self.K):
            if not normalised:
                theta = [0] * (self.m + 1)  # nothing of positive weight is nonzero yet
            elif k > self.smax:
                return trail, f"stopped at weight {k} (truncation)", False
            else:
                theta = Model(self.ring, self.e, self.y0, values).h(values).a[k]
            names = self.unknowns.get(k, [])
            rows = self.conditions(k)
            matrix = [[self.columns[name][i] for name in names] for i in range(rows)]
            rhs = [-theta[i] % p for i in range(rows)]
            if names:
                consistent, rank, particular, kernel = solve_mod(matrix, rhs, p)
            else:
                consistent, rank, particular, kernel = all(x == 0 for x in rhs), 0, [], []
            line = f"k={k}: {len(names)} unknowns, {rows} conditions, rank {rank}"
            if not consistent:
                full = rank == len(names)
                return trail + [line], f"NO SOLUTION at weight {k}" + ("" if full else " (rank not full modulo p: not a proof)"), full
            for name, v in zip(names, particular):
                if v:
                    values[name] = v
            if kernel:
                if normalised or len(kernel) > 1:
                    return trail + [line + f", kernel {len(kernel)}"], f"a further free parameter appears at weight {k}; not followed", False
                for name, v in zip(names, kernel[0]):
                    if v:
                        values[name] = (values.get(name, 0) + v) % p
                normalised = True
                line += f", kernel 1 -> the parameter of weight {k} is set to 1"
            trail.append(line)
        if not normalised:
            return trail, "no free parameter at any weight", True
        return trail, "every condition at q below weight K can be met; not decided", False

    def kernel_weights(self) -> list[int]:
        return [k for k, unknowns, _, rank in self.linear_table() if unknowns > rank]

    def reachable(self, generators: list[int]) -> bool:
        """Is K a sum of the given weights?  (The older test of the zero branch; printed only.)

        h is homogeneous: its part of weight k is a sum of monomials in the unknowns of positive
        weight. By induction on k an unknown of weight k can be nonzero only if k is a sum of
        weights at which the homogeneous linear system has a kernel. If K is not such a sum, the
        coefficient h_0K vanishes identically and R is not a cusp of type (m, K).
        """
        # Why not decide the zero branch with this test: h is linear in the x, so products of
        # late unknowns never occur in theta_k; zero_branch_premise needs only weights 1 and 2.
        reach = [True] + [False] * self.K
        for total in range(1, self.K + 1):
            reach[total] = any(total >= g and reach[total - g] for g in generators)
        return reach[self.K]

    def zero_branch_premise(self) -> int | None:
        """k1 if the weight-1 and weight-2 systems have a one-dimensional kernel at k1 and are
        injective at the other weight (as computed modulo p), else None.

        Then a solution with z_k1 = 0 has lam = c1 = 0 and q1 = q2 = 0: at k1 by assumption, at
        the other weight because theta is 0 there (theta_2 has a factor of weight 1) and the
        system is injective. Injectivity modulo p implies it over Q(y0).
        """
        kernels = {k: unknowns - rank for k, unknowns, _rows, rank in self.linear_table() if k in (1, 2)}
        if kernels == {1: 1, 2: 0}:
            return 1
        if kernels == {1: 0, 2: 1}:
            return 2
        return None

    def zero_branch_evidence(self) -> None:
        """Check, for this prime and root, the two facts that close the zero branch.

        (a) With lam = q1 = q2 = c1 = 0 and every x pseudo-random, the coefficient of sigma^K
            in h is 0 (every power of w), and that of sigma^top is not, top = nu - 1 the
            largest weight of an x (so h is not just 0).
        (b) h is linear in x: h_(x + x') = h_x + h_(x'), on a surface with pseudo-random
            lam, q1, q2, c1.
        """
        # Why (b) stops at sigma^8: with q1, q2 != 0 the full expansion to sigma^K costs seconds
        # per root (17 s at e = 13). Every B_ij still enters, through its x of weight (nu - j) mod 3.
        p, e, big_k = self.p, self.e, self.K
        ring = Ring(p, self.m, big_k)  # lam = q1 = q2 = c1 = 0: the full expansion is cheap
        seed = 271828

        def draw() -> int:
            nonlocal seed
            seed = (seed * 1103515245 + 12345) % (2**31)
            return seed % p

        def random_x() -> dict:
            return {name: draw() for k in range(self.nu + 1) for name in self.unknowns.get(k, [])
                    if isinstance(name, tuple) and isinstance(name[0], tuple)}

        x = random_x()
        top = max(k for k, names in self.unknowns.items() if any(name in x for name in names))
        h = Model(ring, e, self.y0, x).h(x)
        check(f"zero branch, lam = q1 = q2 = c1 = 0, pseudo-random x of every weight 0..{top}: "
              f"the coefficients of sigma^{top + 1} .. sigma^K = sigma^{big_k} in h are 0 for every power of w "
              f"(that of sigma^{top} is not)",
              not any(any(row) for row in h.a[top + 1:]) and any(h.a[top]))
        surface = {name: draw() for name in ("lam", "q1", "q2", "c1")}
        smax = min(big_k, 8)
        model = Model(Ring(p, self.m, smax), e, self.y0, surface)
        x1, x2 = random_x(), random_x()
        both = {name: (x1[name] + x2[name]) % p for name in x1}
        h1 = model.h(x1)
        check(f"h is linear in x: h_(x + x') = h_x + h_(x') != 0 up to sigma^{smax}, pseudo-random x, x', lam, q1, q2, c1",
              (model.h(both) - h1 - model.h(x2)).is_zero() and not h1.is_zero())

    # ------------------------------------------------ the linear systems of the homogeneous model

    def linear_table(self) -> list[tuple[int, int, int, int]]:
        """(weight, unknowns, conditions, rank) for the homogeneous linear system at each weight."""
        out = []
        for k in range(1, self.nu):
            names = self.unknowns.get(k, [])
            rows = self.conditions(k)
            matrix = [[self.columns[name][i] for name in names] for i in range(rows)]
            rank = solve_mod(matrix, [0] * rows, self.p)[1] if names else 0
            out.append((k, len(names), rows, rank))
        return out

    # ------------------------------------------------ the involution Y -> -Y at the symmetric root

    @staticmethod
    def tau(name) -> tuple:
        """Image of an unknown under tau: (X, Y, t) -> (X, -Y, t), which exchanges P1 and P2."""
        if name == "lam":
            return "lam", 1
        if name == "c1":
            return "c1", -1
        if name in ("q1", "q2"):
            return ("q2" if name == "q1" else "q1"), 1
        (kind, i, j), d = name
        sign = -1 if j % 2 else 1
        return ((kind, 3 - i if kind == "P" else 0, j), d), sign

    def tau_values(self, values: dict) -> dict:
        out = {}
        for name, v in values.items():
            image, sign = self.tau(name)
            out[image] = sign * v % self.p
        return out

    def tau_check(self) -> bool:
        """At y0 = 0: every solution of the cusp conditions is tau-invariant.

        tau acts on the unknowns and h_x(w, sigma) = -h_{tau x}(-w, sigma). At the lowest weight
        where a solution has a tau-odd component, that component satisfies the homogeneous linear
        system restricted to the even rows; if that restricted system is injective, the component
        is zero. A tau-invariant solution has h odd in w, so h_0K = 0 and R contains { w = 0 }.
        """
        p, ok = self.p, True
        # (a) the nonlinear equivariance, on pseudo-random values
        ring = Ring(p, self.m, min(4, self.K))
        values = dict(self.lead)
        seed = 12345
        for k in range(1, ring.S + 1):
            for name in self.unknowns.get(k, []):
                seed = (seed * 1103515245 + 12345) % (2**31)
                values[name] = seed % p
        h1 = Model(ring, self.e, 0, values).h(values)
        mirrored = self.tau_values(values)
        h2 = Model(ring, self.e, 0, mirrored).h(mirrored)
        same = all((h1.a[j][i] + (-1) ** i * h2.a[j][i]) % p == 0 for j in range(ring.S + 1) for i in range(self.m + 1))
        check(f"h_x(w, sigma) = -h_(tau x)(-w, sigma) for pseudo-random x up to weight {ring.S}", same)
        check("the leading term is tau-invariant", self.tau_values(self.lead) == self.lead)
        ok = ok and same
        # (b) injectivity of the odd sector on the even rows, at every weight
        details = []
        for k in range(1, self.nu):
            names = self.unknowns.get(k, [])
            odd_columns, seen = [], set()
            for name in names:
                if name in seen:
                    continue
                image, sign = self.tau(name)
                seen |= {name, image}
                if image == name:
                    if sign == -1:
                        odd_columns.append(self.columns[name])
                else:
                    odd_columns.append([(x - sign * y) % p for x, y in zip(self.columns[name], self.columns[image])])
            rows = [i for i in range(self.conditions(k)) if i % 2 == 0]
            clean = all(col[i] == 0 for col in odd_columns for i in range(1, self.m, 2))
            rank = solve_mod([[col[i] for col in odd_columns] for i in rows], [0] * len(rows), p)[1] if odd_columns else 0
            details.append(f"{k}:{len(odd_columns)}/{len(rows)}")
            ok = ok and clean and rank == len(odd_columns)
        print("      tau-odd unknowns / even rows by weight: " + " ".join(details))
        # Not a check: for large e the odd sector does acquire kernels, and then this argument does not apply.
        print("      the tau-odd sector is " + ("injective on the even rows at every weight: every solution is tau-invariant"
                                                if ok else "not injective at some weight: the argument does not apply"))
        return ok


def theory_table(e: int) -> None:
    nu, m, big_k = 4 * e, 3 * e + 1, 4 * e + 1
    table = unknowns_by_weight(e)
    print(f"  weights for e = {e}: m = {m}, K = {big_k}, nu = {nu}; the space J of local deformations has dimension {m} at every weight")
    print("    k  unknowns  conditions  excess")
    total_unknowns = len(table.get(0, [])) + 1  # the leading coefficients and y0
    total_conditions = m
    for k in range(1, nu + 1):
        names = table.get(k, [])
        rows = -((-m * (big_k - k)) // big_k)
        total_unknowns += len(names)
        total_conditions += rows
        print(f"   {k:2d}  {len(names):7d}  {rows:9d}  {rows - len(names):6d}")
    at_o = e * (e + 1) // 2 - 1
    print(f"    in all: {total_unknowns - 2} unknowns up to the two scalings, {total_conditions} conditions at q, "
          f"{at_o} at the point of multiplicity e on O; expected dimension {total_unknowns - 2 - total_conditions - at_o}")


def slack(e: int, k: int) -> int | None:
    """delta_k: the number of spare zeros (in orbits of three) of the differential of a weight-k deformation.

    Only for weights 3 <= k <= 3e with k not congruent to e modulo 3 (elsewhere the count is different).
    """
    if k < 3 or k > 3 * e or (k - e) % 3 == 0:
        return None
    return (3 * k) // 4 - -((-2 * k) // 3)


def predicted_excess(e: int, k: int) -> int:
    """Unknowns minus conditions of the homogeneous linear system at weight k >= 3, from the polynomial model.

    The polynomial model: the unknowns of weight k are the polynomials in y
    of degree <= d_k, modulo one constant direction when k = e modulo 3, and the system says that
    T_k(Q) = (y^2 - 1) Q' - (2 (nu - k) / 3) y Q is divisible by (y - y0)^c_k. With
    delta_k = d_k + 1 - c_k there are delta_k more unknowns than conditions, or delta_k - 1 when
    k = e modulo 3 (the constant direction is not an unknown).
    """
    nu, m = 4 * e, 3 * e + 1
    n = nu - k
    top = min(e, n)
    pole = top - (top - n) % 3  # the largest order of pole at O: at most min(e, n), congruent to n modulo 3
    degree = (pole + 2 * n) // 3  # d_k
    spare = degree + 1 - (m - (3 * k) // 4)  # delta_k
    return spare - (1 if n % 3 == 0 else 0)


def predicted_kernel(e: int, k: int) -> int:
    """Dimension of the kernel at weight k >= 3 when the linear system has maximal rank.

    Why not derive the dimension from the model alone: for k = e modulo 3 the model leaves open
    whether the two residue conditions are independent. Maximal rank
    modulo one prime settles it in characteristic 0, because the rank cannot grow modulo p.
    """
    return max(predicted_excess(e, k), 0)


def weight_support_closes(e: int) -> bool:
    """Is K = 4e + 1 not a sum of the weights (>= 3) at which the polynomial model predicts a kernel?"""
    big_k = 4 * e + 1
    generators = [k for k in range(3, 4 * e) if predicted_kernel(e, k)]
    reach = [True] + [False] * big_k
    for total in range(1, big_k + 1):
        reach[total] = any(total >= g and reach[total - g] for g in generators)
    return not reach[big_k]


# What the runs of 2026-12-02 found at the symmetric root y0 = 0 (a root only for even e). An
# earlier written argument rested on these outcomes; paper II treats y0 = 0 without them.
RECORDED_ZERO_ROOT = {
    1: "not a root", 2: "closed by tau", 4: "closed by tau", 5: "not a root", 7: "not a root",
    8: "closed by tau", 10: "not decided", 11: "not a root", 13: "not a root", 14: "not decided", 16: "not decided",
}


def part_b(e: int, primes_wanted: int, smax: int) -> str:
    nu, m, big_k = 4 * e, 3 * e + 1, 4 * e + 1
    alpha = Fraction(-nu, 3) - 1
    pi0 = period_polynomial(m, alpha, alpha)
    ints = primitive(pi0)
    print(f"Part B (e = {e}): Pi_0 = {show(pi0)}")
    gamma = -m - alpha - 1
    check(f"Pi_0 is a multiple of the Jacobi polynomial P_{m}^(g, g), g = -(5e + 3) / 3 = {gamma}",
          gamma == Fraction(-(5 * e + 3), 3) and proportional(pi0, jacobi_polynomial(m, gamma, gamma)))
    in_square = in_z(pi0)
    certificate = irreducible_certificate(in_square)
    print(f"  Pi_0 without the factor y (m odd), in z = y^2: degree {len(in_square) - 1}, irreducible over Q: {certificate}")
    theory_table(e)
    found = 0
    p = 2_000_000_000
    verdicts: dict[str, set[str]] = {}
    k1s: set[int | None] = set()
    while found < primes_wanted:
        p += 1
        if not is_prime(p):
            continue
        roots = roots_mod_p(ints, p)
        nonzero_roots = [r for r in roots if r and r < p - r]  # y0 and -y0 are exchanged by Y -> -Y
        if not nonzero_roots:
            continue
        found += 1
        # Reducing a root of Pi_0 modulo p needs the leading coefficient of its irreducible
        # factor, which divides this one, to be a unit modulo p.
        check(f"p = {p} does not divide the leading coefficient of Pi_0", ints[-1] % p != 0)
        for y0 in ([0] if 0 in roots else []) + nonzero_roots[:1]:
            label = "y0 = 0" if y0 == 0 else "y0 != 0"
            print(f"  p = {p}, {label}" + ("" if y0 == 0 else f" (root {y0})"))
            solver = Solver(e, p, y0, smax, verify=(found == 1))
            check("the weight-0 system has a one-dimensional kernel with h_m0 != 0", solver.lead_kernel == 1 and bool(solver.lead))
            if found == 1:
                other = next(c for c in range(2, 50) if c not in roots and (c * c - 1) % p)
                check(f"at a point that is not a root (y0 = {other}) the weight-0 system has no kernel",
                      Solver(e, p, other, 0).lead_kernel == 0)
            # transversality of the linear systems, against the period polynomials
            agree, cells = True, []
            for k, unknowns, _rows, rank in solver.linear_table():
                delta = slack(e, k)
                cell = f"{k}:{unknowns - rank}"
                if delta == 0:
                    c_k = solver.conditions(k)
                    a_k = Fraction(-(nu - k), 3) - 1
                    poly = period_polynomial(c_k, a_k, a_k)
                    value = sum(int(c.numerator) * pow(int(c.denominator), -1, p) * pow(y0, i, p) for i, c in enumerate(poly)) % p
                    agree = agree and ((unknowns - rank > 0) == (value == 0))
                    cell += "*" if value == 0 else "."
                cells.append(cell)
            print("      kernel of the linear system by weight (. / * = period polynomial nonzero / zero, where it applies): " + " ".join(cells))
            check("where the count leaves no spare zero, the linear system has a kernel exactly when the period polynomial vanishes", agree)
            if y0:
                check(f"at every weight 3 <= k < {nu} the unknowns exceed the conditions by the number that the polynomial model predicts",
                      all(unknowns - rows == predicted_excess(e, k) for k, unknowns, rows, _rank in solver.linear_table() if k >= 3))
                check(f"at every weight 3 <= k < {nu} the kernel has the dimension that the polynomial model predicts",
                      all(unknowns - rank == predicted_kernel(e, k) for k, unknowns, _rows, rank in solver.linear_table() if k >= 3))
            if y0 == 0:
                verdicts.setdefault(label, set()).add(
                    "dead: every solution is tau-invariant, so h is odd in w and h_0K = 0" if solver.tau_check()
                    else "not decided: the tau-odd sector has a kernel at some weight")
                continue
            trail, outcome, proof = solver.shape_branch()
            for line in trail:
                print("      " + line)
            print("    => shape branch: " + outcome)
            weights = solver.kernel_weights()
            late = weights[1:]
            reach = solver.reachable(late)
            print(f"      the linear system has a kernel at the weights {weights}; "
                  f"K = {big_k} is {'a' if reach else 'not a'} sum of the weights after the first (older test, not used)")
            solver.zero_branch_evidence()
            k1 = solver.zero_branch_premise()
            k1s.add(k1)
            print("    => zero branch: " + (
                f"weights 1, 2 have kernel 1 at k1 = {k1} only, so lam = q1 = q2 = c1 = 0 and h_0K = 0" if k1
                else "the weight-1 and weight-2 systems are not as the argument needs; not decided"))
            verdicts.setdefault(label + ", shape branch", set()).add(("dead: " if proof else "not decided: ") + outcome)
            verdicts.setdefault(label + ", zero branch", set()).add(
                "dead: lam = q1 = q2 = c1 = 0, and h is linear in x, so h_0K = 0" if k1
                else "not decided: the kernels at weights 1, 2 are not of dimensions (1, 0) or (0, 1)")
    print(f"  summary for e = {e} over {primes_wanted} primes:")
    for key in sorted(verdicts):
        for outcome in sorted(verdicts[key]):
            print(f"    {key}: {outcome}")
    dead = all(o.startswith("dead") for v in verdicts.values() for o in v)
    covered = certificate == "yes"
    if e in RECORDED_ZERO_ROOT:
        # Why these are checks and not only printed lines: with arguments (e >= 8) nothing else in
        # the run fails when a verdict changes, and the earlier written argument used exactly these facts.
        k1_recorded, k_star = (2, 4) if e % 3 == 1 else (1, 5)
        zero_root = verdicts.get("y0 = 0")
        status = "not a root" if zero_root is None else "closed by tau" if all(o.startswith("dead") for o in zero_root) else "not decided"
        check(f"e = {e}: Pi_0 without the factor y is irreducible in z = y^2 (E0)", covered)
        check(f"e = {e}: at y0 != 0 the kernels at weights 1, 2 are one-dimensional at k1 = {k1_recorded} and zero at the other (E1)",
              k1s == {k1_recorded})
        check(f"e = {e}: at y0 != 0 the shape branch ends at weight {k_star} with full column rank, for every prime (E2)",
              verdicts.get("y0 != 0, shape branch") == {f"dead: NO SOLUTION at weight {k_star}"})
        check(f"e = {e}: the root y0 = 0 is {RECORDED_ZERO_ROOT[e]} (E4 where it is closed)", status == RECORDED_ZERO_ROOT[e])
    verdict = ("no partner g exists (every branch ends; all roots covered)" if dead and covered
               else "not decided here" + ("" if covered else " (irreducibility of Pi_0 not certified)"))
    print(f"  => e = {e} (N = {9 * e}, degrees ({16 * e * (3 * e + 1)}, {12 * (3 * e + 1)})): {verdict}")
    return verdict


# ============================================================ Part C: n = 3 (topological degree 15)

class PowerSolver:
    """The cusp conditions when D g vanishes to order n - 1 along R:  h = unit * r^(n-1).

    r = w^d + r_(d-1)(sigma) w^(d-1) + ... + r_0(sigma) is the Weierstrass polynomial of R at q,
    and its Newton polygon is the segment from (d, 0) to (0, kr). Writing h = Q r^(n-1) with a
    series Q, the part of weight k gives m = (n-1) d linear equations in the unknowns of weight k:
    the global ones and the coefficients of sigma^k in r_i that the Newton polygon allows.
    For n = 2 this is the same system as in Solver, written differently; the script uses that
    as a regression test.
    """

    def __init__(self, e: int, nu: int, n: int, d: int, kr: int, p: int, y0: int, smax: int) -> None:
        self.e, self.nu, self.n, self.d, self.kr, self.p, self.y0, self.smax = e, nu, n, d, kr, p, y0, smax
        self.m = m = (n - 1) * d
        self.W = (smax + 2) * m  # enough rows of h to recover the quotient Q to the order needed
        self.ring = Ring(p, self.W, smax)
        self.unknowns = unknowns_by_weight(e, nu)
        small = Ring(p, self.W, 2)
        base = Model(small, e, y0, {}, nu=nu)
        t0 = base.t.a[0]
        self.columns: dict = {}
        for names in self.unknowns.values():
            for name in names:
                if isinstance(name, tuple):
                    basis, j = name
                    col = base.d[basis].a[0]
                    for _ in range(j):
                        col = truncated_product(col, t0, self.W + 1, p)
                    self.columns[name] = col
        lead_names = self.unknowns[0]
        _, _, _, kernel = solve_mod([[self.columns[name][i] for name in lead_names] for i in range(m)], [0] * m, p)
        self.lead_kernel = len(kernel)
        self.lead: dict = {}
        if len(kernel) == 1:
            top = sum(v * self.columns[name][m] for v, name in zip(kernel[0], lead_names)) % p
            if top:
                scale = pow(top, -1, p)
                self.lead = {name: v * scale % p for name, v in zip(lead_names, kernel[0]) if v}
        if self.lead:
            self.h0 = [sum(v * self.columns[name][i] for name, v in self.lead.items()) % p for i in range(self.W + 1)]
            self.columns["c1"] = [(i + 1) * self.h0[i + 1] % p for i in range(self.W)] + [0]
            for name, order in (("lam", 1), ("q1", 2), ("q2", 2)):
                values = dict(self.lead)
                values[name] = 1
                self.columns[name] = Model(small, e, y0, values, nu=nu).h(values).a[order]

    def allowed(self, i: int, k: int) -> bool:
        """May r_i have a term sigma^k?  (i, k) must lie on or above the segment (d, 0) - (0, kr)."""
        return k * self.d >= (self.d - i) * self.kr

    def local_names(self, k: int) -> list[tuple]:
        return [("r", i) for i in range(self.d) if self.allowed(i, k)]

    def power_of_r(self, rho: dict[int, list[int]], top: int) -> list[list[int]]:
        """Coefficients of sigma^0 .. sigma^top of (w^d + sum_k sigma^k rho_k)^(n-1), as polynomials in w."""
        p, size = self.p, self.m + 1
        r = [[0] * size for _ in range(top + 1)]
        r[0][self.d] = 1
        for k, poly in rho.items():
            if k <= top:
                for i, c in enumerate(poly):
                    r[k][i] = c
        out = [row[:] for row in r]
        for _ in range(self.n - 2):
            new = [[0] * size for _ in range(top + 1)]
            for a in range(top + 1):
                for b in range(top + 1 - a):
                    prod = truncated_product(out[a], r[b], size, p)
                    new[a + b] = [(x + y) % p for x, y in zip(new[a + b], prod)]
            out = new
        return out

    def system(self, k: int, theta: list[int], rho: dict, quotients: list[list[int]]) -> tuple[list, list, list]:
        """Names, matrix and right-hand side of the weight-k equations (rows 0 .. m-1)."""
        p, m, size = self.p, self.m, self.W + 1
        names = list(self.unknowns.get(k, [])) + self.local_names(k)
        known = self.power_of_r(rho, k)  # with rho_k = 0
        residual = list(theta)
        for a in range(k):
            prod = truncated_product(quotients[a], known[k - a], size, p)
            residual = [(x - y) % p for x, y in zip(residual, prod)]
        q0 = quotients[0]
        shift = self.d * (self.n - 2)
        matrix = []
        for i in range(m):
            row = []
            for name in names:
                if name[0] == "r":
                    j = i - shift - name[1]
                    row.append(-(self.n - 1) * q0[j] % p if j >= 0 else 0)
                else:
                    row.append(self.columns[name][i])
            matrix.append(row)
        return names, matrix, [-residual[i] % p for i in range(m)]

    def linear_kernels(self, top: int) -> dict[int, int]:
        """Dimension of the kernel of the homogeneous system at each weight (everything below being zero)."""
        q0 = self.h0[self.m:] + [0] * self.m
        out = {}
        for k in range(1, top + 1):
            names, matrix, rhs = self.system(k, [0] * (self.W + 1), {}, [q0] + [[0] * (self.W + 1)] * k)
            out[k] = len(names) - solve_mod(matrix, rhs, self.p)[1] if names else 0
        return out

    def shape_branch(self) -> tuple[list[str], str, bool]:
        p, m, size = self.p, self.m, self.W + 1
        values, rho, trail, normalised = dict(self.lead), {}, [], False
        quotients = [self.h0[m:] + [0] * m]
        for k in range(1, self.smax + 1):
            theta = Model(self.ring, self.e, self.y0, values, nu=self.nu).h(values).a[k] if normalised else [0] * size
            names, matrix, rhs = self.system(k, theta, rho, quotients)
            consistent, rank, particular, kernel = solve_mod(matrix, rhs, p)
            line = f"k={k}: {len(names)} unknowns ({len(self.local_names(k))} local), {m} equations, rank {rank}"
            if not consistent:
                full = rank == len(names)
                return trail + [line], f"NO SOLUTION at weight {k}" + ("" if full else " (rank not full modulo p: not a proof)"), full
            solution = list(particular)
            if kernel:
                if normalised or len(kernel) > 1:
                    return trail + [line + f", kernel {len(kernel)}"], f"a further free parameter appears at weight {k}; not followed", False
                solution = [(x + y) % p for x, y in zip(solution, kernel[0])]
                normalised = True
                line += f", kernel 1 -> the parameter of weight {k} is set to 1"
            trail.append(line)
            h_k = list(theta)
            rho_k = [0] * (m + 1)
            for name, v in zip(names, solution):
                if not v:
                    continue
                if name[0] == "r":
                    rho_k[name[1]] = v
                else:
                    values[name] = v
                    h_k = [(x + v * y) % p for x, y in zip(h_k, self.columns[name])]
            if any(rho_k):
                rho[k] = rho_k
            powers = self.power_of_r(rho, k)
            residual = h_k
            for a in range(k):
                prod = truncated_product(quotients[a], powers[k - a], size, p)
                residual = [(x - y) % p for x, y in zip(residual, prod)]
            assert not any(residual[:m]), "the solved weight leaves a remainder"
            quotients.append(residual[m:] + [0] * m)
        if not normalised:
            return trail, "no free parameter at any weight", True
        r0 = rho.get(self.kr, [0])[0]
        return trail, f"the conditions hold up to weight {self.smax}; r_0 has the term sigma^{self.kr} with coefficient "\
            + ("nonzero" if r0 else "zero") + " modulo p; not decided", False


def part_c(primes_wanted: int) -> str:
    """Topological degree 15: n = 3, a = 2, poles (7, 7, 1), cusp of type (3, 4) with doubled vanishing."""
    e, nu, n, d, kr = 1, 7, 3, 3, 4
    print("Part C: topological degree 15 (degrees (147, 63)), n = 3, a = 2, poles (7, 7, 1)")
    want = {"R1": 3, "D1": 7, "n": 3, "a": 2, "D2": 3, "Q2": 28, "degP": 147, "degQ": 63}
    check("Orevkov's equations have this solution (Q2 / D2 = 28 / 3 gives K = 8, so r has type (3, 4))",
          any(all(sol[k] == v for k, v in want.items()) for sol in solutions(15)))
    # the boundary: fibre IV*, three sections, R and one (-2)-curve A attached to R
    names = ["T0"] + [f"T{i}{s}" for i in (1, 2, 3) for s in ("b", "a")] + ["s1", "s2", "s3", "R", "A"]
    idx = {name: i for i, name in enumerate(names)}
    size = len(names)
    r_square = 12
    gram = [[Fraction(0)] * size for _ in range(size)]
    for name in names:
        gram[idx[name]][idx[name]] = Fraction(-2)
    gram[idx["s1"]][idx["s1"]] = gram[idx["s2"]][idx["s2"]] = Fraction(-1)
    gram[idx["s3"]][idx["s3"]] = Fraction(-3)
    gram[idx["R"]][idx["R"]] = Fraction(r_square)
    pairs = [("T0", f"T{i}b") for i in (1, 2, 3)] + [(f"T{i}b", f"T{i}a") for i in (1, 2, 3)] \
        + [(f"T{i}a", f"s{i}") for i in (1, 2, 3)] + [("R", "A")]
    for a, b in pairs:
        gram[idx[a]][idx[b]] = gram[idx[b]][idx[a]] = Fraction(1)
    gram[idx["T0"]][idx["R"]] = gram[idx["R"]][idx["T0"]] = Fraction(d)
    det, pos, neg = signature(gram)
    check(f"the 12 boundary curves span a unimodular lattice of signature (1, 11): det = {det}", abs(det) == 1 and (pos, neg) == (1, 11))
    rhs = [Fraction(-2) - gram[i][i] for i in range(size)]
    rhs[idx["R"]] = Fraction(2 * 3 - 2 - r_square)  # a cusp of type (3, 4) has delta = 3
    canon = solve(gram, rhs)
    expected = {"R": 2, "A": 1, "s1": -8, "s2": -8, "s3": -2, "T0": -11}
    check("the canonical class is 2R + A - 8 s1 - 8 s2 - 2 s3 - 11 T0 - ... with integral coefficients",
          all(c.denominator == 1 for c in canon) and all(canon[idx[k]] == v for k, v in expected.items()))
    k_square = sum(canon[i] * canon[j] * gram[i][j] for i in range(size) for j in range(size))
    check(f"K^2 = {k_square} = 10 - 12 (two blow-ups of a rational elliptic surface)", k_square == -2)
    rays = toric_chain((kr, d))
    graph = Graph()
    graph.add("T0", -3)
    for i in (1, 2, 3):
        graph.add(f"T{i}b", -2)
        graph.add(f"T{i}a", -2)
        graph.add(f"s{i}", -3 if i == 3 else -1)
        graph.join("T0", f"T{i}b", f"T{i}a", f"s{i}")
    previous = "T0"
    for i in range(1, len(rays) - 1):
        (a, b), (c, dd), (x, y) = rays[i - 1], rays[i + 1], rays[i]
        weight = -((a + c) // x) if x else -((b + dd) // y)
        name = f"E{x}_{y}"
        graph.add(name, weight)
        graph.join(previous, name)
        previous = name
    graph.add("R", r_square - d * kr)
    graph.add("A", -2)
    graph.join(f"E{kr}_{d}", "R", "A")
    check("after resolving the cusp the boundary is unimodular", abs(graph.determinant()) == 1)
    graph.minimise()
    chain = graph.chain()
    reduced = reduce_chain(chain) if chain is not None else None
    print(f"     minimal normal-crossing boundary: {chain}; reduced: {reduced}")
    check("it reduces to the boundary of the plane, [1] or [0, n]",
          reduced is not None and (reduced == [1] or (len(reduced) == 2 and 0 in reduced)))

    alpha = Fraction(-nu, 3) - 1
    pi0 = period_polynomial((n - 1) * d, alpha, alpha)
    ints = primitive(pi0)
    certificate = irreducible_certificate(in_z(pi0))
    print(f"  Pi_0 = {show(pi0)}; irreducible in z = y^2 over Q: {certificate}")
    gamma = -(n - 1) * d - alpha - 1
    check(f"Pi_0 is a multiple of the Jacobi polynomial P_{(n - 1) * d}^(g, g), g = {gamma}",
          proportional(pi0, jacobi_polynomial((n - 1) * d, gamma, gamma)))
    # Regression: the same machinery with n = 2 must reproduce what Solver finds for e = 1 and e = 2.
    for ee, kk in ((1, 4), (2, 5)):
        aa = Fraction(-4 * ee, 3) - 1
        ints2 = primitive(period_polynomial(3 * ee + 1, aa, aa))
        q = 2_000_000_000
        while True:
            q += 1
            roots2 = [r for r in roots_mod_p(ints2, q) if r] if is_prime(q) else []
            if roots2:
                break
        outcome = PowerSolver(ee, 4 * ee, 2, 3 * ee + 1, 4 * ee + 1, q, roots2[0], kk).shape_branch()[1]
        check(f"regression (n = 2, e = {ee}): the remainder form of the conditions also ends with no solution at weight {kk}",
              outcome == f"NO SOLUTION at weight {kk}")
    verdicts: set[str] = set()
    found, p = 0, 2_000_000_000
    while found < primes_wanted:
        p += 1
        if not is_prime(p):
            continue
        roots = [r for r in roots_mod_p(ints, p) if r and r < p - r]
        if not roots:
            continue
        found += 1
        y0 = roots[0]
        print(f"  p = {p}, root {y0}")
        solver = PowerSolver(e, nu, n, d, kr, p, y0, 6)
        check("the weight-0 system has a one-dimensional kernel with h_m0 != 0", solver.lead_kernel == 1 and bool(solver.lead))
        kernels = solver.linear_kernels(kr)
        print("      kernel of the homogeneous system by weight: " + " ".join(f"{k}:{v}" for k, v in kernels.items()))
        trail, outcome, proof = solver.shape_branch()
        for line in trail:
            print("      " + line)
        print("    => shape branch: " + outcome)
        late = [k for k, v in kernels.items() if v][1:]
        reach = [True] + [False] * kr
        for total in range(1, kr + 1):
            reach[total] = any(total >= g and reach[total - g] for g in late)
        print(f"    => zero branch: kernels at the weights {[k for k, v in kernels.items() if v]}; "
              f"{kr} is {'a' if reach[kr] else 'not a'} sum of the weights after the first, so r_0 "
              + ("may have" if reach[kr] else "has no") + f" term sigma^{kr}")
        verdicts.add(("dead: " if proof else "not decided: ") + "shape branch, " + outcome)
        verdicts.add("not decided: zero branch" if reach[kr] else "dead: zero branch, r is not a cusp of type (3, 4)")
    for outcome in sorted(verdicts):
        print("    " + outcome)
    dead = all(o.startswith("dead") for o in verdicts) and certificate == "yes"
    verdict = "no partner g exists (every branch ends; all roots covered)" if dead else "not decided here"
    print(f"  => N = 15, degrees (147, 63): {verdict}")
    return verdict


def main() -> int:
    default = [1, 2, 4, 5, 7]
    es = [int(x) for x in sys.argv[1:]] or default
    verdicts = {}
    for e in es:
        assert e % 3, "e must not be divisible by 3"
        part_a(e)
        verdicts[e] = part_b(e, primes_wanted=2, smax=8)
        print()
    fifteen = part_c(primes_wanted=2) if es == default else None
    print()
    for e, verdict in verdicts.items():
        print(f"e = {e:2d}, N = {9 * e:3d}: {verdict}")
    if fifteen is not None:
        print(f"n = 3,  N =  15: {fifteen}")
    if es == default:
        closes = [e for e in range(1, 61) if e % 3 and weight_support_closes(e)]
        check(f"by the predicted kernels, the weight-support argument closes the zero branch exactly for e in {closes} among e <= 60",
              closes == default)
        check("e = 1, 2, 4, 5, 7 (N = 9, 18, 36, 45, 63) and N = 15 have no partner g, given the configurations",
              all(v.startswith("no partner") for v in verdicts.values()) and str(fifteen).startswith("no partner"))
    return check.summary()


if __name__ == "__main__":
    raise SystemExit(main())
