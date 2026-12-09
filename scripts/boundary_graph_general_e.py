"""The data S(e) for every e: the covering lattices over the chains at infinity, and the contraction
to the eleven boundary curves of the conditions (A1)-(A4), in closed form.

Paper II is R. Adachi, "An elliptic obstruction for Orevkov maps with the data S(e), e = 1 (mod 3)"
(S is a Fraktur S there); paper I is R. Adachi, "Orevkov maps: the boundary of a possible
counterexample to the plane Jacobian conjecture". The data S(e) are those of paper II, Definition
3.1, and (A1)-(A4) are the conditions (A_e) of paper II, Definition 3.6. The argument checked here is
paper II, Lemmas 3.2 and 3.3 and the proof of Proposition 3.7. It does not need the whole boundary
of a compactification of the domain, only: over each chain of the range, the lattice of the
covering; whether the cone of the chain is unimodular in that lattice (then the whole preimage
contracts to a point); and, where it is not, its Hirzebruch-Jung chain. This script checks

  A. the identities in e that the proofs use, with e (and the index k of a chain) as symbols;
  B. for every e prime to 3 up to E_MAX, that the closed forms are what general routines give:
     the minimal unimodular fan through the ray of L2 (Lemma 3.2 (c)), the uniqueness of each
     lattice (Lemma 3.3; all sublattices of the given index are listed), the Hirzebruch-Jung chains
     (Table 5), the fiber condition and the unimodularity of the boundary of the surface X'
     (Figure 2), the canonical class, and the contractions of Step 2 in their order (Table 6: each
     curve is a (-1)-curve of the fiber when its turn comes, and the multiplicities of the image of
     the curve D~ over D are those of a germ of type (d_2, d_D + 1) = (3e + 1, 4e + 1), Definition 3.5);
  C. for the default values of e, agreement with boundary_graph_genus_one.py, which builds the
     boundary of a regular compactification of the domain from Orevkov's rules without any closed
     form: the same configuration after the fiber over infinity is made relatively minimal, and the
     same multiplicities.
Lemma, table and figure numbers are those of paper II.

Names. In the code and in the printed lines, m = d_2 = 3e + 1, nu = d_D = 4e, Q2 = d_Q =
(4e + 1)(3e + 2), and the tilde is written after the letter (L~1, L~2, D~ for the curves of the
domain over L_1, L_2, D). On X', U and W_k are the curves C_0 and C_k of paper II, Th0 is L~1 (the
future Theta_0), a_i, b_i, s_i are the curves Theta_i'', Theta_i', Sigma_i, and A, B, W_k, 3A + B,
2A + B, A + B are the vectors a, b, w_k, u_3, u_2, u_1 of paper II, Section 3.2. In the printed
lines, R^2 is the self-intersection of the image R_0 of D~. "Phantom" is the last ray v_(r+1) of
the fan of a neighborhood (paper II, Section 3.3).

Coordinates. Stage 1: rays (ord z, ord s) with z = v/u, s = 1/u; these are paper II's coordinates
(xi_inf, eta_inf) = (1/u, v/u) in the other order, so the code's ray (a, b) is paper II's (b, a). The
pole orders of v and u on the ray (a, b) are b - a and b. L1 = (4e - 3, 4e), E1 = (1, 1) (the curve
E_X), l = (0, 1); beyond E1 lies the line v = 0, the ray (1, 0); beyond l lies the line u = 0, the
ray (-1, -1). Stage 2: rays (ord x1, ord y1) at the point p_Q of L1, x1 = 0 being L1; these are
paper II's (xi_Q, eta_Q) in the same order, and the pole order of v on (a, b) is 3a. L2 = (3e + 1, Q2);
beyond the twig of L2 (the dead end) lies the ray (0, 1).

Run:  python -I scripts/boundary_graph_general_e.py [E_MAX]      (default 40; a few seconds)
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction
from math import gcd

import sympy as sp

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import boundary_graph_genus_one as rules
from lib.checklog import Checks

Ray = tuple[int, int]
RULES_E = (1, 2, 4, 5, 7, 8)  # the values for which the construction from the rules is run


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


# ---------------------------------------------------------------- A. identities in e


def symbolic(check: Checks) -> None:
    e, k = sp.symbols("e k", integer=True, positive=True)
    m, q2 = 3 * e + 1, (4 * e + 1) * (3 * e + 2)

    def eq(lhs, rhs) -> bool:
        return sp.expand(lhs - rhs) == 0

    def chain_ok(rays, selfs) -> bool:
        """Consecutive rays have wedge 1, and the inner ones have the stated self-intersections."""
        return (all(eq(cross(rays[i], rays[i + 1]), 1) for i in range(len(rays) - 1))
                and all(eq(cross(rays[i - 1], rays[i + 1]), -selfs[i - 1]) for i in range(1, len(rays) - 1)))

    l1 = (4 * e - 3, 4 * e)
    check("A1 (branches towards l): L1 ^ (-1, -1) = 3, the index of {b - a = 0 mod 3}: the cone is unimodular",
          eq(cross(l1, (-1, -1)), 3))
    # over V_D, index iota_D = e: lattice {b = 0 mod e}, coordinates x (1, 0) + y (0, e)
    d1 = [(1, 0), (e, 1), (2 * e - 1, 2), (3 * e - 2, 3), (4 * e - 3, 4)]
    check("A2 (branch of local degree e): in {b = 0 mod e} the fan (1,0), (e,e), (2e-1,2e), (3e-2,3e), L1 "
          "is regular with self-intersections -2, -2, -2; pole orders of Q are 0, 1, 2, 3",
          chain_ok(d1, [-2, -2, -2]) and [sp.expand(e * y - x) for x, y in d1[1:]] == [0, 1, 2, 3])
    # over V_D, index 4e: lattice {b = 0 mod 4e}, coordinates x (1, 0) + y (0, 4e)
    k1 = [(1, 0), (4 * e, 1), (4 * e - 1, 1), (4 * e - 2, 1), (4 * e - 3, 1)]
    check("A3 (branches of local degree 4e): in {b = 0 mod 4e} the fan (1,0), (4e,4e), (4e-1,4e), (4e-2,4e), L1 "
          "is regular with self-intersections -1, -2, -2; pole orders of Q are 0, 1, 2, 3",
          chain_ok(k1, [-1, -2, -2]) and [sp.expand(4 * e * y - x) for x, y in k1[1:]] == [0, 1, 2, 3])
    # stage 2 in the basis A = (1, 4e + 2), B = (0, 1)
    check("A4: Q2 = (3e + 1)(4e + 2) + e, so L2 = (3e + 1) A + e B with A = (1, 4e + 2), B = (0, 1)",
          eq(q2, (3 * e + 1) * (4 * e + 2) + e))
    l2 = (3 * e + 1, e)

    def w(j):
        return (3 * j + 1, j)
    check("A5 (range, L1 to L2): the rays W_k = (3k + 1) A + k B satisfy W_k ^ W_(k+1) = 1, "
          "W_(k-1) ^ W_(k+1) = 2, W_e = L2, and (A - B) ^ W_1 = 5",
          eq(cross(w(k), w(k + 1)), 1) and eq(cross(w(k - 1), w(k + 1)), 2) and w(e) == l2
          and eq(cross((1, -1), w(1)), 5))
    dead = [w(e - 1), l2, (3, 1), (2, 1), (1, 1), (0, 1)]
    check("A6 (range, dead end of L2): W_(e-1), L2, 3A + B, 2A + B, A + B, B is regular, with "
          "self-intersections -1 (L2), -(e + 1), -2, -2",
          chain_ok(dead, [-1, -(e + 1), -2, -2]))
    check("A7 (L~1 to L~2): (3e + 2) divides Q2, and in {b = 0 mod 3e + 2} the ray of L~2 is "
          "(3e + 1, 4e + 1) = (3e + 1) U + e V with U = (1, 1), V = (0, 1): the same shape as in A5",
          eq(q2, (3 * e + 2) * (4 * e + 1)) and eq(cross((1, 0), (3 * e + 1, 4 * e + 1)), 4 * e + 1))
    check("A8 (branch of local degree 3e + 1 at L~2): in {a = 0 mod 3e + 1} the cone from L2 to (0, 1) is unimodular",
          eq(cross((1, q2), (0, 1)), 1))
    # fibre condition in X': multiplicities 3 (U), 3(3k+1) (W_k), 3m (L~2), 9, 6, 3 (T3, T2, T1)
    check("A9 (fibre condition F.C = 0 in X'): at U, W_k, L~2, T3, T2, T1",
          eq(3 * (-5) + 3 + 3 * 4, 0) and eq(3 * (3 * k + 1) * (-2) + 3 * (3 * k - 2) + 3 * (3 * k + 4), 0)
          and eq(3 * m * (-1) + 3 * (3 * e - 2) + 9, 0) and eq(9 * (-(e + 1)) + 3 * m + 6, 0)
          and 6 * (-2) + 9 + 3 == 0 and 3 * (-2) + 6 == 0)
    check("A10 (multiplicities): D~.U = 1 + 3e = m when U is contracted; the self-intersection of the image "
          "of D~ is e + e + 3e^2 + m^2 = 12e^2 + 8e + 1; m(m - 1)/2 + 3e(e - 1)/2 = 6e^2",
          eq(1 + 3 * e, m) and eq(e + e + 3 * e**2 + m**2, 12 * e**2 + 8 * e + 1)
          and eq(m * (m - 1) + 3 * e * (e - 1), 12 * e**2))


# ---------------------------------------------------------------- general routines


def stern_brocot_fan(target: Ray) -> list[Ray]:
    """The minimal regular fan of the first quadrant that contains the ray `target`."""
    lo, hi, left, right = (1, 0), (0, 1), [], []
    while True:
        mid = (lo[0] + hi[0], lo[1] + hi[1])
        c = cross(mid, target)
        if c == 0:
            return [(1, 0)] + left + [mid] + right[::-1] + [(0, 1)]
        if c > 0:  # the target lies between mid and hi
            left.append(mid)
            lo = mid
        else:
            right.append(mid)
            hi = mid


def sublattices(n: int) -> list[tuple[Ray, Ray]]:
    """Bases (a, 0), (b, d) of all sublattices of Z^2 of index n (Hermite normal form)."""
    return [((a, 0), (b, n // a)) for a in range(1, n + 1) if n % a == 0 for b in range(a)]


def coords(basis: tuple[Ray, Ray], v: Ray) -> tuple[Fraction, Fraction]:
    (a, _), (b, d) = basis
    y = Fraction(v[1], d)
    return (Fraction(v[0]) - y * b) / a, y


def primitive_in(basis: tuple[Ray, Ray], v: Ray) -> bool:
    x, y = coords(basis, v)
    return x.denominator == 1 and y.denominator == 1 and gcd(int(x), int(y)) == 1


def egcd(a: int, b: int) -> tuple[int, int, int]:
    """(g, s, t) with s a + t b = g, |g| = gcd(a, b)."""
    s0, t0, s1, t1 = 1, 0, 0, 1
    while b:
        k = a // b
        a, b, s0, t0, s1, t1 = b, a - k * b, s1, t1, s0 - k * s1, t0 - k * t1
    return a, s0, t0


def hj(basis: tuple[Ray, Ray], u: Ray, w: Ray) -> list[Ray]:
    """Rays strictly inside the cone from u to w (counter-clockwise) in the minimal regular
    subdivision with respect to the lattice with the given basis. Returned in Z^2 coordinates."""
    (a, _), (b, d) = basis

    def to_lat(v: Ray) -> Ray:
        x, y = coords(basis, v)
        assert x.denominator == 1 and y.denominator == 1, (basis, v)
        return int(x), int(y)

    def from_lat(v: Ray) -> Ray:
        return v[0] * a + v[1] * b, v[1] * d

    p, q = to_lat(u), to_lat(w)
    assert gcd(*p) == 1 and gcd(*q) == 1 and cross(p, q) > 0, (basis, u, w)
    out = []
    while cross(p, q) > 1:
        n = cross(p, q)
        # a lattice point r with p ^ r = 1, moved along p until 0 < r ^ q < n
        g, s, t = egcd(p[0], p[1])  # s p0 + t p1 = g = +-1
        r = (-t * g, s * g)
        shift = -(cross(r, q) // n)
        r = (r[0] + shift * p[0], r[1] + shift * p[1])
        assert cross(p, r) == 1 and 0 < cross(r, q) < n
        out.append(from_lat(r))
        p = r
    return out


def selfs(basis: tuple[Ray, Ray], rays: list[Ray]) -> list[int]:
    idx = basis[0][0] * basis[1][1]
    out = []
    for i in range(1, len(rays) - 1):
        num = cross(rays[i - 1], rays[i + 1])
        assert num % idx == 0
        out.append(-(num // idx))
    return out


def unique_lattice(n: int, must: list[Ray], member) -> bool:
    """Exactly one sublattice of index n contains every vector of `must` as a primitive vector, and
    it is the lattice { member } (which has index n, so it is enough that it contains a basis)."""
    found = [bs for bs in sublattices(n) if all(primitive_in(bs, v) for v in must)]
    return len(found) == 1 and all(member(*v) for v in found[0])


# ---------------------------------------------------------------- B. closed forms against the routines


def lattices_and_chains(e: int) -> list[str]:
    """Return the list of statements that fail for this e (empty when all hold)."""
    bad = []
    m, nu, q2 = 3 * e + 1, 4 * e, (4 * e + 1) * (3 * e + 2)
    l1: Ray = (4 * e - 3, 4 * e)
    l2: Ray = (m, q2)
    a_ray: Ray = (1, 4 * e + 2)

    def lin(x: int, y: int) -> Ray:  # x A + y B
        return x * a_ray[0], x * a_ray[1] + y

    # range, stage 2
    want = ([(1, j) for j in range(0, 4 * e + 3)] + [lin(3 * k + 1, k) for k in range(1, e)]
            + [l2, lin(3, 1), lin(2, 1), lin(1, 1), (0, 1)])
    if stern_brocot_fan(l2) != want:
        bad.append("stage 2 fan")
    std = ((1, 0), (0, 1))
    if selfs(std, want) != [-2] * (4 * e + 1) + [-5] + [-2] * (e - 1) + [-1, -(e + 1), -2, -2]:
        bad.append("stage 2 self-intersections")
    if hj(std, l2, (0, 1)) != [lin(3, 1), lin(2, 1), lin(1, 1)]:
        bad.append("dead end of L2")

    # over V_R (the twig gamma_R towards l): index 3, phantom (-1, -1)
    lat = ((3, 0), (1, 1))
    if not unique_lattice(3, [l1, (-1, -1)], lambda x, y: (y - x) % 3 == 0) or hj(lat, l1, (-1, -1)):
        bad.append("branches towards l")
    # over V_D, the twig of index e and the two of index 4e: phantom (1, 0)
    for n, sigma_self, name in ((e, -2, "d1"), (nu, -1, "k1")):
        lat = ((1, 0), (0, n))
        sigma: Ray = (n, n)
        ok = unique_lattice(n, [l1, (1, 0)], lambda x, y, n=n: y % n == 0)
        ok = ok and primitive_in(lat, sigma) and hj(lat, (1, 0), sigma) == []
        inner = hj(lat, sigma, l1)
        want_inner = [(2 * e - 1, 2 * e), (3 * e - 2, 3 * e)] if name == "d1" else [(nu - 1, nu), (nu - 2, nu)]
        ok = ok and inner == want_inner
        chain = [(1, 0), sigma] + inner + [l1]
        ok = ok and selfs(lat, chain) == [sigma_self, -2, -2]
        ok = ok and [y - x for x, y in chain[1:]] == [0, 1, 2, 3] and sigma[1] == n
        if not ok:
            bad.append(f"branch {name}")
    # over V_Q (the chain from L~1 to L~2): index 3e + 2
    n = 3 * e + 2
    lat = ((1, 0), (0, n))
    inner = hj(lat, (1, 0), l2)
    want_inner = [(3 * k + 1, (4 * k + 1) * n) for k in range(0, e)]
    if not (unique_lattice(n, [(1, 0), l2], lambda x, y: y % n == 0) and inner == want_inner
            and selfs(lat, [(1, 0)] + inner + [l2]) == [-5] + [-2] * (e - 1)):
        bad.append("chain from L~1 to L~2")
    # over V_2, index 3e + 1 (the twig at L~2): phantom (0, 1)
    lat = ((m, 0), (0, 1))
    if not unique_lattice(m, [l2, (0, 1)], lambda x, y: x % m == 0) or hj(lat, l2, (0, 1)):
        bad.append("branch k2")
    # over V_p (the point p of L2 on D): index 2, unramified along L~2, ramification index 2 along D~
    two = [bs for bs in sublattices(2) if primitive_in(bs, (1, 0)) and primitive_in(bs, (0, 2))]
    if two != [((1, 0), (0, 2))]:
        bad.append("lattice over the point of D")
    return bad


def canon(g: rules.Config) -> str | None:
    """rules.canon for a tree; None otherwise (rules.canon does not return on a graph with a cycle)."""
    verts = g.names()
    seen, stack = {verts[0]}, [verts[0]]
    while stack:
        for b in g.meet[stack.pop()]:
            if b not in seen:
                seen.add(b)
                stack.append(b)
    edges = sum(len(nb) for nb in g.meet.values()) // 2
    return rules.canon(g) if len(seen) == len(verts) and edges == len(verts) - 1 else None


def intermediate(e: int) -> rules.Config:
    """The boundary of X' (paper II, Figure 2): what is left after the toric contractions of Step 1."""
    m, g = 3 * e + 1, rules.Config()
    g.add("Th0", 3, -3, None, ())
    for i, (s, p) in enumerate(((-1, 4 * e), (-1, 4 * e), (-2, e)), start=1):
        g.add(f"a{i}", 2, -2, None, ())
        g.add(f"b{i}", 1, -2, None, ())
        g.add(f"s{i}", 0, s, p, ())
        g.join("Th0", f"a{i}")
        g.join(f"a{i}", f"b{i}")
        g.join(f"b{i}", f"s{i}")
    g.add("U", 3, -5, None, ())
    g.join("Th0", "U")
    prev = "U"
    for k in range(1, e):
        g.add(f"W{k}", 3 * (3 * k + 1), -2, None, ())
        g.join(prev, f"W{k}")
        prev = f"W{k}"
    g.add("L2", 3 * m, -1, None, ())
    g.join(prev, "L2")
    for name, q, s, to in (("T3", 9, -(e + 1), "L2"), ("T2", 6, -2, "T3"), ("T1", 3, -2, "T2")):
        g.add(name, q, s, None, ())
        g.join(to, name)
    g.add("D~", 0, e, 0, ())
    g.join("L2", "D~")
    return g


def blow_down(e: int) -> list[str]:
    bad = []
    m = 3 * e + 1
    g = intermediate(e)
    names = g.names()
    if any(g.fibre_dot(a) != 0 for a in names if g.q[a] > 0):
        bad.append("F.C = 0 in X'")
    if [g.fibre_dot(f"s{i}") for i in (1, 2, 3)] != [1, 1, 1] or g.fibre_dot("D~") != 3 * m:
        bad.append("F.sigma = 1, F.D~ = 3m in X'")
    det, pos, neg, K = rules.eliminate(g, names, {a: Fraction(-2 - g.s[a]) for a in names})
    if abs(det) != 1 or (pos, neg) != (1, len(names) - 1):
        bad.append("unimodular boundary of signature (1, n - 1) in X'")
    if any(c.denominator != 1 for c in K.values()) or K["D~"] != 1:
        bad.append("K integral with K(D~) = 1 in X'")
    if sum(K[a] * (-2 - g.s[a]) for a in names) != 10 - len(names):
        bad.append("K^2 = 10 - (number of curves) in X'")
    # the order of Step 2 of the proof of Proposition 3.7 (Table 6)
    S = g.copy()
    mult = []
    for a in ["L2"] + [f"W{k}" for k in range(e - 1, 0, -1)] + ["T3", "T2", "T1", "U"]:
        if S.s[a] != -1 or S.q[a] <= 0:
            bad.append(f"{a} is not a (-1)-curve of the fibre at its turn")
            return bad
        mult.append(S.contract(a).get("D~", 0))
    if mult != [1] * e + [e, e, e, m]:
        bad.append("multiplicities of D~")
    seq = sorted(mult, reverse=True)
    if [x for x in seq if x > 1] != [x for x in rules.cusp_sequence(m, 4 * e + 1) if x > 1]:
        bad.append("multiplicity sequence of type (3e + 1, 4e + 1)")
    arms = all(S.s[f"a{i}"] == S.s[f"b{i}"] == -2 and set(S.meet[f"a{i}"]) == {"Th0", f"b{i}"}
               and set(S.meet[f"b{i}"]) == {f"a{i}", f"s{i}"} and set(S.meet[f"s{i}"]) == {f"b{i}"}
               for i in (1, 2, 3))
    if not (len(S.q) == 11 and S.s["Th0"] == -2 and arms and [S.s[f"s{i}"] for i in (1, 2, 3)] == [-1, -1, -2]
            and [S.p[f"s{i}"] for i in (1, 2, 3)] == [4 * e, 4 * e, e]
            and S.meet["D~"] == {"Th0": m} and S.s["D~"] == 12 * e * e + 8 * e + 1
            and set(S.meet["Th0"]) == {"a1", "a2", "a3", "D~"}):
        bad.append("(A1)-(A4)")
    # any other order gives the same surface
    T = g.copy()
    log = rules.minimise_fibre(T)
    if canon(T) is None or canon(T) != canon(S) or sorted(log) != sorted(mult) or T.s["D~"] != S.s["D~"]:
        bad.append("independence of the order of the blow-downs")
    return bad


# ---------------------------------------------------------------- C. against the construction from the rules


def against_rules(e: int) -> list[str]:
    bad = []
    m = 3 * e + 1
    d = rules.series_data(e)
    rg, pieces = rules.range_graph(d)
    res = rules.source_graph(d, rg, pieces, 4 * e + 1)
    if res is None:
        return ["the construction from the rules returned nothing"]
    g, _ = res
    log = rules.minimise_fibre(g)
    S = intermediate(e)
    mine = rules.minimise_fibre(S)
    if canon(g) is None or canon(g) != canon(S):
        bad.append("configuration")
    # between L~2 and D~ the boundary built from the rules has e + 1 further curves that meet D~ once
    if sorted(x for x in log if x) != sorted(mine + [1] * (e + 1)):
        bad.append("multiplicities")
    if g.s["D~"] != S.s["D~"] or g.meet["D~"] != {next(a for a in g.q if g.q[a] == 3): m}:
        bad.append("self-intersection and position of the image of D~")
    return bad


def main() -> int:
    e_max = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    es = [e for e in range(1, e_max + 1) if e % 3]
    check = Checks()
    symbolic(check)
    failures = {e: lattices_and_chains(e) for e in es}
    check(f"B1 (e prime to 3, e <= {e_max}; {len(es)} values): the range fan of stage 2, the uniqueness of the six "
          "lattices, and the Hirzebruch-Jung chains agree with the closed forms"
          + "".join(f"; e={e}: {b}" for e, b in failures.items() if b), not any(failures.values()))
    failures = {e: blow_down(e) for e in es}
    check("B2 (same e): X' has F.C = 0, a unimodular boundary of signature (1, n - 1), K integral with K(D~) = 1; "
          "the blow-downs L~2, W_(e-1), ..., W_1, T3, T2, T1, U are (-1)-curves in turn, D~ has multiplicities "
          "1 (e times), e, e, e, 3e + 1, and the result is (A1)-(A4) with R^2 = 12e^2 + 8e + 1"
          + "".join(f"; e={e}: {b}" for e, b in failures.items() if b), not any(failures.values()))
    failures = {e: against_rules(e) for e in RULES_E}
    check(f"C (e in {RULES_E}): the regular compactification built from Orevkov's rules by boundary_graph_genus_one.py "
          "blows down to the same configuration, with the same multiplicities of D~"
          + "".join(f"; e={e}: {b}" for e, b in failures.items() if b), not any(failures.values()))
    return check.summary()


if __name__ == "__main__":
    sys.exit(main())
