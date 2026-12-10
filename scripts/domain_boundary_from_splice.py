"""The boundary of the domain, with the unnamed (-1)-curves blown down, from a solution of Orevkov's equations.

Input: one solution of the equations (8)-(15) of Orevkov 2001 (a dictionary of
orevkov_splice_solutions.py, `solutions(N)`). Output: the weighted tree

    A - L1t - B - L2t - E - lt - F - Dt - H,    L2t - C

that Fig. 6 of Orevkov's paper forces on the boundary of the compactification of the domain with the line at
infinity as a vertex: the tree of Remark 3.9 of paper IV ("A pencil at infinity for Orevkov maps"; paper I is
hexagon:2612.00809), where L1t, L2t, lt, Dt are L~1, L~2, l~, D~ and the six chains are made of unnamed
curves of self-intersection <= -2. In paper IV's names, A, B, C, H are the chains gamma~^0_D, gamma~^0_Q,
gamma~^0_2, H^0, and E, F are Lambda^l_{L~2}, Lambda^l_{D~}; tD1, tQ2, tD2, a, S2inf, S1inf, x, S2, S1 are
d~_D, d~_Q, d~_2, d_H, d_Lambda, d~_1', -d_inf, d^0_A, d~^0_1. The determinants (det of minus the
intersection matrix, 1 for the empty chain) are

    det A = tD1, det B = tQ2, det C = tD2, det H = a,
    S2 = (S2inf - a tD2) / x,  S1 = tD1 tD2 S2 - tQ2,  det E = tD2 - S2,  det F = x + a

(Definition 3.3 and Remark 3.9 of paper IV). Each chain is fixed from its determinant and one congruence,
and each named vertex from one linear equation (empty chains allowed). The tree is then verified from
scratch: every branch and chain determinant that Fig. 4 and Fig. 6 of Orevkov's paper prescribe is
recomputed on the tree, not taken from the formulas used to build it.

The divisors of poles at infinity of Q - c and P - c (general c) are computed from where the closure
of a general fibre meets the boundary (Lemma 3.6 and Remark 3.8 of paper IV, for every m):

    P_Q . E = 1 at the far end of A (at L1t if A is empty), k1 at L1t, m R1 D2 at Dt, 0 elsewhere;
    P_P . E = k0 at L1t, m D1 D2 at Dt, 0 elsewhere.

The intersection matrix is unimodular, so P_Q and P_P are integral combinations of the duals E^*.
Their coefficients at l~ are the degrees

    deg P = k0 tD1 tD2 + m a D1 D2,   deg Q = k1 tD1 tD2 + tD2 + m a R1 D2,

which is Orevkov's (16) for m = 1; for m >= 2 the printed (16) (the degP, degQ of the enumeration)
lacks the factor m. Why the factor m is not a choice: without it, P_Q and P_P would have a pole along
Dt for every solution with m >= 2 (checked in check_table).

Checks run by `__main__` (no arguments):
  1. N = 9 (the unique solution): the tree computed by hand, P_Q and P_P at l~ equal to deg Q, deg P.
  2. the a = 3 family (N = 7k, k = 2..12; the family of Corollary 1.5 of paper IV with d_2 = 3 and d_R = k):
     the tree is Gamma_k, that of Proposition 6.3 (a) of paper IV with the line at infinity inserted,
     P_Q = k G_k + E17 (Proposition 6.3 (c)), and for k = 3 the pole orders printed in Orevkov2001, Fig. 20.
  3. N <= TABLE_N: the counts of Table 4 of paper IV and of the sentences that quote them (Section 6.5
     and Section 7), for all m, and the same counts restricted to m = 1 (the numbers of an earlier version
     of paper IV, which assumed m = 1) as a cross-check.
  Also: the tree determinant and the tree solver agree with the dense exact ones of lib/exactlinalg.py.

Exact integer and Fraction arithmetic throughout.
Run:  uv run python -I scripts/domain_boundary_from_splice.py
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction
from math import gcd

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from lib.checklog import Checks
from lib.exactlinalg import det_int, signature, solve
from orevkov_splice_solutions import solutions

NAMED = ("L1t", "L2t", "lt", "Dt")
TABLE_N = 120


class Underivable(Exception):
    pass


# ---------------------------------------------------------------- trees


class Tree:
    """Smooth rational curves meeting transversally in a tree: self-intersections and adjacency."""

    def __init__(self) -> None:
        self.selfint: dict[str, int] = {}
        self.adj: dict[str, list[str]] = {}

    def add(self, name: str, s: int) -> None:
        assert name not in self.selfint, name
        self.selfint[name] = s
        self.adj[name] = []

    def join(self, u: str, v: str) -> None:
        assert v not in self.adj[u]
        self.adj[u].append(v)
        self.adj[v].append(u)

    def names(self) -> list[str]:
        return list(self.selfint)

    def _postorder(self, verts: set[str], root: str) -> tuple[list[str], dict[str, str | None]]:
        parent: dict[str, str | None] = {root: None}
        order, stack = [], [root]
        while stack:
            v = stack.pop()
            order.append(v)
            for w in self.adj[v]:
                if w in verts and w not in parent:
                    parent[w] = v
                    stack.append(w)
        return order[::-1], parent

    def det(self, verts) -> int:
        """det(-intersection matrix) of the induced forest, by the vertex formula (Lemma 2.1 (a) of paper IV) bottom up.
        Integers only, so a zero or negative determinant on the way needs no special case."""
        vs = set(verts)
        done: set[str] = set()
        total = 1
        for r in sorted(vs):
            if r in done:
                continue
            order, parent = self._postorder(vs, r)
            done.update(order)
            full: dict[str, int] = {}
            minus: dict[str, int] = {}
            for v in order:
                kids = [w for w in self.adj[v] if w in vs and parent.get(w) == v]
                prod = 1
                for c in kids:
                    prod *= full[c]
                s = 0
                for i, c in enumerate(kids):
                    term = minus[c]
                    for j, c2 in enumerate(kids):
                        if j != i:
                            term *= full[c2]
                    s += term
                full[v] = -self.selfint[v] * prod - s
                minus[v] = prod
            total *= full[r]
        return total

    def components(self, verts) -> list[set[str]]:
        vs, out, seen = set(verts), [], set()
        for r in sorted(vs):
            if r in seen:
                continue
            order, _ = self._postorder(vs, r)
            seen.update(order)
            out.append(set(order))
        return out

    def branches(self, v: str) -> list[set[str]]:
        return self.components(set(self.selfint) - {v})

    def branch_towards(self, v: str, w: str) -> set[str]:
        return next(b for b in self.branches(v) if w in b)

    def branches_avoiding(self, v: str, avoid: tuple[str, ...]) -> set[str]:
        """Union of the branches at v that contain none of `avoid`."""
        out: set[str] = set()
        for b in self.branches(v):
            if not any(a in b for a in avoid):
                out |= b
        return out

    def path(self, u: str, v: str) -> list[str]:
        _, parent = self._postorder(set(self.selfint), u)
        out = [v]
        while parent[out[-1]] is not None:
            out.append(parent[out[-1]])
        return out[::-1]

    def classify(self, verts, root: str | None = None) -> tuple[str, dict[str, Fraction] | None]:
        """For a connected vertex set: 'pd' if -M is positive definite (the curves are negative definite),
        'psd' if it is positive semidefinite and singular, 'no' otherwise. For 'psd' also the kernel
        vector, normalised to primitive positive integers.
        Pivots of the elimination from the leaves: w_v = b_v - sum over children 1/w_c. -M is a Z-matrix
        on a connected tree, so it is psd and singular iff all non-root pivots are > 0 and the root
        pivot is 0 (a singular irreducible M-matrix has all proper principal minors positive)."""
        vs = set(verts)
        root = root or min(vs)
        order, parent = self._postorder(vs, root)
        w: dict[str, Fraction] = {}
        for v in order:
            val = Fraction(-self.selfint[v])
            for c in self.adj[v]:
                if c in vs and parent.get(c) == v:
                    val -= 1 / w[c]
            w[v] = val
            if v != root and val <= 0:
                return "no", None
        if w[root] > 0:
            return "pd", None
        if w[root] < 0:
            return "no", None
        g: dict[str, Fraction] = {root: Fraction(1)}
        for v in reversed(order):
            if v != root:
                g[v] = g[parent[v]] / w[v]
        den = 1
        for x in g.values():
            den = den * x.denominator // gcd(den, x.denominator)
        ints = {v: int(x * den) for v, x in g.items()}
        common = 0
        for x in ints.values():
            common = gcd(common, x)
        return "psd", {v: Fraction(x // common) for v, x in ints.items()}

    def negative_definite(self, verts) -> bool:
        return all(self.classify(c)[0] == "pd" for c in self.components(verts))

    def matrix(self, order: list[str]) -> list[list[int]]:
        idx = {v: i for i, v in enumerate(order)}
        m = [[0] * len(order) for _ in order]
        for v in order:
            m[idx[v]][idx[v]] = self.selfint[v]
            for w in self.adj[v]:
                if w in idx:
                    m[idx[v]][idx[w]] = 1
        return m

    def solve(self, rhs: dict[str, int], root: str) -> dict[str, Fraction]:
        """The divisor X = sum c_E E with X.E = rhs[E] for every vertex (intersection matrix M).
        Elimination from the leaves towards `root`; rooted at l~, every other pivot belongs to a
        negative definite subtree and is nonzero. A zero pivot falls back to dense elimination."""
        vs = set(self.selfint)
        order, parent = self._postorder(vs, root)
        w: dict[str, Fraction] = {}
        r: dict[str, Fraction] = {}
        for v in order:
            wv, rv = Fraction(self.selfint[v]), Fraction(rhs.get(v, 0))
            for c in self.adj[v]:
                if parent.get(c) == v:
                    wv -= 1 / w[c]
                    rv -= r[c] / w[c]
            if wv == 0:
                names = self.names()
                sol = solve([[Fraction(x) for x in row] for row in self.matrix(names)],
                            [Fraction(rhs.get(v, 0)) for v in names])
                return dict(zip(names, sol))
            w[v], r[v] = wv, rv
        c: dict[str, Fraction] = {root: r[root] / w[root]}
        for v in reversed(order):
            if v != root:
                c[v] = (r[v] - c[parent[v]]) / w[v]
        return c


def canon(t: Tree, label) -> str:
    """Canonical string of a labelled tree (labels from `label(vertex)`), rooted at its centre."""
    deg = {v: len(t.adj[v]) for v in t.selfint}
    left = set(t.selfint)
    layer = [v for v in left if deg[v] <= 1]
    while len(left) > 2:
        nxt = []
        for v in layer:
            left.discard(v)
            for b in t.adj[v]:
                if b in left:
                    deg[b] -= 1
                    if deg[b] == 1:
                        nxt.append(b)
        layer = nxt

    def enc(v: str, par: str | None) -> str:
        kids = sorted(enc(c, v) for c in t.adj[v] if c != par)
        return f"({label(v)}" + "".join(kids) + ")"
    return min(enc(c, None) for c in left)


# ---------------------------------------------------------------- data and chains


def derive(s: dict[str, int]) -> dict[str, int]:
    """The quantities of (11)-(15) not stored by the enumeration; raises Underivable if one is not an integer."""
    def q(num: int, den: int, name: str) -> int:
        if den == 0 or num % den:
            raise Underivable(f"{name} not an integer")
        return num // den
    d = dict(s)
    d["d1"] = q(s["D1"], s["tD1"], "d1")
    d["d2"] = q(s["D2"], s["tD2"], "d2")
    d["k0"] = q(s["m1"], s["R1"], "k0")
    d["k1"] = q(s["m1"] - d["d1"], s["D1"], "k1")
    d["m1p"] = d["k0"] + d["k1"]
    d["k1p"] = s["m1"] - d["m1p"]
    d["k2"] = q(s["m2"] - d["d2"], s["D2"], "k2")
    d["m2p"] = d["k2"] + 1
    d["S2inf"] = q(s["n"], d["m2p"], "S2inf")
    d["m"] = q(s["n2"], d["S2inf"], "m")
    d["x"] = s["a"] + s["n"]
    d["S1inf"] = d["S2inf"] * s["tD1"] * s["tD2"] - d["x"] * s["tQ2"]
    return d


def cf_chain(delta: int, q: int) -> list[int]:
    """[b_1, ..., b_r], b_i >= 2, with det = delta and det(chain minus the first vertex) = q
    (delta/q = b_1 - 1/(b_2 - ...)). Empty for delta = 1, q = 0."""
    out = []
    while q:
        b = -(-delta // q)
        out.append(b)
        delta, q = q, b * q - delta
    return out


def inverse(delta: int, other: int) -> int | None:
    """q with 1 <= q < delta and q * other = 1 mod delta; 0 when delta = 1; None if not solvable."""
    if delta == 1:
        return 0
    if gcd(other, delta) != 1:
        return None
    return pow(other % delta, -1, delta)


def exact(num: int, den: int) -> int | None:
    return num // den if num % den == 0 else None


def build(d: dict[str, int]) -> tuple[Tree | None, dict]:
    """The candidate tree (each chain from its determinant and one congruence). info has the chains (lists of b_i, read from
    the named vertex: A, C, B from L1t/L2t; E from L2t; F, H from Dt), the named weights, and on failure
    'reason'."""
    info: dict = {}
    x, a = d["x"], d["a"]
    s2 = Fraction(d["S2inf"] - a * d["tD2"], x)
    if s2.denominator != 1:
        info["reason"] = "S2 not an integer"
        return None, info
    s2 = int(s2)
    s1 = d["tD1"] * d["tD2"] * s2 - d["tQ2"]
    dA, dB, dC, dH = d["tD1"], d["tQ2"], d["tD2"], a
    dE, dF = d["tD2"] - s2, x + a
    info.update(S1=s1, S2=s2, dets=dict(A=dA, B=dB, C=dC, E=dE, F=dF, H=dH))
    if dE <= 0:
        info["reason"] = "det E <= 0"
        return None, info
    qA, qC, qH = inverse(dA, s1), inverse(dC, s2), inverse(dH, -x)
    for name, q in (("A", qA), ("C", qC), ("H", qH)):
        if q is None:
            info["reason"] = f"congruence for q_{name} not solvable"
            return None, info
    qB = inverse(dB, -dA)
    if qB is None:
        info["reason"] = "congruence for q_B not solvable"
        return None, info
    b1 = exact(1 + qA * dB + qB * dA, dA * dB)
    if b1 is None:
        info["reason"] = "b1 not an integer"
        return None, info
    qF = inverse(dF, -dH)
    if qF is None:
        info["reason"] = "congruence for q_F not solvable"
        return None, info
    bD = exact(1 + qF * dH + qH * dF, dF * dH)
    if bD is None:
        info["reason"] = "b_D not an integer"
        return None, info
    chains = {"A": cf_chain(dA, qA), "B": cf_chain(dB, qB), "C": cf_chain(dC, qC),
              "F": cf_chain(dF, qF), "H": cf_chain(dH, qH)}
    t = Tree()

    def chain(tag: str, start: str) -> str:
        prev = start
        for i, b in enumerate(chains[tag]):
            t.add(f"{tag}{i}", -b)
            t.join(prev, f"{tag}{i}")
            prev = f"{tag}{i}"
        return prev
    t.add("L1t", -b1)
    chain("A", "L1t")
    last_b = chain("B", "L1t")
    w1 = set(t.names())
    tt = t.det(w1 - {last_b})
    qE = inverse(dE, -dC)
    if qE is None:
        info["reason"] = "congruence for q_E not solvable"
        return None, info
    b2 = exact(1 + tt * dC * dE + qC * dE + qE * dC, dC * dE)
    if b2 is None:
        info["reason"] = "b2 not an integer"
        return None, info
    chains["E"] = cf_chain(dE, qE)
    t.add("L2t", -b2)
    t.join(last_b, "L2t")
    chain("C", "L2t")
    last_e = chain("E", "L2t")
    t.add("lt", 0)
    t.join(last_e, "lt")
    t.add("Dt", -bD)
    chain("H", "Dt")
    last_f = chain("F", "Dt")
    t.join(last_f, "lt")
    left = t.branch_towards("lt", last_e)
    right = t.branch_towards("lt", last_f)
    c0 = -1 + t.det(left - {last_e}) + t.det(right - {last_f})
    t.selfint["lt"] = -c0
    info.update(chains=chains, b1=b1, b2=b2, c0=c0, bD=bD, t=tt,
                q=dict(A=qA, B=qB, C=qC, E=qE, F=qF, H=qH))
    return t, info


def verify(t: Tree, d: dict[str, int], info: dict) -> list[str]:
    """Names of the conditions of Fig. 4 and Fig. 6 that the tree violates, each recomputed on the tree."""
    s1, s2, x, a = info["S1"], info["S2"], d["x"], d["a"]
    bad = []

    def want(label: str, ok: bool) -> None:
        if not ok:
            bad.append(label)
    allv = t.names()
    want("det = -1", t.det(allv) == -1)
    want("L1t: dead end = tD1", t.det(t.branches_avoiding("L1t", ("L2t",))) == d["tD1"])
    want("L1t: towards L2t = S1", t.det(t.branch_towards("L1t", "L2t")) == s1)
    want("chain L1t-L2t = tQ2", t.det(t.path("L1t", "L2t")[1:-1]) == d["tQ2"])
    want("L2t: towards L1t = 1", t.det(t.branch_towards("L2t", "L1t")) == 1)
    want("L2t: dead end = tD2", t.det(t.branches_avoiding("L2t", ("L1t", "lt"))) == d["tD2"])
    want("L2t: towards lt = S2", t.det(t.branch_towards("L2t", "lt")) == s2)
    br = t.branches("lt")
    want("lt: two branches of det 1", len(br) == 2 and all(t.det(b) == 1 for b in br))
    want("Dt: towards lt = -x", t.det(t.branch_towards("Dt", "lt")) == -x)
    want("Dt: dead end = a", t.det(t.branches_avoiding("Dt", ("lt",))) == a)
    want("chain L2t-Dt = S2inf", t.det(t.path("L2t", "Dt")[1:-1]) == d["S2inf"])
    beyond = t.branches_avoiding("Dt", ("lt",)) | {"Dt"}
    linf = Tree()
    for v in allv:
        if v not in beyond:
            linf.add(v, t.selfint[v])
    for v in linf.names():
        for w in t.adj[v]:
            if w in linf.selfint and v < w:
                linf.join(v, w)
    want("L_inf: L1t towards L2t = S1inf", linf.det(linf.branch_towards("L1t", "L2t")) == d["S1inf"])
    want("self-intersections (named <= -1 except lt, unnamed <= -2)",
         all(t.selfint[v] <= (-1 if v in NAMED else -2) for v in allv if v != "lt"))
    want("negative definite without lt", t.negative_definite(set(allv) - {"lt"}))
    return bad


def a_end(t: Tree) -> str:
    """The vertex of A farthest from L1t, or L1t if A is empty."""
    ends = sorted((v for v in t.names() if v.startswith("A")), key=lambda v: int(v[1:]))
    return ends[-1] if ends else "L1t"


def fibre_points(t: Tree, d: dict[str, int], factor_m: bool = True) -> tuple[dict[str, int], dict[str, int]]:
    """Z.E for a general fibre of Q and of P. factor_m=False drops the factor m at Dt (the form that
    holds only for m = 1; used to show that the factor is forced)."""
    m = d["m"] if factor_m else 1
    zq: dict[str, int] = {}
    for v, k in ((a_end(t), 1), ("L1t", d["k1"]), ("Dt", m * d["R1"] * d["D2"])):
        zq[v] = zq.get(v, 0) + k
    zp = {"L1t": d["k0"], "Dt": m * d["D1"] * d["D2"]}
    return zq, zp


def degrees(d: dict[str, int]) -> tuple[int, int]:
    """(deg P, deg Q) for every m; Orevkov's (16) for m = 1."""
    m, a = d["m"], d["a"]
    return (d["k0"] * d["tD1"] * d["tD2"] + m * a * d["D1"] * d["D2"],
            d["k1"] * d["tD1"] * d["tD2"] + d["tD2"] + m * a * d["R1"] * d["D2"])


def poles(t: Tree, d: dict[str, int]) -> tuple[dict, list[str]]:
    """P_Q, P_P (coefficients on the boundary curves) and the failed pole conditions."""
    zq, zp = fibre_points(t, d)
    pq, pp = t.solve(zq, "lt"), t.solve(zp, "lt")
    bad = []
    if any(c.denominator != 1 for c in list(pq.values()) + list(pp.values())):
        bad.append("poles not integral")
    pq = {v: int(c) if c.denominator == 1 else c for v, c in pq.items()}
    pp = {v: int(c) if c.denominator == 1 else c for v, c in pp.items()}
    deg_p, deg_q = degrees(d)
    if pq["lt"] != deg_q:
        bad.append("P_Q at lt != deg Q")
    if pp["lt"] != deg_p:
        bad.append("P_P at lt != deg P")
    if d["m"] == 1 and (deg_p, deg_q) != (d["degP"], d["degQ"]):
        bad.append("m = 1 and the degrees differ from Orevkov's (16)")
    beyond = t.branches_avoiding("Dt", ("lt",)) | {"Dt"}
    if any(pq[v] != 0 or pp[v] != 0 for v in beyond):
        bad.append("poles on Dt or H not 0")
    if a_end(t) != "L1t" and pq[a_end(t)] != 0:
        bad.append("P_Q at the end of A not 0")
    if any(c < 0 for c in list(pq.values()) + list(pp.values())):
        bad.append("negative pole order")
    return {"PQ": pq, "PP": pp, "zQ": zq, "zP": zp, "degrees": (deg_p, deg_q)}, bad


def canonical_dot(t: Tree) -> dict[str, int]:
    """K.E = -2 - E^2 for every boundary curve (adjunction)."""
    return {v: -2 - s for v, s in t.selfint.items()}


def analyse(s: dict[str, int], all_m: bool = False) -> dict:
    """status: 'underivable', 'no candidate' (a step of the construction fails), 'not realisable'
    (the candidate tree violates a condition), 'realisable'. Poles for m = 1, and for every m with
    all_m=True. Why the default stays m = 1: boundary_scan.py and limit_curve_check.py, which import this
    one, count on 'out of scope: m >= 2' (their outputs were recorded with it)."""
    out: dict = {"solution": s, "reasons": [], "tree": None, "poles": None, "pole_failures": []}
    try:
        d = derive(s)
    except Underivable as exc:
        out.update(status="underivable", reasons=[str(exc)])
        return out
    out["data"] = d
    t, info = build(d)
    out["info"] = info
    if t is None:
        out.update(status="no candidate", reasons=[info["reason"]])
        return out
    out["tree"] = t
    bad = verify(t, d, info)
    if bad:
        out.update(status="not realisable", reasons=bad)
        return out
    out["status"] = "realisable"
    if d["m"] == 1 or all_m:
        out["poles"], out["pole_failures"] = poles(t, d)
    else:
        out["pole_failures"] = ["out of scope: m >= 2"]
    return out


def describe(t: Tree, info: dict) -> str:
    c = info["chains"]
    return (f"A={c['A']} L1t={t.selfint['L1t']} B={c['B']} L2t={t.selfint['L2t']} C={c['C']} E={c['E']} "
            f"lt={t.selfint['lt']} F={c['F']} Dt={t.selfint['Dt']} H={c['H']}")


# ---------------------------------------------------------------- checks


def check_n9(check: Checks) -> None:
    sols = solutions(9)
    check("N = 9: one solution, (R1, D1, tQ2, D2, n, a) = (3, 4, 5, 4, 2, 1)",
          len(sols) == 1 and tuple(sols[0][k] for k in ("R1", "D1", "tQ2", "D2", "n", "a")) == (3, 4, 5, 4, 2, 1))
    r = analyse(sols[0])
    check(f"N = 9: realisable ({r['status']}{': ' + ', '.join(r['reasons']) if r['reasons'] else ''})",
          r["status"] == "realisable")
    if r["status"] != "realisable":
        return
    t, info = r["tree"], r["info"]
    want = {"A": [2, 2, 2], "B": [5], "C": [2, 2, 2], "E": [5], "F": [2, 2, 2], "H": []}
    named = {v: t.selfint[v] for v in NAMED}
    check(f"N = 9: the tree computed by hand ({describe(t, info)}; {len(t.names())} curves)",
          info["chains"] == want and named == {"L1t": -1, "L2t": -2, "lt": -1, "Dt": -1})
    print(f"     note: the hand-computed chains give {sum(map(len, want.values())) + 4} curves")
    pq, pp = r["poles"]["PQ"], r["poles"]["PP"]
    check(f"N = 9: P_Q at l~ = {pq['lt']} = 48 = deg Q, P_P at l~ = {pp['lt']} = 64 = deg P, pole conditions hold"
          + (f" (fail: {r['pole_failures']})" if r["pole_failures"] else ""),
          pq["lt"] == 48 == r["data"]["degQ"] and pp["lt"] == 64 == r["data"]["degP"] and not r["pole_failures"])
    cross_check(t, r["poles"]["zQ"], check, "N = 9")


def cross_check(t: Tree, z: dict[str, int], check: Checks, tag: str) -> None:
    """The tree determinant and solver against the dense exact ones."""
    names = t.names()

    def dense_det(sub: list[str]) -> int:
        return det_int([[-x for x in row] for row in t.matrix(sub)])
    ok = t.det(names) == dense_det(names)
    for v in names:
        sub = [w for w in names if w != v]
        ok &= t.det(sub) == dense_det(sub)
    dense = solve([[Fraction(x) for x in row] for row in t.matrix(names)], [Fraction(z.get(v, 0)) for v in names])
    ok &= dict(zip(names, dense)) == t.solve(z, "lt")
    without = [v for v in names if v != "lt"]
    _, pos, neg = signature([[Fraction(x) for x in row] for row in t.matrix(without)])
    ok &= (neg == len(without)) == t.negative_definite(set(without))
    check(f"{tag}: the tree determinant (whole tree and every vertex removed), the tree solver and the "
          "definiteness test agree with lib/exactlinalg.py", ok)


def gamma_k_expected(k: int) -> dict:
    """Gamma_k (the tree of Proposition 6.3 (a) of paper IV with d_R = k and l~ inserted) in the names of this
    script, and G_k (the divisor G of Proposition 6.3 (b))."""
    chains = {"A": [k, 7], "B": [2] * (k - 2) + [3, 2, 2, 2, 2], "C": [2, 2], "E": [4], "F": [4, 2, 2], "H": [2, 2]}
    named = {"L1t": -1, "L2t": -3, "lt": -1, "Dt": -1}
    # B from L1t: C_{k-2}, ..., C_1, E16, E15, E14, E13, E12; F from Dt: E3, E2, E1
    g = {"L1t": 1, "L2t": 6, "C0": 4, "C1": 2, "E0": 9, "lt": 30, "F0": 3, "F1": 12, "F2": 21}
    for i in range(k - 1):
        g[f"B{i}"] = 1
    for j, m in enumerate((2, 3, 4, 5)):
        g[f"B{k - 1 + j}"] = m
    # Orevkov's names E_j of Fig. 20 (C_j in Section 6.3 of paper IV), for the comparison (k = 3: C2 = E19, C1 = E18)
    fig20_names = {"A1": "E11", "A0": "E17", "L1t": f"C{k - 1}", "L2t": "E10", "C0": "E9", "C1": "E8", "E0": "E7",
            "lt": "E0", "F2": "E1", "F1": "E2", "F0": "E3", "Dt": "E6", "H0": "E5", "H1": "E4"}
    for i in range(k - 2):
        fig20_names[f"B{i}"] = f"C{k - 2 - i}"
    for j, e in enumerate(("E16", "E15", "E14", "E13", "E12")):
        fig20_names[f"B{k - 2 + j}"] = e
    return {"chains": chains, "named": named, "G": g, "names": fig20_names}


# Orevkov2001, Fig. 20: (p_j, q_j), the pole orders of P and Q along E_j.
FIG20 = {"E11": (1, 0), "E17": (7, 1), "E19": (20, 3), "E18": (20, 3), "E16": (20, 3), "E15": (40, 6),
         "E14": (60, 9), "E13": (80, 12), "E12": (100, 15), "E10": (120, 18), "E7": (180, 27), "E0": (600, 90),
         "E1": (420, 63), "E2": (240, 36), "E3": (60, 9), "E6": (0, 0), "E5": (-20, -3), "E4": (-40, -6),
         "E9": (80, 12), "E8": (40, 6)}


def a3_family(k: int) -> dict | None:
    found = [s for s in solutions(7 * k)
             if (s["n"], s["a"], s["R1"], s["D1"], s["D2"]) == (4, 3, k, 7 * k - 1, 3)]
    return found[0] if len(found) == 1 else None


def check_a3(check: Checks) -> None:
    bad: list[str] = []
    for k in range(2, 13):
        s = a3_family(k)
        if s is None:
            bad.append(f"k={k}: not exactly one solution")
            continue
        r = analyse(s)
        if r["status"] != "realisable" or r["pole_failures"]:
            bad.append(f"k={k}: {r['status']} {r['reasons']} {r['pole_failures']}")
            continue
        t, info, exp = r["tree"], r["info"], gamma_k_expected(k)
        if info["chains"] != exp["chains"] or {v: t.selfint[v] for v in NAMED} != exp["named"]:
            bad.append(f"k={k}: tree {describe(t, info)}")
            continue
        g = exp["G"]
        want = {v: k * g.get(v, 0) + (1 if v == "A0" else 0) for v in t.names()}
        if r["poles"]["PQ"] != want:
            bad.append(f"k={k}: P_Q != k G_k + E17")
        if k == 3:
            names = {v: {"C2": "E19", "C1": "E18"}.get(e, e) for v, e in exp["names"].items()}
            pq, pp = r["poles"]["PQ"], r["poles"]["PP"]
            mism = [v for v in t.names() if names[v] not in ("E5", "E4")
                    and (pp[v], pq[v]) != FIG20[names[v]]]
            beyond = {names[v]: (pp[v], pq[v]) for v in ("H0", "H1")}
            print(f"     k = 3, Fig. 20 at E5, E4 (the chain beyond D~): printed {FIG20['E5']}, {FIG20['E4']}; "
                  f"poles of P - c, Q - c here {beyond['E5']}, {beyond['E4']}")
            if mism or len(t.names()) != 20:
                bad.append(f"k=3: Fig. 20 differs at {[names[v] for v in mism]}")
        if k in (2, 3):
            cross_check(t, r["poles"]["zQ"], check, f"a = 3, k = {k}")
    check("the a = 3 family, k = 2..12: the tree is Gamma_k, P_Q = k G_k + E17, P_Q and P_P at l~ are the degrees, "
          "no poles on D~ and beyond, and for k = 3 (p_j, q_j) are those printed in Orevkov2001, Fig. 20 on the 18 "
          "curves other than E5, E4" + (f"; fails: {bad}" if bad else ""), not bad)


def chain_det(bs: list[int]) -> int:
    """det of the chain [b_1, ..., b_r] (1 for the empty chain)."""
    a, b = 1, 0
    for x in reversed(bs):
        a, b = x * a - b, a
    return a


def in_semigroup(gens: tuple[int, ...], kmax: int) -> list[bool]:
    ok = [False] * (kmax + 1)
    ok[0] = True
    for k in range(1, kmax + 1):
        ok[k] = any(k >= g and ok[k - g] for g in gens)
    return ok


def semigroup_violated(p: int, q: int, alpha: int, beta: int) -> bool:
    """Whether #(<p, q> in [1, k]) > #(<alpha, beta> in [1, k]) for some k (Theorem 1.3 (c) of paper IV fails)."""
    kmax = 2 * alpha * beta + 2 * p * q
    lim, gen = in_semigroup((alpha, beta), kmax), in_semigroup((p, q), kmax)
    n_lim = n_gen = 0
    for k in range(1, kmax + 1):
        n_lim += lim[k]
        n_gen += gen[k]
        if n_gen > n_lim:
            return True
    return False


def coprimality(d: dict[str, int]) -> tuple[bool, list[str]]:
    """Theorem 1.1 of paper IV from the data alone: (S2 and S1 are integers, the violated gcd conditions)."""
    x, a = d["x"], d["a"]
    if (d["S2inf"] - a * d["tD2"]) % x:
        return False, []
    s2 = (d["S2inf"] - a * d["tD2"]) // x
    s1 = d["tD1"] * d["tD2"] * s2 - d["tQ2"]
    bad = [name for name, ok in (("gcd(tD2, S2)", gcd(d["tD2"], s2) == 1), ("gcd(tD1, S1)", gcd(d["tD1"], s1) == 1),
                                 ("gcd(a, n)", gcd(a, d["n"]) == 1)) if not ok]
    return True, bad


def table_counts(n_max: int) -> dict:
    """The counts of Table 4 of paper IV and of the text around it, for all m (key 'all') and
    for m = 1 (key 'm1'), and the facts the text states about them."""
    from collections import Counter
    out: dict = {"total": 0, "not integral": 0, "violated": Counter(), "two violated": 0, "three violated": 0,
                 "tree iff Theorem 1.1": True, "pole failures": [], "factor m not forced": [],
                 "min and semigroup differ": [], "all": Counter(), "m1": Counter(), "remaining": [],
                 "excluded k1 >= 2": [], "excluded S1inf = 2": set(), "excluded m >= 2": [], "satisfying m >= 2": [],
                 "S1inf >= 3 with a vertex": [], "a + n >= tD1": Counter(), "j range": set()}
    for n_top in range(2, n_max + 1):
        for s in solutions(n_top):
            out["total"] += 1
            r = analyse(s, all_m=True)
            d = derive(s)
            integral, bad = coprimality(d)
            if not integral:
                out["not integral"] += 1
            for name in bad:
                out["violated"][name] += 1
            out["two violated"] += len(bad) == 2
            out["three violated"] += len(bad) == 3
            if integral and bad:
                out["violated"]["any"] += 1
            if (r["status"] == "realisable") != (integral and not bad):
                out["tree iff Theorem 1.1"] = False
            if r["status"] != "realisable":
                continue
            # Why "P_Q at the end of A not 0" is left out: it is a diagnostic of poles(), not one of the
            # conditions checked here (it fails for many solutions with m = 1 as well).
            failed = [f for f in r["pole_failures"] if f != "P_Q at the end of A not 0"]
            if failed:
                out["pole failures"].append((d["N"], d["m"], failed))
            t = r["tree"]
            if d["m"] >= 2:
                zq, zp = fibre_points(t, d, factor_m=False)
                pq, pp = t.solve(zq, "lt"), t.solve(zp, "lt")
                if pq["Dt"] == 0 and pp["Dt"] == 0:
                    out["factor m not forced"].append(d["N"])
            s1inf, alpha, beta, x = d["S1inf"], d["S2inf"], d["tD2"], d["x"]
            col = "1" if s1inf == 1 else "2" if s1inf == 2 else ">=3"
            keys = ["all"] + (["m1"] if d["m"] == 1 else [])
            for key in keys:
                out[key]["satisfying"] += 1
                out[key][col] += 1
            if col == ">=3":
                chain_a = r["info"]["chains"]["A"]
                for j in range(len(chain_a)):
                    if chain_det(chain_a[:j]) == s1inf and chain_det(chain_a[j + 1:]) == x:
                        pq, pp = r["poles"]["PQ"], r["poles"]["PP"]
                        out["S1inf >= 3 with a vertex"].append(
                            (d["N"], (d["n"], d["n1"], d["n2"]), (s1inf * d["k0"], s1inf * d["k1"]), (alpha, beta),
                             (pp["L1t"], pq["L1t"])))
                        break
                continue
            if x >= d["tD1"]:
                out["a + n >= tD1"][(col, d["m"])] += 1
                if col == "1":
                    q_a = chain_det(r["info"]["chains"]["A"][1:]) if r["info"]["chains"]["A"] else 0
                    j = (x - q_a) // d["tD1"]
                    if (x - q_a) % d["tD1"] or j < 1:
                        out["j range"].add("q_A not = x mod tD1")
                    kind = "A empty" if not r["info"]["chains"]["A"] else "j = 1" if j == 1 else "j >= 2"
                    out["a + n >= tD1"][kind] += 1
                    if kind == "A empty":
                        out["j range"].add(j)
                continue
            genus = (alpha - 1) * (beta - 1) // 2
            p, q = s1inf * d["k0"], s1inf * d["k1"]
            excluded = s1inf * min(d["k0"], d["k1"]) < min(beta, alpha)
            if genus >= 1 and excluded != semigroup_violated(p, q, alpha, beta):
                out["min and semigroup differ"].append(d["N"])
            for key in keys:
                out[key][col + " hyp"] += 1
                out[key][col + (" genus 0" if genus == 0 else " genus >= 1")] += 1
                if genus >= 1:
                    out[key][col + (" excluded" if excluded else " remaining")] += 1
                    if excluded and col == "1" and d["k1"] == 1:
                        out[key]["1 excluded k1 = 1"] += 1
            row = (d["N"], d["m"], (d["n"], d["n1"], d["n2"]), d["a"], (d["R1"], d["D1"], d["D2"]), genus, (p, q),
                   (alpha, beta), r["poles"]["degrees"])
            if genus >= 1 and not excluded:
                out["remaining"].append(row)
            if genus >= 1 and excluded:
                if col == "1" and d["k1"] >= 2:
                    out["excluded k1 >= 2"].append(row + ((d["k0"], d["k1"]),))
                if col == "2":
                    out["excluded S1inf = 2"].add(((d["n"], d["n1"], d["n2"]), d["k1"]))
                if d["m"] >= 2:
                    out["excluded m >= 2"].append(row + ((d["k0"], d["k1"]),))
            if d["m"] >= 2:
                out["satisfying m >= 2"].append(row)
    return out


def check_table(check: Checks) -> None:
    c = table_counts(TABLE_N)
    columns = ("", " hyp", " genus 0", " genus >= 1", " excluded", " remaining")

    def col(key: str, name: str) -> tuple[int, ...]:
        return tuple(c[key][name + suffix] for suffix in columns)
    print(f"     N <= {TABLE_N}: {c['total']} solutions; S2, S1 not integers: {c['not integral']}; "
          f"violating Theorem 1.1: {c['violated']['any']} ({c['violated']['gcd(tD2, S2)']} / "
          f"{c['violated']['gcd(tD1, S1)']} / {c['violated']['gcd(a, n)']}; two conditions {c['two violated']}, "
          f"three {c['three violated']}); satisfying: {c['all']['satisfying']}, with m = 1: {c['m1']['satisfying']}")
    for key in ("all", "m1"):
        print(f"     {key:3s}: S1inf = 1 (all / a + n < tD1 / genus 0 / genus >= 1 / excluded / remaining) "
              f"{col(key, '1')}, k1 = 1 among the excluded {c[key]['1 excluded k1 = 1']}; S1inf = 2 {col(key, '2')}; "
              f"S1inf >= 3 {c[key]['>=3']}")
    print(f"     a + n >= tD1 (column, m): {dict(sorted((k, v) for k, v in c['a + n >= tD1'].items() if isinstance(k, tuple)))}; "
          f"S1inf = 1: A non-empty and j = 1: {c['a + n >= tD1']['j = 1']}, j >= 2: {c['a + n >= tD1']['j >= 2']}, "
          f"A empty: {c['a + n >= tD1']['A empty']} with j in {sorted(c['j range'], key=str)}")
    print("     (N, m, (n, n1, n2), a, (R1, D1, D2), g, (S1inf k0, S1inf k1), (S2inf, tD2), (deg P, deg Q)):")
    for name in ("remaining", "excluded k1 >= 2", "excluded m >= 2", "satisfying m >= 2"):
        for row in c[name]:
            print(f"       {name}: {row}")
    print(f"     excluded with S1inf = 2, ((n, n1, n2), k1): {sorted(c['excluded S1inf = 2'])}")
    vertex = c["S1inf >= 3 with a vertex"]
    print(f"     S1inf >= 3 with a vertex w_j as in Section 7 (b): {len(vertex)}; "
          f"N = 117: {[v for v in vertex if v[0] == 117]}")
    check(f"N <= {TABLE_N}: S2 and S1 are integers for all {c['total']} solutions, and the violations of Theorem 1.1 "
          "come from the three gcd conditions only", c["not integral"] == 0)
    check(f"N <= {TABLE_N}: the boundary tree exists exactly when the conditions of Theorem 1.1 hold",
          c["tree iff Theorem 1.1"])
    check(f"N <= {TABLE_N}, every m: P_P and P_Q (with the factor m at Dt) are effective, integral, 0 on Dt and H, "
          "and their coefficients at l~ are the degrees k0 tD1 tD2 + m a D1 D2, k1 tD1 tD2 + tD2 + m a R1 D2"
          + (f"; fails: {c['pole failures']}" if c["pole failures"] else ""), not c["pole failures"])
    check(f"N <= {TABLE_N}, m >= 2: without the factor m, P_P or P_Q has a pole along Dt",
          not c["factor m not forced"])
    check(f"N <= {TABLE_N}, genus >= 1: the inequality of Corollary 1.4 fails exactly when the semigroup condition of "
          "Theorem 1.3 (c) fails", not c["min and semigroup differ"])
    # The numbers printed in paper IV (Table 4 and the text after it in Section 6.5; Section 7).
    want_all = {"satisfying": 587, "1": (445, 235, 154, 81, 78, 3), "2": (66, 41, 32, 9, 8, 1), ">=3": 76,
                "k1 = 1": 74}
    want_m1 = {"satisfying": 581, "1": (439, 229, 149, 80, 77, 3), "2": (66, 41, 32, 9, 8, 1), ">=3": 76,
               "k1 = 1": 73}
    for key, want in (("all", want_all), ("m1", want_m1)):
        got = {"satisfying": c[key]["satisfying"], "1": col(key, "1"), "2": col(key, "2"), ">=3": c[key][">=3"],
               "k1 = 1": c[key]["1 excluded k1 = 1"]}
        check(f"N <= {TABLE_N}, {'all m' if key == 'all' else 'm = 1 (cross-check)'}: the counts of Table 4 {want}",
              got == want)
    check(f"N <= {TABLE_N}: 857 solutions, 270 violating Theorem 1.1 (156 / 117 / 7, ten violating two conditions)",
          (c["total"], c["violated"]["any"], c["violated"]["gcd(tD2, S2)"], c["violated"]["gcd(tD1, S1)"],
           c["violated"]["gcd(a, n)"], c["two violated"], c["three violated"]) == (857, 270, 156, 117, 7, 10, 0))
    other = {k: v for k, v in c["a + n >= tD1"].items() if isinstance(k, tuple)}
    check(f"N <= {TABLE_N}: a + n >= tD1 for 210 solutions with S1inf = 1 and 25 with S1inf = 2, all with m = 1; "
          "of the 210, 64 / 52 / 94 (A non-empty and j = 1 / j >= 2 / A empty, 3 <= j <= 8)",
          other == {("1", 1): 210, ("2", 1): 25}
          and (c["a + n >= tD1"]["j = 1"], c["a + n >= tD1"]["j >= 2"], c["a + n >= tD1"]["A empty"]) == (64, 52, 94)
          and c["j range"] <= set(range(3, 9)))
    check(f"N <= {TABLE_N}: 29 numerical types with S1inf >= 3 have a vertex w_j as in Section 7 (b)", len(vertex) == 29)


def main() -> int:
    check = Checks()
    check_n9(check)
    check_a3(check)
    check_table(check)
    return check.summary()


if __name__ == "__main__":
    sys.exit(main())
