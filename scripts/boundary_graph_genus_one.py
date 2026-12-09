"""Boundary graphs at infinity for the data S(e) (topological degree 9e), built from Orevkov's rules.

The data S(e) are those of paper II, Definition 3.1 (paper II: R. Adachi, "An elliptic obstruction
for Orevkov maps with the data S(e), e = 1 (mod 3)"; paper I: R. Adachi, "Orevkov maps: the boundary
of a possible counterexample to the plane Jacobian conjecture"). For e prime to 3 they are the
solutions of Orevkov's equations (8)-(16) with

    N = 9e, n = 2, a = 1, x = 3, R1 = 3, D1 = 4e, tD1 = 4, d1 = e, m1 = 9e, n1 = 1, k0 = 3e,
    k1 = 2, m1' = 3e + 2, k1' = 6e - 2, R2 = 24e^2 + e - 2, D2 = tD2 = 3e + 1, d2 = 1,
    m2 = 3e + 2, n2 = 1, k2 = 1, m2' = 2, Q2 = (4e + 1)(3e + 2), tQ2 = 4e + 1.

The code and the printed lines use Orevkov's names (tD1 is D~_1, S1inf and S2inf are S~_1^inf and
S~_2^inf); paper I, Table 3 gives the papers' names for them (for instance R1 = d_R, D1 = d_D,
D2 = d_2, Q2 = d_Q, d1 = iota_D, a = d_H, x = -d_inf). The tilde is written after the letter:
L~1, L~2, D~, l~ are the curves of the domain over L1, L2, D, l. In the printed lines, a "dead
end" is a twig of L and the "weight" of a branch is its determinant (Orevkov prints determinants
as weights on the edges of his splice diagrams). Orevkov's (8)-(15) are the relations
(Or8)-(Or15) of paper I, Lemma 4.6 and Proposition 6.1 (a); (16) gives the degrees of P and Q.

Source: S. Yu. Orevkov, "Counter-examples to the 'Jacobian conjecture at infinity'" (2001),
Sections 1 and 2 (Fig. 4-6, Propositions 1.1-1.9, 2.1, 2.2). The numbers of propositions in the
code are Orevkov's.

What is built, for each e:
  1. The range graph L: the resolution at infinity of the branch curve D and the line l, in two
     toric stages. Stage 1 resolves the contact of D with l at the base point of the pencil v = const;
     its node is L1, the ray (D1 - R1, D1) in the coordinates (ord z, ord s), z = v/u, s = 1/u.
     Stage 2 starts at the free point of L1 that D passes through; its node is L2, the ray (D2, Q2).
     The pole orders of u and v on every curve are read off the rays.
  2. The source graph L~ (the boundary on the side of the domain): over each linear chain of L, the
     preimage is a toric covering given by a sublattice Lambda of Z^2 of index N (Proposition 1.6);
     the source chain is the primitive subdivision obtained by adding the rays of the range fan
     (Proposition 1.9(2)). The numbers of branches and their local degrees are those of Fig. 6 and
     (12). Over the point L2 meet D the covering is unimodular; the line l~ is inserted there as the
     ray (alpha, beta), with alpha = deg Q / (pole order of v on L2), and beta and the
     self-intersection of D~ are found by requiring both branches of L~ at l~ to have determinant 1
     (Proclaim 1.3(b)).
     Self-intersections of the preimages of L1 and L2 come from the projection formula
     n C~^2 = m C^2 - (sum over neighbours contracted to a point of C of their coefficient on C),
     so the fibre condition F.C = 0 at those curves is a check, not an input.
  3. The determinants that Orevkov's Fig. 6 prints at L~1, L~2 and D~, and Proclaim 1.3, for every e.
  4. The fibre of Q over infinity made relatively minimal, and the result compared with the
     conditions (A1)-(A4) of paper II, Definition 3.6 (the fibre IV*, the three sections, the
     curve D~ and its multiplicities), and the canonical class of the result.
"regular" in the printed lines is the graph of step 2; "reduced" is that graph after contracting
(-1)-curves of valence 2 that are neither l~ nor a preimage of L1, L2. Run on its own, the script
also compares the reduced graph for e = 1 with a graph written down by hand in an independent
check, read from the file REFEREE below. That file is not among the published scripts; where it is
absent, these two comparisons are skipped.
boundary_graph_general_e.py does not need it: it uses only the construction (series_data,
range_graph, source_graph, minimise_fibre, eliminate, canon, cusp_sequence).

Where the result disagrees with the expectation, the script prints a failure and goes on: the
expectations come from an assumption that this script is meant to test.

Run:  python -I scripts/boundary_graph_genus_one.py [e ...]      (default e = 1 2 4 5 7 8)
"""

from __future__ import annotations

import functools
import heapq
import pathlib
import sys
from fractions import Fraction
from math import gcd

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from lib.checklog import Checks
from lib.exactlinalg import det_int, signature
from orevkov_splice_solutions import solutions

ROOT = pathlib.Path(__file__).resolve().parents[1]
REFEREE = ROOT / "research" / "referee" / "Q027" / "fibre_at_infinity.py"
BETA_MAX = 400  # search range for the second coordinate of the ray of l~


# ---------------------------------------------------------------- data


def series_data(e: int) -> dict[str, int]:
    return {
        "N": 9 * e, "n": 2, "a": 1, "m": 1, "x": 3, "S1inf": 1, "S2inf": 1,
        "R1": 3, "D1": 4 * e, "tD1": 4, "d1": e, "m1": 9 * e, "n1": 1, "k0": 3 * e, "k1": 2,
        "m1p": 3 * e + 2, "k1p": 6 * e - 2,
        "R2": 24 * e * e + e - 2, "D2": 3 * e + 1, "tD2": 3 * e + 1, "d2": 1, "m2": 3 * e + 2,
        "n2": 1, "k2": 1, "m2p": 2,
        "Q2": (4 * e + 1) * (3 * e + 2), "tQ2": 4 * e + 1,
        "degP": 16 * e * (3 * e + 1), "degQ": 12 * (3 * e + 1),
    }


def check_data(e: int, d: dict[str, int], check: Checks) -> None:
    F = Fraction
    eqs = {
        "(8)": gcd(d["D1"], d["R1"]) == 1 and gcd(d["D2"], d["R2"]) == 1,
        "(9)": -d["Q2"] == d["R2"] - d["R1"] * d["D1"] * d["D2"],
        "(10)": -d["x"] * d["tQ2"] == d["S1inf"] - d["S2inf"] * d["tD1"] * d["tD2"],
        "(11)": d["D1"] == d["d1"] * d["tD1"] and d["D2"] == d["d2"] * d["tD2"]
        and F(d["tQ2"], d["Q2"]) == F(d["n1"], d["m2"]) == F(d["n2"], d["m1p"])
        and F(d["S2inf"]) == F(d["n2"], d["m"]) == F(d["n"], d["m2p"]),
        "(12)": d["k0"] * d["R1"] == d["d1"] + d["k1"] * d["D1"] == d["m1p"] + d["k1p"] == d["m1"]
        and d["d2"] + d["k2"] * d["D2"] == d["m2"],
        "(13)": d["m1p"] == d["k1"] + d["k0"] and d["m2p"] == d["k2"] + 1,
        "(14)": F(d["tD1"] * d["S1inf"], d["x"]) == F(d["n1"], d["m1"]) * d["R1"] * d["D1"]
        and F(d["tD2"] * d["tQ2"] * d["S2inf"], d["S1inf"]) == F(d["n2"], d["m2"]) * d["Q2"] * d["D2"],
        "(15)": d["x"] == d["a"] + d["n"],
        "(16)": d["degP"] == d["k0"] * d["tD1"] * d["tD2"] + d["a"] * d["D1"] * d["D2"]
        and d["degQ"] == d["k1"] * d["tD1"] * d["tD2"] + d["tD2"] + d["a"] * d["R1"] * d["D2"],
        "N = m1 n1": d["N"] == d["m1"] * d["n1"],
    }
    bad = [k for k, ok in eqs.items() if not ok]
    check(f"e={e}: the data satisfy (8)-(16)" + (f" (fail: {bad})" if bad else ""), not bad)
    keys = ("R1", "D1", "tD1", "R2", "D2", "tD2", "m2", "n2", "Q2", "tQ2", "n", "a", "degP", "degQ")
    found = [s for s in solutions(9 * e) if all(s[k] == d[k] for k in keys)]
    check(f"e={e}: the data are among the solutions with N = {9 * e} of orevkov_splice_solutions.py",
          len(found) == 1)


# ---------------------------------------------------------------- fans


def cross(u: tuple[int, int], v: tuple[int, int]) -> int:
    return u[0] * v[1] - u[1] * v[0]


def fan_rays(target: tuple[int, int]) -> list[tuple[int, int]]:
    """Rays of the minimal regular fan between (1, 0) and (0, 1) containing `target`
    (the Stern-Brocot ancestors), sorted by angle. These are the satellite blow-ups."""
    left, right, rays = (1, 0), (0, 1), []
    while True:
        med = (left[0] + right[0], left[1] + right[1])
        rays.append(med)
        if med == target:
            break
        if cross(med, target) > 0:
            left = med
        else:
            right = med
    return sorted(rays, key=lambda r: Fraction(r[1], r[0]))


def fan_weight(prev: tuple[int, int], ray: tuple[int, int], nxt: tuple[int, int]) -> int:
    """Self-intersection -k of the curve of `ray`, from prev + next = k ray."""
    s = (prev[0] + nxt[0], prev[1] + nxt[1])
    k = s[0] // ray[0] if ray[0] else s[1] // ray[1]
    assert (k * ray[0], k * ray[1]) == s, (prev, ray, nxt)
    return -k


def hj(u: tuple[int, int], w: tuple[int, int]) -> list[tuple[int, int]]:
    """Interior rays of the minimal primitive subdivision of the cone (u, w) (Hirzebruch-Jung)."""
    out = []
    d = cross(u, w)
    assert d > 0
    while d > 1:
        c = next(c for c in range(d) if (w[0] + c * u[0]) % d == 0 and (w[1] + c * u[1]) % d == 0)
        v = ((w[0] + c * u[0]) // d, (w[1] + c * u[1]) // d)
        out.append(v)
        u, d = v, c
    return out


# ---------------------------------------------------------------- configurations of curves


class Config:
    """Curves with pole orders of Q (q) and P (p), self-intersections (s), images, and intersections."""

    def __init__(self) -> None:
        self.q: dict[str, int] = {}
        self.p: dict[str, int | None] = {}
        self.s: dict[str, int] = {}
        self.img: dict[str, tuple] = {}
        self.meet: dict[str, dict[str, int]] = {}

    def add(self, name: str, q: int, s: int, p: int | None, img: tuple) -> None:
        assert name not in self.q, name
        self.q[name], self.s[name], self.p[name], self.img[name] = q, s, p, img
        self.meet[name] = {}

    def join(self, a: str, b: str, k: int = 1) -> None:
        self.meet[a][b] = self.meet[a].get(b, 0) + k
        self.meet[b][a] = self.meet[b].get(a, 0) + k

    def copy(self) -> Config:
        c = Config()
        c.q, c.p, c.s, c.img = dict(self.q), dict(self.p), dict(self.s), dict(self.img)
        c.meet = {a: dict(m) for a, m in self.meet.items()}
        return c

    def names(self) -> list[str]:
        return list(self.q)

    def fibre_dot(self, a: str) -> int:
        return self.q[a] * self.s[a] + sum(self.q[b] * k for b, k in self.meet[a].items())

    def branch(self, v: str, towards: str, without: frozenset[str] = frozenset()) -> list[str]:
        seen, stack, out = {v} | set(without), [towards], []
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            out.append(x)
            stack.extend(self.meet[x])
        return out

    def contract(self, a: str) -> dict[str, int]:
        nb = dict(self.meet[a])
        for b, k in nb.items():
            self.s[b] += k * k
            del self.meet[b][a]
        bs = list(nb)
        for i in range(len(bs)):
            for j in range(i + 1, len(bs)):
                self.join(bs[i], bs[j], nb[bs[i]] * nb[bs[j]])
        for dct in (self.q, self.p, self.s, self.img, self.meet):
            del dct[a]
        return nb


def postorder(cfg: Config, verts: set[str], root: str) -> tuple[list[str], dict[str, str | None]]:
    parent: dict[str, str | None] = {root: None}
    order, stack = [], [root]
    while stack:
        v = stack.pop()
        order.append(v)
        for c in cfg.meet[v]:
            if c in verts and c not in parent:
                parent[c] = v
                stack.append(c)
    assert len(order) == len(verts), "not connected"
    return order[::-1], parent


def det_minus(cfg: Config, verts: list[str]) -> int:
    """det(-M) of the intersection matrix on `verts` (a tree with simple edges), division-free."""
    vs = set(verts)
    if not vs:
        return 1
    order, parent = postorder(cfg, vs, verts[0])
    full: dict[str, int] = {}
    bar: dict[str, int] = {}
    for v in order:
        kids = [c for c in cfg.meet[v] if c in vs and parent.get(c) == v]
        assert all(cfg.meet[v][c] == 1 for c in kids)
        ds = [full[c] for c in kids]
        prod = 1
        for x in ds:
            prod *= x
        pre = [1]
        for x in ds:
            pre.append(pre[-1] * x)
        suf = [1]
        for x in reversed(ds):
            suf.append(suf[-1] * x)
        suf.reverse()
        corr = sum(bar[c] * pre[i] * suf[i + 1] for i, c in enumerate(kids))
        bar[v] = prod
        full[v] = -cfg.s[v] * prod - corr
    return full[order[-1]]


def eliminate(cfg: Config, verts: list[str], rhs: dict[str, Fraction] | None = None
              ) -> tuple[Fraction, int, int, dict[str, Fraction]]:
    """Leaf-to-root elimination of the intersection matrix M on a tree (a congruence, so the signs
    of the pivots give the inertia). Returns (det M, #positive, #negative, solution of M x = rhs).
    When a vertex c is left with pivot 0, it is eliminated together with its parent p as the block
    [[0, w], [w, *]] (one positive and one negative eigenvalue, determinant -w^2): c's equation fixes
    x_p, and since c meets nothing else, the rest of the matrix is unchanged.
    Why not just pick another root: the regular graphs have singular subtrees for every root."""
    vs = set(verts)
    b = rhs if rhs is not None else {v: Fraction(0) for v in verts}
    order, parent = postorder(cfg, vs, verts[0])
    state: dict[str, str] = {}
    piv: dict[str, Fraction] = {}
    r: dict[str, Fraction] = {}
    x: dict[str, Fraction] = {}
    pair: dict[str, tuple[str, Fraction, Fraction, int]] = {}
    det, pos, neg = Fraction(1), 0, 0

    def w(v: str) -> int:
        par = parent[v]
        return cfg.meet[v][par] if par is not None else 0

    for v in order:
        diag, rr, zeros = Fraction(cfg.s[v]), Fraction(b[v]), []
        for c in cfg.meet[v]:
            if c not in vs or parent.get(c) != v:
                continue
            if state[c] == "pivot":
                diag -= Fraction(w(c) ** 2) / piv[c]
                rr -= w(c) * r[c] / piv[c]
            elif state[c] == "zero":
                zeros.append(c)
            else:  # c is the upper vertex of a 2x2 block, its value is known
                rr -= w(c) * x[c]
        if len(zeros) > 1:
            raise ZeroDivisionError("singular matrix")
        if zeros:
            c = zeros[0]
            x[v] = r[c] / w(c)
            pair[v] = (c, rr, diag, w(c))
            state[v] = "pair"
            det *= -(w(c) ** 2)
            pos, neg = pos + 1, neg + 1
        elif diag == 0:
            if parent[v] is None:
                raise ZeroDivisionError("singular matrix")
            state[v], r[v] = "zero", rr
        else:
            state[v], piv[v], r[v] = "pivot", diag, rr
            det *= diag
            pos, neg = pos + (diag > 0), neg + (diag < 0)
    for v in reversed(order):
        par = parent[v]
        xpar = x[par] if par is not None else Fraction(0)
        if state[v] == "pivot":
            x[v] = (r[v] - w(v) * xpar) / piv[v]
        elif state[v] == "pair":
            c, rr, diag, wc = pair[v]
            x[c] = (rr - diag * x[v] - w(v) * xpar) / wc
    return det, pos, neg, x


# ---------------------------------------------------------------- the range graph


def range_graph(d: dict[str, int]) -> tuple[Config, dict[str, dict]]:
    """The curves of L (and the branch curve D), and the five linear chains over which the
    covering is described. Rays of stage 1 are (ord z, ord s); rays of stage 2 are (ord x1, ord y1),
    x1 = 0 being L1 and y1 = 0 a curve of maximal contact with D."""
    g = Config()
    l1ray = (d["D1"] - d["R1"], d["D1"])
    st1 = fan_rays(l1ray)
    full1 = [(1, 0), *st1, (0, 1)]
    name1 = {r: ("L1" if r == l1ray else ("E1" if r == (1, 1) else f"A{r[0]}_{r[1]}")) for r in st1}
    for i, r in enumerate(st1, start=1):
        g.add(name1[r], r[1] - r[0], fan_weight(full1[i - 1], r, full1[i + 1]), r[1], ("range",))
    g.add("l", 1, 1 - sum(1 for r in st1 if r[0] == 1), 1, ("range",))
    g.s["L1"] -= 1  # the first blow-up of stage 2 is at a free point of L1
    for a, b in zip(st1, st1[1:]):
        g.join(name1[a], name1[b])
    g.join(name1[st1[-1]], "l")
    l2ray = (d["D2"], d["Q2"])
    st2 = fan_rays(l2ray)
    full2 = [(1, 0), *st2, (0, 1)]
    name2 = {r: ("L2" if r == l2ray else f"B{r[0]}_{r[1]}") for r in st2}
    vl1, ul1 = g.q["L1"], g.p["L1"]
    for i, r in enumerate(st2, start=1):
        g.add(name2[r], r[0] * vl1, fan_weight(full2[i - 1], r, full2[i + 1]), r[0] * ul1, ("range",))
    g.join("L1", name2[st2[0]])
    for a, b in zip(st2, st2[1:]):
        g.join(name2[a], name2[b])
    i1, i2 = st1.index(l1ray), st2.index(l2ray)
    pieces = {
        "R1": {"e0": "L1", "inner": [name1[r] for r in st1[i1 + 1:]] + ["l"], "end": None},
        "D1": {"e0": "L1", "inner": [name1[r] for r in reversed(st1[:i1])], "end": None},
        "L1L2": {"e0": "L1", "inner": [name2[r] for r in st2[:i2]], "end": "L2"},
        "D2": {"e0": "L2", "inner": [name2[r] for r in st2[i2 + 1:]], "end": None},
        "Dpt": {"e0": "L2", "inner": [], "end": "D"},
    }
    pole_of_end = {"L2": (g.q["L2"], g.p["L2"]), "D": (0, 0)}
    for pc in pieces.values():
        rays = [(1, 0), (0, 1)]
        for c in pc["inner"]:
            k = -g.s[c]
            rays.append((k * rays[-1][0] - rays[-2][0], k * rays[-1][1] - rays[-2][1]))
        if not pc["inner"]:
            rays = rays[:2]
        pc["rays"] = rays  # e0, e1..er, e_end
        first = pc["inner"][0] if pc["inner"] else pc["end"]
        fv = (g.q[pc["e0"]], g.q[first] if first in g.q else pole_of_end[first][0])
        fu = (g.p[pc["e0"]], g.p[first] if first in g.p else pole_of_end[first][1])
        pc["fv"], pc["fu"] = fv, fu
        ok_v = all(rays[i + 1][0] * fv[0] + rays[i + 1][1] * fv[1] == g.q[c] for i, c in enumerate(pc["inner"]))
        ok_u = all(rays[i + 1][0] * fu[0] + rays[i + 1][1] * fu[1] == g.p[c] for i, c in enumerate(pc["inner"]))
        if pc["end"] is not None:
            ev, eu = pole_of_end[pc["end"]]
            ok_v &= rays[-1][0] * fv[0] + rays[-1][1] * fv[1] == ev
            ok_u &= rays[-1][0] * fu[0] + rays[-1][1] * fu[1] == eu
        pc["v_toric"], pc["u_toric"] = ok_v, ok_u
        pc["end_v"] = rays[-1][0] * fv[0] + rays[-1][1] * fv[1]
    return g, pieces


def check_range(e: int, d: dict[str, int], g: Config, pieces: dict[str, dict], check: Checks) -> None:
    L = g.names()
    check(f"e={e}: range: det(-L) = -1 (Proclaim 1.3(a))", det_minus(g, L) == -1)
    bad = [c for c in L if c != "E1" and g.fibre_dot(c) != 0]
    check(f"e={e}: range: F_v.C = 0 on every curve of L but E1, and F_v.E1 = 1 (E1 is the section of the pencil v)",
          not bad and g.fibre_dot("E1") == 1)
    br1 = sorted(det_minus(g, g.branch("L1", b)) for b in g.meet["L1"])
    tow = {b: det_minus(g, g.branch("L1", b)) for b in g.meet["L1"]}
    r1 = tow[pieces["R1"]["inner"][0]]
    dd1 = tow[pieces["D1"]["inner"][0]]
    check(f"e={e}: range: at L1 the branch towards l has det R1 = {d['R1']} and the dead end D1 = {d['D1']}",
          r1 == d["R1"] and dd1 == d["D1"])
    towards_l1 = pieces["L1L2"]["inner"][-1]
    dead2 = pieces["D2"]["inner"][0]
    check(f"e={e}: range: at L2 the branch towards L1 has det R2 = {d['R2']} and the dead end D2 = {d['D2']}",
          det_minus(g, g.branch("L2", towards_l1)) == d["R2"] and det_minus(g, g.branch("L2", dead2)) == d["D2"])
    check(f"e={e}: range: the chain between L1 and L2 has det Q2 = {d['Q2']} (edge formula (9))",
          det_minus(g, pieces["L1L2"]["inner"]) == d["Q2"])
    check(f"e={e}: range: both branches at l have det 1 (Proclaim 1.3(b))",
          all(det_minus(g, g.branch("l", b)) == 1 for b in g.meet["l"]))
    check(f"e={e}: range: pole orders of v are those of a toric divisor on every chain "
          "(curvette at E1 is the zero v = 0, at l and at the end of D2 not polar)",
          all(pc["v_toric"] for pc in pieces.values())
          and pieces["D1"]["end_v"] == -1 and pieces["R1"]["end_v"] == 0 and pieces["D2"]["end_v"] == 0)
    check(f"e={e}: range: pole orders of v on L1, L2 are R1 = 3 and R1 D2; of u are D1 and D1 D2",
          (g.q["L1"], g.q["L2"], g.p["L1"], g.p["L2"]) == (d["R1"], d["R1"] * d["D2"], d["D1"], d["D1"] * d["D2"]))
    # Is the ray of L1 forced by the splice weights? Stage 1 with L1 = (a, D1): the dead end then has
    # det D1 for every a; require the branch towards l (chain and l) to have det R1.
    cands = []
    for a in range(1, d["D1"]):
        if gcd(a, d["D1"]) != 1:
            continue
        rays = fan_rays((a, d["D1"]))
        full = [(1, 0), *rays, (0, 1)]
        i = rays.index((a, d["D1"])) + 1
        ks = [-fan_weight(full[j - 1], full[j], full[j + 1]) for j in range(i + 1, len(full) - 1)]
        ks.append(sum(1 for r in rays if r[0] == 1) - 1)  # -l^2
        if continuant(ks) == d["R1"]:
            cands.append(a)
    check(f"e={e}: range: the only ray (a, D1) of L1 whose branch towards l has det R1 is a = D1 - R1"
          f" (found {cands})", cands == [d["D1"] - d["R1"]])
    print(f"     range: {len(L)} curves; L1^2 = {g.s['L1']}, L2^2 = {g.s['L2']}, l^2 = {g.s['l']};"
          f" branch dets at L1: {br1}")


# ---------------------------------------------------------------- toric coverings of chains


def divisors(n: int) -> list[int]:
    return [k for k in range(1, n + 1) if n % k == 0]


def in_lat(lat: tuple[int, int, int], w: tuple[int, int]) -> bool:
    a, b, dd = lat
    return w[0] % a == 0 and (w[1] - (w[0] // a) * b) % dd == 0


def lat_coords(lat: tuple[int, int, int], w: tuple[int, int]) -> tuple[int, int]:
    a, b, dd = lat
    p = w[0] // a
    return p, (w[1] - p * b) // dd


def lat_image(lat: tuple[int, int, int], c: tuple[int, int]) -> tuple[int, int]:
    a, b, dd = lat
    return c[0] * a, c[0] * b + c[1] * dd


def prim_mult(lat: tuple[int, int, int], w: tuple[int, int]) -> int:
    k = 1
    while not in_lat(lat, (k * w[0], k * w[1])):
        k += 1
    return k


def cover(pc: dict, rg: Config, big_n: int, n0: int, n_end: int,
          extra: tuple[tuple[int, int], ...] = ()) -> dict:
    """The source chain over the range chain `pc` for a covering of degree big_n with branching
    n0 along the first end and n_end along the last (Proposition 1.6). `extra` are rays given as
    (alpha, beta) = alpha * e0~ + beta * e_end~, inserted before subdividing."""
    E = pc["rays"]
    lats = [lt for a in divisors(big_n) for b in range(big_n // a) for lt in [(a, b, big_n // a)]
            if prim_mult(lt, E[0]) == n0 and prim_mult(lt, E[-1]) == n_end]
    lat = lats[0]
    lr = [lat_coords(lat, (prim_mult(lat, w) * w[0], prim_mult(lat, w) * w[1])) for w in E]
    t0, t1 = lr[0], lr[-1]
    added = {(al * t0[0] + be * t1[0], al * t0[1] + be * t1[1]) for al, be in extra}
    lr += sorted(added)
    lr = sorted(set(lr), key=functools.cmp_to_key(lambda u, v: -cross(u, v)))
    assert lr[0] == t0 and lr[-1] == t1
    seq = [lr[0]]
    for u, w in zip(lr, lr[1:]):
        seq.extend(hj(u, w))
        seq.append(w)
    names = [pc["e0"], *pc["inner"], pc["end"]]
    out = []
    for j in range(1, len(seq) - 1):
        w = lat_image(lat, seq[j])
        img = None
        for i in range(len(E)):
            if cross(E[i], w) == 0 and E[i][0] * w[0] + E[i][1] * w[1] > 0:
                ram = (w[0] // E[i][0]) if E[i][0] else (w[1] // E[i][1])
                img = ("curve", names[i], ram)
                break
            if i + 1 < len(E) and cross(E[i], w) > 0 and cross(w, E[i + 1]) > 0:
                det = cross(E[i], E[i + 1])
                img = ("point", {names[i]: cross(w, E[i + 1]) // det, names[i + 1]: cross(E[i], w) // det})
                break
        assert img is not None
        q = w[0] * pc["fv"][0] + w[1] * pc["fv"][1]
        p = w[0] * pc["fu"][0] + w[1] * pc["fu"][1] if pc["u_toric"] else None
        out.append({"lam": seq[j], "img": img, "q": q, "p": p, "s": fan_weight(seq[j - 1], seq[j], seq[j + 1]),
                    "extra": seq[j] in added})
    range_det = cross(E[0], E[-1])
    return {"count": len(lats), "lattice": lat, "chain": out, "src_det": cross(seq[0], seq[-1]),
            "range_det": range_det, "N": big_n, "n0": n0, "n_end": n_end}


# ---------------------------------------------------------------- the source graph


def source_graph(d: dict[str, int], rg: Config, pieces: dict[str, dict], beta: int | None,
                 report: dict | None = None) -> tuple[Config, dict] | None:
    g = Config()
    nodes: dict[str, tuple[str, int, int]] = {}
    covers: dict[str, list[dict]] = {}

    def node(name: str, rname: str, m: int, n: int) -> None:
        g.add(name, n * rg.q[rname], 0, n * rg.p[rname], ("curve", rname, n))
        nodes[name] = (rname, m, n)

    def attach(tag: str, start: str, pkey: str, big_n: int, n0: int, n_end: int, end: str | None,
               extra: tuple = ()) -> dict:
        cv = cover(pieces[pkey], rg, big_n, n0, n_end, extra)
        covers.setdefault(pkey + ":" + tag.split("#")[0], []).append(cv)
        prev = start
        for j, c in enumerate(cv["chain"]):
            nm = f"{tag}.{j}"
            if c["extra"]:
                nm = "l~"
            g.add(nm, c["q"], c["s"], c["p"], c["img"])
            g.join(prev, nm)
            prev = nm
        if end is not None:
            g.join(prev, end)
        return cv

    node("L~1", "L1", d["m1"], d["n1"])
    node("L~2", "L2", d["m2"], d["n2"])
    for i in range(d["k0"]):
        attach(f"R1#{i}", "L~1", "R1", d["R1"], d["n1"], 1, None)
    attach("D1t", "L~1", "D1", d["d1"], d["n1"], 1, None)
    for i in range(d["k1"]):
        attach(f"k1#{i}", "L~1", "D1", d["D1"], d["n1"], 1, None)
    for i in range(d["k1p"]):
        cl2 = f"c{i}:L2"
        node(cl2, "L2", 1, 1)
        attach(f"c{i}:L1L2", "L~1", "L1L2", 1, 1, 1, cl2)
        attach(f"c{i}:D2", cl2, "D2", 1, 1, 1, None)
    attach("S1", "L~1", "L1L2", d["m1p"], d["n1"], d["n2"], "L~2")
    attach("D2t", "L~2", "D2", d["d2"], d["n2"], 1, None)
    for i in range(d["k2"]):
        attach(f"k2#{i}", "L~2", "D2", d["D2"], d["n2"], 1, None)
    alpha = d["degQ"] // rg.q["L2"]
    if beta is None or gcd(alpha, beta) != 1:
        return None
    g.add("D~", 0, 0, 0, ("curve", "D", d["n"]))
    cv = attach("G", "L~2", "Dpt", d["m2p"] * d["n2"], d["n2"], d["n"], "D~", ((alpha, beta),))
    if "l~" not in g.q:
        return None
    # self-intersection of D~ from det(branch at l~ towards D~) = 1
    towards = next(b for b in g.meet["l~"] if "D~" in g.branch("l~", b))
    gch = [c for c in g.branch("l~", towards) if c != "D~"]
    near = next(iter(set(g.meet["D~"]) & set(gch)), None)
    det_g = det_minus(g, gch)
    det_g1 = det_minus(g, [c for c in gch if c != near]) if gch else 0
    if (1 + det_g1) % det_g:
        return None
    g.s["D~"] = -((1 + det_g1) // det_g)
    # self-intersections of the preimages of L1, L2 by the projection formula
    for nm, (rname, m, n) in nodes.items():
        corr = sum(g.img[b][1].get(rname, 0) for b in g.meet[nm] if g.img[b][0] == "point")
        val = m * rg.s[rname] - corr
        assert val % n == 0
        g.s[nm] = val // n
    info = {"alpha": alpha, "beta": beta, "covers": covers, "nodes": nodes, "dpt": cv}
    if report is not None:
        report.update(info)
    return g, info


def continuant(ks: list[int]) -> int:
    """det of the chain with self-intersections -k_1, ..., -k_r (det(-M))."""
    a, b = 1, 0
    for k in ks:
        a, b = k * a - b, a
    return a


def find_beta(d: dict[str, int], rg: Config, pieces: dict[str, dict]) -> list[int]:
    alpha = d["degQ"] // rg.q["L2"]
    sols = []
    for beta in range(1, BETA_MAX + 1):
        if gcd(alpha, beta) != 1:
            continue
        # the branch at l~ towards D~ is the chain after l~ and D~; it can have det 1 only if
        # det(chain) divides 1 + det(chain minus its last curve). Cheap test before the whole graph.
        chain = cover(pieces["Dpt"], rg, d["m2p"] * d["n2"], d["n2"], d["n"], ((alpha, beta),))["chain"]
        idx = next(i for i, c in enumerate(chain) if c["extra"])
        ks = [-c["s"] for c in chain[idx + 1:]]
        if (1 + continuant(ks[:-1])) % continuant(ks):
            continue
        res = source_graph(d, rg, pieces, beta)
        if res is None:
            continue
        g, _ = res
        towards = next(b for b in g.meet["l~"] if "D~" not in g.branch("l~", b))
        if det_minus(g, g.branch("l~", towards)) == 1:
            sols.append(beta)
    return sols


# ---------------------------------------------------------------- reductions


def reduce_like_referee(g: Config) -> int:
    """Contract vertical (-1)-curves of valence 2 other than l~ and the preimages of L1, L2."""
    def ok(a: str) -> bool:
        return (a in g.q and g.q[a] > 0 and g.s[a] == -1 and len(g.meet[a]) == 2 and a != "l~"
                and not (g.img[a][0] == "curve" and g.img[a][1] in ("L1", "L2")))
    heap = [a for a in g.q if ok(a)]
    heapq.heapify(heap)
    n = 0
    while heap:
        a = heapq.heappop(heap)
        if not ok(a):
            continue
        nb = g.contract(a)
        n += 1
        for b in nb:
            if ok(b):
                heapq.heappush(heap, b)
    return n


def minimise_fibre(g: Config) -> list[int]:
    """Contract (-1)-curves in the fibre of Q over infinity; return D~.C at each contraction."""
    heap = [a for a in g.q if g.q[a] > 0 and g.s[a] == -1]
    heapq.heapify(heap)
    log = []
    while heap:
        a = heapq.heappop(heap)
        if a not in g.q or g.s[a] != -1:
            continue
        nb = g.contract(a)
        if "D~" in nb:
            log.append(nb["D~"])
        for b in nb:
            if g.q[b] > 0 and g.s[b] == -1:
                heapq.heappush(heap, b)
    return log


def canon(g: Config) -> str:
    """Canonical form of a tree with labels (pole order of Q, self-intersection)."""
    deg = {v: len(g.meet[v]) for v in g.q}
    left = set(g.q)
    layer = [v for v in left if deg[v] <= 1]
    while len(left) > 2:
        nxt = []
        for v in layer:
            left.discard(v)
            for b in g.meet[v]:
                if b in left:
                    deg[b] -= 1
                    if deg[b] == 1:
                        nxt.append(b)
        layer = nxt

    def enc(v: str, par: str | None) -> str:
        kids = sorted(enc(c, v) for c in g.meet[v] if c != par)
        return f"({g.q[v]},{g.s[v]}" + "".join(kids) + ")"
    return min(enc(c, None) for c in left)


def referee_graph() -> Config:
    src = REFEREE.read_text(encoding="utf-8").split("names = list(curves)")[0]
    ns: dict = {}
    exec(src, ns)  # the data part of the independent check (not among the published scripts)
    g = Config()
    for a, (m, s) in ns["curves"].items():
        g.add(a, m, s, None, ())
    for ed in ns["edges"]:
        a, b = tuple(ed)
        g.join(a, b)
    return g


def cusp_sequence(p: int, q: int) -> list[int]:
    seq, a, b = [], q, p
    while b:
        k, r = divmod(a, b)
        seq += [b] * k
        a, b = b, r
    return seq


# ---------------------------------------------------------------- checks on the source graph


def check_source(e: int, d: dict[str, int], g: Config, label: str, check: Checks) -> dict[str, Fraction]:
    names = g.names()
    n = len(names)
    bad = [a for a in names if g.q[a] > 0 and g.fibre_dot(a) != 0]
    check(f"e={e} ({label}): F.C = 0 on all {sum(1 for a in names if g.q[a] > 0)} vertical curves", not bad)
    hor = sorted(a for a in names if g.q[a] == 0)
    sec = [a for a in hor if a != "D~"]
    check(f"e={e} ({label}): the horizontal curves are D~ and three others, with F.sigma = 1 and "
          f"F.D~ = 3(3e+1) = {3 * (3 * e + 1)}",
          len(sec) == 3 and all(g.fibre_dot(a) == 1 for a in sec) and g.fibre_dot("D~") == 3 * (3 * e + 1))
    check(f"e={e} ({label}): no curve with a negative pole order of Q", all(g.q[a] >= 0 for a in names))
    det, pos, neg, K = eliminate(g, names, {a: Fraction(-2 - g.s[a]) for a in names})
    check(f"e={e} ({label}): det of the intersection matrix of the {n} curves is +-1, signature (1, {n - 1})",
          abs(det) == 1 and (pos, neg) == (1, n - 1))
    k2 = sum(K[a] * (-2 - g.s[a]) for a in names)
    check(f"e={e} ({label}): K (solved from adjunction on the boundary) is integral; "
          "K(l~) = -3 (Prop. 1.4(a)), K(D~) = n - 1 = 1 (Prop. 2.2)",
          all(k.denominator == 1 for k in K.values()) and K["l~"] == -3 and K["D~"] == d["n"] - 1)
    check(f"e={e} ({label}): K^2 = 10 - (number of curves) = {10 - n}", k2 == 10 - n)
    kf = sum(K[a] * g.fibre_dot(a) for a in hor)
    check(f"e={e} ({label}): K.F = 0, so the general fibre of Q has genus 1", kf == 0)
    return K


def check_splice(e: int, d: dict[str, int], g: Config, info: dict, check: Checks) -> None:
    w = {b: det_minus(g, g.branch("L~1", b)) for b in g.meet["L~1"]}
    to_l2 = next(b for b in g.meet["L~1"] if "L~2" in g.branch("L~1", b))
    others = sorted(v for b, v in w.items() if b != to_l2)
    expect = sorted([1] * (d["k0"] + d["k1"] + d["k1p"]) + [d["tD1"]])
    check(f"e={e}: splice: weights at L~1 away from L~2 are 1 (k0 + k1 + k1' = {d['k0'] + d['k1'] + d['k1p']} times)"
          f" and tD1 = {d['tD1']}", others == expect)
    w2 = {b: det_minus(g, g.branch("L~2", b)) for b in g.meet["L~2"]}
    to_l1 = next(b for b in g.meet["L~2"] if "L~1" in g.branch("L~2", b))
    to_lt = next(b for b in g.meet["L~2"] if "l~" in g.branch("L~2", b))
    rest = sorted(v for b, v in w2.items() if b not in (to_l1, to_lt))
    check(f"e={e}: splice: weights at L~2: towards L~1 is 1, the others are tD2 = {d['tD2']} and 1 (k2 = {d['k2']})",
          w2[to_l1] == 1 and rest == sorted([d["tD2"]] + [1] * d["k2"]))
    no_d = frozenset({"D~"})
    s1 = det_minus(g, g.branch("L~1", to_l2, no_d))
    s2 = det_minus(g, g.branch("L~2", to_lt, no_d))
    check(f"e={e}: splice: in L~_infinity the weights S~1^inf, S~2^inf are {d['S1inf']}, {d['S2inf']}",
          (s1, s2) == (d["S1inf"], d["S2inf"]))
    path_12 = [b for b in g.branch("L~1", to_l2) if "L~2" not in b and b.startswith("S1.")]
    check(f"e={e}: splice: the chain between L~1 and L~2 has det tQ2 = {d['tQ2']}", det_minus(g, path_12) == d["tQ2"])
    wd = det_minus(g, g.branch("D~", next(iter(g.meet["D~"]))))
    check(f"e={e}: splice: weight at D~ towards l~ is -x = {-d['x']}, and D~ has no other branch (a = 1)",
          wd == -d["x"] and len(g.meet["D~"]) == 1)
    gch = [b for b in g.branch("l~", next(b for b in g.meet["l~"] if "D~" in g.branch("l~", b))) if b != "D~"]
    check(f"e={e}: splice: the chain between l~ and D~ has det x + a = {d['x'] + d['a']} (edge formula)",
          det_minus(g, gch) == d["x"] + d["a"])
    check(f"e={e}: det(-L~) = -1 (Proclaim 1.3(a))", det_minus(g, g.names()) == -1)
    print(f"     weight at L~1 towards L~2 (in L~): {w[to_l2]};  at L~2 towards l~ (in L~): {w2[to_lt]};"
          f"  chain L~2 .. l~ has det {info['beta']}")


# ---------------------------------------------------------------- one value of e


def run(e: int, check: Checks) -> None:
    print(f"==== e = {e} (topological degree {9 * e}) ====")
    d = series_data(e)
    check_data(e, d, check)
    rg, pieces = range_graph(d)
    check_range(e, d, rg, pieces, check)
    betas = find_beta(d, rg, pieces)
    check(f"e={e}: exactly one ray (alpha, beta) of l~ with 1 <= beta <= {BETA_MAX} makes both branches "
          f"at l~ unimodular (found beta = {betas})", len(betas) == 1)
    if not betas:
        return
    info: dict = {}
    res = source_graph(d, rg, pieces, betas[0], info)
    assert res is not None
    g, _ = res
    print(f"     l~ is the ray (alpha, beta) = ({info['alpha']}, {info['beta']}); D~^2 = {g.s['D~']};"
          f" L~1^2 = {g.s['L~1']}, L~2^2 = {g.s['L~2']}")
    check(f"e={e}: alpha = deg Q / ord_L2(v) = x + a = {d['x'] + d['a']}, and l~ has pole orders "
          f"(deg P, deg Q) = ({d['degP']}, {d['degQ']})",
          info["alpha"] == d["x"] + d["a"] and (g.p["l~"], g.q["l~"]) == (d["degP"], d["degQ"]))
    counts = {k: {cv["count"] for cv in v} for k, v in info["covers"].items()}
    check(f"e={e}: on every chain the covering lattice is unique given (N, branching at both ends): {counts}",
          all(c == {1} for c in counts.values()))
    prop16 = all(Fraction(cv["n0"] * cv["n_end"], cv["N"]) * cv["range_det"] == cv["src_det"]
                 for v in info["covers"].values() for cv in v)
    check(f"e={e}: Proposition 1.6(c): det of each source chain = n0 n1 / N x det of the range chain", prop16)
    for k, v in sorted(info["covers"].items()):
        cv = v[0]
        print(f"     {k:10s} x{len(v):3d}: N = {cv['N']:3d}, chain (Q-pole, self) ="
              f" {[(c['q'], c['s']) for c in cv['chain']][:12]}{' ...' if len(cv['chain']) > 12 else ''}")
    regular = g.copy()
    check_source(e, d, regular, "regular", check)
    red = g.copy()
    ncon = reduce_like_referee(red)
    print(f"     regular graph: {len(regular.q)} curves; after contracting {ncon} curves (referee's form):"
          f" {len(red.q)} curves; L~1^2 = {red.s['L~1']}, L~2^2 = {red.s['L~2']}")
    if e == 1 and REFEREE.is_file():
        check("e=1: the reduced graph is isomorphic to the graph of the independent check "
              "(labels: pole order of Q, self-intersection)", canon(red) == canon(referee_graph()))
    K = check_source(e, d, red, "reduced", check)
    check_splice(e, d, red, info, check)
    sec = sorted((a for a in red.q if red.q[a] == 0 and a != "D~"), key=lambda a: -(red.p[a] or 0))
    check(f"e={e}: the pole orders of P along the three sections are (4e, 4e, e) = ({4 * e}, {4 * e}, {e})",
          [red.p[a] for a in sec] == [4 * e, 4 * e, e])
    # ---- relatively minimal fibre
    s_reg = regular.copy()
    minimise_fibre(s_reg)
    S = red.copy()
    log = minimise_fibre(S)
    check(f"e={e}: the regular and the reduced graph give the same minimal configuration",
          canon(S) == canon(s_reg))
    vert = [a for a in S.q if S.q[a] > 0]
    centre = [a for a in vert if S.q[a] == 3]
    arms_ok = False
    if len(centre) == 1:
        c0 = centre[0]
        mids = [b for b in S.meet[c0] if S.q[b] > 0]
        ends = [[x for x in S.meet[b] if S.q[x] > 0 and x != c0] for b in mids]
        arms_ok = (len(vert) == 7 and all(S.s[a] == -2 for a in vert) and len(mids) == 3
                   and all(S.q[b] == 2 and S.meet[c0][b] == 1 for b in mids)
                   and all(len(x) == 1 and S.q[x[0]] == 1 and S.meet[x[0]][b] == 1
                           and len([y for y in S.meet[x[0]] if S.q[y] > 0]) == 1 for x, b in zip(ends, mids)))
    check(f"e={e}: the relatively minimal fibre over infinity is IV* (7 curves of square -2, centre of"
          " multiplicity 3, three arms of multiplicities 2, 1)", arms_ok)
    secs = sorted((a for a in S.q if S.q[a] == 0 and a != "D~"), key=lambda a: -(S.p[a] or 0))
    where = {a: [(b, S.q[b], k) for b, k in S.meet[a].items() if S.q[b] > 0] for a in secs}
    arms = set()
    for a in secs:
        if len(where[a]) == 1 and where[a][0][1] == 1 and where[a][0][2] == 1:
            arms.add(where[a][0][0])
    check(f"e={e}: each section meets the fibre once, in a simple component, the three on different arms",
          len(arms) == 3)
    check(f"e={e}: section self-intersections are (-1, -1, -2) for P-poles (4e, 4e, e)",
          [S.s[a] for a in secs] == [-1, -1, -2] and [S.p[a] for a in secs] == [4 * e, 4 * e, e])
    check(f"e={e}: the sections are pairwise disjoint and disjoint from D~",
          all(b not in S.meet[a] for a in secs for b in secs if a != b)
          and all(a not in S.meet["D~"] for a in secs))
    dv = {b: k for b, k in S.meet["D~"].items() if S.q[b] > 0}
    check(f"e={e}: D~ meets the fibre only in the centre, with intersection number 3e + 1 = {3 * e + 1}",
          len(centre) == 1 and dv == {centre[0]: 3 * e + 1})
    mult = sorted(log, reverse=True)
    pa = sum(m * (m - 1) // 2 for m in mult)
    canon_seq = cusp_sequence(3 * e + 1, 4 * e + 1)
    extra = len(mult) - len(canon_seq)
    check(f"e={e}: arithmetic genus of the image of D~ is 6e^2 = {6 * e * e}", pa == 6 * e * e)
    check(f"e={e}: the multiplicity sequence at q is that of the cusp ({3 * e + 1}, {4 * e + 1}) followed by "
          f"{extra} ones (blow-ups past the smooth branch)",
          extra >= 0 and mult == canon_seq + [1] * extra)
    rbar2 = S.s["D~"]
    check(f"e={e}: R-bar^2 = D~^2 + sum m^2 = {rbar2} equals 12e^2 + 8e + 1 = {12 * e * e + 8 * e + 1} "
          "(the value of R_0^2)",
          rbar2 == 12 * e * e + 8 * e + 1 and rbar2 == red.s["D~"] + sum(m * m for m in mult))
    # ---- canonical class on S~ and the exceptional class E = K + F
    eleven = S.names()
    kS = {a: K[a] for a in eleven}
    fib = {a: S.q[a] for a in eleven}

    def dot(x: dict, y: dict) -> Fraction:
        tot = Fraction(0)
        for a in eleven:
            tot += x[a] * y[a] * S.s[a]
            for b, k in S.meet[a].items():
                tot += x[a] * y[b] * k
        return tot

    kk = dot(kS, kS)
    ez = {a: kS[a] + fib[a] for a in eleven}
    unit = {a: {b: int(a == b) for b in eleven} for a in eleven}
    ez_dot = {a: dot(ez, unit[a]) for a in eleven}
    check(f"e={e}: S~ has {len(eleven)} boundary curves and K^2 = -1 (one blow-up of a relatively minimal"
          " rational elliptic surface)", len(eleven) == 11 and kk == -1)
    check(f"e={e}: K on S~: D~ 1, sections -(4e+1), -(4e+1), -(e+1), centre -(4e+4)",
          kS["D~"] == 1 and [kS[a] for a in secs] == [-(4 * e + 1), -(4 * e + 1), -(e + 1)]
          and kS[centre[0]] == -(4 * e + 4))
    check(f"e={e}: the class E = K + F has E^2 = -1, E.sigma = (0, 0, 1), E.D~ = e, E.(fibre components) = 0",
          dot(ez, ez) == -1 and [ez_dot[a] for a in secs] == [0, 0, 1] and ez_dot["D~"] == e
          and all(ez_dot[a] == 0 for a in vert))
    print(f"     minimal fibre: centre {centre}, arms {sorted(arms)}; sections (P-pole, self): "
          f"{[(S.p[a], S.s[a]) for a in secs]}; D~: square {rbar2}, meets {dv}, multiplicities {mult}")


def main() -> int:
    es = [int(x) for x in sys.argv[1:]] or [1, 2, 4, 5, 7, 8]
    check = Checks()
    for e in es:
        if e < 1 or e % 3 == 0:
            print(f"e = {e} is not in series III (e must be positive and prime to 3)")
            check.record(f"e={e}")
            continue
        run(e, check)
    # the e = 1 graph of the independent check, cross-checked with the generic determinant for small size
    if not REFEREE.is_file():
        return check.summary()
    g = referee_graph()
    names = g.names()
    mat = [[g.s[a] if a == b else g.meet[a].get(b, 0) for b in names] for a in names]
    val, pos, neg = signature(mat)
    det, pos2, neg2, _ = eliminate(g, names)
    check("cross-check: the tree eliminations agree with lib.exactlinalg on the e = 1 graph of the independent check",
          det == val == det_int(mat) and (pos2, neg2) == (pos, neg)
          and det_minus(g, names) == det_int([[-x for x in r] for r in mat]))
    return check.summary()


if __name__ == "__main__":
    sys.exit(main())
