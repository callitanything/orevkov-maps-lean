"""Boundary-graph test for configurations of curves on a rational elliptic surface, topological degree 9.

A minimal normal-crossing boundary of the affine plane is a linear chain of
rational curves (Ramanujam). Starting from a normal-crossing boundary, contract
(-1)-curves that meet at most two other components until none is left; if the
result is not a chain, the complement is not the plane. For a chain, shifting
weight across a 0-curve ([a, 0, b] -> [a + 1, 0, b - 1]) and contracting reduces
the boundary of the plane to [1] or to [0, n].

Each configuration consists of the fibre over infinity of the elliptic fibration, three sections
and a curve R (the image of the curve of the domain over the branch curve) with one singular point
q on that fibre. For configuration (II), these are the curves of the conditions (A1)-(A4) of
Definition 3.6 of paper II (R. Adachi, "An elliptic obstruction for Orevkov maps with the data
S(e), e = 1 (mod 3)") for e = 1, where R is called R_0; the other three differ in the fibre or in
the germ of R at q. The normal-crossing graphs below were written down by hand from the embedded
resolution of q. Each graph must be unimodular, because the unresolved configuration is a basis of
the Picard group and blowing up preserves that; the script checks it, which guards the hand work.

Configurations (the labels are local to this script):
  (II)  fibre IV*, R with a cusp of type (4,5) transverse to the central component;
  (II') fibre IV*, R with a cusp of type (2,13) having contact 2 with it;
  (I)   fibre I2*, q at a node of two double components;
  (III) fibre III*, q on a simple component.
For (I) and (III) the resolution at q is not needed: away from q there is a vertex
carrying two arms made of (-2)-curves, and the branch through q contains R, whose
total transform has positive square. Such a vertex survives every contraction.

Run:  python -I scripts/boundary_graph_degree9.py
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from lib.checklog import Checks
from lib.exactlinalg import det


class Graph:
    def __init__(self) -> None:
        self.weight: dict[str, int] = {}
        self.adj: dict[str, set[str]] = {}

    def add(self, name: str, weight: int) -> None:
        self.weight[name] = weight
        self.adj[name] = set()

    def join(self, *path: str) -> None:
        for a, b in zip(path, path[1:]):
            self.adj[a].add(b)
            self.adj[b].add(a)

    def determinant(self) -> Fraction:
        names = sorted(self.weight)
        return det([[Fraction(self.weight[a]) if a == b else Fraction(1 if b in self.adj[a] else 0) for b in names]
                    for a in names])

    def contract(self, name: str) -> None:
        neighbours = list(self.adj[name])
        for v in neighbours:
            self.weight[v] += 1
            self.adj[v].discard(name)
        if len(neighbours) == 2:
            self.join(*neighbours)
        del self.weight[name], self.adj[name]

    def minimise(self) -> None:
        while True:
            target = next((v for v in sorted(self.weight)
                           if self.weight[v] == -1 and len(self.adj[v]) <= 2), None)
            if target is None:
                return
            self.contract(target)

    def chain(self) -> list[int] | None:
        """Weights along the graph if it is a linear chain, else None."""
        if any(len(n) > 2 for n in self.adj.values()):
            return None
        ends = [v for v in self.weight if len(self.adj[v]) <= 1]
        if len(self.weight) == 1:
            return list(self.weight.values())
        if len(ends) != 2:
            return None
        order, previous, current = [], None, sorted(ends)[0]
        while current is not None:
            order.append(self.weight[current])
            following = [v for v in self.adj[current] if v != previous]
            previous, current = current, (following[0] if following else None)
        return order


def reduce_chain(chain: list[int]) -> list[int]:
    """Reduce a chain by contractions and by shifting weight across interior 0-curves."""
    chain = chain[:]
    for _ in range(1000):
        if len(chain) > 1 and -1 in chain:
            i = chain.index(-1)
            if i > 0:
                chain[i - 1] += 1
            if i + 1 < len(chain):
                chain[i + 1] += 1
            del chain[i]
            continue
        interior = [i for i in range(1, len(chain) - 1) if chain[i] == 0]
        if interior:
            i = interior[0]
            shift = chain[i + 1] + 1
            chain[i - 1] += shift
            chain[i + 1] = -1
            continue
        break
    return chain


def fibre_iv_star(g: Graph, centre_weight: int) -> None:
    g.add("T0", centre_weight)
    for arm, section, section_weight in ((1, "s3", -2), (3, "s1", -1), (5, "s2", -1)):
        g.add(f"T{arm}", -2)
        g.add(f"T{arm + 1}", -2)
        g.add(section, section_weight)
        g.join("T0", f"T{arm}", f"T{arm + 1}", section)


def configuration_45() -> Graph:
    g = Graph()
    fibre_iv_star(g, -2 - 1)  # one blow-up on the central component
    for name, weight in (("E1", -5), ("E2", -2), ("E3", -2), ("E4", -2), ("E5", -1), ("R", 21 - 16 - 4)):
        g.add(name, weight)
    g.join("T0", "E1", "E5", "E4", "E3", "E2")
    g.join("E5", "R")
    return g


def configuration_213() -> Graph:
    g = Graph()
    fibre_iv_star(g, -2 - 2)  # two blow-ups on the central component
    for name, weight in (("E1", -2), ("E2", -2), ("E3", -2), ("E4", -2), ("E5", -2), ("E6", -3),
                         ("E7", -2), ("E8", -1), ("R", 21 - 6 * 4 - 2)):
        g.add(name, weight)
    g.join("E1", "E2", "E3", "E4", "E5", "E6", "E8", "E7")
    g.join("E2", "T0")
    g.join("E8", "R")
    return g


def main() -> int:
    check = Checks()

    g = configuration_45()
    check("(II), cusp (4,5): the resolved boundary is unimodular", abs(g.determinant()) == 1)
    g.minimise()
    chain = g.chain()
    print("     minimal normal-crossing boundary:", chain)
    check("(II), cusp (4,5): the minimal boundary is a chain", chain is not None)
    reduced = reduce_chain(chain or [])
    print("     after shifting across 0-curves and contracting:", reduced)
    check("(II), cusp (4,5): it reduces to the boundary of the plane, [1] or [0, n]",
          reduced == [1] or (len(reduced) == 2 and 0 in reduced))

    g = configuration_213()
    check("(II), cusp (2,13): the resolved boundary is unimodular", abs(g.determinant()) == 1)
    g.minimise()
    forks = sorted(v for v in g.weight if len(g.adj[v]) >= 3)
    print("     vertices with three or more branches after minimising:", forks,
          {v: g.weight[v] for v in forks})
    check("(II), cusp (2,13): the minimal boundary is not a chain", g.chain() is None and bool(forks))

    # (I) and (III): arms of (-2)-curves away from q. Weights before any blow-up at q.
    i2_star = Graph()
    for name, weight in (("T0", -2), ("T1", -2), ("T2", -2), ("s3", -2)):
        i2_star.add(name, weight)
    i2_star.join("s3", "T0", "T2", "T1")
    check("(I): the double component T2 carries the arms [T1] and [T0, s3], all of weight -2",
          all(w == -2 for w in i2_star.weight.values()) and i2_star.adj["T2"] == {"T0", "T1"})
    iii_star = Graph()
    for name in ("s3", "T0", "T1", "T2", "T3", "T7"):
        iii_star.add(name, -2)
    iii_star.join("s3", "T0", "T1", "T2", "T3", "T7")
    check("(III): the component T3 of multiplicity 4 carries the arms [T7] and [T2, T1, T0, s3], all of weight -2",
          all(w == -2 for w in iii_star.weight.values()) and iii_star.adj["T3"] == {"T2", "T7"})
    return check.summary()


if __name__ == "__main__":
    sys.exit(main())
