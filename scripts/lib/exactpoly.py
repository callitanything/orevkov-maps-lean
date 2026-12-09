"""Sparse polynomials with rational coefficients, for the exact checks in this directory.

Kept dependency-free on purpose: the checks should rerun on any Python without
installing a computer algebra system.

Scripts here are run with `python -I`, and isolated mode leaves the script's own
directory off the import path. A script in scripts/ that needs this module therefore starts with

    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    from lib.exactpoly import ...
"""

from __future__ import annotations

from fractions import Fraction

Scalar = Fraction | int


class Poly:
    """Sparse polynomial with rational coefficients in a fixed number of variables."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: dict[tuple[int, ...], Fraction] | None = None) -> None:
        self.nvars = nvars
        self.terms = {m: c for m, c in (terms or {}).items() if c != 0}

    @classmethod
    def const(cls, nvars: int, value: Scalar) -> "Poly":
        return cls(nvars, {(0,) * nvars: Fraction(value)})

    @classmethod
    def var(cls, nvars: int, index: int) -> "Poly":
        return cls(nvars, {tuple(1 if i == index else 0 for i in range(nvars)): Fraction(1)})

    def _lift(self, other: "Poly | Scalar") -> "Poly":
        return other if isinstance(other, Poly) else Poly.const(self.nvars, other)

    def __add__(self, other: "Poly | Scalar") -> "Poly":
        other = self._lift(other)
        terms = dict(self.terms)
        for m, c in other.terms.items():
            terms[m] = terms.get(m, 0) + c
        return Poly(self.nvars, terms)

    __radd__ = __add__

    def __neg__(self) -> "Poly":
        return Poly(self.nvars, {m: -c for m, c in self.terms.items()})

    def __sub__(self, other: "Poly | Scalar") -> "Poly":
        return self + (-self._lift(other))

    def __rsub__(self, other: "Poly | Scalar") -> "Poly":
        return self._lift(other) - self

    def __mul__(self, other: "Poly | Scalar") -> "Poly":
        other = self._lift(other)
        terms: dict[tuple[int, ...], Fraction] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                m = tuple(i + j for i, j in zip(m1, m2))
                terms[m] = terms.get(m, 0) + c1 * c2
        return Poly(self.nvars, terms)

    __rmul__ = __mul__

    def __pow__(self, exponent: int) -> "Poly":
        result = Poly.const(self.nvars, 1)
        for _ in range(exponent):
            result = result * self
        return result

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Poly) and self.nvars == other.nvars and self.terms == other.terms

    def is_zero(self) -> bool:
        return not self.terms

    def diff(self, index: int) -> "Poly":
        terms = {}
        for m, c in self.terms.items():
            if m[index]:
                lowered = tuple(e - 1 if i == index else e for i, e in enumerate(m))
                terms[lowered] = c * m[index]
        return Poly(self.nvars, terms)

    def subs(self, images: list["Poly"]) -> "Poly":
        """Replace variable i by images[i]; the result lives in the variables of the images."""
        target = images[0].nvars
        result = Poly.const(target, 0)
        for m, c in self.terms.items():
            term = Poly.const(target, c)
            for image, e in zip(images, m):
                term = term * image**e
            result = result + term
        return result

    def at(self, point: list[Scalar]) -> Fraction:
        total = Fraction(0)
        for m, c in self.terms.items():
            value = c
            for coordinate, e in zip(point, m):
                value *= Fraction(coordinate) ** e
            total += value
        return total

    def reduce_square(self, index: int, replacement: "Poly") -> "Poly":
        """Normal form modulo the relation (variable index)^2 = replacement.

        The replacement must not involve that variable. The result has degree at most
        one in it, and two polynomials agree on the surface cut out by the relation
        exactly when their normal forms are equal.
        """
        result = Poly.const(self.nvars, 0)
        for m, c in self.terms.items():
            half, parity = divmod(m[index], 2)
            rest = tuple(parity if i == index else e for i, e in enumerate(m))
            result = result + Poly(self.nvars, {rest: c}) * replacement**half
        return result


def det3(rows: list[list[Poly]]) -> Poly:
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def jacobian_det3(components: list[Poly]) -> Poly:
    return det3([[component.diff(i) for i in range(3)] for component in components])
