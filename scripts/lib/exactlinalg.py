"""Exact linear algebra over a field, for the checks in this directory.

The entries may be ints, Fractions or elements of a number field (a class with field operations):
det, solve, row_reduce and kernel only add, subtract, negate, multiply, test == 0, and invert
a pivot as Fraction(1) / p. That last form keeps int entries exact (1 / p would give a float)
and still defers to the number field's own division. Each pivot is inverted once and then
multiplied, because inverting in a number field is itself a linear solve. Everything is
exact, so a result is a proof about the matrix and not an approximation; keep it that way
(no floats). signature also compares with 0, so it is for rational matrices only.

Kept dependency-free like exactpoly.py, and imported the same way, from a script in scripts/:

    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    from lib.exactlinalg import ...

Arithmetic modulo a prime lives in modp.py: a computation there is evidence about one
reduction, not a proof over Q, and the two should not be mixed up by sharing code.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

Matrix = list[list[Any]]

_ONE = Fraction(1)


def det(matrix: Matrix, one: Any = Fraction(1)) -> Any:
    """Determinant by Gaussian elimination. `one` is the unit of the field of the entries:
    pass it for a number field, or a singular matrix gives a Fraction 0 among field elements."""
    rows = [list(r) for r in matrix]
    n = len(rows)
    result = one
    for col in range(n):
        pivot = next((i for i in range(col, n) if rows[i][col] != 0), None)
        if pivot is None:
            return one - one
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            result = -result
        p = rows[col][col]
        result = result * p
        p_inv = _ONE / p
        pivot_row = rows[col]
        for i in range(col + 1, n):
            row = rows[i]
            if row[col] != 0:
                factor = row[col] * p_inv
                # columns left of col are already zero below the diagonal
                row[col:] = [x - factor * y for x, y in zip(row[col:], pivot_row[col:])]
    return result


def det_int(matrix: list[list[int]]) -> int:
    """Determinant of an integer matrix by Bareiss's fraction-free elimination. Every
    division is exact (Sylvester's identity), so the result is the exact integer, as with
    det; it is many times faster, because no Fraction is made and no gcd taken.
    Why not reduce modulo primes instead: |det| = 1 would then be a statement about some
    reductions, not about the matrix."""
    rows = [[int(x) for x in r] for r in matrix]
    n = len(rows)
    sign, previous = 1, 1
    for col in range(n):
        pivot = next((i for i in range(col, n) if rows[i][col] != 0), None)
        if pivot is None:
            return 0
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            sign = -sign
        p = rows[col][col]
        pivot_row = rows[col]
        for i in range(col + 1, n):
            row = rows[i]
            f = row[col]
            row[col:] = [0] + [(p * x - f * y) // previous
                               for x, y in zip(row[col + 1:], pivot_row[col + 1:])]
        previous = p
    return sign * (rows[n - 1][n - 1] if n else 1)


def solve(matrix: Matrix, rhs: list[Any]) -> list[Any]:
    """The solution of a square system matrix x = rhs. Raises ZeroDivisionError if singular."""
    n = len(matrix)
    rows = [list(row) + [b] for row, b in zip(matrix, rhs)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if rows[r][col] != 0), None)
        if pivot is None:
            raise ZeroDivisionError("singular system")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        p_inv = _ONE / rows[col][col]
        # left of col the pivot row is already zero, so only columns col.. change
        pivot_row = rows[col]
        pivot_row[col:] = [x * p_inv for x in pivot_row[col:]]
        for r in range(n):
            row = rows[r]
            if r != col and row[col] != 0:
                factor = row[col]
                row[col:] = [x - factor * y for x, y in zip(row[col:], pivot_row[col:])]
    return [rows[i][n] for i in range(n)]


def row_reduce(matrix: Matrix) -> tuple[Matrix, list[int]]:
    """Reduced row echelon form and the pivot columns."""
    rows = [list(r) for r in matrix]
    pivots: list[int] = []
    r = 0
    ncols = len(rows[0]) if rows else 0
    for col in range(ncols):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        p_inv = _ONE / rows[r][col]
        # left of col the pivot row is already zero (pivot columns are cleared, skipped
        # columns were zero from row r down), so only columns col.. change
        pivot_row = rows[r]
        pivot_row[col:] = [x * p_inv for x in pivot_row[col:]]
        for i in range(len(rows)):
            row = rows[i]
            if i != r and row[col] != 0:
                factor = row[col]
                row[col:] = [x - factor * y for x, y in zip(row[col:], pivot_row[col:])]
        pivots.append(col)
        r += 1
    return rows, pivots


def kernel(matrix: Matrix, zero: Any = Fraction(0), one: Any = Fraction(1)) -> Matrix:
    """Basis of the kernel, read off the reduced row echelon form (so it does not depend on
    the order of elimination): one vector per free column, with 1 there and 0 at the other
    free columns. `zero` and `one` are those of the field of the entries: pass them for a
    number field, or the vectors mix Fractions with field elements."""
    ncols = len(matrix[0])
    rows, pivots = row_reduce(matrix)
    basis = []
    for free in (c for c in range(ncols) if c not in pivots):
        v = [zero] * ncols
        v[free] = one
        for r, p in enumerate(pivots):
            v[p] = -rows[r][free]
        basis.append(v)
    return basis


def signature(matrix: list[list[Fraction]]) -> tuple[Fraction, int, int]:
    """(determinant, number of positive, number of negative eigenvalues) of a symmetric
    rational matrix, by symmetric elimination (the pivots of L D L^T). The entries are taken
    as Fractions, so int entries stay exact.

    A zero diagonal with a nonzero off-diagonal entry is handled by a congruence that adds
    one row and column to another; a zero row and column counts as neither sign."""
    a = [[Fraction(x) for x in row] for row in matrix]
    n = len(a)
    value = Fraction(1)
    pos = neg = 0
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][r] != 0), None)
        if piv is None:
            r2 = next((r for r in range(col + 1, n) if a[col][r] != 0), None)
            if r2 is None:
                # Zero row and column: the remaining matrix is singular.
                value = Fraction(0)
                continue
            for c in range(n):
                a[col][c] += a[r2][c]
            for r in range(n):
                a[r][col] += a[r][r2]
            piv = col
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            for r in range(n):
                a[r][col], a[r][piv] = a[r][piv], a[r][col]
        p = a[col][col]
        value *= p
        pos += p > 0
        neg += p < 0
        # Row operations only: on a symmetric matrix they leave the Schur complement (again
        # symmetric) in the lower right block, so the pivots are those of L D L^T.
        for r in range(col + 1, n):
            f = a[r][col] / p
            if f:
                for c in range(col, n):
                    a[r][c] -= f * a[col][c]
    return value, pos, neg
