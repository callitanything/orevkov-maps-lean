"""Arithmetic modulo a prime p, for the checks in this directory.

Polynomials are lists of ints, lowest degree first, with no trailing zeros (see trim).
A computation here says something about one reduction modulo p. The scripts use it for
evidence and for certificates that are valid as stated (e.g. factor degrees modulo several
primes that leave no room for a proper factor over Q); exact work over Q is in
exactlinalg.py and exactpoly.py.

Imported like exactpoly.py, from a script in scripts/:

    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    from lib.modp import ...
"""

from __future__ import annotations

_SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    """Miller-Rabin with the twelve prime bases up to 37: deterministic below 3.18 * 10^23."""
    if n < 2:
        return False
    for q in _SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in _SMALL_PRIMES:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


# ---------------------------------------------------------------- polynomials over F_p

def trim(a: list[int]) -> list[int]:
    """Drop trailing zero coefficients, in place, and return the list."""
    while a and a[-1] == 0:
        a.pop()
    return a


def monic(f: list[int], p: int) -> list[int]:
    inv = pow(f[-1], -1, p)
    return [c * inv % p for c in f]


def rem(a: list[int], f: list[int], p: int) -> list[int]:
    """a modulo f."""
    a = trim([c % p for c in a])
    inv = pow(f[-1], -1, p)
    while len(a) >= len(f):
        c = a[-1] * inv % p
        k = len(a) - len(f)
        for i, b in enumerate(f):
            a[i + k] = (a[i + k] - c * b) % p
        trim(a)
    return a


def poly_div(f: list[int], g: list[int], p: int) -> list[int]:
    """Exact quotient f / g modulo p (g monic)."""
    r = list(f)
    q = [0] * (len(f) - len(g) + 1)
    for k in range(len(q) - 1, -1, -1):
        c = r[k + len(g) - 1] % p
        q[k] = c
        for i, b in enumerate(g):
            r[i + k] = (r[i + k] - c * b) % p
    return trim(q)


def mulmod(a: list[int], b: list[int], f: list[int], p: int) -> list[int]:
    """a b modulo f."""
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return rem(r, f, p)


def powmod(a: list[int], e: int, f: list[int], p: int) -> list[int]:
    """a^e modulo f."""
    result = [1]
    base = rem(list(a), f, p)
    while e:
        if e & 1:
            result = mulmod(result, base, f, p)
        base = mulmod(base, base, f, p)
        e >>= 1
    return result


def gcd_mod(a: list[int], b: list[int], p: int) -> list[int]:
    a, b = trim([c % p for c in a]), trim([c % p for c in b])
    while b:
        a, b = b, rem(a, b, p)
    return a


def truncated_product(a: list[int], b: list[int], size: int, p: int) -> list[int]:
    """a b modulo (x^size, p), as a list of exactly `size` coefficients."""
    out = [0] * size
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= size:
                    break
                out[i + j] = (out[i + j] + x * y) % p
    return out


def factor_degrees(f_int: list[int], p: int) -> list[int] | None:
    """Degrees of the irreducible factors of f modulo p (distinct-degree factorisation);
    None if p is unusable (divides the leading coefficient, or f is not squarefree mod p)."""
    if f_int[-1] % p == 0:
        return None
    f = trim([c % p for c in f_int])
    df = trim([(i * c) % p for i, c in enumerate(f)][1:])
    if not df or len(gcd_mod(f, df, p)) > 1:
        return None
    degrees = []
    h = [0, 1]
    d = 0
    while len(f) - 1 >= 2 * (d + 1):
        d += 1
        h = powmod(h, p, f, p)
        diff = list(h) + [0] * max(0, 2 - len(h))
        diff[1] = (diff[1] - 1) % p
        g = gcd_mod(f, trim(diff), p)
        if len(g) > 1:
            degrees += [d] * ((len(g) - 1) // d)
            f = poly_div(f, monic(g, p), p)
            h = rem(h, f, p) if len(f) > 1 else []
    if len(f) > 1:
        degrees.append(len(f) - 1)
    return degrees


def roots_mod_p(f_int: list[int], p: int) -> list[int]:
    """All roots in F_p of an integer polynomial that is nonzero mod p (Cantor-Zassenhaus on
    the split part). A polynomial that vanishes mod p gets [], not every point."""
    f = trim([c % p for c in f_int])
    if len(f) <= 1:
        return []
    if p == 2:
        # The splitting below uses (x + s)^((p - 1) / 2) - 1, which is 0 for p = 2 and would loop forever.
        return [x for x in (0, 1) if sum(c * x**k for k, c in enumerate(f)) % 2 == 0]
    xp = powmod([0, 1], p, f, p)
    diff = list(xp) + [0] * max(0, 2 - len(xp))
    diff[1] = (diff[1] - 1) % p
    g = gcd_mod(f, trim(diff), p)
    roots: list[int] = []
    stack = [monic(g, p)] if len(g) > 1 else []
    shift = 0
    while stack:
        g = stack.pop()
        if len(g) == 2:
            roots.append(-g[0] % p)
            continue
        while True:
            shift += 1
            h = powmod([shift, 1], (p - 1) // 2, g, p)
            h = list(h) + [0] * max(0, 1 - len(h))
            h[0] = (h[0] - 1) % p
            d = gcd_mod(g, trim(h), p)
            if 1 < len(d) < len(g):
                d = monic(d, p)
                stack += [d, monic(poly_div(g, d, p), p)]
                break
    return sorted(roots)


# ---------------------------------------------------------------- linear algebra over F_p

def solve_mod(matrix: list[list[int]], rhs: list[int], p: int) -> tuple[bool, int, list[int], list[list[int]]]:
    """Solve matrix x = rhs over F_p. Returns (consistent, rank, particular solution, kernel basis)."""
    ncols = len(matrix[0]) if matrix else 0
    rows = [[x % p for x in row] + [b % p] for row, b in zip(matrix, rhs)]
    pivots: list[int] = []
    r = 0
    for col in range(ncols):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = pow(rows[r][col], -1, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                f = rows[i][col]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[r])]
        pivots.append(col)
        r += 1
    consistent = all(row[ncols] == 0 for row in rows[r:])
    particular = [0] * ncols
    for i, col in enumerate(pivots):
        particular[col] = rows[i][ncols]
    kernel = []
    for free in (c for c in range(ncols) if c not in pivots):
        v = [0] * ncols
        v[free] = 1
        for i, col in enumerate(pivots):
            v[col] = -rows[i][free] % p
        kernel.append(v)
    return consistent, r, particular, kernel
