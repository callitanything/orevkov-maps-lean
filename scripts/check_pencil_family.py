"""The family of Corollary 1.5 of paper IV solves Orevkov's relations for all d_2, d_R >= 2.

Paper IV ("A pencil at infinity for Orevkov maps"), Corollary 1.5, excludes the Orevkov maps with the data

    N = (2 d_2 + 1) d_R, n = 4, m = 1, n_1 = 1, n_2 = 2, d_D = N - 1, d_H = 2 d_2 - 3   (d_2, d_R >= 2).

This excludes something only if these data solve the relations. The script takes the data that
Lemma 6.1 of paper IV derives, completes them by the relations, and checks against the relations as
paper I (hexagon:2612.00809) states them: Or8, Or9 (Lemma 4.6 of paper I), Or10-Or15 and (b), (d) of
Proposition 6.1 of paper I, the closed forms (6.2) of paper I, and Lemma 6.2 of paper I (positivity).

  1. symbolically in d_2, d_R: each equality as an identity of rational functions; each data item
     a polynomial with integer coefficients; each inequality by writing the difference as a
     polynomial in a = d_2 - 2, b = d_R - 2 with nonnegative coefficients;
  2. Or8 by Bezout identities with polynomial coefficients, then numerically;
  3. all of the above numerically for 2 <= d_2, d_R <= 40;
  4. Theorem 1.1 of paper IV (holds exactly for d_2 odd) and the hypothesis (1) of Theorem 1.2 of paper IV;
  5. the members with N <= 120 among the solutions of scripts/orevkov_splice_solutions.py.

Some equalities hold by construction (the data completed from them: Or9, iota_Q, k_Q, m_2, d_Q,
iota_Lambda); they are listed anyway. The others are genuine tests. In the check lines, "I" and "IV"
mark paper I and paper IV, and "(b)", "(d)" are those of Proposition 6.1 of paper I.

Run: python -I scripts/check_pencil_family.py
"""

from __future__ import annotations

import pathlib
import sys
from math import gcd

import sympy as sp

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from lib.checklog import Checks
from orevkov_splice_solutions import solutions

Z = sp.Integer
d2s, dRs = sp.symbols("d_2 d_R", positive=True, integer=True)
a, b = sp.symbols("a b", nonnegative=True, integer=True)  # a = d_2 - 2, b = d_R - 2


def data(d2, dR) -> dict:
    """The numerical data of the member (d_2, d_R), in paper I's names."""
    D = {"d2": d2, "dR": dR, "N": (2 * d2 + 1) * dR, "n": Z(4), "m": Z(1), "n1": Z(1), "n2": Z(2)}
    D["dD"], D["dH"] = D["N"] - 1, 2 * d2 - 3
    # Lemma 6.1 of paper IV
    D.update(kR=2 * d2 + 1, dinf=-(2 * d2 + 1), kD=Z(1), iotaD=Z(1), tdD=D["N"] - 1, k2=Z(1), iota2=Z(1),
             td2=d2, td1p=Z(1), dLam=Z(2), tdQ=2 * d2 * dR - 1, dA0_lemma=2 - d2)
    # the rest, from the relations
    D["m1"] = D["N"] / D["n1"]                                   # (Sh2) of paper I, N = m_1 n_1
    D["iotaQ"] = D["kD"] + D["kR"]                               # Or13
    D["kQ"] = D["m1"] - D["iotaQ"]                               # Or12
    D["m2"] = D["n1"] * D["iotaQ"] / D["n2"]                     # Or11
    D["dQ"] = D["tdQ"] * D["m2"] / D["n1"]                       # Or11
    D["iotaLam"] = D["n"] / D["dLam"]                            # Or11
    D["d2p"] = dR * D["dD"] * d2 - D["dQ"]                       # Or9
    D["kappa"] = D["dQ"] - d2 * (dR + D["dD"])                   # Proposition 6.1 (d) of paper I
    D["dA0"] = (D["dLam"] - D["dH"] * D["td2"]) / (D["dH"] + D["n"])  # Theorem 1.1 of paper IV
    D["td10"] = D["tdD"] * D["td2"] * D["dA0"] - D["tdQ"]         # Theorem 1.1 of paper IV
    return D


def equalities(D) -> dict[str, tuple]:
    g = D.get
    return {
        "Or9   -d_Q = d_2' - d_R d_D d_2": (-g("dQ"), g("d2p") - g("dR") * g("dD") * g("d2")),
        "Or10  d_inf td_Q = td_1' - d_Lam td_D td_2": (g("dinf") * g("tdQ"), g("td1p") - g("dLam") * g("tdD") * g("td2")),
        "Or11  d_D = iota_D td_D": (g("dD"), g("iotaD") * g("tdD")),
        "Or11  d_2 = iota_2 td_2": (g("d2"), g("iota2") * g("td2")),
        "Or11  td_Q/d_Q = n_1/m_2": (g("tdQ") / g("dQ"), g("n1") / g("m2")),
        "Or11  n_1/m_2 = n_2/iota_Q": (g("n1") / g("m2"), g("n2") / g("iotaQ")),
        "Or11  d_Lam = n_2/m": (g("dLam"), g("n2") / g("m")),
        "Or11  n_2/m = n/iota_Lam": (g("n2") / g("m"), g("n") / g("iotaLam")),
        "Or12  k_R d_R = m_1": (g("kR") * g("dR"), g("m1")),
        "Or12  iota_D + k_D d_D = m_1": (g("iotaD") + g("kD") * g("dD"), g("m1")),
        "Or12  iota_Q + k_Q = m_1": (g("iotaQ") + g("kQ"), g("m1")),
        "Or12  iota_2 + k_2 d_2 = m_2": (g("iota2") + g("k2") * g("d2"), g("m2")),
        "Or13  iota_Q = k_D + k_R": (g("iotaQ"), g("kD") + g("kR")),
        "Or13  iota_Lam = k_2 + 1": (g("iotaLam"), g("k2") + 1),
        "Or14  -td_D td_1'/d_inf = (n_1/m_1) d_R d_D":
            (-g("tdD") * g("td1p") / g("dinf"), g("n1") / g("m1") * g("dR") * g("dD")),
        "Or14  td_2 td_Q d_Lam/td_1' = (n_2/m_2) d_Q d_2":
            (g("td2") * g("tdQ") * g("dLam") / g("td1p"), g("n2") / g("m2") * g("dQ") * g("d2")),
        "Or15  -d_inf = d_H + n": (-g("dinf"), g("dH") + g("n")),
        "(d)   -td_2 - n_2 kappa = (d_Lam - d_H td_2)/(n + d_H)":
            (-g("td2") - g("n2") * g("kappa"), (g("dLam") - g("dH") * g("td2")) / (g("n") + g("dH"))),
        "(d)   that d_A equals d_A^0 = 2 - d_2 of Lemma 6.1 of IV": (g("dA0"), g("dA0_lemma")),
        "I (6.2)  td_1' = n_1/(m iota_2)": (g("td1p"), g("n1") / (g("m") * g("iota2"))),
        "I (6.2)  -d_inf = k_R/(m iota_D iota_2)": (-g("dinf"), g("kR") / (g("m") * g("iotaD") * g("iota2"))),
    }


POSITIVE = ["N", "n", "m", "n1", "n2", "m1", "m2", "iotaQ", "iotaLam", "iotaD", "iota2", "kR", "kD", "kQ",
            "k2", "dR", "dD", "dQ", "d2", "d2p", "tdD", "td2", "tdQ", "td1p", "dLam", "dH"]


def inequalities(D) -> dict[str, object]:
    """label -> expression that must be >= 0."""
    ineq = {f"I Lemma 6.2  {k} >= 1": D[k] - 1 for k in POSITIVE}
    ineq.update({
        "I Lemma 6.2  d_R >= 2": D["dR"] - 2, "I Lemma 6.2  d_D >= 2": D["dD"] - 2,
        "I Lemma 6.2  d_inf <= -2": -D["dinf"] - 2,
        "(b)  td_2 >= 2": D["td2"] - 2,
        "(d)  kappa <= -1": -D["kappa"] - 1, "(d)  d_A <= 0": -D["dA0"],
        "Orevkov's R_2 > 1, d_2' >= 2": D["d2p"] - 2,
        "IV (1)  d_H + n < td_D": D["tdD"] - D["dH"] - D["n"] - 1,
    })
    return ineq


def nonneg_in_ab(e) -> bool:
    """e(d_2, d_R) >= 0 for all d_2, d_R >= 2: after d_2 = a + 2, d_R = b + 2, a polynomial with
    nonnegative coefficients (so nonnegative for a, b >= 0)."""
    num, den = sp.fraction(sp.cancel(e.subs({d2s: a + 2, dRs: b + 2})))
    return den == 1 and all(c >= 0 for c in sp.Poly(num, a, b).coeffs())


def is_int_poly(e) -> bool:
    num, den = sp.fraction(sp.cancel(e))
    return den == 1 and sp.Poly(num, d2s, dRs).domain == sp.ZZ


def symbolic(check: Checks) -> None:
    D = data(d2s, dRs)
    for label, (lhs, rhs) in equalities(D).items():
        check(f"[sym] {label}", sp.cancel(lhs - rhs) == 0)
    check("[sym] every data item (and d_A^0, td_1^0) is a polynomial in d_2, d_R with integer coefficients",
          all(is_int_poly(v) for v in D.values()))
    for label, e in inequalities(D).items():
        check(f"[sym] {label}", nonneg_in_ab(e))
    # Bezout certificates u f + v g = 1 with polynomial u, v (the gcd is then 1 for all integer values).
    #  Or8: gcd(d_D, d_R) = 1 since (2 d_2 + 1) d_R - d_D = 1 (d_R divides N = d_D + 1).
    #  Or8: gcd(d_2, d_2') = 1 since d_2' = -d_Q (mod d_2) and d_Q = (2 d_2 d_R - 1)(d_2 + 1) = -1 (mod d_2),
    #       so d_2' - q d_2 = 1 with the polynomial q = (d_2' - 1)/d_2.
    #  Theorem 1.1 of paper IV: gcd(td_D, td_1^0) = 1. With T = td_D = N - 1, td_1^0 = T c + d_R where
    #       c = d_2 (2 - d_2) - 1, and (2 d_2 + 1) d_R - T = 1; so (2 d_2 + 1) td_1^0 - T ((2 d_2 + 1) c + 1) = 1.
    #  Theorem 1.1 of paper IV: gcd(d_H, n) = gcd(2 d_2 - 3, 4) = 1 since (2 d_2 - 3)^2 - 4 (d_2^2 - 3 d_2 + 2) = 1.
    q = sp.cancel((D["d2p"] - 1) / d2s)
    c = d2s * (2 - d2s) - 1
    certs = {
        "Or8  gcd(d_D, d_R) = 1": (D["dD"], -1, D["dR"], 2 * d2s + 1),
        "Or8  gcd(d_2, d_2') = 1": (D["d2"], -q, D["d2p"], 1),
        "IV Theorem 1.1  gcd(td_D, td_1^0) = 1": (D["tdD"], -((2 * d2s + 1) * c + 1), D["td10"], 2 * d2s + 1),
        "IV Theorem 1.1  gcd(d_H, n) = 1": (D["dH"], 2 * d2s - 3, D["n"], -(d2s**2 - 3 * d2s + 2)),
    }
    for label, (f, u, g, v) in certs.items():
        check(f"[sym] {label} (Bezout, polynomial coefficients)",
              is_int_poly(u) and is_int_poly(v) and sp.cancel(u * f + v * g) == 1)
    # Theorem 1.1 of paper IV: gcd(td_2, d_A^0) = gcd(d_2, 2 - d_2) = gcd(d_2, 2): 1 for d_2 odd, 2 for d_2 even.
    check("[sym] d_A^0 = 2 - d_2 and td_2 = d_2, so gcd(td_2, d_A^0) = gcd(d_2, 2)",
          sp.cancel(D["dA0"] - (2 - d2s)) == 0 and D["td2"] == d2s)
    check("[sym] IV (1)  td_1' = 1", D["td1p"] == 1)


def numeric(check: Checks, top: int = 40) -> None:
    bad: dict[str, list] = {}

    def note(label, ok, key):
        if not ok:
            bad.setdefault(label, []).append(key)

    coprime_members = []
    for d2 in range(2, top + 1):
        for dR in range(2, top + 1):
            D = data(Z(d2), Z(dR))
            key = (d2, dR)
            for label, (lhs, rhs) in equalities(D).items():
                note(label, lhs == rhs, key)
            note("integrality", all(sp.Rational(v).q == 1 for v in D.values()), key)
            for label, e in inequalities(D).items():
                note(label, e >= 0, key)
            v = {k: int(x) for k, x in D.items()}
            note("Or8", gcd(v["dD"], v["dR"]) == 1 and gcd(v["d2"], v["d2p"]) == 1, key)
            three = (gcd(v["tdD"], v["td10"]), gcd(v["td2"], v["dA0"]), gcd(v["dH"], v["n"]))
            note("IV Theorem 1.1: gcds are (1, gcd(d_2, 2), 1)", three == (1, gcd(d2, 2), 1), key)
            if three == (1, 1, 1):
                coprime_members.append(key)
            note("IV (1)", v["td1p"] in (1, 2) and v["dH"] + v["n"] < v["tdD"], key)
    check(f"[num] every relation, integrality, positivity, Or8, IV (1) for 2 <= d_2, d_R <= {top}", not bad)
    for label, keys in bad.items():
        print(f"     fails: {label} at {keys[:5]}{' ...' if len(keys) > 5 else ''}")
    check(f"[num] IV Theorem 1.1 holds exactly for d_2 odd (2 <= d_2, d_R <= {top})",
          sorted(coprime_members) == [(x, y) for x in range(3, top + 1, 2) for y in range(2, top + 1)])


def to_orevkov(D) -> dict[str, int]:
    """paper I's names -> Orevkov's (Table 3 of paper I)."""
    names = {"n": "n", "a": "dH", "R1": "dR", "D1": "dD", "R2": "d2p", "D2": "d2", "m1": "m1", "n1": "n1",
             "m2": "m2", "n2": "n2", "Q2": "dQ", "tD1": "tdD", "tD2": "td2", "tQ2": "tdQ"}
    return {o: int(D[p]) for o, p in names.items()}


def main() -> int:
    check = Checks()
    print("1-2. symbolic in d_2, d_R")
    symbolic(check)

    print("Orevkov's example, d_2 = d_R = 3 (Orevkov 2001, Section 2.4)")
    D = data(Z(3), Z(3))
    hand = {"N": 21, "dD": 20, "dH": 3, "kR": 7, "tdQ": 17, "m2": 4, "dQ": 68, "d2p": 112}
    check("d_2 = d_R = 3: N, d_D, d_H, k_R, td_Q, m_2, d_Q, d_2' = 21, 20, 3, 7, 17, 4, 68, 112",
          all(D[k] == v for k, v in hand.items()))
    orevkov = {"R1": 3, "D1": 20, "Q2": 68, "R2": 112, "D2": 3, "n": 4, "a": 3, "m1": 21, "n1": 1, "m2": 4, "n2": 2}
    ov = to_orevkov(D)
    check("in Orevkov's names: R1=3 D1=20 Q2=68 R2=112 D2=3 n=4 a=3 m1=21 n1=1 m2=4 n2=2",
          all(ov[k] == v for k, v in orevkov.items()))

    print("3-4. numerically")
    numeric(check)
    print("     members satisfying Theorem 1.1 (newly excluded by Corollary 1.5): d_2 odd >= 3, any d_R >= 2;")
    print("     for d_2 even, gcd(td_2, d_A^0) = 2 and Theorem 1.1 already excludes the data.")

    print("5. members with N <= 120 among the solutions of orevkov_splice_solutions.py")
    members = [(d2, dR) for d2 in range(2, 60) for dR in range(2, 61) if (2 * d2 + 1) * dR <= 120]
    cache: dict[int, list] = {}
    missing, extra, degree_bad = [], [], []
    for d2, dR in members:
        D = data(Z(d2), Z(dR))
        ov, n_top = to_orevkov(D), int(D["N"])
        found = [s for s in cache.setdefault(n_top, solutions(n_top)) if all(s[k] == x for k, x in ov.items())]
        if not found:
            missing.append((d2, dR))
        if len(found) > 1:
            extra.append((d2, dR))
        degs = (2 * d2 * (2 * d2 - 1) * (n_top - 1), 2 * d2 * (2 * d2 - 1) * dR)  # Remark 6.2 of paper IV
        if any((s["degP"], s["degQ"]) != degs for s in found):
            degree_bad.append((d2, dR))
    check(f"all {len(members)} members with N <= 120 are solutions (n, a, R1, D1, R2, D2, m1, n1, m2, n2, Q2, tD1, tD2, tQ2)",
          not missing)
    check("each matches exactly one solution", not extra)
    check("their degrees are those of Remark 6.2 of paper IV: (2 d_2 (2 d_2 - 1)(N - 1), 2 d_2 (2 d_2 - 1) d_R)", not degree_bad)
    for label, xs in (("missing", missing), ("more than one", extra), ("degrees differ", degree_bad)):
        if xs:
            print(f"     {label}: {xs}")
    for d2 in sorted({x for x, _ in members}):
        rs = [y for x, y in members if x == d2]
        tag = "satisfies Theorem 1.1" if d2 % 2 else "violates Theorem 1.1"
        print(f"     d_2 = {d2:2d}: d_R = {rs[0]}..{rs[-1]} ({len(rs):2d} members, N = {(2 * d2 + 1) * rs[0]}..{(2 * d2 + 1) * rs[-1]}), {tag}")
    n_odd = sum(1 for x, _ in members if x % 2)
    print(f"     {len(members)} members with N <= 120; {n_odd} satisfy Theorem 1.1 (d_2 odd), {len(members) - n_odd} do not")
    return check.summary()


if __name__ == "__main__":
    sys.exit(main())
