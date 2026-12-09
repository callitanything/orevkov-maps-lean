module

public import Mathlib.Algebra.Order.Ring.Int

/-!
# The numerical data of Orevkov maps of topological degree at most nine

An *Orevkov map* (paper I: R. Adachi, *Orevkov maps: the boundary of a possible counterexample to
the plane Jacobian conjecture*) is a non-injective Keller map `F = (P, Q) : ℂ² → ℂ²` whose branch
curve `D` has one place at infinity and two characteristic pairs there, with exactly one
dicritical component `D̃`, and such that the curve `L₁` of the boundary of the compactified range
is unsplit. S. Yu. Orevkov (*Counterexamples to the "Jacobian conjecture at infinity"*, Proc.
Steklov Inst. Math. 235 (2001), 173–201, §2.4) attached integers to the boundary curves of such
maps and stated relations (8)–(15) between them; paper I proves these relations for the minimal
compactification of the map.

The structure `BoundaryData` below packages these integers together with the relations that the
theorem uses, as hypotheses. **The geometry is not formalized**: that the numerical data of an
Orevkov map satisfy the hypotheses of `BoundaryData` is proved in paper I (its appendix
"Formalization" lists which statement of the paper gives each field). Everything in this file is
a statement about integers.

The theorem `BoundaryData.eq_S1_of_degree_le_nine` is the finite enumeration that paper I uses for
its Corollary 1.3: the topological degree of an Orevkov map is `N = n₁ m₁`, and the only data with
`N ≤ 9` that also satisfy Orevkov's relation (9) are the data `𝔖(1)` (paper I, (9.1)). For the
solutions of his relations (8)–(15), Orevkov reports the corresponding result in §2.4 as the output
of a computer program; the enumeration itself is not printed.

## Notation and conventions

Numbers of statements refer to versions 1 (2026-12-08) and 2 (2026-12-09) of paper I, which
number the statements alike. Names follow Definition 5.17
of paper I: `tdD` is `d̃_D`, `td₁'` is `d̃₁'`, `ιQ` is `ι_Q`, `kR` is `k_R`, `dΛ` is `d_Λ`, and so
on. A *determinant* is the determinant of minus the intersection matrix of a curve made of
boundary curves; the empty curve has determinant `1`. A plain symbol refers to the
compactification `X` of the range, with boundary `L ⊃ L₁, L₂`; a symbol with a tilde refers to
the minimal compactification `X̂` of the domain, with boundary `L̂ ⊃ L̃₁, L̃₂, D̃`, the map
`f̂ : X̂ → X` extending `F`, and `L̂_∞ = f̂⁻¹(L)`. The field `x` is Orevkov's `x`, that is `-d_∞`
with `d_∞ = det L̂_∞`.

## What is and is not assumed

* Relations (10)–(15) of Orevkov are fields, with the denominators cleared. Relations (10) and
  (15) are in the form that holds before the determinant `d_T` is known to be `1`.
* Two more fields come from paper I: the edge formula `rel_dA` and the disjunction `proclaim`.
* Orevkov's relation (9), `d₂' = d_R d_D d₂ - d_Q` (paper I, (Or9)), is not a field: it is the
  only relation that involves `d₂'`, and the theorem takes it as a separate hypothesis. With it,
  the theorem determines every field, `d₂' = 23` included.
* Orevkov's relation (8) (two coprimality conditions) is not assumed; the theorem does not need it.
* Signs: `0 < ·` is a field for the 19 data other than `k_R`, `k_D`, `k_Q`, `k₂`, `d_D`, `d₂`,
  `x`, `d_T`, `d_A`; `0 ≤ ·` is a field for `k_D`, `k_Q`, `k₂`; no field assumes a sign of `k_R`,
  `d_D`, `d₂`, `x`, `d_T`, `d_A`. Of these six, only `d_T` occurs in a sign condition: one member
  of the disjunction `proclaim` contains `1 ≤ d_T`.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

/-- The numerical data of an Orevkov map (Definition 5.17 of paper I), with the determinants `d_T`,
`d_A` of two branches at `L̃₂`, and the relations between them that the boundary of the minimal
compactification gives. The position of the line at infinity of the domain is not assumed: it
enters only through the disjunction `proclaim`. -/
structure BoundaryData where
  /-- The ramification index of `f̂` along the dicritical component `D̃`. -/
  n : ℤ
  /-- The degree of the restriction `f̂|_D̃ : D̃ → D`. -/
  m : ℤ
  /-- The ramification index of `f̂` along `L̃₁`, the only boundary curve over `L₁`. -/
  n₁ : ℤ
  /-- The ramification index of `f̂` along `L̃₂`. -/
  n₂ : ℤ
  /-- The degree of `f̂|_L̃₁ : L̃₁ → L₁`. The topological degree of the map is `N = n₁ m₁`. -/
  m₁ : ℤ
  /-- The degree of `f̂|_L̃₂ : L̃₂ → L₂`. -/
  m₂ : ℤ
  /-- The ramification index of `f̂|_L̃₁` at the point over `p_Q` where the branch that contains
  `L̃₂` and `D̃` is attached (Orevkov's `m₁'`). -/
  ιQ : ℤ
  /-- The ramification index of `f̂|_L̃₂` at the point where the branch that contains `D̃` is
  attached (Orevkov's `m₂'`). -/
  ιΛ : ℤ
  /-- The ramification index of `f̂|_L̃₁` at the one point over `p_D` whose index may differ from
  `d_D` (Orevkov's `d₁`). -/
  ιD : ℤ
  /-- The ramification index of `f̂|_L̃₂` at the one point over `q₂` whose index may differ from
  `d₂` (Orevkov's `d₂`, which is not the `d₂` of this structure). -/
  ι₂ : ℤ
  /-- The number of points of `L̃₁` over `p_R`, the point where the twig `γ_R` meets `L₁`; all of
  them have ramification index `d_R` (Orevkov's `k₀`). -/
  kR : ℤ
  /-- The number of points of `L̃₁` of index `d_D` over `p_D`, the point where the twig `γ_D`
  meets `L₁` (Orevkov's `k₁`). -/
  kD : ℤ
  /-- The number of points of `L̃₁` of index `1` over `p_Q`, the point where the chain `γ_Q`
  meets `L₁` (Orevkov's `k₁'`). -/
  kQ : ℤ
  /-- The number of points of `L̃₂` of index `d₂` over `q₂`, the point where the twig `γ₂` meets
  `L₂`. -/
  k₂ : ℤ
  /-- The determinant of the twig `γ_R` of `L` at `L₁` (Orevkov's `R₁`). -/
  dR : ℤ
  /-- The determinant of the branch of `L` at `L₂` that contains `L₁` (Orevkov's `R₂`). -/
  d₂' : ℤ
  /-- The determinant of the twig `γ_D` of `L` at `L₁` (Orevkov's `D₁`). -/
  dD : ℤ
  /-- The determinant of the twig `γ₂` of `L` at `L₂` (Orevkov's `D₂`). -/
  d₂ : ℤ
  /-- The determinant of the chain `γ_Q` of `L` between `L₁` and `L₂` (Orevkov's `Q₂`). -/
  dQ : ℤ
  /-- The determinant of the chain `H` (possibly empty) of boundary curves that `f̂` maps to a
  single point of the range: the boundary curves not over `L` form a chain `D̃ ∪ H` with end `D̃`
  (Orevkov's `a`). -/
  dH : ℤ
  /-- `d̃_D`, the determinant of the twig at `L̃₁` at the point of index `ι_D` (Orevkov's `D̃₁`). -/
  tdD : ℤ
  /-- `d̃₂`, the determinant of the twig at `L̃₂` at the point of index `ι₂` (Orevkov's `D̃₂`). -/
  td₂ : ℤ
  /-- `d̃_Q`, the determinant of the chain `γ̃_Q` between `L̃₁` and `L̃₂` (Orevkov's `Q̃₂`). -/
  tdQ : ℤ
  /-- `d̃₁'`, the determinant of the branch of `L̂_∞` at `L̃₁` that contains `L̃₂`
  (Orevkov's `S̃₁^∞`). -/
  td₁' : ℤ
  /-- `d_Λ`, the determinant of the chain `Λ` between `L̃₂` and `D̃` (Orevkov's `S̃₂^∞`). -/
  dΛ : ℤ
  /-- Orevkov's `x = -d_∞`, where `d_∞ = det L̂_∞`. -/
  x : ℤ
  /-- `d_T`, the determinant of the branch of `L̂` at `L̃₂` that contains `L̃₁`. Orevkov's Fig. 6
  prints it as `1`; here no field assumes `d_T = 1` or a sign of `d_T`, and only one member of
  the disjunction `proclaim` contains `1 ≤ d_T`. -/
  dT : ℤ
  /-- `d_A`, the determinant of the branch of `L̂` at `L̃₂` that contains `D̃`. Nothing is assumed
  about its sign. -/
  dA : ℤ
  /-- `n` is positive (Lemma 6.2 of paper I). -/
  n_pos : 0 < n
  /-- `m` is positive. -/
  m_pos : 0 < m
  /-- `n₁` is positive. -/
  n₁_pos : 0 < n₁
  /-- `n₂` is positive. -/
  n₂_pos : 0 < n₂
  /-- `m₁` is positive. -/
  m₁_pos : 0 < m₁
  /-- `m₂` is positive. -/
  m₂_pos : 0 < m₂
  /-- `ι_Q` is positive. -/
  ιQ_pos : 0 < ιQ
  /-- `ι_Λ` is positive. -/
  ιΛ_pos : 0 < ιΛ
  /-- `ι_D` is positive. -/
  ιD_pos : 0 < ιD
  /-- `ι₂` is positive. -/
  ι₂_pos : 0 < ι₂
  /-- `k_D` is a number of points, hence non-negative. -/
  kD_nonneg : 0 ≤ kD
  /-- `k_Q` is a number of points, hence non-negative. -/
  kQ_nonneg : 0 ≤ kQ
  /-- `k₂` is a number of points, hence non-negative. -/
  k₂_nonneg : 0 ≤ k₂
  /-- `d_R` is positive. -/
  dR_pos : 0 < dR
  /-- `d₂'` is positive. -/
  d₂'_pos : 0 < d₂'
  /-- `d_Q` is positive. -/
  dQ_pos : 0 < dQ
  /-- `d_H` is positive. -/
  dH_pos : 0 < dH
  /-- `d̃_D` is positive. -/
  tdD_pos : 0 < tdD
  /-- `d̃₂` is positive. -/
  td₂_pos : 0 < td₂
  /-- `d̃_Q` is positive. -/
  tdQ_pos : 0 < tdQ
  /-- `d̃₁'` is positive. -/
  td₁'_pos : 0 < td₁'
  /-- `d_Λ` is positive. -/
  dΛ_pos : 0 < dΛ
  /-- Orevkov's relation (11): `d_D = ι_D d̃_D`. -/
  rel11_dD : dD = ιD * tdD
  /-- Orevkov's relation (11): `d₂ = ι₂ d̃₂`. -/
  rel11_d₂ : d₂ = ι₂ * td₂
  /-- Orevkov's relation (11): `d̃_Q / d_Q = n₂ / ι_Q`. -/
  rel11_Q : tdQ * ιQ = n₂ * dQ
  /-- Orevkov's relation (11): `d̃_Q / d_Q = n₁ / m₂`. -/
  rel11_Q' : tdQ * m₂ = n₁ * dQ
  /-- Orevkov's relation (11): `d_Λ = n / ι_Λ`. -/
  rel11_S : dΛ * ιΛ = n
  /-- Orevkov's relation (11): `d_Λ = n₂ / m`. -/
  rel11_S' : dΛ * m = n₂
  /-- Orevkov's relation (12): the ramification indices of `f̂|_L̃₁` over `p_R` add up to its
  degree, `k_R d_R = m₁`. -/
  rel12_R : kR * dR = m₁
  /-- Orevkov's relation (12), over `p_D`: `ι_D + k_D d_D = m₁`. -/
  rel12_D : ιD + kD * dD = m₁
  /-- Orevkov's relation (12), over `p_Q`: `ι_Q + k_Q = m₁`. -/
  rel12_m : ιQ + kQ = m₁
  /-- Orevkov's relation (12), for `f̂|_L̃₂` over `q₂`: `ι₂ + k₂ d₂ = m₂`. -/
  rel12₂ : ι₂ + k₂ * d₂ = m₂
  /-- Orevkov's relation (13): `ι_Q = k_D + k_R`. -/
  rel13₁ : ιQ = kR + kD
  /-- Orevkov's relation (13): `ι_Λ = k₂ + 1`. -/
  rel13₂ : ιΛ = k₂ + 1
  /-- Orevkov's relation (14): `-d̃_D d̃₁' / d_∞ = (n₁ / m₁) d_R d_D`. -/
  rel14₁ : tdD * td₁' * m₁ = x * n₁ * dR * dD
  /-- Orevkov's relation (14): `d̃₂ d̃_Q d_Λ / d̃₁' = (n₂ / m₂) d_Q d₂`. -/
  rel14₂ : td₂ * tdQ * dΛ * m₂ = td₁' * n₂ * dQ * d₂
  /-- Orevkov's relation (15) in the form `-d_∞ = d_H + n - d_H (d_T - 1)(d̃₂ - 1)` of paper I
  ((6.1)); with `d_T = 1` it is (15), `-d_∞ = d_H + n`. -/
  rel15 : x = dH + n - dH * (dT - 1) * (td₂ - 1)
  /-- Orevkov's relation (10) in the form `d_∞ d̃_Q = d̃₁' d_T - d̃_D d̃₂ d_Λ` of paper I
  ((6.1)); with `d_T = 1` it is (10). -/
  rel10 : x * tdQ = dΛ * tdD * td₂ - td₁' * dT
  /-- The edge determinant formula across the chain `Λ` between `L̃₂` and `D̃` in paper I:
  `-d_∞ d_A = d_Λ - d_T d̃₂ d_H`. With `d_T = 1` and (15), it is the formula
  `(n + d_H) d_A = d_Λ - d_H d̃₂` of Proposition 6.1 (d) of paper I. -/
  rel_dA : x * dA = dΛ - dT * td₂ * dH
  /-- What Orevkov's Proclaim 1.3 (c) and the negative definiteness of the boundary away from the
  line at infinity `l̃` of the domain give at `L̃₂` (Lemma 3.9 (d), (e) of paper I): among the
  branches at a vertex other than `l̃` that do not contain `l̃`, at most one has determinant
  different from `1`, and such a branch has positive determinant. The three members are the
  three positions of `l̃`: outside the branch towards `L̃₁` and the twig of determinant `d̃₂`; in
  that twig; in the branch towards `L̃₁`. -/
  proclaim : (dT = 1 ∨ td₂ = 1) ∨ (1 ≤ dT ∧ (dT = 1 ∨ dA = 1)) ∨ (dA = 1 ∨ td₂ = 1)

/-- **The data of topological degree at most nine** (the enumeration in the proof of Corollary 1.3
of paper I). If the topological degree `N = n₁ m₁` is at most `9`, then `N = 9` and the data are
the values (9.1) of `𝔖(1)` in paper I, with `d_T = 1` and `d_A = -1`:
`m₁ = 9`, `n₁ = n₂ = 1`, `n = 2`, `m = 1`, `d_H = 1`, `m₂ = 5`, `ι_Q = 5`, `ι_Λ = 2`,
`ι_D = ι₂ = 1`, `k_R = 3`, `k_D = 2`, `k_Q = 4`, `k₂ = 1`, `d_R = 3`, `d_D = d₂ = 4`, `d_Q = 25`,
`d₂' = 23`, `d̃_D = d̃₂ = 4`, `d̃_Q = 5`, `d̃₁' = d_Λ = 1`, `-d_∞ = 3`, `d_T = 1` and `d_A = -1`.
The hypothesis `h9` is Orevkov's relation (9), `d₂' = d_R d_D d₂ - d_Q`, which paper I proves
((Or9)) and which is not a field of `BoundaryData`; it is used only for `d₂' = 23`. -/
theorem BoundaryData.eq_S1_of_degree_le_nine (d : BoundaryData)
    (h9 : d.d₂' = d.dR * d.dD * d.d₂ - d.dQ) (hN : d.n₁ * d.m₁ ≤ 9) :
    d.m₁ = 9 ∧ d.n₁ = 1 ∧ d.n = 2 ∧ d.m = 1 ∧ d.dH = 1 ∧ d.n₂ = 1 ∧ d.m₂ = 5 ∧ d.ιQ = 5 ∧
      d.ιΛ = 2 ∧ d.ιD = 1 ∧ d.ι₂ = 1 ∧ d.kR = 3 ∧ d.kD = 2 ∧ d.kQ = 4 ∧ d.k₂ = 1 ∧
      d.dR = 3 ∧ d.d₂' = 23 ∧ d.dD = 4 ∧ d.d₂ = 4 ∧ d.dQ = 25 ∧ d.tdD = 4 ∧ d.td₂ = 4 ∧ d.tdQ = 5 ∧
      d.td₁' = 1 ∧ d.dΛ = 1 ∧ d.x = 3 ∧ d.dT = 1 ∧ d.dA = -1 := by
  sorry

end PlaneJacobian.Orevkov
