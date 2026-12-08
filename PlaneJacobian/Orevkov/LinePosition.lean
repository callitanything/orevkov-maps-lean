module

public import PlaneJacobian.Orevkov.Relations

/-!
# Orevkov's class: `d_T = 1` without an assumption on the position of the line

`OrevkovData` (in `PlaneJacobian.Orevkov.Relations`) obtains `d_T = 1`, where `d_T` is the
determinant of the branch at `L̃₂` towards `L̃₁`, from a hypothesis `proclaim : 2 ≤ d̃₂ → d_T = 1`,
which encodes an assumption on the position of the line at infinity `l̃` of the domain. This file
removes that assumption. The structure `BoundaryData` keeps the integers and the relations
(10)–(15) of `OrevkovData` (with `d_T` free and no positivity assumption on `d_T`) and adds:

* the determinant `d_A` of the branch at `L̃₂` that contains the dicritical curve `D̃`;
* the edge formula `rel_dA` across the chain between `L̃₂` and `D̃`;
* the disjunction `proclaim` that Proclaim 1.3 (c) of [Orevkov2001] gives at `L̃₂` for the three
  possible positions of `l̃`.

The fields `rel_dA` and `proclaim` are the geometric input; their derivation from the geometry of
the boundary is not formalized here. Everything below is arithmetic of integers.

The formula for the coefficient of the canonical divisor at `L̃₂` (with `d_T = 1` it reads
`n₂ κ = -(d_A + d̃₂)`) is not a field: it follows from the other relations (`dA_eq`). Neither is
`gcd(d₂, d_Q) = 1`, which no proof below uses.

## Main results

* `BoundaryData.two_le_td₂`: `d̃₂ ≥ 2`.
* `BoundaryData.dT_formula`, `BoundaryData.kR_mul_kappa`: the closed form of `d_T` and the identity
  `k_R κ = -ι_D (d₂ + m₂ d_T)`.
* `BoundaryData.dT_eq_one`: `d_T = 1`, whatever the position of the line.
* `BoundaryData.x_eq`, `BoundaryData.dA_eq`, `BoundaryData.dA_nonpos`, `BoundaryData.kappa_le`:
  `x = d_H + n`, `d_A = -d̃₂ - n₂ κ ≤ 0` and `κ ≤ -1`.
* `BoundaryData.toOrevkovData`: the data satisfy the hypotheses of `OrevkovData`.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

/-- The numerical data of a map whose boundary has the shape of Orevkov's Fig. 6, with no
assumption on the position of the line at infinity of the domain. The names are those of
`OrevkovData`; the field `x` is Orevkov's `x = -det L̂_∞`, which the papers write as `-d_∞`, where
`d_∞ = det L̂_∞`. -/
structure BoundaryData where
  n : ℤ
  m : ℤ
  n₁ : ℤ
  n₂ : ℤ
  m₁ : ℤ
  m₂ : ℤ
  ιQ : ℤ
  ιΛ : ℤ
  ιD : ℤ
  ι₂ : ℤ
  kR : ℤ
  kD : ℤ
  kQ : ℤ
  k₂ : ℤ
  dR : ℤ
  d₂' : ℤ
  dD : ℤ
  d₂ : ℤ
  dQ : ℤ
  dH : ℤ
  tdD : ℤ
  td₂ : ℤ
  tdQ : ℤ
  td₁' : ℤ
  dΛ : ℤ
  x : ℤ
  /-- The determinant of the branch at `L̃₂` that contains `L̃₁`. -/
  dT : ℤ
  /-- The determinant of the branch at `L̃₂` that contains the dicritical curve `D̃`. -/
  dA : ℤ
  n_pos : 0 < n
  m_pos : 0 < m
  n₁_pos : 0 < n₁
  n₂_pos : 0 < n₂
  m₁_pos : 0 < m₁
  m₂_pos : 0 < m₂
  ιQ_pos : 0 < ιQ
  ιΛ_pos : 0 < ιΛ
  ιD_pos : 0 < ιD
  ι₂_pos : 0 < ι₂
  kD_nonneg : 0 ≤ kD
  kQ_nonneg : 0 ≤ kQ
  k₂_nonneg : 0 ≤ k₂
  dR_pos : 0 < dR
  d₂'_pos : 0 < d₂'
  dQ_pos : 0 < dQ
  dH_pos : 0 < dH
  tdD_pos : 0 < tdD
  td₂_pos : 0 < td₂
  tdQ_pos : 0 < tdQ
  td₁'_pos : 0 < td₁'
  dΛ_pos : 0 < dΛ
  /-- Relation (11), first part: `d_D = ι_D d̃_D` and `d₂ = ι₂ d̃₂`. -/
  rel11_dD : dD = ιD * tdD
  rel11_d₂ : d₂ = ι₂ * td₂
  /-- Relation (11), second part: `d̃_Q / d_Q = n₂ / ι_Q = n₁ / m₂`. -/
  rel11_Q : tdQ * ιQ = n₂ * dQ
  rel11_Q' : tdQ * m₂ = n₁ * dQ
  /-- Relation (11), third part: `d_Λ = n / ι_Λ = n₂ / m`. -/
  rel11_S : dΛ * ιΛ = n
  rel11_S' : dΛ * m = n₂
  /-- Relation (12). -/
  rel12_R : kR * dR = m₁
  rel12_D : ιD + kD * dD = m₁
  rel12_m : ιQ + kQ = m₁
  rel12₂ : ι₂ + k₂ * d₂ = m₂
  /-- Relation (13). -/
  rel13₁ : ιQ = kR + kD
  rel13₂ : ιΛ = k₂ + 1
  /-- Relation (14). -/
  rel14₁ : tdD * td₁' * m₁ = x * n₁ * dR * dD
  rel14₂ : td₂ * tdQ * dΛ * m₂ = td₁' * n₂ * dQ * d₂
  /-- Relation (15) before `d_T = 1` is known. -/
  rel15 : x = dH + n - dH * (dT - 1) * (td₂ - 1)
  /-- Relation (10) before `d_T = 1` is known. -/
  rel10 : x * tdQ = dΛ * tdD * td₂ - td₁' * dT
  /-- The edge formula across the chain between `L̃₂` and `D̃`, in a tree of determinant `-1`. -/
  rel_dA : x * dA = dΛ - dT * td₂ * dH
  /-- Proclaim 1.3 (c) at `L̃₂`. The line lies in exactly one branch at `L̃₂`; among the other
  branches at most one has determinant different from `1`, and a branch that does not contain
  the line has positive determinant. First alternative: the line is in neither the branch towards
  `L̃₁` nor the twig of determinant `d̃₂`. Second: it is in that twig. Third: it is in the branch
  towards `L̃₁`. -/
  proclaim : (dT = 1 ∨ td₂ = 1) ∨ (1 ≤ dT ∧ (dT = 1 ∨ dA = 1)) ∨ (dA = 1 ∨ td₂ = 1)

namespace BoundaryData

variable (d : BoundaryData)

/-- `κ = d_Q - d₂ (d_R + d_D)`, the order of `du ∧ dv` along `L₂` plus one. -/
def kappa : ℤ := d.dQ - d.d₂ * (d.dR + d.dD)

/-- `d̃₁' = n₁ / (m ι₂)`. -/
theorem td₁'_mul : d.td₁' * (d.m * d.ι₂) = d.n₁ := by
  have h₀ : d.td₂ * d.dΛ * d.dQ ≠ 0 := by
    have := d.td₂_pos; have := d.dΛ_pos; have := d.dQ_pos; positivity
  refine mul_left_cancel₀ h₀ ?_
  linear_combination -d.rel14₂ + d.td₂ * d.dΛ * d.rel11_Q' +
    d.td₁' * d.dQ * d.d₂ * d.rel11_S' - d.td₁' * d.dQ * d.dΛ * d.m * d.rel11_d₂

/-- `d̃₁' = x n₁ ι_D / k_R`. -/
theorem td₁'_mul_kR : d.td₁' * d.kR = d.x * d.n₁ * d.ιD := by
  have h₀ : d.tdD * d.dR ≠ 0 := by
    have := d.tdD_pos; have := d.dR_pos; positivity
  refine mul_left_cancel₀ h₀ ?_
  linear_combination d.rel14₁ + d.tdD * d.td₁' * d.rel12_R + d.x * d.n₁ * d.dR * d.rel11_dD

/-- `x = k_R / (m ι_D ι₂)`. -/
theorem x_mul : d.x * (d.m * d.ιD * d.ι₂) = d.kR := by
  refine mul_left_cancel₀ d.td₁'_pos.ne' ?_
  linear_combination d.x * d.ιD * d.td₁'_mul - d.td₁'_mul_kR

theorem kR_pos : 0 < d.kR := by
  have h := d.m₁_pos
  rw [← d.rel12_R] at h
  exact pos_of_mul_pos_left h d.dR_pos.le

/-- `n = d_Λ (k₂ + 1)`. -/
theorem n_eq : d.n = d.dΛ * (d.k₂ + 1) := by
  linear_combination -d.rel11_S + d.dΛ * d.rel13₂

/-- `n₁ ι_Q = n₂ m₂`, from the two expressions of `d̃_Q / d_Q` in relation (11). -/
theorem n₁_mul_ιQ : d.n₁ * d.ιQ = d.n₂ * d.m₂ := by
  refine mul_left_cancel₀ d.dQ_pos.ne' ?_
  linear_combination d.m₂ * d.rel11_Q - d.ιQ * d.rel11_Q'

/-- `d_Λ ≤ n`, because `n = d_Λ ι_Λ` with `ι_Λ ≥ 1`. -/
theorem dΛ_le_n : d.dΛ ≤ d.n := by
  have := d.n_eq
  nlinarith [d.dΛ_pos, d.k₂_nonneg]

/-- `d̃₂ ≥ 2`: with `d̃₂ = 1` the relations force `d_H ≤ 0`. -/
theorem two_le_td₂ : 2 ≤ d.td₂ := by
  by_contra hlt
  have h1 : d.td₂ = 1 := by have := d.td₂_pos; omega
  have hx : d.x = d.dH + d.n := by rw [d.rel15, h1]; ring
  have h₁ := d.n₁_mul_ιQ
  have hm₂ : d.m₂ = d.ι₂ * (1 + d.k₂) := by
    linear_combination -d.rel12₂ + d.k₂ * d.rel11_d₂ + d.k₂ * d.ι₂ * h1
  have hmn : d.m * d.n * d.ι₂ = d.n₁ * (d.kR + d.kD) := by
    linear_combination d.m * d.ι₂ * d.n_eq + d.ι₂ * (d.k₂ + 1) * d.rel11_S' - d.n₂ * hm₂ - h₁ +
      d.n₁ * d.rel13₁
  have hE : d.m * d.dH * d.ιD * d.ι₂ = d.kR - d.n₁ * (d.kR + d.kD) * d.ιD := by
    linear_combination d.x_mul - d.m * d.ιD * d.ι₂ * hx - d.ιD * hmn
  have hpos : 0 < d.m * d.dH * d.ιD * d.ι₂ := by
    have := d.m_pos; have := d.dH_pos; have := d.ιD_pos; have := d.ι₂_pos; positivity
  have hnd : 1 ≤ d.n₁ * d.ιD := by nlinarith [d.n₁_pos, d.ιD_pos]
  nlinarith [d.kR_pos, d.kD_nonneg]

/-- The closed form of `d_T`: `ι_D m₂ d_T = ι_Q d_D d₂ − k_R d_Q`. -/
theorem dT_formula : d.ιD * d.m₂ * d.dT = d.ιQ * d.dD * d.d₂ - d.kR * d.dQ := by
  refine mul_left_cancel₀ d.n₁_pos.ne' ?_
  linear_combination d.m * d.ιD * d.ι₂ * d.m₂ * d.rel10 - d.ιD * d.m₂ * d.dT * d.td₁'_mul -
    d.m₂ * d.tdQ * d.x_mul - d.kR * d.rel11_Q' + d.ιD * d.tdD * d.ι₂ * d.td₂ * d.m₂ * d.rel11_S' -
    d.n₂ * d.ι₂ * d.td₂ * d.m₂ * d.rel11_dD - d.n₂ * d.dD * d.m₂ * d.rel11_d₂ -
    d.dD * d.d₂ * d.n₁_mul_ιQ

/-- `k_R κ = −ι_D (d₂ + m₂ d_T)`. -/
theorem kR_mul_kappa : d.kR * d.kappa = -(d.ιD * (d.d₂ + d.m₂ * d.dT)) := by
  unfold kappa
  linear_combination d.dT_formula - d.d₂ * d.rel12_R + d.d₂ * d.rel12_D +
    d.dD * d.d₂ * d.rel13₁

/-- If `d_A = 1`, relations (15) and `rel_dA` give `d_Λ = n + d_H (d_T + d̃₂)`. -/
private theorem dΛ_of_dA_eq_one (hA : d.dA = 1) :
    d.dΛ = d.n + d.dH * (d.dT + d.td₂) := by
  have h := d.rel_dA
  rw [hA] at h
  linear_combination -h + d.rel15

/-- `d_A ≠ 1`: with `d_A = 1`, relations (15) and `rel_dA` give
`k_R = ι_D n₁ (k_R + k_D) + m d_H ι_D ι₂ d̃₂²`, whose right-hand side exceeds `k_R`. -/
theorem dA_ne_one : d.dA ≠ 1 := by
  intro hA
  have hS := d.dΛ_of_dA_eq_one hA
  -- `d_H d_T = -d_H d̃₂ - k₂ d_Λ`
  have hT : d.dH * d.dT = -(d.dH * d.td₂) - d.k₂ * d.dΛ := by
    linear_combination -hS - d.n_eq
  have h := d.rel_dA
  rw [hA] at h
  have hx : d.x = d.dΛ * (1 + d.k₂ * d.td₂) + d.dH * d.td₂ ^ 2 := by
    linear_combination h - d.td₂ * hT
  have hkey : d.kR = d.ιD * d.n₁ * (d.kR + d.kD) + d.m * d.dH * d.ιD * d.ι₂ * d.td₂ ^ 2 := by
    linear_combination -d.x_mul + d.m * d.ιD * d.ι₂ * hx +
      d.ιD * d.ι₂ * (1 + d.k₂ * d.td₂) * d.rel11_S' + d.n₂ * d.ιD * d.rel12₂ -
      d.n₂ * d.ιD * d.k₂ * d.rel11_d₂ + d.ιD * d.n₁ * d.rel13₁ - d.ιD * d.n₁_mul_ιQ
  have hpos : 0 < d.m * d.dH * d.ιD * d.ι₂ * d.td₂ ^ 2 := by
    have := d.m_pos; have := d.dH_pos; have := d.ιD_pos; have := d.ι₂_pos; have := d.td₂_pos
    positivity
  have hnd : 1 ≤ d.ιD * d.n₁ := by nlinarith [d.n₁_pos, d.ιD_pos]
  nlinarith [d.kR_pos, d.kD_nonneg]

/-- `d_T = 1`, whatever the position of the line at infinity of the domain. -/
theorem dT_eq_one : d.dT = 1 := by
  have h2 := d.two_le_td₂
  rcases d.proclaim with (hT | h1) | ⟨hT₁, hT | hA⟩ | (hA | h1)
  · exact hT
  · omega
  · exact hT
  · exfalso
    have hS := d.dΛ_of_dA_eq_one hA
    have : 0 < d.dH * (d.dT + d.td₂) := mul_pos d.dH_pos (by omega)
    linarith [d.dΛ_le_n]
  · exact absurd hA d.dA_ne_one
  · omega

/-- Relation (15): `x = d_H + n`. -/
theorem x_eq : d.x = d.dH + d.n := by
  rw [d.rel15, d.dT_eq_one]; ring

/-- `(n + d_H) d_A = d_Λ − d_H d̃₂`. -/
private theorem dA_mul : (d.n + d.dH) * d.dA = d.dΛ - d.dH * d.td₂ := by
  have h := d.rel_dA
  rw [d.x_eq, d.dT_eq_one] at h
  linear_combination h

/-- `d_A = −d̃₂ − n₂ κ`. Geometrically, both sides of `n₂ κ = −(d_A + d̃₂)` are the coefficient of
the canonical divisor at `L̃₂` plus one: from the ramification along `L̃₂` and from the tree. -/
theorem dA_eq : d.dA = -d.td₂ - d.n₂ * d.kappa := by
  have h1 : (d.dH + d.n) * (d.m * d.ιD * d.ι₂) = d.kR := by rw [← d.x_eq]; exact d.x_mul
  have h2 : d.kR * d.kappa = -(d.ιD * (d.d₂ + d.m₂)) := by
    have h := d.kR_mul_kappa
    rw [d.dT_eq_one] at h
    linear_combination h
  have h0 : (d.n + d.dH) * (d.m * d.ιD * d.ι₂) ≠ 0 := by
    have := d.n_pos; have := d.dH_pos; have := d.m_pos; have := d.ιD_pos; have := d.ι₂_pos
    positivity
  refine mul_left_cancel₀ h0 ?_
  linear_combination d.m * d.ιD * d.ι₂ * d.dA_mul + d.n₂ * d.kappa * h1 + d.n₂ * h2 +
    (d.ιD * d.ι₂ + (d.k₂ + 1) * d.ιD * d.ι₂ * d.td₂) * d.rel11_S' +
    d.m * d.ιD * d.ι₂ * d.td₂ * d.n_eq - d.n₂ * d.ιD * (1 + d.k₂) * d.rel11_d₂ +
    d.n₂ * d.ιD * d.rel12₂

/-- `d_A ≤ 0`: `(n + d_H) d_A = d_Λ − d_H d̃₂ ≤ n − 2 d_H < n + d_H`. -/
theorem dA_nonpos : d.dA ≤ 0 := by
  by_contra h
  push Not at h
  have hA := d.dA_mul
  have hndH : 0 < d.n + d.dH := by linarith [d.n_pos, d.dH_pos]
  have : d.n + d.dH ≤ (d.n + d.dH) * d.dA := by nlinarith
  nlinarith [d.dΛ_le_n, d.two_le_td₂, d.dH_pos]

/-- `κ ≤ −1`: `(d_A + d̃₂)(n + d_H) = d_Λ + n d̃₂ > 0` and `n₂ κ = −(d_A + d̃₂)`. -/
theorem kappa_le : d.kappa ≤ -1 := by
  have hA := d.dA_mul
  have hE := d.dA_eq
  have hndH : 0 < d.n + d.dH := by linarith [d.n_pos, d.dH_pos]
  have hpos : 0 < (d.dA + d.td₂) * (d.n + d.dH) := by
    have : (d.dA + d.td₂) * (d.n + d.dH) = d.dΛ + d.n * d.td₂ := by
      linear_combination hA
    rw [this]
    have := mul_pos d.n_pos d.td₂_pos
    linarith [d.dΛ_pos]
  have hAt : 0 < d.dA + d.td₂ := pos_of_mul_pos_left hpos hndH.le
  have hnk : d.n₂ * d.kappa < 0 := by linarith
  by_contra h
  push Not at h
  have : 0 ≤ d.n₂ * d.kappa := mul_nonneg d.n₂_pos.le (by omega)
  linarith

/-- The data satisfy the hypotheses of `OrevkovData`: the field `proclaim` there is a theorem
here. -/
def toOrevkovData : OrevkovData where
  n := d.n
  m := d.m
  n₁ := d.n₁
  n₂ := d.n₂
  m₁ := d.m₁
  m₂ := d.m₂
  ιQ := d.ιQ
  ιΛ := d.ιΛ
  ιD := d.ιD
  ι₂ := d.ι₂
  kR := d.kR
  kD := d.kD
  kQ := d.kQ
  k₂ := d.k₂
  dR := d.dR
  d₂' := d.d₂'
  dD := d.dD
  d₂ := d.d₂
  dQ := d.dQ
  dH := d.dH
  tdD := d.tdD
  td₂ := d.td₂
  tdQ := d.tdQ
  td₁' := d.td₁'
  dΛ := d.dΛ
  x := d.x
  dT := d.dT
  n_pos := d.n_pos
  m_pos := d.m_pos
  n₁_pos := d.n₁_pos
  n₂_pos := d.n₂_pos
  m₁_pos := d.m₁_pos
  m₂_pos := d.m₂_pos
  ιQ_pos := d.ιQ_pos
  ιΛ_pos := d.ιΛ_pos
  ιD_pos := d.ιD_pos
  ι₂_pos := d.ι₂_pos
  kD_nonneg := d.kD_nonneg
  kQ_nonneg := d.kQ_nonneg
  k₂_nonneg := d.k₂_nonneg
  dR_pos := d.dR_pos
  d₂'_pos := d.d₂'_pos
  dQ_pos := d.dQ_pos
  dH_pos := d.dH_pos
  tdD_pos := d.tdD_pos
  td₂_pos := d.td₂_pos
  tdQ_pos := d.tdQ_pos
  td₁'_pos := d.td₁'_pos
  dΛ_pos := d.dΛ_pos
  dT_pos := by rw [d.dT_eq_one]; exact one_pos
  rel11_dD := d.rel11_dD
  rel11_d₂ := d.rel11_d₂
  rel11_Q := d.rel11_Q
  rel11_Q' := d.rel11_Q'
  rel11_S := d.rel11_S
  rel11_S' := d.rel11_S'
  rel12_R := d.rel12_R
  rel12_D := d.rel12_D
  rel12_m := d.rel12_m
  rel12₂ := d.rel12₂
  rel13₁ := d.rel13₁
  rel13₂ := d.rel13₂
  rel14₁ := d.rel14₁
  rel14₂ := d.rel14₂
  rel15 := d.rel15
  rel10 := d.rel10
  proclaim := fun _ => d.dT_eq_one

end BoundaryData

end PlaneJacobian.Orevkov
