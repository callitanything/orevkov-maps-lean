module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Orevkov's class: arithmetic of the numerical data

A map of the class of [Orevkov, *Counterexamples to the "Jacobian conjecture at infinity"*,
Proc. Steklov Inst. Math. 235 (2001), §2.4] carries integers that satisfy the relations (8)–(15)
of that paper. This file takes the relations (10)–(15) as the hypotheses of a structure and proves
the arithmetic consequences that paper I (`paper/orevkov-boundary.tex`) and paper IV
(`paper/boundary-pencil.tex`) use; the relations (8) and (9) are not needed. Nothing here is
geometry: the statements are about integers only, and the geometric input is exactly the list of
fields of `OrevkovData` and `Weights`.

The relations are written with denominators cleared. Relation (15) is taken in the form that the
tree gives before the weight `d_T` at `L̃₂` towards `L̃₁` is known to be `1`; the consequence of
Proclaim 1.3 (c) of the same paper (if `d̃₂ ≥ 2` then `d_T = 1`) is the field `proclaim`.

## Main results

* `OrevkovData.td₁'_mul`, `OrevkovData.td₁'_mul_kR`, `OrevkovData.x_mul`: closed forms.
* `OrevkovData.two_le_td₂`, `OrevkovData.dT_eq_one`, `OrevkovData.x_eq`, `OrevkovData.rel10'`:
  `d̃₂ ≥ 2`, hence `d_T = 1`, relation (15) `x = d_H + n` and relation (10).
* `OrevkovData.one_le_kD`: `k_D ≥ 1`.
* `OrevkovData.genus_identity`: the identity behind the genus formula.
* `Weights.x_mul_td₁₀`, `Weights.parity`, `Weights.two_mul_qA`: the weights in `L̃` and the parity
  lemma for `d̃₁' = 2`.
* `OrevkovData.family`: the two-parameter family satisfies the hypotheses of the exclusion.
* `min_le_min_of_card_le`: the counting inequality between two numerical semigroups implies the
  inequality between the smaller generators.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

/-- The numerical data of a map of Orevkov's class, with the relations (10)–(15) of
[Orevkov2001] as hypotheses. Names follow `def:data` in paper I
(`paper/orevkov-boundary/setting.tex`): `tdD` is `d̃_D`, `td₁'` is `d̃₁'`, `ιQ` is `ι_Q`, `kR` is
`k_R`, `dH` is `d_H`, and so on. The field `x` is Orevkov's `x = -det L̂_∞`; the papers write it as
`-d_∞`, where `d_∞ = det L̂_∞`. -/
structure OrevkovData where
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
  dT_pos : 0 < dT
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
  /-- Proclaim 1.3 (c) at `L̃₂`: if the twig of determinant `d̃₂` is not trivial, the branch
  towards `L̃₁` has determinant `1`. -/
  proclaim : 2 ≤ td₂ → dT = 1

namespace OrevkovData

variable (d : OrevkovData)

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

theorem x_pos : 0 < d.x := by
  have h := d.kR_pos
  rw [← d.x_mul] at h
  exact pos_of_mul_pos_left h (by have := d.m_pos; have := d.ιD_pos; have := d.ι₂_pos; positivity)

/-- `n = d_Λ (k₂ + 1)`. -/
theorem n_eq : d.n = d.dΛ * (d.k₂ + 1) := by
  linear_combination -d.rel11_S + d.dΛ * d.rel13₂

/-- `n₁ ι_Q = n₂ m₂`, from the two expressions of `d̃_Q / d_Q` in relation (11). -/
theorem n₁_mul_ιQ : d.n₁ * d.ιQ = d.n₂ * d.m₂ := by
  refine mul_left_cancel₀ d.dQ_pos.ne' ?_
  linear_combination d.m₂ * d.rel11_Q - d.ιQ * d.rel11_Q'

/-- `d̃₁' (k_R + k_D) = d_Λ (1 + k₂ d̃₂)`. -/
theorem td₁'_mul_sum : d.td₁' * (d.kR + d.kD) = d.dΛ * (1 + d.k₂ * d.td₂) := by
  have h₁ := d.n₁_mul_ιQ
  have h₀ : d.m * d.ι₂ ≠ 0 := by
    have := d.m_pos; have := d.ι₂_pos; positivity
  refine mul_left_cancel₀ h₀ ?_
  linear_combination d.ιQ * d.td₁'_mul + h₁ - d.m₂ * d.rel11_S' - d.dΛ * d.m * d.rel12₂ +
    d.dΛ * d.m * d.k₂ * d.rel11_d₂ - d.td₁' * d.m * d.ι₂ * d.rel13₁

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

theorem dT_eq_one : d.dT = 1 := d.proclaim d.two_le_td₂

/-- Relation (15): `x = d_H + n`. -/
theorem x_eq : d.x = d.dH + d.n := by
  rw [d.rel15, d.dT_eq_one]; ring

/-- Relation (10): `x d̃_Q = d_Λ d̃_D d̃₂ − d̃₁'`. -/
theorem rel10' : d.x * d.tdQ = d.dΛ * d.tdD * d.td₂ - d.td₁' := by
  rw [d.rel10, d.dT_eq_one]; ring

/-- `k_D ≥ 1`: if `k_D = 0`, relation (12) gives `k_R d_R = ι_D`, while `k_R = x m ι_D ι₂ ≥ 2 ι_D`
because `x = d_H + n ≥ 2`. -/
theorem one_le_kD : 1 ≤ d.kD := by
  by_contra hlt
  have h0 : d.kD = 0 := by have := d.kD_nonneg; omega
  have hR : d.kR * d.dR = d.ιD := by
    linear_combination d.rel12_R - d.rel12_D + d.dD * h0
  have hx : 2 ≤ d.x := by rw [d.x_eq]; linarith [d.dH_pos, d.n_pos]
  have hm : 1 ≤ d.m := d.m_pos
  have hι₂ : 1 ≤ d.ι₂ := d.ι₂_pos
  have hdR : 1 ≤ d.dR := d.dR_pos
  have hmι₂ : 1 ≤ d.m * d.ι₂ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hι₂)]
  have hmd : d.ιD ≤ d.m * d.ιD * d.ι₂ := by
    nlinarith [mul_nonneg d.ιD_pos.le (sub_nonneg.mpr hmι₂)]
  have hM : 0 ≤ d.m * d.ιD * d.ι₂ := by linarith [d.ιD_pos]
  have hk : 2 * d.ιD ≤ d.kR := by
    rw [← d.x_mul]
    linarith [mul_le_mul_of_nonneg_right hx hM]
  have hkR : 0 ≤ d.kR := by linarith [d.ιD_pos]
  linarith [mul_le_mul_of_nonneg_left hdR hkR, d.ιD_pos]

/-- The identity behind the genus formula: `d̃₂ (n − 1) − d̃₁' (k_R + k_D) − 1` equals
`(d_Λ − 1)(d̃₂ − 1) − 2`. -/
theorem genus_identity :
    d.td₂ * (d.n - 1) - d.td₁' * (d.kR + d.kD) - 1 = (d.dΛ - 1) * (d.td₂ - 1) - 2 := by
  linear_combination d.td₂ * d.n_eq - d.td₁'_mul_sum

/-- The two-parameter family `N = (2d + 1)k`, `n = 4`, `m = 1`, `n₁ = 1`, `n₂ = 2`,
`(d_R, d_D) = (k, N − 1)`, `d₂ = d`, `d_H = 2d − 3` satisfies the hypotheses of the exclusion:
`d̃₁' = 1`, `d_H + n < d̃_D`, `d_Λ ≥ 2` and `d̃₁' · min(k_R, k_D) < min(d̃₂, d_Λ)`. -/
theorem family (dd k : ℤ) (hd : 2 ≤ dd) (hk : 2 ≤ k)
    (hN : d.m₁ * d.n₁ = (2 * dd + 1) * k) (hn : d.n = 4) (hm : d.m = 1) (hn₁ : d.n₁ = 1)
    (hn₂ : d.n₂ = 2) (hR : d.dR = k) (hD : d.dD = (2 * dd + 1) * k - 1) (hd₂ : d.d₂ = dd)
    (hdH : d.dH = 2 * dd - 3) :
    d.td₁' = 1 ∧ d.dH + d.n < d.tdD ∧ 2 ≤ d.dΛ ∧
      d.td₁' * min d.kR d.kD < min d.td₂ d.dΛ := by
  have hm₁ : d.m₁ = (2 * dd + 1) * k := by rw [← hN, hn₁, mul_one]
  have hkR : d.kR = 2 * dd + 1 := by
    refine mul_right_cancel₀ (show k ≠ 0 by omega) ?_
    rw [← hR, d.rel12_R, hm₁, hR]
  have hdD : d.dD = d.m₁ - 1 := by rw [hD, hm₁]
  have hdDpos : 0 < d.dD := by rw [hD]; nlinarith
  have hkD := d.one_le_kD
  have hιD := d.ιD_pos
  have hprod : (d.kD - 1) * d.dD = 1 - d.ιD := by linear_combination d.rel12_D - hdD
  have hkD' : d.kD = 1 := by
    have : 0 ≤ (d.kD - 1) * d.dD := mul_nonneg (by omega) hdDpos.le
    have h0 : (d.kD - 1) * d.dD = 0 := by omega
    rcases mul_eq_zero.mp h0 with h | h <;> omega
  have hιD' : d.ιD = 1 := by rw [hkD'] at hprod; omega
  have htdD : d.tdD = d.dD := by rw [d.rel11_dD, hιD', one_mul]
  have hdΛ : d.dΛ = 2 := by rw [← hn₂, ← d.rel11_S', hm, mul_one]
  have h1 : d.td₁' * d.ι₂ = 1 := by have := d.td₁'_mul; rwa [hm, hn₁, one_mul] at this
  have htd₁' : d.td₁' = 1 := Int.eq_one_of_mul_eq_one_right d.td₁'_pos.le h1
  have hι₂ : d.ι₂ = 1 := Int.eq_one_of_mul_eq_one_left d.ι₂_pos.le h1
  have htd₂ : d.td₂ = dd := by rw [← hd₂, d.rel11_d₂, hι₂, one_mul]
  refine ⟨htd₁', ?_, by omega, ?_⟩
  · rw [hdH, hn, htdD, hD]; nlinarith
  · rw [htd₁', hkR, hkD', htd₂, hdΛ]; omega

end OrevkovData

/-- The weights `d̃₁⁰`, `d_A⁰` of the splice diagram of `L̃` at `L̃₁` and `L̃₂` (the determinants of
the branches that contain `l̃`), with the identities that define them. -/
structure Weights (d : OrevkovData) where
  td₁₀ : ℤ
  dA₀ : ℤ
  hS₂ : d.x * dA₀ = d.dΛ - d.dH * d.td₂
  hS₁ : td₁₀ = d.tdD * d.td₂ * dA₀ - d.tdQ

namespace Weights

variable {d : OrevkovData} (w : Weights d)

/-- `x d̃₁⁰ = d̃₁' − d_H d̃_D d̃₂²`. -/
theorem x_mul_td₁₀ : d.x * w.td₁₀ = d.td₁' - d.dH * d.tdD * d.td₂ ^ 2 := by
  linear_combination d.x * w.hS₁ + d.tdD * d.td₂ * w.hS₂ - d.rel10'

/-- The parity lemma for `d̃₁' = 2`: `x = d_H + n` and `d̃_D` are odd. Here `qA` is the determinant
of the chain `A` without its first vertex, which satisfies `qA d̃₁⁰ ≡ 1 (mod d̃_D)`. -/
theorem parity (hS : d.td₁' = 2) (hdHx : IsCoprime d.dH d.x) (qA : ℤ)
    (hq : d.tdD ∣ qA * w.td₁₀ - 1) : Odd d.x ∧ Odd d.tdD := by
  have hS₁ := w.x_mul_td₁₀
  rw [hS] at hS₁
  -- `x m ι₂ d_R = 1 + k_D d̃_D`
  have hk : d.x * d.m * d.ι₂ * d.dR = 1 + d.kD * d.tdD := by
    refine mul_left_cancel₀ d.ιD_pos.ne' ?_
    linear_combination d.dR * d.x_mul + d.rel12_R - d.rel12_D + d.kD * d.rel11_dD
  -- `d_H d̃_D d̃₂² = 2 - x d̃₁⁰`
  have hA : d.dH * d.tdD * d.td₂ ^ 2 = 2 - d.x * w.td₁₀ := by linear_combination hS₁
  have hx : Odd d.x := by
    by_contra hx
    rw [Int.not_odd_iff_even] at hx
    have h1 : Odd (d.kD * d.tdD) := by
      have he : Even (d.kD * d.tdD + 1) := by
        rw [add_comm, ← hk]; exact ((hx.mul_right _).mul_right _).mul_right _
      exact Int.not_even_iff_odd.mp (Int.even_add_one.mp he)
    have htdD : Odd d.tdD := (Int.odd_mul.mp h1).2
    rcases Int.even_or_odd d.dH with hdH | hdH
    · have hu := hdHx.isUnit_of_dvd' (even_iff_two_dvd.mp hdH) (even_iff_two_dvd.mp hx)
      rcases Int.isUnit_iff.mp hu with h | h <;> norm_num at h
    · have he : Even (d.dH * d.tdD * d.td₂ ^ 2) := by
        rw [hA]; exact even_two.sub (hx.mul_right _)
      have hd₂ : Even d.td₂ := by
        rcases Int.even_mul.mp he with h | h
        · exact absurd h (Int.not_even_iff_odd.mpr (hdH.mul htdD))
        · exact (Int.even_pow.mp h).1
      have hdΛ : Even d.dΛ := by
        have : d.dΛ = d.x * w.dA₀ + d.dH * d.td₂ := by linear_combination -w.hS₂
        rw [this]; exact (hx.mul_right _).add (hd₂.mul_left _)
      have hn : Even d.n := by rw [d.n_eq]; exact hdΛ.mul_right _
      have hn' : Odd d.n := by
        have : d.n = d.x - d.dH := by linear_combination -d.x_eq
        rw [this]; exact hx.sub_odd hdH
      exact Int.not_even_iff_odd.mpr hn' hn
  refine ⟨hx, ?_⟩
  by_contra htdD
  rw [Int.not_odd_iff_even] at htdD
  have he : Even (d.x * w.td₁₀) := by
    have : d.x * w.td₁₀ = 2 - d.dH * d.tdD * d.td₂ ^ 2 := by linear_combination hS₁
    rw [this]; exact even_two.sub ((htdD.mul_left _).mul_right _)
  have htd₁₀ : Even w.td₁₀ := (Int.even_mul.mp he).resolve_left (Int.not_even_iff_odd.mpr hx)
  have hodd : Odd (qA * w.td₁₀ - 1) := (htd₁₀.mul_left _).sub_odd odd_one
  exact Int.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp htdD).trans hq))

/-- Under the hypotheses of `parity`, if `x < d̃_D` then `2 qA = x + d̃_D`. -/
theorem two_mul_qA (hS : d.td₁' = 2) (hdHx : IsCoprime d.dH d.x) (qA : ℤ)
    (hq : d.tdD ∣ qA * w.td₁₀ - 1) (hq₀ : 0 < qA) (hq₁ : qA < d.tdD) (hx : d.x < d.tdD) :
    2 * qA = d.x + d.tdD := by
  have hxo := (w.parity hS hdHx qA hq).1
  have hS₁ := w.x_mul_td₁₀
  rw [hS] at hS₁
  -- `d̃_D` divides `x (qA d̃₁⁰ - 1) - qA (x d̃₁⁰ - 2) = 2 qA - x`.
  have hdvd : d.tdD ∣ 2 * qA - d.x := by
    have h2 : d.tdD ∣ d.x * w.td₁₀ - 2 := ⟨-(d.dH * d.td₂ ^ 2), by linear_combination hS₁⟩
    have := dvd_sub (dvd_mul_of_dvd_right hq d.x) (dvd_mul_of_dvd_right h2 qA)
    convert this using 1; ring
  obtain ⟨c, hc⟩ := hdvd
  have hx₀ := d.x_pos
  have htD := d.tdD_pos
  have hc₀ : -1 < c := by nlinarith
  have hc₁ : c < 2 := by nlinarith
  interval_cases c
  · exact absurd ⟨qA, by linarith⟩ (Int.not_even_iff_odd.mpr hxo)
  · linarith

end Weights

/-- `s` lies in the numerical semigroup generated by `a` and `b`. -/
def InSemigroup (a b s : ℕ) : Prop := ∃ i j : ℕ, s = i * a + j * b

/-- If, for every `k ≥ 1`, the semigroup `⟨a, b⟩` has at most as many elements in `[1, k]` as
`⟨α, β⟩` (in the application, `⟨d_Λ, d̃₂⟩`), then `min α β ≤ min a b`. -/
theorem min_le_min_of_card_le (a b α β : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ∀ k : ℕ, 1 ≤ k →
      {s : ℕ | 1 ≤ s ∧ s ≤ k ∧ InSemigroup a b s}.ncard ≤
        {s : ℕ | 1 ≤ s ∧ s ≤ k ∧ InSemigroup α β s}.ncard) :
    min α β ≤ min a b := by
  set k := min a b with hk
  have hk1 : 1 ≤ k := le_min ha hb
  have hfin : {s : ℕ | 1 ≤ s ∧ s ≤ k ∧ InSemigroup a b s}.Finite :=
    (Set.finite_le_nat k).subset fun s hs => hs.2.1
  have hmem : k ∈ {s : ℕ | 1 ≤ s ∧ s ≤ k ∧ InSemigroup a b s} := by
    refine ⟨hk1, le_rfl, ?_⟩
    rcases min_choice a b with h | h
    · exact ⟨1, 0, by rw [hk, h]; ring⟩
    · exact ⟨0, 1, by rw [hk, h]; ring⟩
  have hpos := (Set.ncard_pos hfin).mpr ⟨k, hmem⟩
  have hne : {s : ℕ | 1 ≤ s ∧ s ≤ k ∧ InSemigroup α β s}.ncard ≠ 0 := by
    have := h k hk1; omega
  obtain ⟨s, hs₁, hsk, i, j, rfl⟩ := Set.nonempty_of_ncard_ne_zero hne
  rcases Nat.eq_zero_or_pos (i * α) with h₀ | h₀
  · have hj : 0 < j * β := by omega
    have : β ≤ j * β := Nat.le_mul_of_pos_left β (Nat.pos_of_mul_pos_right hj)
    omega
  · have : α ≤ i * α := Nat.le_mul_of_pos_left α (Nat.pos_of_mul_pos_right h₀)
    omega

end PlaneJacobian.Orevkov
