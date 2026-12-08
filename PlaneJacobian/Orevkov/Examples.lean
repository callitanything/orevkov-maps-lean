module

public import PlaneJacobian.Orevkov.LinePosition

/-!
# Examples of the numerical data, the degrees, and the data of topological degree at most nine

The structure `BoundaryData` (in `PlaneJacobian.Orevkov.LinePosition`) bundles the integers of a
map of Orevkov's class with the relations that the boundary gives. This file shows that the
hypotheses are satisfiable, by the data that papers II and III treat:

* `BoundaryData.seriesIII e`: the data `𝔖(e)` of topological degree `9e` (`def:series` in
  paper II, `paper/orevkov-elliptic/series.tex`), for every `e ≥ 1`;
* `BoundaryData.cusps21`, `cusps16`, `cusps22`: the three data of the theorem on local models
  (`cor:cusps` in paper III, `paper/orevkov-local/orevkov.tex`), with
  `(N, n, d_H; d_R, d_D, d₂', d₂)` equal to `(21, 5, 2; 3, 2, 7, 4)`, `(16, 5, 3; 2, 3, 5, 3)`,
  `(22, 10, 1; 2, 3, 3, 2)`.

It also proves consequences of the relations that paper I uses: the degree formulas of
`prop:degrees` in paper I (`paper/orevkov-boundary/line.tex`), written without division; the
inequalities of `lem:positive` in paper I (`paper/orevkov-boundary/relations.tex`) that
`LinePosition` does not contain; and the enumeration behind the corollary on the topological
degree (`cor:degree` in paper I, `paper/orevkov-boundary/intro.tex`, proved in
`paper/orevkov-boundary/degree.tex`): the only data with `m₁ n₁ ≤ 9` are those of `𝔖(1)`
(`eq:S1` in the same file). The
topological degree of a map of the class is `N = n₁ m₁`, since exactly one curve lies over `L₁`.

Relation (9), `d₂' = d_R d_D d₂ - d_Q`, is not a field of `BoundaryData`; for the examples it is
stated separately.

The statements were checked numerically before they were proved.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

namespace BoundaryData

/-- The data `𝔖(e)` of `def:series` in paper II: `N = 9e`, `n = 2`, `m = 1`, `d_H = 1`, `x = 3`,
`d_R = 3`, `d_D = 4e`, `d₂ = 3e + 1`, `d_Q = (4e + 1)(3e + 2)`, `d₂' = 24e² + e - 2`, `d_T = 1`,
`d_A = -e`. -/
def seriesIII (e : ℤ) (he : 1 ≤ e) : BoundaryData where
  n := 2
  m := 1
  n₁ := 1
  n₂ := 1
  m₁ := 9 * e
  m₂ := 3 * e + 2
  ιQ := 3 * e + 2
  ιΛ := 2
  ιD := e
  ι₂ := 1
  kR := 3 * e
  kD := 2
  kQ := 6 * e - 2
  k₂ := 1
  dR := 3
  d₂' := 24 * e ^ 2 + e - 2
  dD := 4 * e
  d₂ := 3 * e + 1
  dQ := (4 * e + 1) * (3 * e + 2)
  dH := 1
  tdD := 4
  td₂ := 3 * e + 1
  tdQ := 4 * e + 1
  td₁' := 1
  dΛ := 1
  x := 3
  dT := 1
  dA := -e
  n_pos := by omega
  m_pos := by omega
  n₁_pos := by omega
  n₂_pos := by omega
  m₁_pos := by omega
  m₂_pos := by omega
  ιQ_pos := by omega
  ιΛ_pos := by omega
  ιD_pos := by omega
  ι₂_pos := by omega
  kD_nonneg := by omega
  kQ_nonneg := by omega
  k₂_nonneg := by omega
  dR_pos := by omega
  d₂'_pos := by nlinarith
  dQ_pos := by nlinarith
  dH_pos := by omega
  tdD_pos := by omega
  td₂_pos := by omega
  tdQ_pos := by omega
  td₁'_pos := by omega
  dΛ_pos := by omega
  rel11_dD := by omega
  rel11_d₂ := by omega
  rel11_Q := by omega
  rel11_Q' := by omega
  rel11_S := by omega
  rel11_S' := by omega
  rel12_R := by omega
  rel12_D := by omega
  rel12_m := by omega
  rel12₂ := by omega
  rel13₁ := by omega
  rel13₂ := by omega
  rel14₁ := by omega
  rel14₂ := by ring
  rel15 := by omega
  rel10 := by omega
  rel_dA := by omega
  proclaim := Or.inl (Or.inl rfl)

/-- Relation (9) for `𝔖(e)`. -/
theorem seriesIII_rel9 (e : ℤ) (he : 1 ≤ e) :
    (seriesIII e he).d₂' = (seriesIII e he).dR * (seriesIII e he).dD * (seriesIII e he).d₂ -
      (seriesIII e he).dQ := by
  simp only [seriesIII]; ring

/-- `κ = d_Q - d₂ (d_R + d_D) = -(2e + 1)` for `𝔖(e)`. -/
theorem seriesIII_kappa (e : ℤ) (he : 1 ≤ e) : (seriesIII e he).kappa = -(2 * e + 1) := by
  simp only [kappa, seriesIII]; ring

/-- The condition `3 ∤ e` of `def:series` in paper II is `gcd(d_R, d_D) = 1`, and `gcd(d₂, d₂') = 1`
always. -/
theorem seriesIII_coprime (e : ℤ) (he : 1 ≤ e) :
    (IsCoprime (seriesIII e he).dR (seriesIII e he).dD ↔ ¬ (3 : ℤ) ∣ e) ∧
      IsCoprime (seriesIII e he).d₂ (seriesIII e he).d₂' := by
  simp only [seriesIII]
  refine ⟨⟨fun ⟨u, v, h⟩ ⟨k, hk⟩ => ?_, fun h => ?_⟩, ⟨7 - 24 * e, 3, by ring⟩⟩
  · subst hk
    have : (3 : ℤ) ∣ 1 := ⟨u + 4 * v * k, by linear_combination -h⟩
    omega
  · rcases (by omega : e % 3 = 1 ∨ e % 3 = 2) with hr | hr
    · have he' : e = 3 * (e / 3) + 1 := by omega
      exact ⟨-(4 * (e / 3) + 1), 1, by linear_combination 4 * he'⟩
    · have he' : e = 3 * (e / 3) + 2 := by omega
      exact ⟨4 * (e / 3) + 3, -1, by linear_combination -4 * he'⟩

/-- The datum `(21, 5, 2; 3, 2, 7, 4)` of `cor:cusps` in paper III. -/
def cusps21 : BoundaryData where
  n := 5
  m := 1
  n₁ := 1
  n₂ := 1
  m₁ := 21
  m₂ := 17
  ιQ := 17
  ιΛ := 5
  ιD := 1
  ι₂ := 1
  kR := 7
  kD := 10
  kQ := 4
  k₂ := 4
  dR := 3
  d₂' := 7
  dD := 2
  d₂ := 4
  dQ := 17
  dH := 2
  tdD := 2
  td₂ := 4
  tdQ := 1
  td₁' := 1
  dΛ := 1
  x := 7
  dT := 1
  dA := -1
  n_pos := by norm_num
  m_pos := by norm_num
  n₁_pos := by norm_num
  n₂_pos := by norm_num
  m₁_pos := by norm_num
  m₂_pos := by norm_num
  ιQ_pos := by norm_num
  ιΛ_pos := by norm_num
  ιD_pos := by norm_num
  ι₂_pos := by norm_num
  kD_nonneg := by norm_num
  kQ_nonneg := by norm_num
  k₂_nonneg := by norm_num
  dR_pos := by norm_num
  d₂'_pos := by norm_num
  dQ_pos := by norm_num
  dH_pos := by norm_num
  tdD_pos := by norm_num
  td₂_pos := by norm_num
  tdQ_pos := by norm_num
  td₁'_pos := by norm_num
  dΛ_pos := by norm_num
  rel11_dD := by norm_num
  rel11_d₂ := by norm_num
  rel11_Q := by norm_num
  rel11_Q' := by norm_num
  rel11_S := by norm_num
  rel11_S' := by norm_num
  rel12_R := by norm_num
  rel12_D := by norm_num
  rel12_m := by norm_num
  rel12₂ := by norm_num
  rel13₁ := by norm_num
  rel13₂ := by norm_num
  rel14₁ := by norm_num
  rel14₂ := by norm_num
  rel15 := by norm_num
  rel10 := by norm_num
  rel_dA := by norm_num
  proclaim := by norm_num

/-- The datum `(16, 5, 3; 2, 3, 5, 3)` of `cor:cusps` in paper III. -/
def cusps16 : BoundaryData where
  n := 5
  m := 1
  n₁ := 1
  n₂ := 1
  m₁ := 16
  m₂ := 13
  ιQ := 13
  ιΛ := 5
  ιD := 1
  ι₂ := 1
  kR := 8
  kD := 5
  kQ := 3
  k₂ := 4
  dR := 2
  d₂' := 5
  dD := 3
  d₂ := 3
  dQ := 13
  dH := 3
  tdD := 3
  td₂ := 3
  tdQ := 1
  td₁' := 1
  dΛ := 1
  x := 8
  dT := 1
  dA := -1
  n_pos := by norm_num
  m_pos := by norm_num
  n₁_pos := by norm_num
  n₂_pos := by norm_num
  m₁_pos := by norm_num
  m₂_pos := by norm_num
  ιQ_pos := by norm_num
  ιΛ_pos := by norm_num
  ιD_pos := by norm_num
  ι₂_pos := by norm_num
  kD_nonneg := by norm_num
  kQ_nonneg := by norm_num
  k₂_nonneg := by norm_num
  dR_pos := by norm_num
  d₂'_pos := by norm_num
  dQ_pos := by norm_num
  dH_pos := by norm_num
  tdD_pos := by norm_num
  td₂_pos := by norm_num
  tdQ_pos := by norm_num
  td₁'_pos := by norm_num
  dΛ_pos := by norm_num
  rel11_dD := by norm_num
  rel11_d₂ := by norm_num
  rel11_Q := by norm_num
  rel11_Q' := by norm_num
  rel11_S := by norm_num
  rel11_S' := by norm_num
  rel12_R := by norm_num
  rel12_D := by norm_num
  rel12_m := by norm_num
  rel12₂ := by norm_num
  rel13₁ := by norm_num
  rel13₂ := by norm_num
  rel14₁ := by norm_num
  rel14₂ := by norm_num
  rel15 := by norm_num
  rel10 := by norm_num
  rel_dA := by norm_num
  proclaim := by norm_num

/-- The datum `(22, 10, 1; 2, 3, 3, 2)` of `cor:cusps` in paper III. -/
def cusps22 : BoundaryData where
  n := 10
  m := 1
  n₁ := 1
  n₂ := 2
  m₁ := 22
  m₂ := 9
  ιQ := 18
  ιΛ := 5
  ιD := 1
  ι₂ := 1
  kR := 11
  kD := 7
  kQ := 4
  k₂ := 4
  dR := 2
  d₂' := 3
  dD := 3
  d₂ := 2
  dQ := 9
  dH := 1
  tdD := 3
  td₂ := 2
  tdQ := 1
  td₁' := 1
  dΛ := 2
  x := 11
  dT := 1
  dA := 0
  n_pos := by norm_num
  m_pos := by norm_num
  n₁_pos := by norm_num
  n₂_pos := by norm_num
  m₁_pos := by norm_num
  m₂_pos := by norm_num
  ιQ_pos := by norm_num
  ιΛ_pos := by norm_num
  ιD_pos := by norm_num
  ι₂_pos := by norm_num
  kD_nonneg := by norm_num
  kQ_nonneg := by norm_num
  k₂_nonneg := by norm_num
  dR_pos := by norm_num
  d₂'_pos := by norm_num
  dQ_pos := by norm_num
  dH_pos := by norm_num
  tdD_pos := by norm_num
  td₂_pos := by norm_num
  tdQ_pos := by norm_num
  td₁'_pos := by norm_num
  dΛ_pos := by norm_num
  rel11_dD := by norm_num
  rel11_d₂ := by norm_num
  rel11_Q := by norm_num
  rel11_Q' := by norm_num
  rel11_S := by norm_num
  rel11_S' := by norm_num
  rel12_R := by norm_num
  rel12_D := by norm_num
  rel12_m := by norm_num
  rel12₂ := by norm_num
  rel13₁ := by norm_num
  rel13₂ := by norm_num
  rel14₁ := by norm_num
  rel14₂ := by norm_num
  rel15 := by norm_num
  rel10 := by norm_num
  rel_dA := by norm_num
  proclaim := by norm_num

/-- The values of the three data of `cor:cusps` in paper III: `(N, n, d_H; d_R, d_D, d₂', d₂)` with
`N = n₁ m₁`,
and relation (9). -/
theorem cusps_values :
    (cusps21.n₁ * cusps21.m₁, cusps21.n, cusps21.dH, cusps21.dR, cusps21.dD, cusps21.d₂',
        cusps21.d₂) = (21, 5, 2, 3, 2, 7, 4) ∧
      (cusps16.n₁ * cusps16.m₁, cusps16.n, cusps16.dH, cusps16.dR, cusps16.dD, cusps16.d₂',
        cusps16.d₂) = (16, 5, 3, 2, 3, 5, 3) ∧
      (cusps22.n₁ * cusps22.m₁, cusps22.n, cusps22.dH, cusps22.dR, cusps22.dD, cusps22.d₂',
        cusps22.d₂) = (22, 10, 1, 2, 3, 3, 2) ∧
      cusps21.d₂' = cusps21.dR * cusps21.dD * cusps21.d₂ - cusps21.dQ ∧
      cusps16.d₂' = cusps16.dR * cusps16.dD * cusps16.d₂ - cusps16.dQ ∧
      cusps22.d₂' = cusps22.dR * cusps22.dD * cusps22.d₂ - cusps22.dQ := by
  simp only [cusps21, cusps16, cusps22]; norm_num

variable (d : BoundaryData)

/-- `2 ι_D ≤ k_R`, since `k_R = x m ι_D ι₂` and `x = d_H + n ≥ 2`. -/
theorem two_mul_ιD_le_kR : 2 * d.ιD ≤ d.kR := by
  have := d.m_pos; have := d.ιD_pos; have := d.ι₂_pos; have := d.dH_pos; have := d.n_pos
  have hmd : 1 ≤ d.m * d.ι₂ := by nlinarith
  rw [← d.x_mul, d.x_eq]
  nlinarith [mul_le_mul_of_nonneg_left hmd d.ιD_pos.le]

/-- `lem:positive`: `k₂ ≥ 1`. -/
theorem one_le_k₂ : 1 ≤ d.k₂ := by
  by_contra hlt
  have h0 : d.k₂ = 0 := by have := d.k₂_nonneg; omega
  have hm₂ : d.m₂ = d.ι₂ := by linear_combination -d.rel12₂ + d.d₂ * h0
  have hn : d.n = d.dΛ := by rw [d.n_eq, h0]; ring
  have hmn : d.m * d.n * d.ι₂ = d.n₁ * (d.kR + d.kD) := by
    linear_combination d.m * d.ι₂ * hn + d.ι₂ * d.rel11_S' - d.n₂ * hm₂ - d.n₁_mul_ιQ +
      d.n₁ * d.rel13₁
  have := d.m_pos; have := d.ιD_pos; have := d.ι₂_pos; have := d.n₁_pos; have := d.dH_pos
  have := d.n_pos; have := d.kD_nonneg; have := d.kR_pos
  have h1 : d.kR ≤ d.n₁ * d.kR := by nlinarith
  have hxm : 0 < d.x * (d.m * d.ι₂) := by rw [d.x_eq]; positivity
  have h2 : d.x * (d.m * d.ι₂) ≤ d.kR := by
    rw [← d.x_mul]; nlinarith
  have hpos : 0 < d.dH * (d.m * d.ι₂) := by positivity
  have h3 := d.x_eq
  rw [h3] at h2
  nlinarith

/-- `lem:positive`: `x ≥ 2`. -/
theorem two_le_x : 2 ≤ d.x := by
  have := d.dH_pos; have := d.n_pos; rw [d.x_eq]; omega

/-- `lem:positive`: `k_Q ≥ 1`. -/
theorem one_le_kQ : 1 ≤ d.kQ := by
  by_contra h
  have h0 : d.kQ = 0 := by have := d.kQ_nonneg; omega
  have hk := d.two_mul_ιD_le_kR
  have hkD : d.kD = d.kR * (d.dR - 1) := by
    linear_combination -d.rel13₁ + d.rel12_m - h0 - d.rel12_R
  have hd : d.ιD = d.kR * (d.dR - (d.dR - 1) * d.dD) := by
    linear_combination d.rel12_D - d.rel12_R - d.dD * hkD
  have hc : 0 < d.dR - (d.dR - 1) * d.dD :=
    pos_of_mul_pos_right (hd ▸ d.ιD_pos) d.kR_pos.le
  have hc1 : 1 ≤ d.dR - (d.dR - 1) * d.dD := hc
  have : d.kR ≤ d.ιD := by rw [hd]; nlinarith [d.kR_pos]
  linarith [d.ιD_pos]

/-- `lem:positive`: `d_R ≥ 2`. -/
theorem two_le_dR : 2 ≤ d.dR := by
  by_contra h
  have h1 : d.dR = 1 := by have := d.dR_pos; omega
  have h2 := d.rel12_R
  rw [h1, mul_one] at h2
  have := d.rel12_m; have := d.rel13₁; have : 1 ≤ d.kD := d.toOrevkovData.one_le_kD
  have := d.kQ_nonneg
  omega

/-- `lem:positive`: `d_D ≥ 2`. -/
theorem two_le_dD : 2 ≤ d.dD := by
  by_contra h
  have h1 : d.dD = 1 := by
    have : 0 < d.dD := by rw [d.rel11_dD]; exact mul_pos d.ιD_pos d.tdD_pos
    omega
  have h2 : d.ιD * d.tdD = 1 := by rw [← d.rel11_dD, h1]
  have hιD : d.ιD = 1 := Int.eq_one_of_mul_eq_one_right d.ιD_pos.le h2
  have := d.rel12_D; have := d.rel12_m; have := d.rel13₁; have := d.one_le_kQ
  have := d.kR_pos
  rw [h1, hιD] at *
  omega

/-- `prop:degrees` in paper I, for `P`: `m d_D d₂ (n + 2 d_H) = k_R d̃_D d̃₂ + m d_H d_D d₂`. -/
theorem degP :
    d.m * d.dD * d.d₂ * (d.n + 2 * d.dH) = d.kR * d.tdD * d.td₂ + d.m * d.dH * d.dD * d.d₂ := by
  linear_combination d.m * d.d₂ * (d.n + d.dH) * d.rel11_dD +
    d.m * d.ιD * d.tdD * (d.n + d.dH) * d.rel11_d₂ + d.tdD * d.td₂ * d.x_mul -
    d.tdD * d.td₂ * d.m * d.ιD * d.ι₂ * d.x_eq

/-- `prop:degrees` in paper I, for `Q`:
`m d_R d₂ (n + 2 d_H) = k_D d̃_D d̃₂ + d̃₂ + m d_H d_R d₂`. -/
theorem degQ :
    d.m * d.dR * d.d₂ * (d.n + 2 * d.dH) =
      d.kD * d.tdD * d.td₂ + d.td₂ + d.m * d.dH * d.dR * d.d₂ := by
  refine mul_left_cancel₀ d.ιD_pos.ne' ?_
  linear_combination d.m * d.dR * d.ιD * (d.n + d.dH) * d.rel11_d₂ + d.dR * d.td₂ * d.x_mul -
    d.dR * d.td₂ * d.m * d.ιD * d.ι₂ * d.x_eq + d.td₂ * d.rel12_R - d.td₂ * d.rel12_D +
    d.td₂ * d.kD * d.rel11_dD

/-- The enumeration behind `cor:degree` in paper I: if the topological degree `n₁ m₁` is at most
`9`, the data are those of `𝔖(1)` (with `d₂'` not determined, since relation (9) is not a
field). -/
theorem eq_seriesIII_one (hN : d.n₁ * d.m₁ ≤ 9) :
    d.m₁ = 9 ∧ d.n₁ = 1 ∧ d.n = 2 ∧ d.m = 1 ∧ d.dH = 1 ∧ d.n₂ = 1 ∧ d.m₂ = 5 ∧ d.ιQ = 5 ∧
      d.ιΛ = 2 ∧ d.ιD = 1 ∧ d.ι₂ = 1 ∧ d.kR = 3 ∧ d.kD = 2 ∧ d.kQ = 4 ∧ d.k₂ = 1 ∧
      d.dR = 3 ∧ d.dD = 4 ∧ d.d₂ = 4 ∧ d.dQ = 25 ∧ d.tdD = 4 ∧ d.td₂ = 4 ∧ d.tdQ = 5 ∧
      d.td₁' = 1 ∧ d.dΛ = 1 ∧ d.x = 3 ∧ d.dT = 1 ∧ d.dA = -1 := by
  have hT := d.dT_eq_one
  have hx := d.x_eq
  have hxm := d.x_mul
  have hS₁ := d.td₁'_mul
  have hsum : d.td₁' * (d.kR + d.kD) = d.dΛ * (1 + d.k₂ * d.td₂) :=
    d.toOrevkovData.td₁'_mul_sum
  have hkD : 1 ≤ d.kD := d.toOrevkovData.one_le_kD
  have hk₂ := d.one_le_k₂
  have hkQ := d.one_le_kQ
  have hdR := d.two_le_dR
  have hdD := d.two_le_dD
  have hn := d.n_eq
  have hnm := d.n₁_mul_ιQ
  obtain ⟨n, m, n₁, n₂, m₁, m₂, ιQ, ιΛ, ιD, ι₂, kR, kD, kQ, k₂, dR, d₂', dD, d₂, dQ, dH, tdD,
    td₂, tdQ, td₁', dΛ, x, dT, dA, n_pos, m_pos, n₁_pos, n₂_pos, m₁_pos, m₂_pos, ιQ_pos,
    ιΛ_pos, ιD_pos, ι₂_pos, kD_nonneg, kQ_nonneg, k₂_nonneg, dR_pos, d₂'_pos, dQ_pos, dH_pos,
    tdD_pos, td₂_pos, tdQ_pos, td₁'_pos, dΛ_pos, rel11_dD, rel11_d₂, rel11_Q, rel11_Q',
    rel11_S, rel11_S', rel12_R, rel12_D, rel12_m, rel12₂, rel13₁, rel13₂, rel14₁, rel14₂, rel15,
    rel10, rel_dA, proclaim⟩ := d
  dsimp only at *
  subst hT
  have hP : 0 < m * ιD * ι₂ := by positivity
  have hn2 : 2 * dΛ ≤ n := by rw [hn]; nlinarith
  have hx3 : 3 ≤ x := by omega
  have hxk : x ≤ kR := by rw [← hxm]; nlinarith
  have hm₁ : 2 * kR ≤ m₁ := by rw [← rel12_R]; nlinarith
  have hn₁ : n₁ = 1 := by
    have : n₁ < 2 := by
      by_contra h
      push Not at h
      have := mul_le_mul_of_nonneg_right h m₁_pos.le
      linarith
    omega
  subst hn₁
  have hP1 : m * ιD * ι₂ = 1 := by
    have : m * ιD * ι₂ < 2 := by
      by_contra h
      push Not at h
      have := mul_le_mul hx3 h (by norm_num) (by omega)
      linarith
    omega
  have hι₂ : ι₂ = 1 := Int.eq_one_of_mul_eq_one_left (by positivity) hP1
  have hmd : m * ιD = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) hP1
  have hm : m = 1 := Int.eq_one_of_mul_eq_one_right m_pos.le hmd
  have hιD : ιD = 1 := Int.eq_one_of_mul_eq_one_left ιD_pos.le hmd
  subst hι₂ hm hιD
  simp only [mul_one, one_mul] at *
  subst hS₁ hxm rel11_S' rel11_dD rel11_d₂
  have hs2 : dΛ = 1 := by omega
  subst hs2
  simp only [mul_one, one_mul] at *
  have hR : dR ≤ 3 := by
    have := mul_le_mul_of_nonneg_right hx3 dR_pos.le
    linarith
  have hD : dD ≤ 8 := by
    have := mul_le_mul_of_nonneg_right hkD (by omega : (0 : ℤ) ≤ dD)
    linarith
  have hk : k₂ ≤ 2 := by omega
  have hx4 : x ≤ 4 := by omega
  interval_cases x <;> interval_cases dR <;> interval_cases dD <;> interval_cases k₂ <;>
    try omega
  -- the only remaining case is `𝔖(1)`
  have hm₂ : m₂ = 5 := by omega
  have htQ : tdQ = 5 := by omega
  have hd₂ : d₂ = 4 := by omega
  subst hm₂ htQ hd₂
  simp only [true_and]
  omega

end BoundaryData

end PlaneJacobian.Orevkov
