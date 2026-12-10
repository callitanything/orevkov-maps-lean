module

public import PlaneJacobian.Orevkov.LocalModels

/-!
# Local models over the cusps: the branches with two or more characteristic pairs

`LocalModels` takes the facts about a point of `R` whose branch has at least two characteristic
pairs as bare numbers: `Branch.multi δ μ p` with `δ ≥ 8` (Lemma 7.1 of paper III, "Local models
of Orevkov maps over the singular points of the branch curve") and, for `n = 5`, `μ ≤ 12`
(Lemma 7.2, proved in Appendix A). This file derives these two facts from the data that the
proofs of the two lemmas start from, and states the exclusions of Theorem 2.2 with the numbers of
gaps of the semigroups themselves.

* `TwoPairs`: a branch with two characteristic pairs, given by its semigroup
  `⟨a₁ a₂, b₁ a₂, γ⟩` (the first sentence of Lemma 7.1, from Wall, *Singular points of plane
  curves*); its `δ`-invariant is the formula of Lemma 7.1.
* A branch with at least three characteristic pairs is given by the number `θ ≥ 3` of its
  characteristic pairs (the variable `κ` in the Lean code), its multiplicity `m ≥ 2 ^ θ` (`ν₀` in
  the paper) and `2 δ ≥ m (m - 1)` (the proof of Lemma 7.1).
* `CableData`: the numbers in the proof of Lemma 7.2 (Appendix A). The orbit `Ω₀` of the group of
  the cable space has at most `10` points (step (1)). The pieces over the exterior of the trefoil
  (step (2)) carry the length `q` of the cycles of the centre, the width `w` of the torus towards
  `Ω₀`, the number `l` (`k_j` in the paper) of the other tori, and the numbers `s₂`, `s₃` of fixed
  points of the generators of orders `2` and `3`; the Euler characteristic
  gives `5 l + 3 s₂ + 4 s₃ = 6 + w` (step (3)). The sheets add up as `|Ω₀| = Σ q w` and
  `μ = |Ω₀| + Σ q l`. If `|Ω₀| = 9` or `10`,
  there is one piece, and for `10` its width divides `5` (step (4)).
* `GBranch`, `GConfig`: the points of `R` with a singular branch, as in `Config`, but with these
  data in place of `Branch.multi`. A branch with two characteristic pairs carries a `CableData`
  of its local degree when `n = 5` and `δ ≤ 13`, the case in which Lemma 7.2 applies.

## Main results

* `TwoPairs.eight_le_delta`: `δ ≥ 8` for two characteristic pairs.
* `TwoPairs.of_delta_le`: the branches with `δ ≤ 13` have the semigroups `⟨4, 6, γ⟩`,
  `γ = 13, 15, …, 23`, and `2 δ = γ + 3`.
* `twentyEight_le_of_many`: `δ ≥ 28` for three or more characteristic pairs.
* `CableData.mu_le`: the count of Lemma 7.2, `μ ≤ 12`.
* `GConfig.toConfig`: a `GConfig` with at most `13` gaps gives a `Config`.
* `isEmpty_gconfig_21`, `isEmpty_gconfig_16`, `isEmpty_gconfig_22`: the three data are excluded,
  with the numbers of gaps of `⟨8, 12, 7⟩`, `⟨6, 9, 5⟩`, `⟨4, 6, 3⟩`.
* `nonempty_gconfig_S1`, `admissible_two_example`: the hypotheses are satisfiable.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov.LocalModels

/-- The number of gaps of the semigroup `⟨x, y, z⟩`. -/
noncomputable def numGaps (x y z : ℕ) : ℕ :=
  {k : ℕ | k ∉ AddSubmonoid.closure ({x, y, z} : Set ℕ)}.ncard

/-- A branch with two characteristic pairs: its semigroup is `⟨a₁ a₂, b₁ a₂, γ⟩` with
`2 ≤ a₁ < b₁` coprime, `a₂ ≥ 2`, `γ > a₁ b₁ a₂` and `gcd(γ, a₂) = 1` (Lemma 7.1). -/
structure TwoPairs where
  a₁ : ℕ
  b₁ : ℕ
  a₂ : ℕ
  γ : ℕ
  two_le_a₁ : 2 ≤ a₁
  a₁_lt_b₁ : a₁ < b₁
  coprime₁ : Nat.Coprime a₁ b₁
  two_le_a₂ : 2 ≤ a₂
  lt_γ : a₁ * b₁ * a₂ < γ
  coprime₂ : Nat.Coprime γ a₂

namespace TwoPairs

variable (B : TwoPairs)

/-- The `δ`-invariant, `((a₁ - 1) b₁ a₂ + (a₂ - 1) γ - a₁ a₂ + 1) / 2` (Lemma 7.1). -/
def delta : ℕ := ((B.a₁ - 1) * B.b₁ * B.a₂ + (B.a₂ - 1) * B.γ + 1 - B.a₁ * B.a₂) / 2

/-- The numerator of `delta` is even, so `delta` is exactly half of it. -/
theorem two_mul_delta :
    2 * B.delta + B.a₁ * B.a₂ = (B.a₁ - 1) * B.b₁ * B.a₂ + (B.a₂ - 1) * B.γ + 1 := by
  obtain ⟨a₁, b₁, a₂, γ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := B
  simp only [delta]
  -- The subtraction of `a₁ a₂` does not truncate: `(a₂ - 1) γ ≥ γ > a₁ b₁ a₂ ≥ a₁ a₂`.
  have hγ : γ ≤ (a₂ - 1) * γ := Nat.le_mul_of_pos_left γ (by omega)
  have hb : a₁ * a₂ ≤ a₁ * b₁ * a₂ := by
    rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hle : a₁ * a₂ ≤ (a₁ - 1) * b₁ * a₂ + (a₂ - 1) * γ + 1 := by omega
  -- The numerator is even: if `a₂` is even, `γ` is odd; if `a₂` is odd, the numerator is
  -- `(a₁ - 1)(b₁ - 1)` mod `2`, and `a₁`, `b₁` are not both even.
  have hc₁ : ¬ (Even a₁ ∧ Even b₁) := fun ⟨h, h'⟩ => by
    have := Nat.dvd_gcd (even_iff_two_dvd.1 h) (even_iff_two_dvd.1 h')
    rw [h₃] at this
    omega
  have hc₂ : ¬ (Even γ ∧ Even a₂) := fun ⟨h, h'⟩ => by
    have := Nat.dvd_gcd (even_iff_two_dvd.1 h) (even_iff_two_dvd.1 h')
    rw [h₆] at this
    omega
  have heven : Even ((a₁ - 1) * b₁ * a₂ + (a₂ - 1) * γ + 1 - a₁ * a₂) := by
    rw [Nat.even_sub hle]
    simp only [Nat.even_add, Nat.even_mul, Nat.even_sub (show 1 ≤ a₁ by omega),
      Nat.even_sub (show 1 ≤ a₂ by omega)]
    tauto
  obtain ⟨k, hk⟩ := heven
  omega

/-- Lemma 7.1: a branch with two characteristic pairs has `δ ≥ 8`. -/
theorem eight_le_delta : 8 ≤ B.delta := by
  have h := B.two_mul_delta
  have h₁ := B.two_le_a₁
  have h₂ := B.a₁_lt_b₁
  have h₄ := B.two_le_a₂
  have h₅ := B.lt_γ
  generalize B.delta = δ at h ⊢
  generalize B.a₁ = a₁ at *
  generalize B.b₁ = b₁ at *
  generalize B.a₂ = a₂ at *
  generalize B.γ = γ at *
  -- `2 δ ≥ b₁ a₂ + (a₁ b₁ a₂ + 1) + 1 - a₁ a₂`, and `a₁ a₂ (b₁ - 1) ≥ 8`, `b₁ a₂ ≥ 6`.
  have hγ : γ ≤ (a₂ - 1) * γ := Nat.le_mul_of_pos_left γ (by omega)
  have h1 : b₁ * a₂ ≤ (a₁ - 1) * b₁ * a₂ := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h2 : a₁ * a₂ * 3 ≤ a₁ * a₂ * b₁ := Nat.mul_le_mul_left _ (by omega)
  have h3 : 4 ≤ a₁ * a₂ := Nat.mul_le_mul h₁ h₄
  have h4 : 6 ≤ b₁ * a₂ := Nat.mul_le_mul (show 3 ≤ b₁ by omega) h₄
  rw [Nat.mul_right_comm a₁ a₂ b₁] at h2
  omega

/-- Lemma 7.1: the branches with two characteristic pairs and `δ ≤ 13` have the semigroups
`⟨4, 6, γ⟩` with `γ = 13, 15, …, 23`, and `2 δ = γ + 3`. -/
theorem of_delta_le (h : B.delta ≤ 13) :
    B.a₁ = 2 ∧ B.b₁ = 3 ∧ B.a₂ = 2 ∧ B.γ ∈ ({13, 15, 17, 19, 21, 23} : Finset ℕ) ∧
      2 * B.delta = B.γ + 3 := by
  have h := B.two_mul_delta
  obtain ⟨h₁, h₂, h₃, hγ⟩ := two_pairs B.a₁ B.b₁ B.a₂ B.γ B.two_le_a₁ B.a₁_lt_b₁ B.coprime₁
    B.two_le_a₂ B.lt_γ B.coprime₂ (by omega)
  rw [h₁, h₂, h₃] at h
  exact ⟨h₁, h₂, h₃, hγ, by omega⟩

end TwoPairs

/-- Lemma 7.1: a branch with `θ ≥ 3` characteristic pairs has multiplicity `m ≥ 2 ^ θ`, and
`δ ≥ m (m - 1) / 2`; hence `δ ≥ 28`. -/
theorem twentyEight_le_of_many {κ m δ : ℕ} (hκ : 3 ≤ κ) (hm : 2 ^ κ ≤ m)
    (hδ : m * (m - 1) ≤ 2 * δ) : 28 ≤ δ := by
  have h8 : 8 ≤ m := (Nat.pow_le_pow_right (by omega) hκ).trans hm
  have := Nat.mul_le_mul h8 (show 7 ≤ m - 1 by omega)
  omega

/-- A piece of the covering over the exterior of the trefoil in the proof of Lemma 7.2: the
length `q` of the cycles of the centre, the width `w` of the torus that leads to `Ω₀`, the number
`l` of the other tori, and the numbers `s₂`, `s₃` of fixed points of the generators of orders `2`
and `3` of `PSL₂(ℤ)`. -/
structure CablePiece where
  q : ℕ
  w : ℕ
  l : ℕ
  s₂ : ℕ
  s₃ : ℕ

/-- The numbers in the proof of Lemma 7.2 for a covering of degree `μ`. -/
structure CableData where
  μ : ℕ
  /-- The number of points of the orbit `Ω₀`. -/
  Ω₀ : ℕ
  pieces : List CablePiece
  q_pos : ∀ P ∈ pieces, 0 < P.q
  w_pos : ∀ P ∈ pieces, 0 < P.w
  /-- Step (3): the Euler characteristic of the base of a piece. -/
  euler : ∀ P ∈ pieces, 5 * P.l + 3 * P.s₂ + 4 * P.s₃ = 6 + P.w
  /-- Step (3): `|Ω₀| = Σ q w`. -/
  sum_Ω₀ : (pieces.map fun P => P.q * P.w).sum = Ω₀
  /-- Step (3): `μ - |Ω₀| = Σ q l`. -/
  sum_μ : μ = Ω₀ + (pieces.map fun P => P.q * P.l).sum
  /-- Step (1): `|Ω₀| ≤ 9` if the supports meet, `|Ω₀| = 10` otherwise. -/
  Ω₀_le : Ω₀ ≤ 10
  /-- Step (4): if `|Ω₀| = 9`, then `𝔪₁` is one cycle on `Ω₀`, and there is one piece. -/
  nine : Ω₀ = 9 → pieces.length = 1
  /-- Step (4): if `|Ω₀| = 10`, there is one piece, and its width divides the length `5` of the
  cycles of `𝔪₁`. -/
  ten : Ω₀ = 10 → pieces.length = 1 ∧ ∀ P ∈ pieces, P.w ∣ 5

/-- Step (3) of the proof of Lemma 7.2: `l ≤ w / 2` on every piece, from the Euler relation
(for `w = 1`, `l = 1` would give `3 s₂ + 4 s₃ = 2`). -/
private theorem CablePiece.two_mul_l_le {P : CablePiece} (hw : 0 < P.w)
    (h : 5 * P.l + 3 * P.s₂ + 4 * P.s₃ = 6 + P.w) : 2 * P.l ≤ P.w := by
  rcases Nat.lt_or_ge P.s₃ 1 with h₃ | h₃ <;> omega

/-- Summing step (3) over the pieces: `2 Σ q l ≤ Σ q w`. -/
private theorem two_mul_sum_ql_le (L : List CablePiece) (h : ∀ P ∈ L, 2 * P.l ≤ P.w) :
    2 * (L.map fun P => P.q * P.l).sum ≤ (L.map fun P => P.q * P.w).sum := by
  induction L with
  | nil => simp
  | cons P L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : 2 * (P.q * P.l) ≤ P.q * P.w := by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (h P (by simp))
    have h2 := ih fun Q hQ => h Q (by simp [hQ])
    omega

/-- Lemma 7.2: `μ ≤ 12`. -/
theorem CableData.mu_le (D : CableData) : D.μ ≤ 12 := by
  obtain ⟨μ, Ω₀, pieces, hq, hw, heuler, hΩ, hμ, hle, hnine, hten⟩ := D
  simp only
  have hsum := two_mul_sum_ql_le pieces fun P hP =>
    CablePiece.two_mul_l_le (hw P hP) (heuler P hP)
  -- Step (4): `Ω₀ ≤ 8` by the sum; `Ω₀ = 9, 10` with one piece.
  by_cases h8 : Ω₀ ≤ 8
  · omega
  have hone : pieces.length = 1 := by
    rcases (show Ω₀ = 9 ∨ Ω₀ = 10 by omega) with h | h
    · exact hnine h
    · exact (hten h).1
  obtain ⟨P, rfl⟩ := List.length_eq_one_iff.1 hone
  obtain ⟨q, w, l, s₂, s₃⟩ := P
  have hq := hq _ (List.mem_singleton_self _)
  have hw := hw _ (List.mem_singleton_self _)
  have he := heuler _ (List.mem_singleton_self _)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hq hw he hΩ hμ ⊢
  have hw10 : w ≤ 10 := (Nat.le_mul_of_pos_left w hq).trans (by omega)
  have hq10 : q ≤ 10 := (Nat.le_mul_of_pos_right q hw).trans (by omega)
  rcases (show Ω₀ = 9 ∨ Ω₀ = 10 by omega) with h | h
  · interval_cases q <;> interval_cases w <;> omega
  · have h5 : w ∣ 5 := (hten h).2 _ (List.mem_singleton_self _)
    interval_cases q <;> interval_cases w <;> omega

/-- A point of `R` whose branch is singular: one characteristic pair (a local model), two
characteristic pairs (`TwoPairs`, with the local degree `μ` and the order `p`), or `θ ≥ 3`
characteristic pairs (with the multiplicity `m` and `δ`). -/
inductive GBranch
  | cusp (M : Model)
  | two (B : TwoPairs) (μ p : ℕ)
  | many (κ m δ μ p : ℕ)

namespace GBranch

/-- The `δ`-invariant of the branch. -/
def delta : GBranch → ℕ
  | cusp M => M.delta
  | two B _ _ => B.delta
  | many _ _ δ _ _ => δ

/-- The local degree at the point. -/
def mu : GBranch → ℕ
  | cusp M => M.mu
  | two _ μ _ => μ
  | many _ _ _ μ _ => μ

/-- The order of the first homology group of the link of the point. -/
def p : GBranch → ℕ
  | cusp M => M.p
  | two _ _ p => p
  | many _ _ _ _ p => p

/-- The conditions on one point for the ramification index `n`: a valid model for a cusp
(Lemma 6.2 (b)); `μ ≥ n` (Section 5); for two characteristic pairs, if `n = 5` and
`δ ≤ 13`, the data of the proof of Lemma 7.2 with the degree `μ`; for `θ ≥ 3` pairs, the
multiplicity facts of the proof of Lemma 7.1. -/
def Admissible (n : ℕ) : GBranch → Prop
  | cusp M => M.Valid ∧ M.n = n
  | two B μ _ => n ≤ μ ∧ (n = 5 → B.delta ≤ 13 → ∃ D : CableData, D.μ = μ)
  | many κ m δ μ _ => 3 ≤ κ ∧ 2 ^ κ ≤ m ∧ m * (m - 1) ≤ 2 * δ ∧ n ≤ μ

/-- The point as a `Branch` of `LocalModels`. -/
def toBranch : GBranch → Branch
  | cusp M => .cusp M
  | two B μ p => .multi B.delta μ p
  | many _ _ δ μ p => .multi δ μ p

@[simp] private theorem toBranch_delta (b : GBranch) : b.toBranch.delta = b.delta := by
  cases b <;> rfl

@[simp] private theorem toBranch_mu (b : GBranch) : b.toBranch.mu = b.mu := by
  cases b <;> rfl

@[simp] private theorem toBranch_p (b : GBranch) : b.toBranch.p = b.p := by
  cases b <;> rfl

end GBranch

/-- The points of `R` with a singular branch, for the data `(N, n, d_H)` (`dH` is the invariant
`d_H` of (Cpt)) and a semigroup with `G` gaps, under the conditions of Lemma 5.1, as in
`Config`. -/
structure GConfig (N n dH G : ℕ) where
  pts : List GBranch
  admissible : ∀ b ∈ pts, b.Admissible n
  /-- Lemma 5.1 (a). -/
  budget : (pts.map fun b => b.mu - n).sum = N - 1 - n
  /-- Lemma 5.1 (b). -/
  gaps : (pts.map GBranch.delta).sum ≤ G
  /-- Lemma 5.1 (c) with Lemma 6.2 (a). -/
  orders : (∀ b ∈ pts, b.p = 1 ∨ b.p = dH) ∧ (1 < dH → (pts.filter (·.p = dH)).length = 1)

/-- A `GConfig` with at most `13` gaps gives a `Config`: the conditions of `Branch.multi` follow
from `TwoPairs.eight_le_delta`, `twentyEight_le_of_many` and `CableData.mu_le`. -/
def GConfig.toConfig {N n dH G : ℕ} (c : GConfig N n dH G) (hG : G ≤ 13) : Config N n dH G where
  pts := c.pts.map GBranch.toBranch
  admissible := by
    intro b hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
    -- Every point has `δ ≤ Σ δ ≤ G ≤ 13`.
    have hδ : g.delta ≤ 13 := by
      have := le_sum_map (f := Branch.delta) hb
      simp only [List.map_map, Function.comp_def, GBranch.toBranch_delta] at this
      exact (this.trans c.gaps).trans hG
    have hadm := c.admissible g hg
    cases g with
    | cusp M => exact hadm
    | two B μ p =>
      obtain ⟨hn, hD⟩ := hadm
      refine ⟨B.eight_le_delta, hn, fun h5 => ?_⟩
      obtain ⟨D, rfl⟩ := hD h5 hδ
      exact D.mu_le
    | many κ m δ μ p =>
      obtain ⟨hκ, hm, hmδ, hn⟩ := hadm
      have h28 := twentyEight_le_of_many hκ hm hmδ
      simp only [GBranch.delta] at hδ
      omega
  budget := by
    simpa only [List.map_map, Function.comp_def, GBranch.toBranch_mu] using c.budget
  gaps := by
    simpa only [List.map_map, Function.comp_def, GBranch.toBranch_delta] using c.gaps
  orders := by
    obtain ⟨h1, h2⟩ := c.orders
    refine ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
      simpa only [GBranch.toBranch_p] using h1 g hg
    · simpa only [List.filter_map, List.length_map, Function.comp_def, GBranch.toBranch_p]
        using h2

/-- The data `(21, 5, 2, ⟨8, 12, 7⟩)` are excluded. -/
theorem isEmpty_gconfig_21 : IsEmpty (GConfig 21 5 2 (numGaps 8 12 7)) := by
  rw [numGaps, ncard_gaps_8_12_7]
  exact ⟨fun c => isEmpty_config_21.elim' (c.toConfig le_rfl)⟩

/-- The data `(16, 5, 3, ⟨6, 9, 5⟩)` are excluded. -/
theorem isEmpty_gconfig_16 : IsEmpty (GConfig 16 5 3 (numGaps 6 9 5)) := by
  rw [numGaps, ncard_gaps_6_9_5]
  exact ⟨fun c => isEmpty_config_16.elim' (c.toConfig (by omega))⟩

/-- The data `(22, 10, 1, ⟨4, 6, 3⟩)` are excluded. -/
theorem isEmpty_gconfig_22 : IsEmpty (GConfig 22 10 1 (numGaps 4 6 3)) := by
  rw [numGaps, ncard_gaps_4_6_3]
  exact ⟨fun c => isEmpty_config_22.elim' (c.toConfig (by omega))⟩

/-- The hypotheses are satisfiable: the data `𝔖(1)`, `(9, 2, 1, ⟨16, 12, 23⟩)`
(Remark 7.3). -/
theorem nonempty_gconfig_S1 : Nonempty (GConfig 9 2 1 (numGaps 16 12 23)) := by
  rw [numGaps, ncard_gaps_16_12_23]
  refine ⟨⟨List.replicate 6 (.cusp ⟨2, 3, 2, 2, 3, [1], []⟩), ?_, by decide, by decide, by decide⟩⟩
  intro b hb
  rw [List.eq_of_mem_replicate hb]
  exact ⟨by decide, rfl⟩

/-- The conditions on a branch with two characteristic pairs are satisfiable for `n = 5`: the
semigroup `⟨4, 6, 13⟩` with the local degree `12`. -/
theorem admissible_two_example :
    ∃ B : TwoPairs, B.a₁ = 2 ∧ B.b₁ = 3 ∧ B.a₂ = 2 ∧ B.γ = 13 ∧
      (GBranch.two B 12 1).Admissible 5 := by
  -- One piece with `q = 2`, `w = 4`, `l = 2`: `|Ω₀| = 8` and `μ = 8 + 4`.
  refine ⟨⟨2, 3, 2, 13, le_rfl, by omega, by decide, le_rfl, by omega, by decide⟩,
    rfl, rfl, rfl, rfl, by omega, fun _ _ => ⟨⟨12, 8, [⟨2, 4, 2, 0, 0⟩], ?_, ?_, ?_, rfl, rfl,
      by omega, by omega, by omega⟩, rfl⟩⟩ <;> simp

end PlaneJacobian.Orevkov.LocalModels
