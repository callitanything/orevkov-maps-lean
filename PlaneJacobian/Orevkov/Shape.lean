module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The arithmetic of the shape of the boundary, for arbitrary twigs

Section 5 of paper I (`paper/orevkov-boundary/shape.tex`) determines the determinants of the
twigs of the boundary of an Orevkov map. The boundary `L̂` of the minimal compactification has
two curves `L̃₁`, `L̃₂` mapped onto the components `L₁`, `L₂` of the boundary of the range. Twigs
(branches that are linear chains) are attached to `L̃₁` at the points over `p_R` and `p_D`, and to
`L̃₂` at the points over `q₂`. This file proves the arithmetic of that section for arbitrary
determinants of the twigs:

* `lem:count` (b)–(d): the closed forms of the numbers `𝔲`, `𝔴` and the values of `𝔲`, `𝔴`,
  `Π₁`, `Π₂`, `𝔠` when at most one or two twigs have determinant different from `1`;
* the relations `eq:g8`, `eq:g9` of `lem:general`, which are algebraic consequences of the others;
* `prop:line-branch`: the proper transform `l̃` of the line at infinity of any polynomial
  coordinates lies in the branch at `L̃₂` that contains the dicritical curve `D̃`;
* `cor:leaves`: at most one twig at `L̃₁` and exactly one twig at `L̃₂` have determinant different
  from `1`, and the branch at `L̃₂` that contains `L̃₁` has determinant `d_T = 1`.

## The hypotheses

`LeafData` holds the ramification data at `L̃₁` and `L̃₂`: the determinants of the twigs are
`d_R / ι`, `d_D / ι` and `d₂ / ι` for the ramification indices `ι` (`lem:canonical` in paper I), and
the indices over one point add up to the degree. The field `count₁`, `count₂` is `lem:count` (a),
which comes from the Riemann–Hurwitz formula.

`ShapeData` adds the other numbers of `subsec:shape-notation` and the relations `eq:g1`–`eq:g5`
and `eq:g7` of `lem:general`, with the denominators cleared, together with `gcd(d_R, d_D) = 1`
(`eq:coprime`), `ι_Q ≤ m₁` (`lem:canonical`), `n₁ ι_Q = n₂ m₂` (`lem:canonical`) and `d_H > 0`
(`lem:a-positive`). The relation `eq:g6` is not a field: no proof below uses it. The number `κ` is
the one of `setting.tex`, `κ = d_Q - d₂ (d_R + d_D)`.

The position of `l̃` enters only through `lem:common` (d), (e) of paper I, applied at `L̃₁` and at
`L̃₂`: at a vertex other than `l̃`, the branches that do not contain `l̃` have positive
determinants, and at most one of them has determinant different from `1`; at the vertex `l̃` all
branches have determinant `1`. The theorems take these as hypotheses on the lists `branches₁` and
`branches₂` of the determinants of the branches at `L̃₁` and `L̃₂`, with the branch that contains
`l̃` removed by its index (an index past the end removes nothing, which covers `l̃ = L̃ᵢ` and a
branch of exceptional curves over a point of `L̃ᵢ`). The twigs at `L̃₁` over `p_Q`, of determinant
`1`, are not listed; leaving them out only weakens the hypotheses.

## Main results

* `LeafData.fu_eq`, `LeafData.fw_eq`: `lem:count` (b).
* `LeafData.fu_eq_one`, `LeafData.fu_nonpos`, `LeafData.fu_of_two`: `lem:count` (c).
* `LeafData.fw_of_none`, `LeafData.fw_of_one`: `lem:count` (d).
* `ShapeData.g8`, `ShapeData.g9`: `eq:g8` and `eq:g9`.
* `ShapeData.line_branch`: `prop:line-branch`.
* `ShapeData.leaves`: `cor:leaves`.
* `ShapeData.seriesIII`, `ShapeData.seriesIII_leaves`: the data `𝔖(e)` of paper II with
  `3 ∤ e` satisfy the hypotheses, including those of `ShapeData.leaves`.

The statements were checked numerically before they were proved.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

/-- The ramification data at `L̃₁` and `L̃₂` and the determinants of the twigs there
(`subsec:shape-notation` in paper I). -/
structure LeafData where
  dR : ℕ
  dD : ℕ
  d₂ : ℕ
  /-- The degree of `f̂` on `L̃₁`. -/
  m₁ : ℕ
  /-- `ι_Q`: the ramification index of `f̂|L̃₁` at the point of the chain `γ̃_Q`. -/
  ιQ : ℕ
  /-- The degree of `f̂` on `L̃₂`. -/
  m₂ : ℕ
  /-- `ι_Λ`: the ramification index of `f̂|L̃₂` at the point where `B_A` is attached. -/
  ιΛ : ℕ
  /-- The determinants `d̃_z` (`z ∈ I_R`) of the twigs at the points `z` of `L̃₁` over `p_R`. -/
  tdLeavesR : List ℕ
  /-- The determinants `d̃_z` (`z ∈ I_D`) of the twigs at the points `z` of `L̃₁` over `p_D`. -/
  tdLeavesD : List ℕ
  /-- The determinants `d̃_z` (`z ∈ I_2`) of the twigs at the points `z` of `L̃₂` over `q₂`. -/
  tdLeaves₂ : List ℕ
  dR_pos : 0 < dR
  dD_pos : 0 < dD
  d₂_pos : 0 < d₂
  m₁_pos : 0 < m₁
  tdLeavesR_dvd : ∀ r ∈ tdLeavesR, r ∣ dR
  tdLeavesD_dvd : ∀ r ∈ tdLeavesD, r ∣ dD
  tdLeaves₂_dvd : ∀ r ∈ tdLeaves₂, r ∣ d₂
  /-- The ramification indices `ι_z = d_R / d̃_z` (`z ∈ I_R`) add up to `m₁`. -/
  sum_tdLeavesR : (tdLeavesR.map (dR / ·)).sum = m₁
  /-- The ramification indices `ι_z = d_D / d̃_z` (`z ∈ I_D`) add up to `m₁`. -/
  sum_tdLeavesD : (tdLeavesD.map (dD / ·)).sum = m₁
  /-- The ramification indices `ι_z = d₂ / d̃_z` (`z ∈ I_2`) add up to `m₂`. -/
  sum_tdLeaves₂ : (tdLeaves₂.map (d₂ / ·)).sum = m₂
  /-- `lem:count` (a): `|I_R| + |I_D| = ι_Q + 1`. -/
  count₁ : tdLeavesR.length + tdLeavesD.length = ιQ + 1
  /-- `lem:count` (a): `|I_2| = ι_Λ`. -/
  count₂ : tdLeaves₂.length = ιΛ

namespace LeafData

variable (L : LeafData)

/-- `Π₁`: the product of the determinants of the twigs at `L̃₁` over `p_R` and `p_D`. -/
def Pi₁ : ℕ := L.tdLeavesR.prod * L.tdLeavesD.prod

/-- `Π₂`: the product of the determinants of the twigs at `L̃₂`. -/
def Pi₂ : ℕ := L.tdLeaves₂.prod

/-- `𝔲 = Π₁ (1 - Σ_{z ∈ I_R} (1 - 1/d̃_z) - Σ_{z ∈ I_D} (1 - 1/d̃_z))`. -/
def fu : ℚ :=
  L.Pi₁ * (1 - (L.tdLeavesR.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum -
    (L.tdLeavesD.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum)

/-- `𝔴 = Π₂ Σ_{z ∈ I_2} (1 - 1/d̃_z)`. -/
def fw : ℚ := L.Pi₂ * (L.tdLeaves₂.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum

/-- `𝔠 = Π₁ m₁ / (d_R d_D)`. -/
def fc : ℚ := L.Pi₁ * L.m₁ / (L.dR * L.dD)

/-- The sum of the terms `1 - 1/r` is the length minus the sum of the `1/r`. -/
private lemma sum_one_sub (l : List ℕ) :
    (l.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum =
      l.length - (l.map fun r : ℕ => 1 / (r : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons r t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

/-- If every `r` divides `N`, then `N Σ 1/r = Σ N/r`, the divisions on the right being in `ℕ`. -/
private lemma mul_sum_inv (N : ℕ) (hN : 0 < N) (l : List ℕ) (h : ∀ r ∈ l, r ∣ N) :
    (N : ℚ) * (l.map fun r : ℕ => 1 / (r : ℚ)).sum = ((l.map (N / ·)).sum : ℕ) := by
  induction l with
  | nil => simp
  | cons r t ih =>
    have hr : r ∣ N := h r (by simp)
    have hr0 : (r : ℚ) ≠ 0 := by
      have : r ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hr; omega
      exact_mod_cast this
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_div hr hr0]
    rw [mul_add, ih (fun s hs => h s (by simp [hs]))]
    field_simp

/-- Removing the entries `1` does not change the product. -/
private lemma prod_filter (l : List ℕ) : (l.filter (· ≠ 1)).prod = l.prod := by
  induction l with
  | nil => rfl
  | cons r t ih => rw [List.filter_cons]; split_ifs <;> simp_all

/-- Removing the entries `1` does not change the sum of the terms `1 - 1/r`. -/
private lemma sum_filter (l : List ℕ) :
    ((l.filter (· ≠ 1)).map fun r : ℕ => 1 - 1 / (r : ℚ)).sum =
      (l.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum := by
  induction l with
  | nil => rfl
  | cons r t ih => rw [List.filter_cons]; split_ifs <;> simp_all

/-- A list with at most one entry different from `1` is empty or a singleton after removing the
entries `1`. -/
private lemma filter_of_countP_le_one {l : List ℕ} (h : l.countP (· ≠ 1) ≤ 1) :
    l.filter (· ≠ 1) = [] ∨ ∃ b, l.filter (· ≠ 1) = [b] := by
  rw [List.countP_eq_length_filter] at h
  rcases hl : l.filter (· ≠ 1) with _ | ⟨b, _ | ⟨c, t⟩⟩
  · exact Or.inl hl
  · exact Or.inr ⟨b, hl⟩
  · rw [hl] at h; simp at h

/-- A list without entries different from `1` is a list of `1`. -/
private lemma eq_replicate_of_countP {l : List ℕ} (h : l.countP (· ≠ 1) = 0) :
    l = List.replicate l.length 1 :=
  List.eq_replicate_iff.2 ⟨rfl, fun b hb => by simpa using List.countP_eq_zero.1 h b hb⟩

/-- If every entry divides `N` and at most one is different from `1`, the product divides `N`. -/
private lemma prod_dvd {N : ℕ} {l : List ℕ} (h : ∀ r ∈ l, r ∣ N)
    (hc : l.countP (· ≠ 1) ≤ 1) : l.prod ∣ N := by
  rw [← prod_filter]
  rcases filter_of_countP_le_one hc with hf | ⟨b, hf⟩
  · rw [hf, List.prod_nil]; exact one_dvd N
  · rw [hf, List.prod_singleton]
    exact h b (List.mem_of_mem_filter (hf ▸ List.mem_singleton_self b))

/-- The entries of a list of divisors of a positive number are positive. -/
private lemma pos_of_dvd {N r : ℕ} (hN : 0 < N) (h : r ∣ N) : 0 < r :=
  Nat.pos_of_dvd_of_pos h hN

/-- The determinants of the twigs at `L̃₁` are positive. -/
private lemma pos_of_mem {r : ℕ} (h : r ∈ L.tdLeavesR ++ L.tdLeavesD) : 0 < r := by
  rcases List.mem_append.1 h with h | h
  · exact pos_of_dvd L.dR_pos (L.tdLeavesR_dvd r h)
  · exact pos_of_dvd L.dD_pos (L.tdLeavesD_dvd r h)

/-- `Π₁ > 0`. -/
private lemma Pi₁_pos : 0 < L.Pi₁ :=
  Nat.mul_pos (List.prod_pos fun r hr => pos_of_dvd L.dR_pos (L.tdLeavesR_dvd r hr))
    (List.prod_pos fun r hr => pos_of_dvd L.dD_pos (L.tdLeavesD_dvd r hr))

/-- `Π₂ > 0`. -/
private lemma Pi₂_pos : 0 < L.Pi₂ :=
  List.prod_pos fun r hr => pos_of_dvd L.d₂_pos (L.tdLeaves₂_dvd r hr)

/-- `Σ_{z ∈ I_R} 1/d̃_z = m₁ / d_R`. -/
private lemma sum_tdLeavesR_inv : (L.tdLeavesR.map fun r : ℕ => 1 / (r : ℚ)).sum = L.m₁ / L.dR := by
  rw [eq_div_iff (by exact_mod_cast L.dR_pos.ne'), mul_comm,
    mul_sum_inv _ L.dR_pos _ L.tdLeavesR_dvd, L.sum_tdLeavesR]

/-- `Σ_{z ∈ I_D} 1/d̃_z = m₁ / d_D`. -/
private lemma sum_tdLeavesD_inv : (L.tdLeavesD.map fun r : ℕ => 1 / (r : ℚ)).sum = L.m₁ / L.dD := by
  rw [eq_div_iff (by exact_mod_cast L.dD_pos.ne'), mul_comm,
    mul_sum_inv _ L.dD_pos _ L.tdLeavesD_dvd, L.sum_tdLeavesD]

/-- `Σ_{z ∈ I_2} 1/d̃_z = m₂ / d₂`. -/
private lemma sum_tdLeaves₂_inv : (L.tdLeaves₂.map fun r : ℕ => 1 / (r : ℚ)).sum = L.m₂ / L.d₂ := by
  rw [eq_div_iff (by exact_mod_cast L.d₂_pos.ne'), mul_comm,
    mul_sum_inv _ L.d₂_pos _ L.tdLeaves₂_dvd, L.sum_tdLeaves₂]

/-- The value of the indicator in `List.countP_cons` at an entry `1`. -/
private lemma ite_one {r : ℕ} (h : r = 1) :
    (if decide (r ≠ 1) = true then 1 else 0 : ℕ) = 0 := by simp [h]

/-- The value of the indicator in `List.countP_cons` at an entry different from `1`. -/
private lemma ite_ne_one {r : ℕ} (h : r ≠ 1) :
    (if decide (r ≠ 1) = true then 1 else 0 : ℕ) = 1 := by simp [h]

/-- Each entry `r ≥ 2` contributes at least `1/2` to the sum of the terms `1 - 1/r`. -/
private lemma half_countP_le_sum {l : List ℕ} (hl : ∀ r ∈ l, 0 < r) :
    (l.countP (· ≠ 1) : ℚ) / 2 ≤ (l.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons r t ih =>
    have ih := ih (fun s hs => hl s (by simp [hs]))
    have hr := hl r (by simp)
    rw [List.countP_cons, List.map_cons, List.sum_cons]
    by_cases h1 : r = 1
    · rw [ite_one h1, h1]; simpa using ih
    · rw [ite_ne_one h1]
      have h2 : (2 : ℚ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
      have : 1 / (r : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      push_cast
      linarith

/-- Each entry `r ≥ 2` contributes less than `1` to the sum of the terms `1 - 1/r`. -/
private lemma sum_le_countP {l : List ℕ} (hl : ∀ r ∈ l, 0 < r) :
    (l.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum ≤ l.countP (· ≠ 1) := by
  induction l with
  | nil => simp
  | cons r t ih =>
    have ih := ih (fun s hs => hl s (by simp [hs]))
    rw [List.countP_cons, List.map_cons, List.sum_cons]
    by_cases h1 : r = 1
    · rw [ite_one h1, h1]; simpa using ih
    · rw [ite_ne_one h1]
      have : 0 ≤ 1 / (r : ℚ) := by positivity
      push_cast
      linarith

/-- The strict form of `sum_le_countP` when some entry is different from `1`. -/
private lemma sum_lt_countP {l : List ℕ} (hl : ∀ r ∈ l, 0 < r) (h : 0 < l.countP (· ≠ 1)) :
    (l.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum < l.countP (· ≠ 1) := by
  induction l with
  | nil => simp at h
  | cons r t ih =>
    have hl' : ∀ s ∈ t, 0 < s := fun s hs => hl s (by simp [hs])
    have hr := hl r (by simp)
    rw [List.countP_cons] at h ⊢
    rw [List.map_cons, List.sum_cons]
    by_cases h1 : r = 1
    · rw [ite_one h1] at h ⊢
      rw [h1]; simpa using ih hl' h
    · rw [ite_ne_one h1]
      have : 0 < 1 / (r : ℚ) := by positivity
      have := sum_le_countP hl'
      push_cast
      linarith

/-- `lem:count` (b), first formula. -/
theorem fu_eq : L.fu = L.Pi₁ * ((L.m₁ : ℚ) / L.dR + (L.m₁ : ℚ) / L.dD - L.ιQ) := by
  have hc : (L.tdLeavesR.length : ℚ) + L.tdLeavesD.length = L.ιQ + 1 := by exact_mod_cast L.count₁
  rw [fu, sum_one_sub, sum_one_sub, sum_tdLeavesR_inv, sum_tdLeavesD_inv]
  linear_combination (-(L.Pi₁ : ℚ)) * hc

/-- `lem:count` (b), second formula. -/
theorem fw_eq : L.fw = L.Pi₂ * ((L.ιΛ : ℚ) - (L.m₂ : ℚ) / L.d₂) := by
  have hc : (L.tdLeaves₂.length : ℚ) = L.ιΛ := by exact_mod_cast L.count₂
  rw [fw, sum_one_sub, sum_tdLeaves₂_inv, hc]

/-- `lem:count` (c), first sentence. -/
theorem fu_eq_one (h : (L.tdLeavesR ++ L.tdLeavesD).countP (· ≠ 1) ≤ 1) :
    L.fu = 1 ∧ L.fc ≤ L.ιQ := by
  refine ⟨?_, ?_⟩
  · have hS := sum_filter (L.tdLeavesR ++ L.tdLeavesD)
    have hP := prod_filter (L.tdLeavesR ++ L.tdLeavesD)
    rw [List.map_append, List.sum_append] at hS
    rw [List.prod_append] at hP
    rw [fu, Pi₁, sub_sub, ← hS, ← hP]
    rcases filter_of_countP_le_one h with hf | ⟨b, hf⟩
    · rw [hf]; simp
    · have hb : (b : ℚ) ≠ 0 := by
        have := L.pos_of_mem (List.mem_of_mem_filter (hf ▸ List.mem_singleton_self b))
        exact_mod_cast this.ne'
      simp only [hf, List.prod_singleton, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      field_simp
      ring
  · have hR : 0 < L.tdLeavesR.length := by
      rcases htdR : L.tdLeavesR with _ | ⟨r, t⟩
      · have := L.sum_tdLeavesR
        rw [htdR, List.map_nil, List.sum_nil] at this
        exact absurd this L.m₁_pos.ne
      · simp
    have hD : 0 < L.tdLeavesD.length := by
      rcases htdD : L.tdLeavesD with _ | ⟨r, t⟩
      · have := L.sum_tdLeavesD
        rw [htdD, List.map_nil, List.sum_nil] at this
        exact absurd this L.m₁_pos.ne
      · simp
    have key : L.Pi₁ * L.m₁ ≤ L.ιQ * (L.dR * L.dD) := by
      rw [List.countP_append] at h
      rcases Nat.eq_zero_or_pos (L.tdLeavesD.countP (· ≠ 1)) with htdD | htdD
      · have htdRd : L.tdLeavesR.prod ≤ L.dR :=
          Nat.le_of_dvd L.dR_pos (prod_dvd L.tdLeavesR_dvd (by omega))
        have hm := L.sum_tdLeavesD
        rw [eq_replicate_of_countP htdD] at hm
        have hP : L.Pi₁ = L.tdLeavesR.prod := by
          rw [Pi₁, eq_replicate_of_countP htdD]; simp
        simp only [List.map_replicate, Nat.div_one, List.sum_replicate, smul_eq_mul] at hm
        rw [hP, ← hm]
        have : L.tdLeavesD.length ≤ L.ιQ := by have := L.count₁; omega
        calc L.tdLeavesR.prod * (L.tdLeavesD.length * L.dD) ≤ L.dR * (L.ιQ * L.dD) :=
              Nat.mul_le_mul htdRd (Nat.mul_le_mul_right _ this)
          _ = L.ιQ * (L.dR * L.dD) := by ring
      · have htdR : L.tdLeavesR.countP (· ≠ 1) = 0 := by omega
        have htdDd : L.tdLeavesD.prod ≤ L.dD :=
          Nat.le_of_dvd L.dD_pos (prod_dvd L.tdLeavesD_dvd (by omega))
        have hm := L.sum_tdLeavesR
        rw [eq_replicate_of_countP htdR] at hm
        have hP : L.Pi₁ = L.tdLeavesD.prod := by
          rw [Pi₁, eq_replicate_of_countP htdR]; simp
        simp only [List.map_replicate, Nat.div_one, List.sum_replicate, smul_eq_mul] at hm
        rw [hP, ← hm]
        have : L.tdLeavesR.length ≤ L.ιQ := by have := L.count₁; omega
        calc L.tdLeavesD.prod * (L.tdLeavesR.length * L.dR) ≤ L.dD * (L.ιQ * L.dR) :=
              Nat.mul_le_mul htdDd (Nat.mul_le_mul_right _ this)
          _ = L.ιQ * (L.dR * L.dD) := by ring
    have hpos : (0 : ℚ) < L.dR * L.dD := by
      have := L.dR_pos; have := L.dD_pos; positivity
    rw [fc, div_le_iff₀ hpos]
    exact_mod_cast key

/-- `lem:count` (c), second sentence. -/
theorem fu_nonpos (h : 2 ≤ (L.tdLeavesR ++ L.tdLeavesD).countP (· ≠ 1)) : L.fu ≤ 0 := by
  have hS := half_countP_le_sum (fun r hr => L.pos_of_mem hr)
  rw [List.map_append, List.sum_append] at hS
  have h2 : (2 : ℚ) ≤ (L.tdLeavesR ++ L.tdLeavesD).countP (· ≠ 1) := by exact_mod_cast h
  have hP : (0 : ℚ) ≤ L.Pi₁ := by positivity
  rw [fu, sub_sub]
  exact mul_nonpos_of_nonneg_of_nonpos hP (by linarith)

/-- `lem:count` (c), third sentence. -/
theorem fu_of_two {α α' : ℕ} (h : (L.tdLeavesR ++ L.tdLeavesD).filter (· ≠ 1) = [α, α']) :
    L.Pi₁ = α * α' ∧ L.fu = 1 - ((α : ℚ) - 1) * ((α' : ℚ) - 1) := by
  have hmem : ∀ r ∈ [α, α'], 0 < r := fun r hr =>
    L.pos_of_mem (List.mem_of_mem_filter (h ▸ hr))
  have hα : (α : ℚ) ≠ 0 := by exact_mod_cast (hmem α (by simp)).ne'
  have hα' : (α' : ℚ) ≠ 0 := by exact_mod_cast (hmem α' (by simp)).ne'
  have hP : L.Pi₁ = α * α' := by
    rw [Pi₁, ← List.prod_append, ← prod_filter, h]; simp
  refine ⟨hP, ?_⟩
  have hS := sum_filter (L.tdLeavesR ++ L.tdLeavesD)
  rw [List.map_append, List.sum_append, h] at hS
  rw [fu, sub_sub, ← hS, hP]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  push_cast
  field_simp
  ring

/-- `lem:count` (d), first sentence. -/
theorem fw_of_none (h : L.tdLeaves₂.countP (· ≠ 1) = 0) : L.fw = 0 ∧ L.Pi₂ = 1 := by
  have htd₂ := eq_replicate_of_countP h
  refine ⟨?_, ?_⟩
  · rw [fw, htd₂]; simp
  · rw [Pi₂, htd₂]; simp

/-- `lem:count` (d), second sentence. -/
theorem fw_of_one {b : ℕ} (h : L.tdLeaves₂.filter (· ≠ 1) = [b]) : L.fw = b - 1 ∧ L.Pi₂ = b := by
  have hb : 0 < b :=
    pos_of_dvd L.d₂_pos (L.tdLeaves₂_dvd b (List.mem_of_mem_filter (h ▸ List.mem_singleton_self b)))
  have hP : L.Pi₂ = b := by rw [Pi₂, ← prod_filter, h, List.prod_singleton]
  refine ⟨?_, hP⟩
  rw [fw, ← sum_filter, h, hP]
  have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  field_simp

end LeafData

/-- The numbers of `subsec:shape-notation` in paper I and the relations of `lem:general` between
them that the proofs of `prop:line-branch` and `cor:leaves` use. -/
structure ShapeData where
  leaf : LeafData
  /-- The ramification index of `f̂` along `D̃`. -/
  n : ℕ
  /-- The ramification index of `f̂` along `L̃₁`. -/
  n₁ : ℕ
  /-- The ramification index of `f̂` along `L̃₂`. -/
  n₂ : ℕ
  /-- The degree of `f̂` on `D̃`. -/
  m : ℕ
  /-- `d_H`: the determinant of the chain `H`. -/
  dH : ℤ
  /-- `x = -det L̂_∞`; the papers write it as `-d_∞`, where `d_∞ = det L̂_∞`. -/
  x : ℤ
  /-- The determinant of the branch of `L̂_∞` at `L̃₁` that contains `L̃₂`. -/
  td₁' : ℤ
  /-- The determinant of the chain `Λ` between `L̃₂` and `D̃`. -/
  dΛ : ℤ
  /-- The determinant of the chain `γ̃_Q` between `L̃₁` and `L̃₂`. -/
  tdQ : ℤ
  dQ : ℤ
  /-- The determinant of the branch `B_T` at `L̃₂` that contains `L̃₁`. -/
  dT : ℤ
  /-- The determinant of the branch `B_A` at `L̃₂` that contains `D̃`. -/
  dA : ℤ
  /-- The determinant of the dicritical branch, the branch at `L̃₁` that contains `L̃₂`. -/
  dDic : ℤ
  n_pos : 0 < n
  n₁_pos : 0 < n₁
  n₂_pos : 0 < n₂
  m_pos : 0 < m
  /-- `lem:a-positive`. -/
  dH_pos : 0 < dH
  /-- `eq:coprime`. -/
  coprime : Nat.Coprime leaf.dR leaf.dD
  /-- `lem:canonical`: `m₁ - ι_Q` is the number of further points of `L̃₁` over `p_Q`. -/
  ιQ_le : leaf.ιQ ≤ leaf.m₁
  /-- `lem:canonical`: the degree of the toric neighbourhood of `p_Q`, computed at `L̃₁` and at
  `L̃₂`. -/
  main : n₁ * leaf.ιQ = n₂ * leaf.m₂
  /-- `eq:g1`: `d_Λ = n / ι_Λ`. -/
  g1a : (dΛ : ℚ) * leaf.ιΛ = n
  /-- `eq:g1`: `d_Λ = n₂ / m`. -/
  g1b : (dΛ : ℚ) * m = n₂
  /-- `eq:g1`: `d̃_Q / d_Q = n₁ / m₂`. -/
  g1c : (tdQ : ℚ) * leaf.m₂ = n₁ * dQ
  /-- `eq:g1`: `d̃_Q / d_Q = n₂ / ι_Q`. -/
  g1d : (tdQ : ℚ) * leaf.ιQ = n₂ * dQ
  /-- `eq:g2`: `d̃₁' = n₁ Π₂ / (m d₂)`. -/
  g2a : (td₁' : ℚ) * (m * leaf.d₂) = n₁ * leaf.Pi₂
  /-- `eq:g2`: `x = Π₁ Π₂ m₁ / (m d_R d_D d₂)`. -/
  g2b : (x : ℚ) * (m * leaf.dR * leaf.dD * leaf.d₂) = leaf.Pi₁ * leaf.Pi₂ * leaf.m₁
  /-- `eq:g3`. -/
  g3 : -(x : ℚ) * tdQ = td₁' * dT - leaf.Pi₁ * leaf.Pi₂ * dΛ
  /-- `eq:g4`. -/
  g4 : (n : ℚ) = x - dH * leaf.Pi₂ * leaf.fu + dH * dT * leaf.fw
  /-- `eq:g5`. -/
  g5 : (x : ℚ) * dA = dΛ - dT * leaf.Pi₂ * dH
  /-- `eq:g7`. -/
  g7 : -((n₁ : ℚ) * (leaf.dR + leaf.dD)) =
    -dDic * leaf.fu + leaf.Pi₁ * dA * leaf.fw - leaf.Pi₁ * leaf.Pi₂

namespace ShapeData

variable (S : ShapeData)

/-- `κ = d_Q - d₂ (d_R + d_D)`. -/
def κ : ℤ := S.dQ - S.leaf.d₂ * (S.leaf.dR + S.leaf.dD)

/-- The determinants of the branches at `L̃₁`: the dicritical branch, then the twigs over `p_R`
and over `p_D`. -/
def branches₁ : List ℤ := S.dDic :: (S.leaf.tdLeavesR ++ S.leaf.tdLeavesD).map fun r : ℕ => (r : ℤ)

/-- The determinants of the branches at `L̃₂`: `B_T`, `B_A`, then the twigs over `q₂`. -/
def branches₂ : List ℤ := S.dT :: S.dA :: S.leaf.tdLeaves₂.map fun r : ℕ => (r : ℤ)

/-- `𝔠 d_R d_D = Π₁ m₁`. -/
private lemma fc_mul : S.leaf.fc * (S.leaf.dR * S.leaf.dD) = S.leaf.Pi₁ * S.leaf.m₁ := by
  have := S.leaf.dR_pos; have := S.leaf.dD_pos
  rw [LeafData.fc]; field_simp

/-- `lem:count` (b) for `𝔲`, with the denominators cleared. -/
private lemma fu_mul : S.leaf.fu * (S.leaf.dR * S.leaf.dD) = S.leaf.Pi₁ *
    (S.leaf.m₁ * S.leaf.dD + S.leaf.m₁ * S.leaf.dR - S.leaf.ιQ * S.leaf.dR * S.leaf.dD) := by
  have := S.leaf.dR_pos; have := S.leaf.dD_pos
  rw [LeafData.fu_eq]; field_simp

/-- `lem:count` (b) for `𝔴`, with the denominator cleared. -/
private lemma fw_mul : S.leaf.fw * S.leaf.d₂ =
    S.leaf.Pi₂ * (S.leaf.ιΛ * S.leaf.d₂ - S.leaf.m₂) := by
  have := S.leaf.d₂_pos
  rw [LeafData.fw_eq]; field_simp

/-- `lem:canonical`, `n₁ ι_Q = n₂ m₂`, in `ℚ`. -/
private lemma main_q : (S.n₁ : ℚ) * S.leaf.ιQ = S.n₂ * S.leaf.m₂ := by exact_mod_cast S.main

/-- `x > 0`, from `eq:g2`. -/
theorem x_pos : 0 < S.x := by
  have h := S.g2b
  have := S.leaf.Pi₁_pos; have := S.leaf.Pi₂_pos; have := S.leaf.m₁_pos
  have := S.leaf.dR_pos; have := S.leaf.dD_pos; have := S.leaf.d₂_pos; have := S.m_pos
  have hd : (0 : ℚ) < S.m * S.leaf.dR * S.leaf.dD * S.leaf.d₂ := by positivity
  have hr : (0 : ℚ) < S.leaf.Pi₁ * S.leaf.Pi₂ * S.leaf.m₁ := by positivity
  have : (0 : ℚ) < S.x := by
    by_contra hx
    rw [not_lt] at hx
    have := mul_nonpos_of_nonpos_of_nonneg hx hd.le
    linarith
  exact_mod_cast this

/-- `d_Λ ≤ n`, from `eq:g1`. -/
theorem dΛ_le : S.dΛ ≤ S.n := by
  have h1 := S.g1a
  have h2 := S.g1b
  have hn : (0 : ℚ) < S.n := by exact_mod_cast S.n_pos
  have hn2 : (0 : ℚ) < S.n₂ := by exact_mod_cast S.n₂_pos
  have hm : (0 : ℚ) < S.m := by exact_mod_cast S.m_pos
  have hS : (0 : ℚ) < S.dΛ := by
    by_contra hx
    rw [not_lt] at hx
    nlinarith
  have hm2 : (1 : ℚ) ≤ S.leaf.ιΛ := by
    rcases Nat.eq_zero_or_pos S.leaf.ιΛ with h | h
    · rw [h] at h1; simp at h1; linarith
    · exact_mod_cast h
  have : (S.dΛ : ℚ) ≤ S.n := by nlinarith
  exact_mod_cast this

/-- `eq:g8`: `m₂ d_T = -d₂ 𝔲 - 𝔠 κ`. -/
theorem g8 : (S.leaf.m₂ : ℚ) * S.dT = -(S.leaf.d₂ * S.leaf.fu) - S.leaf.fc * S.κ := by
  have := S.leaf.Pi₂_pos; have := S.leaf.dR_pos; have := S.leaf.dD_pos; have := S.n₂_pos
  have hne : (S.n₂ : ℚ) * S.leaf.Pi₂ * S.leaf.dR * S.leaf.dD ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  simp only [κ]
  push_cast
  linear_combination (S.n₂ : ℚ) * S.leaf.Pi₂ * S.leaf.d₂ * S.fu_mul +
    (S.n₂ : ℚ) * S.leaf.Pi₂ * (S.dQ - S.leaf.d₂ * (S.leaf.dR + S.leaf.dD)) * S.fc_mul -
    (S.n₂ : ℚ) * S.dQ * S.g2b - (S.x : ℚ) * S.m * S.leaf.dR * S.leaf.dD * S.leaf.d₂ * S.g1d -
    (S.leaf.dR : ℚ) * S.leaf.dD * S.leaf.Pi₂ * S.dT * S.main_q -
    (S.leaf.dR : ℚ) * S.leaf.dD * S.leaf.ιQ * S.dT * S.g2a +
    (S.leaf.dR : ℚ) * S.leaf.dD * S.leaf.ιQ * S.leaf.Pi₁ * S.leaf.Pi₂ * S.leaf.d₂ * S.g1b -
    (S.leaf.dR : ℚ) * S.leaf.dD * S.leaf.ιQ * S.m * S.leaf.d₂ * S.g3

/-- `eq:g9`: if `d_A 𝔴 - Π₂ = -1`, then `𝔠 - n₁ ι_Q = d_H m d₂ Π₂ 𝔲`. -/
theorem g9 (h : (S.dA : ℚ) * S.leaf.fw - S.leaf.Pi₂ = -1) :
    S.leaf.fc - S.n₁ * S.leaf.ιQ = S.dH * S.m * S.leaf.d₂ * S.leaf.Pi₂ * S.leaf.fu := by
  have h1 : (S.x : ℚ) = S.leaf.Pi₂ * S.n - S.leaf.fw * S.dΛ +
      S.dH * S.leaf.Pi₂ ^ 2 * S.leaf.fu := by
    linear_combination -(S.leaf.Pi₂ : ℚ) * S.g4 - S.leaf.fw * S.g5 + (S.x : ℚ) * h
  have := S.leaf.Pi₂_pos; have := S.leaf.dR_pos; have := S.leaf.dD_pos
  have hne : (S.leaf.dR : ℚ) * S.leaf.dD * S.leaf.Pi₂ ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination (S.leaf.Pi₂ : ℚ) * S.fc_mul - S.g2b +
    (S.m : ℚ) * S.leaf.dR * S.leaf.dD * S.leaf.d₂ * h1 -
    (S.m : ℚ) * S.leaf.dR * S.leaf.dD * S.leaf.d₂ * S.leaf.Pi₂ * S.g1a -
    (S.m : ℚ) * S.leaf.dR * S.leaf.dD * S.dΛ * S.fw_mul +
    (S.leaf.dR : ℚ) * S.leaf.dD * S.leaf.Pi₂ * S.leaf.m₂ * S.g1b -
    (S.leaf.dR : ℚ) * S.leaf.dD * S.leaf.Pi₂ * S.main_q

/-- Casting to `ℤ` does not change which entries are different from `1`. -/
private lemma countP_map_cast (l : List ℕ) :
    (l.map fun r : ℕ => (r : ℤ)).countP (· ≠ 1) = l.countP (· ≠ 1) := by
  rw [List.countP_map]
  congr 1
  funext r
  simp

/-- Removing one entry removes at most one entry with the property. -/
private lemma countP_le_eraseIdx {α : Type*} (p : α → Bool) (l : List α) (j : ℕ) :
    l.countP p ≤ (l.eraseIdx j).countP p + 1 := by
  induction l generalizing j with
  | nil => simp
  | cons a t ih =>
    cases j with
    | zero => rw [List.eraseIdx_cons_zero, List.countP_cons]; split_ifs <;> omega
    | succ k =>
      rw [List.eraseIdx_cons_succ, List.countP_cons, List.countP_cons]
      have := ih k
      split_ifs <;> omega

/-- Adding an entry does not decrease the count. -/
private lemma countP_le_cons (B : ℤ) (l : List ℤ) :
    l.countP (· ≠ 1) ≤ (B :: l).countP (· ≠ 1) := by
  rw [List.countP_cons]; omega

/-- Adding an entry different from `1` increases the count by one. -/
private lemma countP_cons_ne {B : ℤ} (l : List ℤ) (h : B ≠ 1) :
    (B :: l).countP (· ≠ 1) = l.countP (· ≠ 1) + 1 := by
  rw [List.countP_cons]; simp [h]

/-- A proper divisor of a positive number is at most its half. -/
private lemma two_mul_le_of_dvd {α N : ℕ} (hN : 0 < N) (h : α ∣ N) (hne : α ≠ N) :
    2 * α ≤ N := by
  obtain ⟨k, rfl⟩ := h
  rcases k with _ | _ | k
  · simp at hN
  · simp at hne
  · nlinarith

/-- The case of two twigs over the same point in the proof of `prop:line-branch`: two divisors
`α₀, α₁ ≥ 2` of `N` cannot add up to a positive multiple of `N + K` when `gcd(N, K) = 1`. -/
private lemma two_dvd_same {N K n₁ α₀ α₁ : ℕ} (hN : 0 < N) (hK : 0 < K)
    (hcop : Nat.Coprime N K) (h0 : α₀ ∣ N) (h1 : α₁ ∣ N) (h0' : 2 ≤ α₀) (h1' : 2 ≤ α₁)
    (hn : 0 < n₁) (hsum : α₀ + α₁ = n₁ * (N + K)) : False := by
  have hα0 := Nat.le_of_dvd hN h0
  have hα1 := Nat.le_of_dvd hN h1
  have hn1 : n₁ = 1 := by
    by_contra hne
    have : 2 * (N + K) ≤ n₁ * (N + K) := Nat.mul_le_mul_right _ (by omega)
    omega
  subst hn1
  rw [one_mul] at hsum
  by_cases e0 : α₀ = N
  · have hK1 := Nat.Coprime.eq_one_of_dvd hcop.symm ((by omega : α₁ = K) ▸ h1)
    omega
  by_cases e1 : α₁ = N
  · have hK1 := Nat.Coprime.eq_one_of_dvd hcop.symm ((by omega : α₀ = K) ▸ h0)
    omega
  have := two_mul_le_of_dvd hN h0 e0
  have := two_mul_le_of_dvd hN h1 e1
  omega

/-- The contradiction at the end of the case `𝔲 = 1` of `prop:line-branch` and of the proof of
`cor:leaves`: `eq:g9` with `𝔲 = 1` gives `𝔠 > n₁ ι_Q ≥ ι_Q`. -/
private lemma g9_contra (h : (S.dA : ℚ) * S.leaf.fw - S.leaf.Pi₂ = -1) (hfu : S.leaf.fu = 1)
    (hfc : S.leaf.fc ≤ S.leaf.ιQ) : False := by
  have h9 := S.g9 h
  rw [hfu] at h9
  have := S.dH_pos; have := S.m_pos; have := S.leaf.d₂_pos; have := S.leaf.Pi₂_pos
  have hpos : (0 : ℚ) < S.dH * S.m * S.leaf.d₂ * S.leaf.Pi₂ * 1 := by positivity
  have hn : (S.leaf.ιQ : ℚ) ≤ S.n₁ * S.leaf.ιQ := by
    exact_mod_cast Nat.le_mul_of_pos_left _ S.n₁_pos
  linarith

/-- `prop:line-branch`. Let `l̃` lie in the branch of index `i₂` of `branches₂` (index `0`: `B_T`;
index `1`: `B_A`; an index past the end: `l̃ = L̃₂` or a branch of exceptional curves over a point
of `L̃₂`), and in the branch of index `i₁` of `branches₁` in the same sense. Unless `l̃` lies in
`B_T`, it lies in the branch at `L̃₁` that contains `L̃₂`, which has index `0` (`hi₁`). The
hypotheses `hT`, `hA` and `he₂`, `he₁` are `lem:common` (d) and (e). Then `l̃` lies in `B_A`:
the index `i₂ ≠ 1` is impossible. -/
theorem line_branch (i₁ i₂ : ℕ) (hi₂ : i₂ ≠ 1) (hT : i₂ ≠ 0 → 0 < S.dT) (hA : 0 < S.dA)
    (he₂ : (S.branches₂.eraseIdx i₂).countP (· ≠ 1) ≤ 1) (hi₁ : i₂ ≠ 0 → i₁ = 0)
    (he₁ : (S.branches₁.eraseIdx i₁).countP (· ≠ 1) ≤ 1) : False := by
  have hb : ∀ r ∈ S.leaf.tdLeaves₂, 0 < r :=
    fun r hr => Nat.pos_of_dvd_of_pos (S.leaf.tdLeaves₂_dvd r hr)
    S.leaf.d₂_pos
  have hctd₂ := countP_map_cast S.leaf.tdLeaves₂
  have hdH : (0 : ℚ) < S.dH := by exact_mod_cast S.dH_pos
  have hPi₂ : (0 : ℚ) < S.leaf.Pi₂ := by exact_mod_cast S.leaf.Pi₂_pos
  have hfw : S.leaf.fw =
      S.leaf.Pi₂ * (S.leaf.tdLeaves₂.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum := rfl
  unfold branches₂ at he₂
  unfold branches₁ at he₁
  rcases Nat.eq_zero_or_pos i₂ with rfl | hi₂0
  · -- (P3): `l̃` lies in `B_T`.
    rw [List.eraseIdx_cons_zero] at he₂
    have hAfw : (S.dA : ℚ) * S.leaf.fw - S.leaf.Pi₂ = -1 := by
      rcases Nat.eq_zero_or_pos (S.leaf.tdLeaves₂.countP (· ≠ 1)) with h0 | h0
      · obtain ⟨h1, h2⟩ := S.leaf.fw_of_none h0
        rw [h1, h2]; simp
      · have hA1 : S.dA = 1 := by
          by_contra hA1
          rw [countP_cons_ne _ hA1, hctd₂] at he₂
          omega
        have hc1 : (S.leaf.tdLeaves₂.filter (· ≠ 1)).length = 1 := by
          rw [← List.countP_eq_length_filter]
          have := countP_le_cons S.dA (S.leaf.tdLeaves₂.map fun r : ℕ => (r : ℤ))
          omega
        obtain ⟨b, hbf⟩ := List.length_eq_one_iff.1 hc1
        obtain ⟨h1, h2⟩ := S.leaf.fw_of_one hbf
        rw [h1, h2, hA1]; ring
    by_cases hc : (S.leaf.tdLeavesR ++ S.leaf.tdLeavesD).countP (· ≠ 1) ≤ 1
    · obtain ⟨hfu, hfc⟩ := S.leaf.fu_eq_one hc
      exact S.g9_contra hAfw hfu hfc
    -- At least two twigs at `L̃₁` have determinant different from `1`.
    have hcl := countP_map_cast (S.leaf.tdLeavesR ++ S.leaf.tdLeavesD)
    rcases i₁ with _ | k
    · rw [List.eraseIdx_cons_zero, hcl] at he₁
      exact hc he₁
    rw [List.eraseIdx_cons_succ] at he₁
    have hle := countP_le_eraseIdx (· ≠ 1)
      ((S.leaf.tdLeavesR ++ S.leaf.tdLeavesD).map fun r : ℕ => (r : ℤ)) k
    rw [hcl] at hle
    have hM : S.dDic = 1 := by
      by_contra hM
      rw [countP_cons_ne _ hM] at he₁
      omega
    have hc2 : ((S.leaf.tdLeavesR ++ S.leaf.tdLeavesD).filter (· ≠ 1)).length = 2 := by
      rw [← List.countP_eq_length_filter]
      have := countP_le_cons S.dDic
        (((S.leaf.tdLeavesR ++ S.leaf.tdLeavesD).map fun r : ℕ => (r : ℤ)).eraseIdx k)
      omega
    obtain ⟨α₀, α₁, hf⟩ := List.length_eq_two.1 hc2
    obtain ⟨hP, hfu⟩ := S.leaf.fu_of_two hf
    have hge : ∀ r ∈ [α₀, α₁], 2 ≤ r := by
      intro r hr
      rw [← hf, List.mem_filter] at hr
      have := S.leaf.pos_of_mem hr.1
      have := hr.2
      simp only [ne_eq, decide_eq_true_eq] at this
      omega
    have h0 := hge α₀ (by simp)
    have h1 := hge α₁ (by simp)
    -- `eq:g7` gives `α₀ + α₁ = n₁ (d_R + d_D)`.
    have hsumq : (α₀ : ℚ) + α₁ = S.n₁ * (S.leaf.dR + S.leaf.dD) := by
      have hMq : (S.dDic : ℚ) = 1 := by exact_mod_cast hM
      have hPq : (S.leaf.Pi₁ : ℚ) = α₀ * α₁ := by exact_mod_cast hP
      linear_combination S.g7 - S.leaf.fu * hMq - hfu - hPq + (S.leaf.Pi₁ : ℚ) * hAfw
    have hsum : α₀ + α₁ = S.n₁ * (S.leaf.dR + S.leaf.dD) := by exact_mod_cast hsumq
    have hR := S.leaf.dR_pos
    have hD := S.leaf.dD_pos
    rw [List.filter_append] at hf
    rcases htdRf : S.leaf.tdLeavesR.filter (· ≠ 1) with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, t⟩⟩⟩ <;>
      rw [htdRf] at hf
    · -- Both twigs lie over `p_D`.
      rw [List.nil_append] at hf
      have hd : ∀ r ∈ [α₀, α₁], r ∣ S.leaf.dD := fun r hr =>
        S.leaf.tdLeavesD_dvd r (List.mem_of_mem_filter (show r ∈ S.leaf.tdLeavesD.filter (· ≠ 1) by
          rw [hf]; exact hr))
      exact two_dvd_same hD hR S.coprime.symm (hd α₀ (by simp)) (hd α₁ (by simp)) h0 h1
        S.n₁_pos (by rw [hsum, add_comm S.leaf.dD])
    · -- One twig over `p_R`, one over `p_D`.
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hf
      obtain ⟨rfl, htdDf⟩ := hf
      have hα₀ : y₀ ≤ S.leaf.dR := Nat.le_of_dvd hR
        (S.leaf.tdLeavesR_dvd y₀
          (List.mem_of_mem_filter (show y₀ ∈ S.leaf.tdLeavesR.filter (· ≠ 1) by
            rw [htdRf]; simp)))
      have hα₁ : α₁ ≤ S.leaf.dD := Nat.le_of_dvd hD
        (S.leaf.tdLeavesD_dvd α₁
          (List.mem_of_mem_filter (show α₁ ∈ S.leaf.tdLeavesD.filter (· ≠ 1) by
            rw [htdDf]; simp)))
      have hle' : S.leaf.dR + S.leaf.dD ≤ S.n₁ * (S.leaf.dR + S.leaf.dD) :=
        Nat.le_mul_of_pos_left _ S.n₁_pos
      have e0 : y₀ = S.leaf.dR := by omega
      have e1 : α₁ = S.leaf.dD := by omega
      have hn1 : S.n₁ = 1 :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < S.leaf.dR + S.leaf.dD) (by omega)
      rw [e0] at hP hfu h0
      rw [e1] at hP hfu h1
      have hfc : S.leaf.fc = S.leaf.m₁ := by
        rw [LeafData.fc, hP]; push_cast; field_simp
      have hne : ¬ (S.leaf.dR = 2 ∧ S.leaf.dD = 2) := by
        rintro ⟨h2, h2'⟩
        have := S.coprime
        rw [h2, h2'] at this
        exact absurd this (by decide)
      have hfu' : S.leaf.fu ≤ -1 := by
        rw [hfu]
        have : (2 : ℚ) ≤ ((S.leaf.dR : ℚ) - 1) * ((S.leaf.dD : ℚ) - 1) := by
          rcases (by omega : 3 ≤ S.leaf.dR ∨ 3 ≤ S.leaf.dD) with h3 | h3
          · have h3 : (3 : ℚ) ≤ S.leaf.dR := by exact_mod_cast h3
            have h2 : (2 : ℚ) ≤ S.leaf.dD := by exact_mod_cast h1
            nlinarith
          · have h3 : (3 : ℚ) ≤ S.leaf.dD := by exact_mod_cast h3
            have h2 : (2 : ℚ) ≤ S.leaf.dR := by exact_mod_cast h0
            nlinarith
        linarith
      have h9 := S.g9 hAfw
      rw [hfc, hn1] at h9
      have := S.dH_pos; have := S.m_pos; have := S.leaf.d₂_pos; have := S.leaf.Pi₂_pos
      have hpos : (0 : ℚ) < S.dH * S.m * S.leaf.d₂ * S.leaf.Pi₂ := by positivity
      have hneg := mul_neg_of_pos_of_neg hpos (by linarith : S.leaf.fu < 0)
      have hm : (S.leaf.ιQ : ℚ) ≤ S.leaf.m₁ := by exact_mod_cast S.ιQ_le
      push_cast at h9
      linarith
    · -- Both twigs lie over `p_R`.
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hf
      obtain ⟨rfl, rfl, -⟩ := hf
      have hd : ∀ r ∈ [y₀, y₁], r ∣ S.leaf.dR := fun r hr =>
        S.leaf.tdLeavesR_dvd r (List.mem_of_mem_filter (show r ∈ S.leaf.tdLeavesR.filter (· ≠ 1) by
          rw [htdRf]; exact hr))
      exact two_dvd_same hR hD S.coprime (hd y₀ (by simp)) (hd y₁ (by simp)) h0 h1
        S.n₁_pos hsum
    · simp at hf
  · -- (P1), (P2): `l̃` lies in a twig at `L̃₂`, or past the end.
    obtain ⟨j, rfl⟩ : ∃ j, i₂ = j + 2 := ⟨i₂ - 2, by omega⟩
    have hT := hT (by omega)
    obtain rfl := hi₁ (by omega)
    rw [List.eraseIdx_cons_zero, countP_map_cast] at he₁
    obtain ⟨hfu, -⟩ := S.leaf.fu_eq_one he₁
    rw [List.eraseIdx_cons_succ, List.eraseIdx_cons_succ] at he₂
    have hxq : (0 : ℚ) < S.x := by exact_mod_cast S.x_pos
    have hSq : (S.dΛ : ℚ) ≤ S.n := by exact_mod_cast S.dΛ_le
    have hAq : (1 : ℚ) ≤ S.dA := by exact_mod_cast hA
    have hTq : (1 : ℚ) ≤ S.dT := by exact_mod_cast hT
    have g4 := S.g4
    have g5 := S.g5
    rw [hfu] at g4
    have h1 : (S.x : ℚ) ≤ S.x * S.dA := by nlinarith
    have h2 : (S.dH : ℚ) * (S.leaf.Pi₂ * (1 + S.dT)) ≤ S.dH * (S.dT * S.leaf.fw) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hdH
    rw [hfw] at h3
    have h4 : 1 + (S.dT : ℚ) ≤ S.dT * (S.leaf.tdLeaves₂.map fun r : ℕ => 1 - 1 / (r : ℚ)).sum := by
      refine le_of_mul_le_mul_left ?_ hPi₂
      linarith
    have hle := countP_le_eraseIdx (· ≠ 1) (S.leaf.tdLeaves₂.map fun r : ℕ => (r : ℤ)) j
    rw [hctd₂] at hle
    have hA' := countP_le_cons S.dA ((S.leaf.tdLeaves₂.map fun r : ℕ => (r : ℤ)).eraseIdx j)
    have hT' := countP_le_cons S.dT (S.dA :: (S.leaf.tdLeaves₂.map fun r : ℕ => (r : ℤ)).eraseIdx j)
    by_cases hT1 : S.dT = 1
    · have hc2 : S.leaf.tdLeaves₂.countP (· ≠ 1) ≤ 2 := by omega
      rw [hT1] at h4
      push_cast at h4
      rcases Nat.eq_zero_or_pos (S.leaf.tdLeaves₂.countP (· ≠ 1)) with h0 | h0
      · have := LeafData.sum_le_countP hb
        rw [h0] at this
        push_cast at this
        linarith
      · have := LeafData.sum_lt_countP hb h0
        have : (S.leaf.tdLeaves₂.countP (· ≠ 1) : ℚ) ≤ 2 := by exact_mod_cast hc2
        linarith
    · rw [countP_cons_ne _ hT1] at he₂
      have hc1 : S.leaf.tdLeaves₂.countP (· ≠ 1) ≤ 1 := by omega
      have hT2 : (2 : ℚ) ≤ S.dT := by exact_mod_cast (by omega : (2 : ℤ) ≤ S.dT)
      have h5 := LeafData.sum_le_countP hb
      have h6 : (S.leaf.tdLeaves₂.countP (· ≠ 1) : ℚ) ≤ 1 := by exact_mod_cast hc1
      nlinarith

/-- `cor:leaves`. With `l̃` in `B_A` (by `line_branch`), the hypotheses are `lem:common` (e) at
`L̃₂` and at `L̃₁`. -/
theorem leaves (he₂ : (S.branches₂.eraseIdx 1).countP (· ≠ 1) ≤ 1)
    (he₁ : (S.branches₁.eraseIdx 0).countP (· ≠ 1) ≤ 1) :
    (S.leaf.tdLeavesR ++ S.leaf.tdLeavesD).countP (· ≠ 1) ≤ 1 ∧ S.leaf.fu = 1 ∧
      S.leaf.fc ≤ S.leaf.ιQ ∧ S.leaf.tdLeaves₂.countP (· ≠ 1) = 1 ∧ S.dT = 1 := by
  unfold branches₁ at he₁
  unfold branches₂ at he₂
  rw [List.eraseIdx_cons_zero, countP_map_cast] at he₁
  rw [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at he₂
  obtain ⟨hfu, hfc⟩ := S.leaf.fu_eq_one he₁
  have hctd₂ := countP_map_cast S.leaf.tdLeaves₂
  have hle := countP_le_cons S.dT (S.leaf.tdLeaves₂.map fun r : ℕ => (r : ℤ))
  have htd₂ : S.leaf.tdLeaves₂.countP (· ≠ 1) = 1 := by
    rcases Nat.eq_zero_or_pos (S.leaf.tdLeaves₂.countP (· ≠ 1)) with h0 | h0
    · obtain ⟨h1, h2⟩ := S.leaf.fw_of_none h0
      exact (S.g9_contra (by rw [h1, h2]; simp) hfu hfc).elim
    · omega
  refine ⟨he₁, hfu, hfc, htd₂, ?_⟩
  by_contra hT
  rw [countP_cons_ne _ hT] at he₂
  omega

/-- The data `𝔖(e)` of `def:series` in paper II, for `3 ∤ e`: `d_R = 3`, `d_D = 4e`,
`d₂ = 3e + 1`, `m₁ = 9e`, `ι_Q = m₂ = 3e + 2`, `ι_Λ = 2`; `3e` twigs of determinant `1` over
`p_R`, twigs of determinants `1, 1, 4` over `p_D` and `1, 3e + 1` over `q₂`; `n = 2`,
`n₁ = n₂ = m = d_H = 1`, `x = 3`, `d̃₁' = d_Λ = d_T = 1`, `d̃_Q = 4e + 1`, `d_Q = (4e + 1)(3e + 2)`,
`d_A = -e` and `d_dic = -12e² - 8e - 1`. -/
def seriesIII (e : ℕ) (he : 1 ≤ e) (h3 : ¬ 3 ∣ e) : ShapeData where
  leaf :=
    { dR := 3
      dD := 4 * e
      d₂ := 3 * e + 1
      m₁ := 9 * e
      ιQ := 3 * e + 2
      m₂ := 3 * e + 2
      ιΛ := 2
      tdLeavesR := List.replicate (3 * e) 1
      tdLeavesD := [1, 1, 4]
      tdLeaves₂ := [1, 3 * e + 1]
      dR_pos := by norm_num
      dD_pos := by omega
      d₂_pos := by omega
      m₁_pos := by omega
      tdLeavesR_dvd := by
        intro r hr
        rw [List.eq_of_mem_replicate hr]
        exact one_dvd _
      tdLeavesD_dvd := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact one_dvd _
        · exact one_dvd _
        · exact dvd_mul_right 4 e
      tdLeaves₂_dvd := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact one_dvd _
        · exact dvd_rfl
      sum_tdLeavesR := by simp [List.map_replicate, List.sum_replicate]; ring
      sum_tdLeavesD := by simp [Nat.mul_div_cancel_left e (by norm_num : 0 < 4)]; ring
      sum_tdLeaves₂ := by simp [Nat.div_self (by omega : 0 < 3 * e + 1)]
      count₁ := by simp
      count₂ := rfl }
  n := 2
  n₁ := 1
  n₂ := 1
  m := 1
  dH := 1
  x := 3
  td₁' := 1
  dΛ := 1
  tdQ := 4 * e + 1
  dQ := (4 * e + 1) * (3 * e + 2)
  dT := 1
  dA := -e
  dDic := -12 * e ^ 2 - 8 * e - 1
  n_pos := by norm_num
  n₁_pos := by norm_num
  n₂_pos := by norm_num
  m_pos := by norm_num
  dH_pos := by norm_num
  coprime := by
    change Nat.Coprime 3 (4 * e)
    exact Nat.Coprime.mul_right (by decide) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  ιQ_le := by change 3 * e + 2 ≤ 9 * e; omega
  main := rfl
  g1a := by norm_num
  g1b := by norm_num
  g1c := by push_cast; ring
  g1d := by push_cast; ring
  g2a := by simp [LeafData.Pi₂]
  g2b := by simp [LeafData.Pi₁, LeafData.Pi₂]; ring
  g3 := by simp [LeafData.Pi₁, LeafData.Pi₂]; ring
  g4 := by
    have : (3 * (e : ℚ) + 1) ≠ 0 := by positivity
    simp [LeafData.fu, LeafData.fw, LeafData.Pi₁, LeafData.Pi₂]
    field_simp
    ring
  g5 := by simp [LeafData.Pi₂]
  g7 := by
    have : (3 * (e : ℚ) + 1) ≠ 0 := by positivity
    simp [LeafData.fu, LeafData.fw, LeafData.Pi₁, LeafData.Pi₂]
    field_simp
    ring

/-- The data `𝔖(e)` satisfy the hypotheses of `leaves`. -/
theorem seriesIII_leaves (e : ℕ) (he : 1 ≤ e) (h3 : ¬ 3 ∣ e) :
    ((seriesIII e he h3).branches₂.eraseIdx 1).countP (· ≠ 1) ≤ 1 ∧
      ((seriesIII e he h3).branches₁.eraseIdx 0).countP (· ≠ 1) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simp only [seriesIII, branches₂, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
    simp [List.countP_cons]
    split_ifs <;> omega
  · simp [seriesIII, branches₁]

end ShapeData

end PlaneJacobian.Orevkov
