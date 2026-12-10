module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.IntervalCases

/-!
# Local models over the cusps of the branch curve: the finite combinatorics

This file formalises the finite combinatorics in the proof of the theorem on local models over
the singular points of the branch curve (Theorem 2.2 of paper III, "Local models of Orevkov maps
over the singular points of the branch curve").
The numbers below are those of paper III. The file covers the list of numerical local models
(Proposition 6.3 (a) and Table 3), the branches with two characteristic pairs (Lemma 7.1, the part
with two pairs), the numbers of gaps (Lemma 5.1 (b)) and the exclusion of the three data. The
geometry enters only as hypotheses:

* `Model.Valid` collects the conditions of Definition 6.1, which a germ over a cusp satisfies by
  Lemma 6.2 (b): the ramification index `nb` (`ι_b` in the paper) of the
  map of the bases at the point of `R` divides `n` and is at least `2`; the degree on a regular
  fibre is `df = n / nb` (`m_f` in the paper; this is where the hypothesis (Cpt2) of
  Definition 2.1, that `R` maps with degree `1`, is used); the Riemann–Hurwitz count (i); at most
  two exceptional fibres (ii); the integrality of the
  order of the first homology group of the link (iii). A special point over the cone point of
  order `c` is given by its base index `ι` (the bound variable `ε` in the Lean
  code), with `ι ∣ c` and `ι < c`; the points with `ι = c` are not listed, their number is
  `(db - sum of the listed indices) / c`.
* `Config` collects the conditions of Lemma 5.1 on the points of `R` whose branch is singular:
  the jumps `μ - n` add up to the budget `N - 1 - n` (a smooth branch has jump `0` by
  Lemma 6.2 (a)); the `δ`-invariants add up to at most the number of gaps; one point has the
  order `dH` (the invariant `d_H` of (Cpt)) and the others the order `1`. A branch with at least
  two characteristic pairs (`Branch.multi`) has `δ ≥ 8` (Lemma 7.1) and, for `n = 5`, local
  degree at most `12` (Lemma 7.2); a branch with one characteristic pair (`Branch.cusp`) carries
  a valid model.

## Main results

* `Model.mem_table`, `Model.table_attained`: for `n = 5` and `δ ≤ 13` the valid models are the
  rows of Table 3 of paper III.
* `two_pairs`: the branches with two characteristic pairs and `δ ≤ 13`.
* `ncard_gaps_8_12_7`, `ncard_gaps_6_9_5`, `ncard_gaps_4_6_3`, `ncard_gaps_16_12_23`: the numbers
  of gaps.
* `isEmpty_config_21`, `isEmpty_config_16`, `isEmpty_config_22`: the three data are excluded.
* `nonempty_config_S1`: the hypotheses are satisfiable (the data `𝔖(1)`), so the exclusions are
  not vacuous.

## Implementation notes

The finite statements are proved by `decide +kernel` after the search has been bounded by
hand-proved lemmas; no `native_decide` is used.

* `Model.Valid.shape`: in a valid model, `sa` and `sb` are lists of at most two proper divisors
  (`lists2 (divs α)`), and `db = sum sa + α ka` with `ka ≤ nb + 1` by (i). `Model.Valid.bounds`:
  `δ ≤ D` bounds `α` and `β`. For `n = 5` this leaves `α < 6`, `β < 29`, `nb = 5`, `ka < 7`, and
  `Model.table_check` runs over these models; for `n = 10` and `δ ≤ 3` the same is done in
  `Model.jump_check_10`. `Model.table_attained` uses one explicit model for each row
  (`Model.witnesses`).
* `two_pairs`: the inequality bounds `a₁ < 7`, `a₂ < 7`, `b₁ < 10`; then `interval_cases`.
* The numbers of gaps (`ncard_gaps`): membership in `⟨x, y, z⟩` is rewritten as a representation
  `a x + b y + c z` with bounded `a`, `b` (`Rep`); if the `z` numbers from a conductor `C` on are
  representable, so is every `k ≥ C`, and the gaps are counted below `C`.
* The exclusions: for `n = 5` every point satisfies `μ - 5 ≤ δ + [p ≠ 1]` (`jump_le_5`, from the
  table and `μ ≤ 12 < δ + 5` for a branch with two pairs), so the jumps add up to at most
  `G + 1`, less than the budget (`isEmpty_config_5`). For `n = 10`, `δ ≤ 3` and `p = 1` every jump
  is divisible by `5` (`Model.dvd_jump_10`), and the budget `11` is not.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov.LocalModels

/-- A numerical local model over the cusp `u^α = v^β` for the ramification index `n` along `R`:
`nb` is the ramification index `ι_b` of the map of the bases at the point of `R`, `db` the degree
`m_b` of the map of the bases, and `sa`, `sb` are the base indices of the special points over
the cone
points of orders `α` and `β`. -/
structure Model where
  α : ℕ
  β : ℕ
  n : ℕ
  nb : ℕ
  db : ℕ
  sa : List ℕ
  sb : List ℕ
  deriving DecidableEq

namespace Model

variable (M : Model)

/-- The multiplicity of `R` as a fibre of the link. -/
def y : ℕ := M.n / M.nb

/-- The degree `m_f` on a regular fibre; by (Cpt2) it equals `y`. -/
def df : ℕ := M.y

/-- The multiplicities of the special points. -/
def special : List ℕ := M.sa.map (M.α / ·) ++ M.sb.map (M.β / ·)

/-- The multiplicities of the exceptional fibres: the special points, and `R` if `y > 1`. -/
def mults : List ℕ := M.special ++ (if 1 < M.y then [M.y] else [])

/-- The local degree `μ = m_b m_f`. -/
def mu : ℕ := M.db * M.df

/-- The order of the first homology group of the link. -/
def p : ℕ := M.db * M.mults.prod / (M.df * M.α * M.β)

/-- The `δ`-invariant of the cusp `u^α = v^β`. -/
def delta : ℕ := (M.α - 1) * (M.β - 1) / 2

/-- The conditions of Definition 6.1 in paper III, with `df = y`. -/
def Valid : Prop :=
  2 ≤ M.α ∧ M.α < M.β ∧ Nat.Coprime M.α M.β ∧
  2 ≤ M.nb ∧ M.nb ∣ M.n ∧ M.nb ≤ M.db ∧
  (∀ ε ∈ M.sa, ε ∣ M.α ∧ ε < M.α) ∧ (∀ ε ∈ M.sb, ε ∣ M.β ∧ ε < M.β) ∧
  M.sa.sum ≤ M.db ∧ M.α ∣ M.db - M.sa.sum ∧ M.sb.sum ≤ M.db ∧ M.β ∣ M.db - M.sb.sum ∧
  -- (i) Riemann–Hurwitz on the base
  M.sa.length + (M.db - M.sa.sum) / M.α + M.sb.length + (M.db - M.sb.sum) / M.β = M.nb + 1 ∧
  (∀ ε ∈ M.sa, Nat.Coprime (M.α / ε) M.df) ∧ (∀ ε ∈ M.sb, Nat.Coprime (M.β / ε) M.df) ∧
  -- (ii) at most two exceptional fibres
  M.sa.length + M.sb.length + (if 1 < M.y then 1 else 0) ≤ 2 ∧
  -- (iii) the order of the first homology group is an integer
  M.df * M.α * M.β ∣ M.db * M.mults.prod

/-- Table 3 of paper III: `(α, β, μ, p, multiplicities of the special points)`. -/
def table : List (ℕ × ℕ × ℕ × ℕ × Multiset ℕ) :=
  [(2, 3, 6, 4, {2, 2}), (2, 7, 8, 4, {7}), (2, 9, 9, 1, {2}), (2, 15, 8, 4, {3, 5}),
   (2, 21, 8, 12, {3, 21}), (2, 27, 9, 1, {2, 3}), (3, 4, 8, 6, {3, 3}), (3, 4, 9, 3, {4}),
   (3, 5, 10, 2, {3}), (3, 7, 9, 21, {7, 7}), (3, 8, 10, 5, {3, 4}), (3, 8, 12, 1, {2}),
   (3, 10, 12, 2, {5}), (3, 11, 11, 3, {3, 3}), (3, 11, 12, 4, {11}), (3, 13, 13, 1, {3}),
   (4, 5, 10, 8, {4, 4}), (4, 7, 14, 1, {2}), (5, 6, 12, 10, {5, 5}), (5, 6, 15, 1, {2}),
   (5, 7, 15, 3, {7})]

/-! ### The finite search for the valid models -/

/-- `Valid` is decidable (all its quantifiers are over lists). -/
instance : DecidablePred Valid := fun M => by unfold Valid; infer_instance

/-- The proper divisors of `k`. -/
def divs (k : ℕ) : List ℕ := (List.range k).filter (· ∣ k)

/-- The lists of length at most `2` with entries in `l`. -/
def lists2 (l : List ℕ) : List (List ℕ) :=
  [] :: (l.map fun a => [a]) ++ l.flatMap fun a => l.map fun b => [a, b]

/-- A proper divisor of `k` is in `divs k`. -/
theorem mem_divs {k ε : ℕ} (h : ε ∣ k ∧ ε < k) : ε ∈ divs k := by
  simp [divs, h.1, h.2]

/-- A list of length at most `2` with entries in `l` is in `lists2 l`. -/
theorem mem_lists2 {l s : List ℕ} (hlen : s.length ≤ 2) (h : ∀ x ∈ s, x ∈ l) : s ∈ lists2 l := by
  match s, hlen with
  | [], _ => simp [lists2]
  | [a], _ => simp_all [lists2]
  | [a, b], _ => simp_all [lists2]

/-- A valid model is determined by `α`, `β`, `n`, `nb`, `sa`, `sb` and the number `ka` of the
points over the cone point of order `α` with base index `α`; the lists `sa`, `sb` are lists of at
most two proper divisors. -/
theorem Valid.shape {M : Model} (hM : M.Valid) :
    ∃ ka ≤ M.nb + 1, M.db = M.sa.sum + M.α * ka ∧ M.sa ∈ lists2 (divs M.α) ∧
      M.sb ∈ lists2 (divs M.β) := by
  obtain ⟨-, -, -, -, -, -, hsa, hsb, hla, hda, -, -, hi, -, -, hii, -⟩ := hM
  have hlen : M.sa.length + M.sb.length ≤ 2 := by split_ifs at hii <;> omega
  generalize (M.db - M.sb.sum) / M.β = kb at hi
  refine ⟨(M.db - M.sa.sum) / M.α, by omega, ?_,
    mem_lists2 (by omega) fun x hx => mem_divs (hsa x hx),
    mem_lists2 (by omega) fun x hx => mem_divs (hsb x hx)⟩
  rw [Nat.mul_div_cancel' hda]
  omega

/-- The bound on `α` and `β` given by `δ ≤ D`. -/
theorem Valid.bounds {M : Model} (hM : M.Valid) {D A B : ℕ} (hδ : M.delta ≤ D)
    (hA : 2 * D + 1 < (A - 1) * A) (hB : 2 * D + 1 < B - 1) : M.α < A ∧ M.β < B := by
  obtain ⟨h2, hlt, -⟩ := hM
  have hδ' : (M.α - 1) * (M.β - 1) ≤ 2 * D + 1 := by unfold delta at hδ; omega
  constructor
  · by_contra h
    have := Nat.mul_le_mul (show A - 1 ≤ M.α - 1 by omega) (show A ≤ M.β - 1 by omega)
    omega
  · by_contra h
    have := Nat.mul_le_mul (show 1 ≤ M.α - 1 by omega) (show B - 1 ≤ M.β - 1 by omega)
    omega

/-- The data of a model that the table records: `(α, β, μ, p, multiplicities of the special
points)`. -/
def row (M : Model) : ℕ × ℕ × ℕ × ℕ × Multiset ℕ :=
  (M.α, M.β, M.mu, M.p, (M.special : Multiset ℕ))

/-- The model with `n = nb = 5` determined by `α`, `β`, `sa`, `sb` and `ka`. -/
def mk5 (α β ka : ℕ) (sa sb : List ℕ) : Model := ⟨α, β, 5, 5, sa.sum + α * ka, sa, sb⟩

/-- The predicate checked by `table_check`. -/
def RowOK (M : Model) : Prop := M.Valid → M.row ∈ table

instance : DecidablePred RowOK := fun M => by unfold RowOK; infer_instance

set_option synthInstance.maxSize 2048 in
/-- The finite check behind `mem_table`. -/
theorem table_check :
    ∀ α : ℕ, α < 6 → ∀ β : ℕ, β < 29 → 2 ≤ α → α < β → Nat.Coprime α β →
      (α - 1) * (β - 1) / 2 ≤ 13 →
      ∀ sa ∈ lists2 (divs α), ∀ sb ∈ lists2 (divs β), ∀ ka : ℕ, ka < 7 →
        (mk5 α β ka sa sb).RowOK := by
  decide +kernel

/-- Proposition 6.3 (a) in paper III: for `n = 5` and `δ ≤ 13` every valid model is a row of
the table. -/
theorem mem_table (hM : M.Valid) (hn : M.n = 5) (hδ : M.delta ≤ 13) :
    (M.α, M.β, M.mu, M.p, (M.special : Multiset ℕ)) ∈ table := by
  obtain ⟨ka, hka, hdb, hsa, hsb⟩ := hM.shape
  obtain ⟨hα, hβ⟩ := hM.bounds hδ (A := 6) (B := 29) (by omega) (by omega)
  obtain ⟨α, β, n, nb, db, sa, sb⟩ := M
  obtain ⟨h2, hlt, hcop, hnb, hdvd, -⟩ := id hM
  dsimp only at *
  subst hn hdb
  have hnb5 : nb = 5 := by
    have := Nat.le_of_dvd (by omega) hdvd
    interval_cases nb <;> omega
  subst hnb5
  exact table_check α hα β hβ h2 hlt hcop hδ sa hsa sb hsb ka (by omega) hM

/-- One valid model for each row of the table. -/
def witnesses : List Model :=
  [⟨2, 3, 5, 5, 6, [1, 1], []⟩, ⟨2, 7, 5, 5, 8, [], [1]⟩, ⟨2, 9, 5, 5, 9, [1], []⟩,
   ⟨2, 15, 5, 5, 8, [], [3, 5]⟩, ⟨2, 21, 5, 5, 8, [], [1, 7]⟩, ⟨2, 27, 5, 5, 9, [1], [9]⟩,
   ⟨3, 4, 5, 5, 8, [1, 1], []⟩, ⟨3, 4, 5, 5, 9, [], [1]⟩, ⟨3, 5, 5, 5, 10, [1], []⟩,
   ⟨3, 7, 5, 5, 9, [], [1, 1]⟩, ⟨3, 8, 5, 5, 10, [1], [2]⟩, ⟨3, 8, 5, 5, 12, [], [4]⟩,
   ⟨3, 10, 5, 5, 12, [], [2]⟩, ⟨3, 11, 5, 5, 11, [1, 1], []⟩, ⟨3, 11, 5, 5, 12, [], [1]⟩,
   ⟨3, 13, 5, 5, 13, [1], []⟩, ⟨4, 5, 5, 5, 10, [1, 1], []⟩, ⟨4, 7, 5, 5, 14, [2], []⟩,
   ⟨5, 6, 5, 5, 12, [1, 1], []⟩, ⟨5, 6, 5, 5, 15, [], [3]⟩, ⟨5, 7, 5, 5, 15, [], [1]⟩]

/-- Every row of the table is attained by a valid model. -/
theorem table_attained :
    ∀ r ∈ table, ∃ M : Model, M.Valid ∧ M.n = 5 ∧ M.delta ≤ 13 ∧
      (M.α, M.β, M.mu, M.p, (M.special : Multiset ℕ)) = r := by
  have hw : ∀ M ∈ witnesses, M.Valid ∧ M.n = 5 ∧ M.delta ≤ 13 := by decide +kernel
  have ht : table = witnesses.map row := by decide +kernel
  intro r hr
  rw [ht, List.mem_map] at hr
  obtain ⟨M, hM, rfl⟩ := hr
  exact ⟨M, (hw M hM).1, (hw M hM).2.1, (hw M hM).2.2, rfl⟩

/-- For `n = 5` the jump `μ - 5` is at most `δ`, plus one if the order is not `1`. -/
theorem table_jump : ∀ r ∈ table, r.2.2.1 - 5 ≤ (r.1 - 1) * (r.2.1 - 1) / 2 +
    if r.2.2.2.1 = 1 then 0 else 1 := by
  decide +kernel

/-- The model with `n = 10` determined by `α`, `β`, `nb`, `sa`, `sb` and `ka`. -/
def mk10 (α β nb ka : ℕ) (sa sb : List ℕ) : Model := ⟨α, β, 10, nb, sa.sum + α * ka, sa, sb⟩

/-- The predicate checked by `jump_check_10`. -/
def JumpOK10 (M : Model) : Prop := M.Valid → M.p = 1 → 5 ∣ M.mu - 10

instance : DecidablePred JumpOK10 := fun M => by unfold JumpOK10; infer_instance

set_option synthInstance.maxSize 8192 in
/-- The finite check behind `dvd_jump_10`. -/
theorem jump_check_10 :
    ∀ α : ℕ, α < 4 → ∀ β : ℕ, β < 9 → 2 ≤ α → α < β → Nat.Coprime α β →
      (α - 1) * (β - 1) / 2 ≤ 3 → ∀ nb : ℕ, nb < 11 → 2 ≤ nb → nb ∣ 10 →
      ∀ sa ∈ lists2 (divs α), ∀ sb ∈ lists2 (divs β), ∀ ka : ℕ, ka < 12 →
        (mk10 α β nb ka sa sb).JumpOK10 := by
  decide +kernel

/-- For `n = 10`, `δ ≤ 3` and the order `1`, the jump `μ - 10` is divisible by `5`. -/
theorem dvd_jump_10 (hM : M.Valid) (hn : M.n = 10) (hδ : M.delta ≤ 3) (hp : M.p = 1) :
    5 ∣ M.mu - 10 := by
  obtain ⟨ka, hka, hdb, hsa, hsb⟩ := hM.shape
  obtain ⟨hα, hβ⟩ := hM.bounds hδ (A := 4) (B := 9) (by omega) (by omega)
  obtain ⟨α, β, n, nb, db, sa, sb⟩ := M
  obtain ⟨h2, hlt, hcop, hnb, hdvd, -⟩ := id hM
  dsimp only at *
  subst hn hdb
  have := Nat.le_of_dvd (by omega) hdvd
  exact jump_check_10 α hα β hβ h2 hlt hcop hδ nb (by omega) hnb hdvd sa hsa sb hsb ka (by omega)
    hM hp

end Model

/-- Lemma 7.1 of paper III, the branches with two characteristic pairs: the semigroup
`⟨a₁ a₂, b₁ a₂, γ⟩` has `2δ = (a₁ - 1) b₁ a₂ + (a₂ - 1) γ - a₁ a₂ + 1`, and `δ ≤ 13` only for
`⟨4, 6, γ⟩` with `γ = 13, 15, …, 23`. The inequality is written without subtraction of
`a₁ a₂`. -/
theorem two_pairs (a₁ b₁ a₂ γ : ℕ) (h₁ : 2 ≤ a₁) (h₂ : a₁ < b₁) (h₃ : Nat.Coprime a₁ b₁)
    (h₄ : 2 ≤ a₂) (h₅ : a₁ * b₁ * a₂ < γ) (h₆ : Nat.Coprime γ a₂)
    (hδ : (a₁ - 1) * b₁ * a₂ + (a₂ - 1) * γ + 1 ≤ 26 + a₁ * a₂) :
    a₁ = 2 ∧ b₁ = 3 ∧ a₂ = 2 ∧ γ ∈ ({13, 15, 17, 19, 21, 23} : Finset ℕ) := by
  obtain ⟨c₁, rfl⟩ : ∃ c, a₁ = c + 1 := ⟨a₁ - 1, by omega⟩
  obtain ⟨c₂, rfl⟩ : ∃ c, a₂ = c + 1 := ⟨a₂ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hδ
  have hγ : γ ≤ c₂ * γ := Nat.le_mul_of_pos_left γ (by omega)
  have key : (c₁ + 1) * b₁ * (c₂ + 1) + c₁ * b₁ * (c₂ + 1) < 26 + (c₁ + 1) * (c₂ + 1) := by omega
  rw [Nat.mul_right_comm (c₁ + 1) b₁ (c₂ + 1)] at key
  have hP₁ : (c₁ + 1) * 2 ≤ (c₁ + 1) * (c₂ + 1) := Nat.mul_le_mul_left _ (by omega)
  have hP₂ : 2 * (c₂ + 1) ≤ (c₁ + 1) * (c₂ + 1) := Nat.mul_le_mul_right _ (by omega)
  have hPb : (c₁ + 1) * (c₂ + 1) * 3 ≤ (c₁ + 1) * (c₂ + 1) * b₁ := Nat.mul_le_mul_left _ (by omega)
  have hPb' : 4 * b₁ ≤ (c₁ + 1) * (c₂ + 1) * b₁ := Nat.mul_le_mul_right _ (by omega)
  have hb : b₁ < 10 := by omega
  have hc₁ : c₁ < 6 := by omega
  have hc₂ : c₂ < 6 := by omega
  clear hP₁ hP₂ hPb hPb' key
  interval_cases c₁ <;> interval_cases c₂ <;> interval_cases b₁ <;> try omega
  all_goals first
    | exact absurd h₃ (by decide)
    | refine ⟨rfl, rfl, rfl, ?_⟩
      have : γ ≤ 23 := by omega
      interval_cases γ <;> first | decide | exact absurd h₆ (by decide)

/-! ### Numerical semigroups with three generators -/

/-- `k` is in the semigroup `⟨x, y, z⟩`, in a form with bounded quantifiers: `k = a x + b y + c z`
with `a ≤ k / x` and `b ≤ k / y`. -/
def Rep (x y z k : ℕ) : Prop :=
  ∃ a : ℕ, a < k / x + 1 ∧ ∃ b : ℕ, b < k / y + 1 ∧ a * x + b * y ≤ k ∧ z ∣ k - (a * x + b * y)

instance (x y z : ℕ) : DecidablePred (Rep x y z) := fun k => by unfold Rep; infer_instance

/-- The semigroup `⟨x, y, z⟩` consists of the sums `a x + b y + c z`. -/
theorem mem_closure_three {x y z k : ℕ} :
    k ∈ AddSubmonoid.closure ({x, y, z} : Set ℕ) ↔ ∃ a b c : ℕ, a * x + b * y + c * z = k := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem k hk =>
      rcases hk with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by omega⟩
      · exact ⟨0, 1, 0, by omega⟩
      · exact ⟨0, 0, 1, by omega⟩
    | zero => exact ⟨0, 0, 0, by omega⟩
    | add k l _ _ hk hl =>
      obtain ⟨a, b, c, rfl⟩ := hk
      obtain ⟨a', b', c', rfl⟩ := hl
      exact ⟨a + a', b + b', c + c', by simp only [Nat.add_mul]; omega⟩
  · rintro ⟨a, b, c, rfl⟩
    have hmem : ∀ w ∈ ({x, y, z} : Set ℕ), ∀ m : ℕ,
        m * w ∈ AddSubmonoid.closure ({x, y, z} : Set ℕ) := fun w hw m => by
      simpa using AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure hw) m
    exact add_mem (add_mem (hmem x (by simp) a) (hmem y (by simp) b)) (hmem z (by simp) c)

/-- `Rep` is membership in `⟨x, y, z⟩`. -/
theorem rep_iff {x y z k : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Rep x y z k ↔ ∃ a b c : ℕ, a * x + b * y + c * z = k := by
  constructor
  · rintro ⟨a, -, b, -, hle, c, hc⟩
    exact ⟨a, b, c, by rw [Nat.mul_comm c z, ← hc]; omega⟩
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨a, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hx).2 (by omega)), b,
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hy).2 (by omega)), by omega, c, ?_⟩
    rw [show a * x + b * y + c * z - (a * x + b * y) = z * c by rw [Nat.mul_comm z c]; omega]

/-- Above a conductor `C`: if `C, C + 1, …, C + z - 1` are in `⟨x, y, z⟩`, so is every `k ≥ C`. -/
theorem rep_of_le {x y z C : ℕ} (hz : 0 < z)
    (hC : ∀ i < z, ∃ a b c : ℕ, a * x + b * y + c * z = C + i) :
    ∀ k, C ≤ k → ∃ a b c : ℕ, a * x + b * y + c * z = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h : k < C + z
    · obtain ⟨a, b, c, h'⟩ := hC (k - C) (by omega)
      exact ⟨a, b, c, by omega⟩
    · obtain ⟨a, b, c, h'⟩ := ih (k - z) (by omega) (by omega)
      exact ⟨a, b, c + 1, by rw [Nat.add_mul]; omega⟩

/-- The number of gaps of `⟨x, y, z⟩` is the number of the non-representable `k < C`, if the
`z` numbers from `C` on are representable. -/
theorem ncard_gaps {x y z C : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hC : ∀ i : ℕ, i < z → Rep x y z (C + i)) :
    {k : ℕ | k ∉ AddSubmonoid.closure ({x, y, z} : Set ℕ)}.ncard =
      ((Finset.range C).filter fun k => ¬ Rep x y z k).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range, mem_closure_three,
    rep_iff hx hy]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hk
    exact h (rep_of_le hz (fun i hi => (rep_iff hx hy).1 (hC i hi)) k (by omega))
  · exact fun h => h.2

/-- The number of gaps of `⟨8, 12, 7⟩`. -/
theorem ncard_gaps_8_12_7 :
    {k : ℕ | k ∉ AddSubmonoid.closure ({8, 12, 7} : Set ℕ)}.ncard = 13 := by
  rw [ncard_gaps (C := 26) (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-- The number of gaps of `⟨6, 9, 5⟩`. -/
theorem ncard_gaps_6_9_5 :
    {k : ℕ | k ∉ AddSubmonoid.closure ({6, 9, 5} : Set ℕ)}.ncard = 7 := by
  rw [ncard_gaps (C := 14) (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-- The number of gaps of `⟨4, 6, 3⟩`. -/
theorem ncard_gaps_4_6_3 :
    {k : ℕ | k ∉ AddSubmonoid.closure ({4, 6, 3} : Set ℕ)}.ncard = 3 := by
  rw [ncard_gaps (C := 6) (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-- The number of gaps of `⟨16, 12, 23⟩`, the semigroup of the data `𝔖(1)`. -/
theorem ncard_gaps_16_12_23 :
    {k : ℕ | k ∉ AddSubmonoid.closure ({16, 12, 23} : Set ℕ)}.ncard = 45 := by
  rw [ncard_gaps (C := 90) (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-- A point of `R` whose branch is singular: a branch with one characteristic pair carries a
local model; for a branch with at least two characteristic pairs only `δ`, the local degree and
the order are kept. -/
inductive Branch
  | cusp (M : Model)
  | multi (δ μ p : ℕ)

namespace Branch

/-- The `δ`-invariant of the branch. -/
def delta : Branch → ℕ
  | cusp M => M.delta
  | multi δ _ _ => δ

/-- The local degree at the point. -/
def mu : Branch → ℕ
  | cusp M => M.mu
  | multi _ μ _ => μ

/-- The order of the first homology group of the link of the point. -/
def p : Branch → ℕ
  | cusp M => M.p
  | multi _ _ p => p

/-- The conditions on one point for the ramification index `n`: a valid model for a cusp
(Lemma 6.2 (b)); for a branch with at least two characteristic pairs, `δ ≥ 8`
(Lemma 7.1), `μ ≥ n`, and `μ ≤ 12` if `n = 5` (Lemma 7.2). -/
def Admissible (n : ℕ) : Branch → Prop
  | cusp M => M.Valid ∧ M.n = n
  | multi δ μ _ => 8 ≤ δ ∧ n ≤ μ ∧ (n = 5 → μ ≤ 12)

end Branch

/-- The points of `R` with a singular branch, for the data `(N, n, d_H)` (`dH` is the invariant
`d_H` of (Cpt)) and a semigroup with `G` gaps, under the conditions of Lemma 5.1. -/
structure Config (N n dH G : ℕ) where
  pts : List Branch
  admissible : ∀ b ∈ pts, b.Admissible n
  /-- Lemma 5.1 (a): the jumps add up to the budget. -/
  budget : (pts.map fun b => b.mu - n).sum = N - 1 - n
  /-- Lemma 5.1 (b): the `δ`-invariants add up to at most the number of gaps. -/
  gaps : (pts.map Branch.delta).sum ≤ G
  /-- Lemma 5.1 (c) with Lemma 6.2 (a): one point has the order `d_H` and the others the
  order `1` (if `d_H = 1`, every point has the order `1`). -/
  orders : (∀ b ∈ pts, b.p = 1 ∨ b.p = dH) ∧ (1 < dH → (pts.filter (·.p = dH)).length = 1)

/-! ### Sums over the points -/

/-- A term of a sum over the points is at most the sum. -/
theorem le_sum_map {l : List Branch} {f : Branch → ℕ} {b : Branch} (h : b ∈ l) :
    f b ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

/-- If `f ≤ g` on every point, up to `1` at the points of order `d_H`, then the sums satisfy
`∑ f ≤ ∑ g + #{points of order d_H}`. -/
theorem sum_le_sum_add {l : List Branch} {f g : Branch → ℕ} {dH : ℕ}
    (h : ∀ b ∈ l, f b ≤ g b + if b.p = dH then 1 else 0) :
    (l.map f).sum ≤ (l.map g).sum + (l.filter (·.p = dH)).length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := h c (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    split_ifs at hc ⊢ <;> simp_all <;> omega

/-- If `d` divides `f` at every point, it divides the sum. -/
theorem dvd_sum_map {l : List Branch} {f : Branch → ℕ} {d : ℕ} (h : ∀ b ∈ l, d ∣ f b) :
    d ∣ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.dvd_add (h c (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- For `n = 5`, an admissible point with `δ ≤ 13` has the jump `μ - 5` at most `δ`, plus one if
its order is not `1` (`table_jump`; a branch with two pairs has `μ - 5 ≤ 7 < 8 ≤ δ`). -/
theorem jump_le_5 {b : Branch} (hb : b.Admissible 5) (hδ : b.delta ≤ 13) :
    b.mu - 5 ≤ b.delta + if b.p = 1 then 0 else 1 := by
  cases b with
  | cusp M =>
    obtain ⟨hV, hn⟩ := hb
    exact Model.table_jump _ (M.mem_table hV hn hδ)
  | multi δ μ p =>
    obtain ⟨h8, -, h12⟩ := hb
    have := h12 rfl
    simp only [Branch.mu, Branch.delta]
    split_ifs <;> omega

/-- The data `(N, 5, d_H)` with `d_H > 1` and a semigroup with `G ≤ 13` gaps are excluded if the
budget exceeds `G + 1`. -/
theorem isEmpty_config_5 {N dH G : ℕ} (hdH : 1 < dH) (hG : G ≤ 13) (hN : G + 1 < N - 1 - 5) :
    IsEmpty (Config N 5 dH G) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨pts, hadm, hbud, hgaps, hord, hone⟩ := c
  have key : (pts.map fun b => b.mu - 5).sum ≤
      (pts.map Branch.delta).sum + (pts.filter (·.p = dH)).length := by
    apply sum_le_sum_add
    intro b hb
    have h1 := jump_le_5 (hadm b hb) ((le_sum_map hb).trans (hgaps.trans hG))
    rcases hord b hb with h | h <;> rw [h] at h1 ⊢ <;> split_ifs at h1 ⊢ <;> omega
  have := hone hdH
  omega

/-- The data `(21, 5, 2, ⟨8, 12, 7⟩)` are excluded. -/
theorem isEmpty_config_21 : IsEmpty (Config 21 5 2 13) := by
  exact isEmpty_config_5 (by omega) (by omega) (by omega)

/-- The data `(16, 5, 3, ⟨6, 9, 5⟩)` are excluded. -/
theorem isEmpty_config_16 : IsEmpty (Config 16 5 3 7) := by
  exact isEmpty_config_5 (by omega) (by omega) (by omega)

/-- The data `(22, 10, 1, ⟨4, 6, 3⟩)` are excluded. -/
theorem isEmpty_config_22 : IsEmpty (Config 22 10 1 3) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨pts, hadm, hbud, hgaps, hord, -⟩ := c
  have h5 : 5 ∣ (pts.map fun b => b.mu - 10).sum := by
    apply dvd_sum_map
    intro b hb
    have hδ := (le_sum_map (f := Branch.delta) hb).trans hgaps
    have hp : b.p = 1 := by rcases hord b hb with h | h <;> exact h
    cases b with
    | cusp M =>
      obtain ⟨hV, hn⟩ := hadm _ hb
      exact M.dvd_jump_10 hV hn hδ hp
    | multi δ μ p =>
      obtain ⟨h8, -⟩ := hadm _ hb
      simp only [Branch.delta] at hδ
      omega
  rw [hbud] at h5
  omega

/-- The hypotheses are satisfiable: the data `𝔖(1) = (9, 2, 1, ⟨16, 12, 23⟩)` admit a
configuration. -/
theorem nonempty_config_S1 : Nonempty (Config 9 2 1 45) := by
  refine ⟨⟨List.replicate 6 (.cusp ⟨2, 3, 2, 2, 3, [1], []⟩), ?_, by decide, by decide, by decide⟩⟩
  intro b hb
  rw [List.eq_of_mem_replicate hb]
  exact ⟨by decide, rfl⟩

end PlaneJacobian.Orevkov.LocalModels
