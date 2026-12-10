module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PlaneJacobian.Orevkov.ForestMatrix
public import PlaneJacobian.Orevkov.ForestRelabel
public import PlaneJacobian.Orevkov.Reduced

/-!
# The divisor of fiber type in the contracted boundary

Section 4 of paper IV finds in the boundary of the contracted compactification
an effective divisor `G` with `G · E = 0` for every component `E` of its support:
`G = w₁^* + d̃₂ D̃^*` under `(1a)`, `(1b)` (item (b) of Theorem 4.9) and `G = U^* + d̃₂ D̃^*`
with `U = w₂` under `(2a)`, `(2b)` (item (a) of Theorem 4.11). Here `u^*` is the divisor
supported on the boundary with `u^* · w = δ_{uw}`. This file computes the coefficients of `G` at
every component, for every tree of the shape of `ReducedTree` that satisfies the hypotheses.

The tree `A − L̃₁ − B − L̃₂ − Λ − D̃ − H`, `L̃₂ − C` is a *spider*: the centre `L̃₂` with three
arms, listed from `L̃₂` outwards,

  arm `0` = `B ++ [b₁] ++ A`,  arm `1` = `C`,  arm `2` = `Λ ++ [bD] ++ H`.

The matrix of the spider (`spiderMat`) is written out entry by entry. Its determinant is the
determinant `ReducedTree.det` of `PlaneJacobian.Orevkov.Reduced` (`ReducedTree.det_mat`). The
divisor `u^*` is the column `u` of the adjugate (`dualVec`). When the determinant is `-1`, this is
the only vector with `u^* · w = δ_{uw}` (`mulVec_dualVec`, `eq_dualVec`).

## Main definitions

* `spiderMat b arms`: minus the intersection matrix of a spider.
* `dualVec M u`: the column `u` of the adjugate of `M`.
* `ReducedTree.gCoeff head`: the coefficients of `G`, by an explicit formula.

## Main results

* `ReducedTree.pencilOne_G`: item (b) of Theorem 4.9, except the positivity:
  `w₁^* + d̃₂ D̃^* = gCoeff (B ++ [b₁])`.
* `ReducedTree.pencilOne_G_support`: its coefficient is `0` on `A`, `D̃`, `H`, `1` at `L̃₁`, and
  positive at the other components.
* `ReducedTree.pencilTwo_G`: item (a) of Theorem 4.11, except the positivity:
  `w₂^* + d̃₂ D̃^* = gCoeff (B ++ [b₁, 2])`.
* `ReducedTree.pencilTwo_G_support`: its coefficient is `0` on `w₂, …, w_s`, `D̃`, `H`, `1` at
  `w₁`, `2` at `L̃₁`, `d_Λ d̃₂` at `L̃₂`, and positive at the other components; moreover
  `b₁ = 1` and `B` is not empty (the part of item (c) of Theorem 4.11 about the tree).

The positivity is proved here from the weights alone. Paper IV derives it from a lemma on chains
(Lemma 4.3).

## Implementation notes

`det_spiderMat` relabels the vertices of the arms as those of the forest `spiderForest arms`
(`Forest.Models` in `PlaneJacobian.Orevkov.ForestRelabel`) and expands at the centre
(`det_bordered`). The equality of `pencilOne_G` and `pencilTwo_G` is proved row by row: the vector
`gCoeff head` satisfies `-(mat *ᵥ gCoeff head) = δ_U + d̃₂ δ_D̃`, where `U` is the first vertex
after `head` (`neg_mat_mulVec_gCoeff`), from two facts about the tree, `det head = d_Λ d̃₂`
(`chainDet_head_one`, `chainDet_head_two`) and the equation at the centre (`centre_eq`); since
`det mat = -1`, the solution is unique (`eq_adjugate_mulVec`).
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

/-! ### Spiders -/

/-- The vertices of a spider with the arms `arms`: the centre `none`, and `some ⟨i, j⟩`, the vertex
`j` of the arm `i`, counted from the centre (`j = 0` is the neighbour of the centre). -/
abbrev SpiderVert {k : ℕ} (arms : Fin k → List ℤ) : Type :=
  Option (Σ i : Fin k, Fin (arms i).length)

/-- Minus the intersection matrix of the spider whose centre has self-intersection `-b` and whose
arms are the chains `arms i`, listed from the centre outwards as minus self-intersection numbers.
Each arm is joined to the centre by its vertex `0`. -/
def spiderMat {k : ℕ} (b : ℤ) (arms : Fin k → List ℤ) :
    Matrix (SpiderVert arms) (SpiderVert arms) ℤ :=
  Matrix.of fun u v =>
    match u, v with
    | none, none => b
    | none, some ⟨_, j⟩ => if (j : ℕ) = 0 then -1 else 0
    | some ⟨_, j⟩, none => if (j : ℕ) = 0 then -1 else 0
    | some ⟨i, j⟩, some ⟨i', j'⟩ =>
      if i = i' then
        if (j : ℕ) = j' then (arms i)[j] else if (j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j then -1 else 0
      else 0

/-- The arms of a spider as a forest: the chains `arms 0`, …, `arms (k - 1)`. -/
def spiderForest : {k : ℕ} → (Fin k → List ℤ) → Forest
  | 0, _ => .nil
  | _ + 1, arms => Forest.append (Forest.ofChain (arms 0)) (spiderForest fun i => arms i.succ)

/-- The block of `spiderMat` at the vertices of the arms (it does not depend on the centre). -/
def armsMat {k : ℕ} (arms : Fin k → List ℤ) :
    Matrix (Σ i : Fin k, Fin (arms i).length) (Σ i : Fin k, Fin (arms i).length) ℤ :=
  fun u v => spiderMat 0 arms (some u) (some v)

/-- The row of `spiderMat` at the centre, restricted to the vertices of the arms. -/
def armsRoot {k : ℕ} (arms : Fin k → List ℤ) : (Σ i : Fin k, Fin (arms i).length) → ℤ :=
  fun u => spiderMat 0 arms none (some u)

/-- The vertices of the arms of a spider with `k + 1` arms: those of the arm `0`, and those of
the other arms. -/
def sigmaFinSuccEquiv {k : ℕ} (arms : Fin (k + 1) → List ℤ) :
    (Σ i : Fin (k + 1), Fin (arms i).length) ≃
      Fin (arms 0).length ⊕ Σ i : Fin k, Fin (arms i.succ).length where
  toFun p := Fin.cases (motive := fun i => Fin (arms i).length → _) (fun j => Sum.inl j)
    (fun i j => Sum.inr ⟨i, j⟩) p.1 p.2
  invFun := Sum.elim (fun j => ⟨0, j⟩) (fun p => ⟨p.1.succ, p.2⟩)
  left_inv := by
    rintro ⟨i, j⟩
    induction i using Fin.cases <;> rfl
  right_inv := by
    rintro (j | ⟨i, j⟩) <;> rfl

/-- The arms of a spider, relabelled, are the forest `spiderForest arms`. -/
theorem models_spiderForest :
    ∀ {k : ℕ} (arms : Fin k → List ℤ),
      Forest.Models (spiderForest arms) (armsMat arms) (armsRoot arms)
  | 0, arms => by
    have : IsEmpty (Σ i : Fin 0, Fin (arms i).length) := ⟨fun p => p.1.elim0⟩
    have : IsEmpty (Forest.Vert (spiderForest arms)) := inferInstanceAs (IsEmpty Empty)
    exact ⟨Equiv.equivOfIsEmpty _ _, by ext i; exact isEmptyElim i,
      by ext i; exact isEmptyElim i⟩
  | k + 1, arms => by
    have h := ((Forest.models_ofChain (arms 0)).append
      (models_spiderForest fun i => arms i.succ)).reindex (sigmaFinSuccEquiv arms)
    change Forest.Models (Forest.append _ _) _ _
    convert h using 1
    · ext ⟨i, j⟩ ⟨i', j'⟩
      induction i using Fin.cases <;> induction i' using Fin.cases <;>
        simp [armsMat, spiderMat, chainMat, sigmaFinSuccEquiv, Fin.succ_ne_zero,
          eq_comm (a := (0 : Fin _))]
    · ext ⟨i, j⟩
      induction i using Fin.cases <;> simp [armsRoot, spiderMat, chainRoot, sigmaFinSuccEquiv]

/-- The vertices of a spider: the centre, and those of the arms. -/
def spiderEquiv {k : ℕ} (arms : Fin k → List ℤ) :
    SpiderVert arms ≃ Unit ⊕ Σ i : Fin k, Fin (arms i).length where
  toFun
    | none => Sum.inl ()
    | some u => Sum.inr u
  invFun := Sum.elim (fun _ => none) some
  left_inv := by rintro (_ | u) <;> rfl
  right_inv := by rintro (_ | u) <;> rfl

/-- The determinant of the spider is that of the tree whose root `b` has the arms as branches. -/
theorem det_spiderMat {k : ℕ} (b : ℤ) (arms : Fin k → List ℤ) :
    (spiderMat b arms).det = Forest.treeDet b (spiderForest arms) := by
  have hM : spiderMat b arms = (fromBlocks (of fun _ _ => b) (of fun _ => armsRoot arms)
      (of fun v _ => armsRoot arms v) (armsMat arms)).submatrix (spiderEquiv arms)
        (spiderEquiv arms) := by
    ext (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) <;> rfl
  rw [hM, det_submatrix_equiv_self, det_bordered, (models_spiderForest arms).det,
    (models_spiderForest arms).del]
  rfl

/-! ### Dual divisors -/

/-- The column `u` of the adjugate of `M`. If `M` is minus the intersection matrix of a tree of
determinant `-1`, this is the divisor `u^*` with `u^* · w = δ_{uw}` (`mulVec_dualVec`). -/
def dualVec {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ) (u : V) : V → ℤ :=
  M.adjugate *ᵥ Pi.single u 1

/-- `u^* · w = δ_{uw}`: the intersection matrix is `-M`. -/
theorem mulVec_dualVec {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℤ}
    (h : M.det = -1) (u : V) : -(M *ᵥ dualVec M u) = Pi.single u 1 := by
  rw [dualVec, mulVec_mulVec, mul_adjugate, h, neg_smul, one_smul, neg_mulVec, one_mulVec, neg_neg]

/-- If `det M = -1`, the solution of `-(M *ᵥ g) = c` is `adjugate M *ᵥ c`. -/
theorem eq_adjugate_mulVec {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℤ}
    (h : M.det = -1) {g c : V → ℤ} (hg : -(M *ᵥ g) = c) : g = M.adjugate *ᵥ c := by
  subst hg
  rw [mulVec_neg, mulVec_mulVec, adjugate_mul, h, neg_smul, one_smul, neg_mulVec, one_mulVec,
    neg_neg]

/-- `u^*` is the only vector with `u^* · w = δ_{uw}`. -/
theorem eq_dualVec {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℤ}
    (h : M.det = -1) (u : V) {g : V → ℤ} (hg : -(M *ᵥ g) = Pi.single u 1) : g = dualVec M u :=
  eq_adjugate_mulVec h hg

/-! ### The rows of the spider matrix -/

/-- A row of a tridiagonal matrix, as a sum over `range n`. -/
theorem sum_range_tri (n j : ℕ) (hj : j < n) (a : ℤ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range n, (if j = k then a else if j + 1 = k ∨ k + 1 = j then -1 else 0) * f k =
      a * f j - (if 0 < j then f (j - 1) else 0) - (if j + 1 < n then f (j + 1) else 0) := by
  have h : ∀ k, (if j = k then a else if j + 1 = k ∨ k + 1 = j then -1 else 0) * f k =
      (if j = k then a * f k else 0) - (if j + 1 = k then f k else 0) -
        (if k + 1 = j then f k else 0) := by
    intro k
    split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_range, ite_eq_left hj]
  rcases j with _ | j
  · simp
  · simp [Finset.sum_ite_eq', Nat.lt_of_succ_lt hj]
    ring

/-- The row of the spider matrix at a vertex of an arm. The vector `g` is given along the arm `i`
by `ν i`, shifted by one: `ν i 0` is the value at the centre, `ν i (j + 1)` that at the vertex `j`.
-/
theorem spiderMat_mulVec_some {k : ℕ} (b : ℤ) (arms : Fin k → List ℤ) (ν : Fin k → ℕ → ℤ)
    (g : SpiderVert arms → ℤ) (hc : ∀ i, ν i 0 = g none)
    (ha : ∀ i j, g (some ⟨i, j⟩) = ν i (j + 1)) (i : Fin k) (j : Fin (arms i).length) :
    (spiderMat b arms *ᵥ g) (some ⟨i, j⟩) = (arms i)[(j : ℕ)] * ν i (j + 1) - ν i j -
      (if (j : ℕ) + 1 < (arms i).length then ν i (j + 2) else 0) := by
  rw [mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sigma, Finset.sum_eq_single i]
  · have hs := Fin.sum_univ_eq_sum_range (fun j' => (if (j : ℕ) = j' then (arms i)[(j : ℕ)] else
      if (j : ℕ) + 1 = j' ∨ j' + 1 = (j : ℕ) then -1 else 0) * ν i (j' + 1)) (arms i).length
    simp only [spiderMat, of_apply, ite_true, ha, Fin.getElem_fin] at hs ⊢
    rw [hs, sum_range_tri _ _ j.isLt, ← hc i]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · simp [h0]
      ring
    · simp only [h0, ite_true, Nat.ne_of_gt h0, ite_false, Nat.sub_add_cancel h0]
      ring
  · intro i' _ hi'
    simp [spiderMat, Ne.symm hi']
  · simp

/-- The row of the spider matrix at the centre. -/
theorem spiderMat_mulVec_none {k : ℕ} (b : ℤ) (arms : Fin k → List ℤ) (ν : Fin k → ℕ → ℤ)
    (g : SpiderVert arms → ℤ) (ha : ∀ i j, g (some ⟨i, j⟩) = ν i (j + 1)) :
    (spiderMat b arms *ᵥ g) none =
      b * g none - ∑ i, (if 0 < (arms i).length then ν i 1 else 0) := by
  rw [mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sigma, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := Fin.sum_univ_eq_sum_range
    (fun j' => (if j' = 0 then -1 else 0) * ν i (j' + 1)) (arms i).length
  simp only [spiderMat, of_apply, ha] at hs ⊢
  rw [hs]
  simp only [ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, zero_add]
  split_ifs <;> simp

/-- The coefficient of `G` along an arm, shifted by one as in `spiderMat_mulVec_some`: `c` times
the determinant of the part of `head` beyond the vertex `j - 1`, and `0` beyond `head`. -/
def armCoeff (head : List ℤ) (c : ℤ) (j : ℕ) : ℤ :=
  if j ≤ head.length then c * chainDet (head.drop j) else 0

/-- Along an arm `head ++ rest`, `armCoeff head c` satisfies the equation of the arm at every
vertex except the first vertex of `rest`, where it gives `-c`. -/
theorem armCoeff_row (l head rest : List ℤ) (hl : l = head ++ rest) (c : ℤ) (j : ℕ)
    (hj : j < l.length) :
    l[j] * armCoeff head c (j + 1) - armCoeff head c j -
        (if j + 1 < l.length then armCoeff head c (j + 2) else 0) =
      if j = head.length then -c else 0 := by
  subst hl
  rcases lt_trichotomy (j + 1) head.length with h | h | h
  · have hr := chainDet_drop_recurrence head j h
    rw [List.getElem_append_left (by omega)]
    simp only [armCoeff, ite_eq_left (show j + 1 ≤ head.length by omega),
      ite_eq_left (show j ≤ head.length by omega), ite_eq_left (show j + 2 ≤ head.length by omega),
      ite_eq_right (show j ≠ head.length by omega),
      ite_eq_left (show j + 1 < (head ++ rest).length by simp; omega)]
    linear_combination (-c) * hr
  · have hr := chainDet_drop_last head j h
    rw [List.getElem_append_left (by omega)]
    simp only [armCoeff, ite_eq_left (show j + 1 ≤ head.length by omega),
      ite_eq_left (show j ≤ head.length by omega),
      ite_eq_right (show ¬ j + 2 ≤ head.length by omega),
      ite_eq_right (show j ≠ head.length by omega), ite_self]
    linear_combination (-c) * hr
  · simp only [armCoeff, ite_eq_right (show ¬ j + 1 ≤ head.length by omega),
      ite_eq_right (show ¬ j + 2 ≤ head.length by omega), ite_self]
    rcases Nat.lt_or_ge head.length j with h' | h'
    · simp [Nat.not_le.2 h', Nat.ne_of_gt h']
    · have : j = head.length := by omega
      subst this
      simp

/-- The value of `armCoeff` at the vertex `0` of an arm, as it enters the row of the centre. -/
theorem armCoeff_one (l head rest : List ℤ) (hl : l = head ++ rest) (c : ℤ) :
    (if 0 < l.length then armCoeff head c 1 else 0) = c * tailDet head := by
  subst hl
  cases head with
  | nil => simp [armCoeff]
  | cons h hs => simp [armCoeff]

/-! ### Positivity along a chain -/

/-- A chain with all weights `≥ 2` followed by a `(-1)`-curve has positive determinant. -/
theorem chainDet_append_one_pos {l : List ℤ} (hl : ∀ b ∈ l, 2 ≤ b) : 0 < chainDet (l ++ [1]) := by
  have hr : ∀ b ∈ l.reverse, 2 ≤ b := fun b hb => hl b (List.mem_reverse.1 hb)
  have h := (tailDet_bounds hr).2
  rw [chainDet_reverse] at h
  rw [chainDet_append_eq_mul, chainProd_zero_zero, chainProd_zero_one_eq]
  simp only [tailDet_cons, chainDet_nil, chainDet_singleton]
  linarith

/-- Adding vertices of weight `≥ 2` in front of a chain `r` whose tail has positive determinant:
the pair `(chainDet, tailDet)` stays in the set `{u > 0, v > 0} ∪ {u ≤ 0, u < v}`, and once the
determinant of a part `l.drop j ++ r` is `≤ 0`, the pair stays in the second set. -/
theorem chainDet_append_invariant {r : List ℤ} (hr : 0 < tailDet r) :
    ∀ {l : List ℤ}, (∀ b ∈ l, 2 ≤ b) →
      ((0 < chainDet (l ++ r) ∧ 0 < tailDet (l ++ r)) ∨
        (chainDet (l ++ r) ≤ 0 ∧ chainDet (l ++ r) < tailDet (l ++ r))) ∧
      ∀ j ≤ l.length, chainDet (l.drop j ++ r) ≤ 0 →
        chainDet (l ++ r) ≤ 0 ∧ chainDet (l ++ r) < tailDet (l ++ r)
  | [], _ => by
    simp only [List.nil_append, List.length_nil, Nat.le_zero, List.drop_nil]
    refine ⟨?_, ?_⟩
    · by_cases h : 0 < chainDet r
      · exact Or.inl ⟨h, hr⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro j rfl h
      exact ⟨h, by omega⟩
  | b :: l, hl => by
    obtain ⟨hJ, hab⟩ := chainDet_append_invariant hr (l := l)
      (fun c hc => hl c (List.mem_cons_of_mem b hc))
    have hb := hl b List.mem_cons_self
    have step : chainDet (l ++ r) ≤ 0 → chainDet (l ++ r) < tailDet (l ++ r) →
        b * chainDet (l ++ r) - tailDet (l ++ r) ≤ 0 ∧
          b * chainDet (l ++ r) - tailDet (l ++ r) < chainDet (l ++ r) :=
      fun h1 h2 => ⟨by nlinarith, by nlinarith⟩
    simp only [List.cons_append, chainDet_cons, tailDet_cons]
    refine ⟨?_, ?_⟩
    · rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases h : 0 < b * chainDet (l ++ r) - tailDet (l ++ r)
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr (step h1 h2)
    · intro j hj h
      cases j with
      | zero =>
        simp only [List.drop_zero, List.cons_append, chainDet_cons] at h
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h, by omega⟩
        · exact step h1 h2
      | succ j =>
        simp only [List.drop_succ_cons, List.length_cons] at h hj
        obtain ⟨h1, h2⟩ := hab j (by omega) h
        exact step h1 h2

/-- If a chain `l` with all weights `≥ 2`, followed by a chain `r` whose tail has positive
determinant, has positive determinant, so has every part `l.drop j ++ r`. -/
theorem chainDet_drop_append_pos {r : List ℤ} (hr : 0 < tailDet r) {l : List ℤ}
    (hl : ∀ b ∈ l, 2 ≤ b) (hpos : 0 < chainDet (l ++ r)) (j : ℕ) (hj : j ≤ l.length) :
    0 < chainDet (l.drop j ++ r) := by
  by_contra h
  have := ((chainDet_append_invariant hr hl).2 j hj (by omega)).1
  omega

namespace ReducedTree

variable (t : ReducedTree)

/-! ### The contracted boundary as a spider -/

/-- The three arms at `L̃₂`, listed from `L̃₂` outwards: `B`, `L̃₁`, `A`; `C`; `Λ`, `D̃`, `H`. -/
def arm : Fin 3 → List ℤ := ![t.B ++ t.b₁ :: t.A, t.C, t.L ++ t.bD :: t.H]

/-- The components of the contracted boundary. -/
abbrev Vtx : Type := SpiderVert t.arm

/-- Minus the intersection matrix of the contracted boundary. -/
def mat : Matrix t.Vtx t.Vtx ℤ := spiderMat t.b₂ t.arm

/-- The vertex `i` of `B`, counted from `L̃₂`. -/
def vB (i : Fin t.B.length) : t.Vtx := some ⟨0, ⟨i, by simp [arm]; omega⟩⟩

/-- `L̃₁`. -/
def vL₁ : t.Vtx := some ⟨0, ⟨t.B.length, by simp [arm]⟩⟩

/-- The vertex `w_{i+1}` of `A`, counted from `L̃₁`. -/
def vA (i : Fin t.A.length) : t.Vtx := some ⟨0, ⟨t.B.length + 1 + i, by simp [arm]; omega⟩⟩

/-- The vertex `i` of `C`, counted from `L̃₂`. -/
def vC (i : Fin t.C.length) : t.Vtx := some ⟨1, ⟨i, by simp [arm]⟩⟩

/-- The vertex `i` of `Λ`, counted from `L̃₂`. -/
def vL (i : Fin t.L.length) : t.Vtx := some ⟨2, ⟨i, by simp [arm]; omega⟩⟩

/-- `D̃`. -/
def vD : t.Vtx := some ⟨2, ⟨t.L.length, by simp [arm]⟩⟩

/-- The vertex `i` of `H`, counted from `D̃`. -/
def vH (i : Fin t.H.length) : t.Vtx := some ⟨2, ⟨t.L.length + 1 + i, by simp [arm]; omega⟩⟩

/-- Every component is `L̃₂` or one of the vertices named above. -/
theorem vtx_cases (v : t.Vtx) :
    v = none ∨ (∃ i, v = t.vB i) ∨ v = t.vL₁ ∨ (∃ i, v = t.vA i) ∨ (∃ i, v = t.vC i) ∨
      (∃ i, v = t.vL i) ∨ v = t.vD ∨ ∃ i, v = t.vH i := by
  rcases v with _ | ⟨i, j⟩
  · exact Or.inl rfl
  fin_cases i
  · have hj : (j : ℕ) < t.B.length + 1 + t.A.length := by
      have := j.isLt
      simp [arm] at this
      omega
    rcases lt_trichotomy (j : ℕ) t.B.length with h | h | h
    · exact Or.inr (Or.inl ⟨⟨j, h⟩, rfl⟩)
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp [vL₁, Fin.ext_iff, h]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨j - t.B.length - 1, by omega⟩, ?_⟩)))
      simp only [vA, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff]
      omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨j, by simpa [arm] using j.isLt⟩, rfl⟩))))
  · have hj : (j : ℕ) < t.L.length + 1 + t.H.length := by
      have := j.isLt
      simp [arm] at this
      omega
    rcases lt_trichotomy (j : ℕ) t.L.length with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨j, h⟩, rfl⟩)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
      simp [vD, Fin.ext_iff, h]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨⟨j - t.L.length - 1, by omega⟩, ?_⟩))))))
      simp only [vH, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff]
      omega

/-- The matrix has the determinant of the tree. -/
theorem det_mat : t.mat.det = t.det := by
  rw [mat, det_spiderMat, ReducedTree.det, branchL₁, branchD, Forest.chainTo_ofChain,
    Forest.chainTo_ofChain]
  simp only [spiderForest, arm]
  simp only [Forest.treeDet, Forest.det_append, Forest.del_append, Forest.det_nil,
    Forest.del_nil, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  simp only [Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  ring

/-! ### The coefficients of `G` -/

/-- The coefficients of `G`. The list `head` is the part of the arm `B, L̃₁, A` in the support of
`G`: `B ++ [b₁]` in Theorem 4.9, `B ++ [b₁, 2]` (with `w₁`) in Theorem 4.11. The
coefficient is `d_Λ d̃₂` at `L̃₂`; at a vertex of `head`, the determinant of the part of `head`
beyond it; at the vertex `j` of `C`, `d_Λ` times the determinant of the part of `C` beyond it; at
the vertex `j` of `Λ`, `d̃₂` times the determinant of the part of `Λ` beyond it; and `0` at the
other vertices. Here `d_Λ = det Λ` and `d̃₂ = det C`. -/
def gCoeff (head : List ℤ) : t.Vtx → ℤ
  | none => chainDet t.L * chainDet t.C
  | some ⟨i, j⟩ =>
    if i = 0 then (if (j : ℕ) < head.length then chainDet (head.drop (j + 1)) else 0)
    else if i = 1 then chainDet t.L * chainDet (t.C.drop (j + 1))
    else if (j : ℕ) < t.L.length then chainDet t.C * chainDet (t.L.drop (j + 1)) else 0

/-! ### The equations of `G` -/

/-- The coefficients `gCoeff` along the three arms, shifted by one as in
`spiderMat_mulVec_some`. -/
def gArm (head : List ℤ) : Fin 3 → ℕ → ℤ :=
  ![armCoeff head 1, armCoeff t.C (chainDet t.L), armCoeff t.L (chainDet t.C)]

/-- `gCoeff` on the arm `B, L̃₁, A`. -/
theorem gCoeff_arm0 (head : List ℤ) (j : Fin (t.arm 0).length) :
    t.gCoeff head (some ⟨0, j⟩) =
      if (j : ℕ) < head.length then chainDet (head.drop (j + 1)) else 0 := by
  simp [gCoeff]

/-- `gCoeff` on the arm `C`. -/
theorem gCoeff_arm1 (head : List ℤ) (j : Fin (t.arm 1).length) :
    t.gCoeff head (some ⟨1, j⟩) = chainDet t.L * chainDet (t.C.drop (j + 1)) := by
  simp [gCoeff]

/-- `gCoeff` on the arm `Λ, D̃, H`. -/
theorem gCoeff_arm2 (head : List ℤ) (j : Fin (t.arm 2).length) :
    t.gCoeff head (some ⟨2, j⟩) =
      if (j : ℕ) < t.L.length then chainDet t.C * chainDet (t.L.drop (j + 1)) else 0 := by
  simp [gCoeff]

/-- `gCoeff` at the vertices of the arms is `gArm`, shifted by one. -/
theorem gCoeff_some (head : List ℤ) (i : Fin 3) (j : Fin (t.arm i).length) :
    t.gCoeff head (some ⟨i, j⟩) = t.gArm head i (j + 1) := by
  fin_cases i
  · simp [gCoeff, gArm, armCoeff]
  · have := j.isLt
    simp only [arm] at this
    simp [gCoeff, gArm, armCoeff, Nat.succ_le_of_lt (by simpa using this)]
  · simp [gCoeff, gArm, armCoeff]

/-- At `0`, every `gArm` gives the value of `gCoeff` at the centre. -/
theorem gArm_zero (head : List ℤ) (hF1 : chainDet head = chainDet t.L * chainDet t.C)
    (i : Fin 3) : t.gArm head i 0 = t.gCoeff head none := by
  fin_cases i <;> simp [gArm, armCoeff, gCoeff, hF1, mul_comm]

/-- The equations `G · E = 0` at the vertices of the spider: `-(mat *ᵥ gCoeff head)` is `1` at the
first vertex after `head` on the arm `0`, `d̃₂` at `D̃`, and `0` elsewhere. Here the arm `0` is
`head ++ rest`; the hypotheses are the determinant of `head` (at the vertex `0` of the arm) and the
equation at the centre `L̃₂`. -/
theorem neg_mat_mulVec_gCoeff (head rest : List ℤ) (harm : t.B ++ t.b₁ :: t.A = head ++ rest)
    (n : Fin (t.arm 0).length) (hn : (n : ℕ) = head.length)
    (hF1 : chainDet head = chainDet t.L * chainDet t.C)
    (hF2 : t.b₂ * (chainDet t.L * chainDet t.C) =
      tailDet head + chainDet t.L * tailDet t.C + chainDet t.C * tailDet t.L) :
    -(t.mat *ᵥ t.gCoeff head) = Pi.single (some ⟨0, n⟩) 1 + chainDet t.C • Pi.single t.vD 1 := by
  have hc := t.gArm_zero head hF1
  have ha := t.gCoeff_some head
  have h0 : t.arm 0 = head ++ rest := harm
  have h1 : t.arm 1 = t.C ++ [] := (List.append_nil _).symm
  have h2 : t.arm 2 = t.L ++ t.bD :: t.H := rfl
  have g0 : t.gArm head 0 = armCoeff head 1 := rfl
  have g1 : t.gArm head 1 = armCoeff t.C (chainDet t.L) := rfl
  have g2 : t.gArm head 2 = armCoeff t.L (chainDet t.C) := rfl
  have r0 (j : Fin (t.arm 0).length) : (-(t.mat *ᵥ t.gCoeff head)) (some ⟨0, j⟩) =
      (Pi.single (some ⟨0, n⟩) 1 + chainDet t.C • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨0, j⟩) := by
    rw [Pi.neg_apply, mat, spiderMat_mulVec_some _ _ (t.gArm head) _ hc ha, g0,
      armCoeff_row _ _ _ h0 1 j j.isLt]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, vD, smul_eq_mul]
    simp [Fin.ext_iff, hn]
    split_ifs <;> simp
  have r1 (j : Fin (t.arm 1).length) : (-(t.mat *ᵥ t.gCoeff head)) (some ⟨1, j⟩) =
      (Pi.single (some ⟨0, n⟩) 1 + chainDet t.C • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨1, j⟩) := by
    rw [Pi.neg_apply, mat, spiderMat_mulVec_some _ _ (t.gArm head) _ hc ha, g1,
      armCoeff_row _ _ _ h1 _ j j.isLt]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, vD, smul_eq_mul]
    have := j.isLt
    simp [arm] at this
    simp [Nat.ne_of_lt this]
  have r2 (j : Fin (t.arm 2).length) : (-(t.mat *ᵥ t.gCoeff head)) (some ⟨2, j⟩) =
      (Pi.single (some ⟨0, n⟩) 1 + chainDet t.C • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨2, j⟩) := by
    rw [Pi.neg_apply, mat, spiderMat_mulVec_some _ _ (t.gArm head) _ hc ha, g2,
      armCoeff_row _ _ _ h2 _ j j.isLt]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, vD, smul_eq_mul]
    simp [Fin.ext_iff]
    split_ifs <;> simp
  ext v
  rcases v with _ | ⟨i, j⟩
  · rw [Pi.neg_apply, mat, spiderMat_mulVec_none _ _ (t.gArm head) _ ha, Fin.sum_univ_three,
      g0, g1, g2, armCoeff_one _ _ _ h0, armCoeff_one _ _ _ h1, armCoeff_one _ _ _ h2]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, vD, reduceCtorEq, ite_false,
      smul_eq_mul, mul_zero, add_zero, gCoeff]
    linear_combination -hF2
  · fin_cases i
    exacts [r0 j, r1 j, r2 j]

/-- The equation at the centre `L̃₂`, from the determinant of `head` and the value of `x`. -/
theorem centre_eq (head rest : List ℤ) (harm : t.B ++ t.b₁ :: t.A = head ++ rest)
    (hT : Forest.det t.branchL₁ = 1) (hF1 : chainDet head = chainDet t.L * chainDet t.C)
    (hq : tailDet rest = t.x) :
    t.b₂ * (chainDet t.L * chainDet t.C) =
      tailDet head + chainDet t.L * tailDet t.C + chainDet t.C * tailDet t.L := by
  have hb : t.branchL₁ = Forest.ofChain (head ++ rest) := by
    rw [branchL₁, Forest.chainTo_ofChain, harm]
  obtain ⟨h00, h01, -, -⟩ := chainProd_reverse t.L
  have hxd := (Forest.detPair_chainTo t.L.reverse t.b₂
    (Forest.append t.branchL₁ (Forest.ofChain t.C))).1
  rw [← neg_neg (Forest.det _), ← x, h00, h01, chainProd_zero_zero, chainProd_one_zero, hb] at hxd
  simp only [Forest.treeDet, Forest.det_append, Forest.del_append, Forest.det_ofChain,
    Forest.del_ofChain] at hxd
  rw [hb, Forest.det_ofChain] at hT
  have e1 := chainDet_append_eq_mul head rest
  have e2 : tailDet (head ++ rest) =
      chainProd head 1 0 * chainDet rest + chainProd head 1 1 * tailDet rest := by
    rw [← chainProd_one_zero, chainProd_append, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [chainProd_zero_zero, chainProd_one_zero]
  have hdet := chainProd_det head
  rw [chainProd_zero_zero] at e1 hdet
  rw [chainProd_one_zero] at e2 hdet
  linear_combination -hxd + (-(t.b₂ * chainDet t.L * chainDet t.C) + chainDet t.L * tailDet t.C +
      tailDet t.L * chainDet t.C + tailDet head) * hT - tailDet head * e1 +
    chainDet head * e2 + tailDet rest * hdet - tailDet (head ++ rest) * hF1 + hq

/-! ### The determinant of `head` -/

/-- `F1` in the case of Theorem 4.9: `det(B, L̃₁) = d_Λ d̃₂`. -/
theorem chainDet_head_one (hT : Forest.det t.branchL₁ = 1) (hA : ∀ b ∈ t.A, 2 ≤ b)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 1)
    (hqA : tailDet t.A = t.x) :
    chainDet (t.B ++ [t.b₁]) = chainDet t.L * chainDet t.C := by
  rw [det_branchL₁, show t.B ++ t.b₁ :: t.A = (t.B ++ [t.b₁]) ++ t.A by simp,
    chainDet_append_eq_mul, chainProd_zero_zero, chainProd_concat_zero_one, hqA] at hT
  have hD := one_le_chainDet hA
  have h : chainDet t.A * (chainDet (t.B ++ [t.b₁]) - chainDet t.L * chainDet t.C) = 0 := by
    linear_combination hT + hN1
  have := (mul_eq_zero.1 h).resolve_left (by omega)
  linarith

/-- The determinant of `B, L̃₁, w₁` with `w₁` a `(-2)`-curve. -/
theorem chainDet_append_two (l : List ℤ) (b : ℤ) :
    chainDet (l ++ [b, 2]) = 2 * chainDet (l ++ [b]) - chainDet l := by
  rw [show l ++ [b, 2] = (l ++ [b]) ++ [2] by simp, chainDet_append_eq_mul, chainProd_zero_zero,
    chainProd_concat_zero_one]
  simp only [chainDet_singleton, tailDet_cons, chainDet_nil]
  ring

/-- `F1` in the case of Theorem 4.11: `det(B, L̃₁, w₁) = d_Λ d̃₂`. -/
theorem chainDet_head_two (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hT : Forest.det t.branchL₁ = 1) (hA : ∀ b ∈ t.A, 2 ≤ b)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) :
    chainDet (t.B ++ [t.b₁, 2]) = chainDet t.L * chainDet t.C := by
  have harm : t.B ++ t.b₁ :: t.A = ((t.B ++ [t.b₁]) ++ [2]) ++ (bU :: A₃) := by
    rw [hAeq]; simp
  rw [det_branchL₁, harm, chainDet_append_eq_mul, chainProd_zero_zero,
    chainProd_concat_zero_one, tailDet_cons, hN2] at hT
  have hH := chainDet_append_two t.B t.b₁
  rw [show t.B ++ [t.b₁, 2] = (t.B ++ [t.b₁]) ++ [2] by simp] at hH ⊢
  have hdD : chainDet t.A = 2 * chainDet (bU :: A₃) - t.x := by
    rw [hAeq, chainDet_cons_cons, hN2]
  have hD := one_le_chainDet hA
  have h : chainDet t.A *
      (chainDet ((t.B ++ [t.b₁]) ++ [2]) - chainDet t.L * chainDet t.C) = 0 := by
    linear_combination chainDet ((t.B ++ [t.b₁]) ++ [2]) * hdD + 2 * hT - t.x * hH + hN1
  have := (mul_eq_zero.1 h).resolve_left (by omega)
  linarith

/-- The part of item (c) of Theorem 4.11 about `L̃₁`: it is a `(-1)`-curve. -/
theorem b₁_eq_one_of_two (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) : t.b₁ = 1 := by
  have hF1 := t.chainDet_head_two bU A₃ hAeq hT hA hN1 hN2
  have hBr : ∀ b ∈ t.B.reverse, 2 ≤ b := fun b hb => hB b (List.mem_reverse.1 hb)
  obtain ⟨hq0, hq1⟩ := tailDet_bounds hBr
  rw [chainDet_reverse] at hq1
  have hQ' : chainDet (t.B ++ [t.b₁]) = t.b₁ * chainDet t.B - tailDet t.B.reverse := by
    rw [chainDet_append_eq_mul, chainProd_zero_zero, chainProd_zero_one_eq]
    simp only [chainDet_singleton, tailDet_cons, chainDet_nil]
    ring
  rw [chainDet_append_two, hQ'] at hF1
  have hdD : chainDet t.A = 2 * chainDet (bU :: A₃) - t.x := by
    rw [hAeq, chainDet_cons_cons, hN2]
  have hα : t.x < chainDet (bU :: A₃) := by
    rw [← hN2]
    rw [hAeq] at hA
    exact chainDet_tail_lt fun c hc => hA c (List.mem_cons_of_mem _ hc)
  have hS := one_le_chainDet hL
  have hD := one_le_chainDet hC
  have hQ := one_le_chainDet hB
  have hP : 1 ≤ chainDet t.L * chainDet t.C := by nlinarith
  have hdDx : t.x + 2 ≤ chainDet t.A := by omega
  have hN1' : t.x * chainDet t.B = chainDet t.L * chainDet t.C * chainDet t.A - 2 := by
    linear_combination hN1
  -- `d_Λ d̃₂ ≤ d̃_Q`
  have hPQ : chainDet t.L * chainDet t.C ≤ chainDet t.B := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_right (show chainDet t.B + 1 ≤ chainDet t.L * chainDet t.C
      by omega) (show 0 ≤ chainDet t.A by omega),
      mul_le_mul_of_nonneg_left hdDx (show 0 ≤ chainDet t.B + 1 by omega)]
  have h1 : t.b₁ ≤ 1 := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ t.b₁ by omega)
      (show 0 ≤ chainDet t.B by omega)]
  have h2 : 1 ≤ t.b₁ := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_right (show t.b₁ ≤ 0 by omega)
      (show 0 ≤ chainDet t.B by omega)]
  omega

/-- With `d̃₂ ≥ 2` (Proposition 6.1 (b) of paper I), the chain `B` is not empty (item (c) of
Theorem 4.11). This hypothesis is not among those of `pencilTwo_G_support`. -/
theorem B_ne_nil_of_two (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) (hD2 : 2 ≤ chainDet t.C) : t.B ≠ [] := by
  intro hB0
  rw [hB0, chainDet_nil, mul_one] at hN1
  have hdD : chainDet t.A = 2 * chainDet (bU :: A₃) - t.x := by
    rw [hAeq, chainDet_cons_cons, hN2]
  have hα : t.x < chainDet (bU :: A₃) := by
    rw [← hN2]
    rw [hAeq] at hA
    exact chainDet_tail_lt fun c hc => hA c (List.mem_cons_of_mem _ hc)
  have hS := one_le_chainDet hL
  nlinarith [mul_le_mul_of_nonneg_left hS (show 0 ≤ chainDet t.A * chainDet t.C by nlinarith)]

/-- Item (b) of Theorem 4.9 in paper IV, the coefficients: under `(1a)` (in the form
`x d̃_Q = d_Λ d̃_D d̃₂ - 1` of the relation (Or10)) and `(1b)` (`x < d̃_D`), the divisor
`G = w₁^* + d̃₂ D̃^*` has the coefficients `gCoeff (B ++ [b₁])`. The hypotheses are those of
`ReducedTree.qA_eq_and_b₁_eq_one`, together with `det = -1`. -/
theorem pencilOne_G (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 1)
    (hN2 : t.x < chainDet t.A) (hA0 : 0 < t.A.length) :
    dualVec t.mat (t.vA ⟨0, hA0⟩) + chainDet t.C • dualVec t.mat t.vD =
      t.gCoeff (t.B ++ [t.b₁]) := by
  have hq := t.qA_eq_and_b₁_eq_one hT hA hB hC hL hx hN1 hN2
  have hAne : t.A ≠ [] := by
    rintro h
    simp [h] at hA0
  have hqA : tailDet t.A = t.x := (tailDet_of_ne_nil hAne).trans hq.1
  have hF1 := t.chainDet_head_one hT hA hN1 hqA
  have harm : t.B ++ t.b₁ :: t.A = (t.B ++ [t.b₁]) ++ t.A := by simp
  have hF2 := t.centre_eq _ _ harm hT hF1 hqA
  have key := t.neg_mat_mulVec_gCoeff _ _ harm ⟨t.B.length + 1 + 0, by simp [arm]; omega⟩
    (by simp) hF1 hF2
  rw [eq_adjugate_mulVec (t.det_mat.trans hdet) key, mulVec_add, mulVec_smul]
  rfl

/-- Item (b) of Theorem 4.9 in paper IV, the support: the coefficient of `G` is `0` on `A`,
at `D̃` and on `H`, `1` at `L̃₁`, and positive at `L̃₂` and on `B`, `C`, `Λ`. -/
theorem pencilOne_G_support (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 1)
    (hN2 : t.x < chainDet t.A) (hA0 : 0 < t.A.length) :
    let G := dualVec t.mat (t.vA ⟨0, hA0⟩) + chainDet t.C • dualVec t.mat t.vD
    (∀ i, G (t.vA i) = 0) ∧ G t.vD = 0 ∧ (∀ i, G (t.vH i) = 0) ∧ G t.vL₁ = 1 ∧ 0 < G none ∧
      (∀ i, 0 < G (t.vB i)) ∧ (∀ i, 0 < G (t.vC i)) ∧ ∀ i, 0 < G (t.vL i) := by
  intro G
  have hG : G = t.gCoeff (t.B ++ [t.b₁]) := t.pencilOne_G hdet hT hA hB hC hL hx hN1 hN2 hA0
  have hb₁ := (t.qA_eq_and_b₁_eq_one hT hA hB hC hL hx hN1 hN2).2
  have hS := one_le_chainDet hL
  have hD := one_le_chainDet hC
  rw [hG]
  refine ⟨fun i => ?_, ?_, fun i => ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h : ¬ t.B.length + 1 + (i : ℕ) < (t.B ++ [t.b₁]).length := by simp; omega
    rw [vA, gCoeff_arm0, ite_eq_right h]
  · rw [vD, gCoeff_arm2]
    simp
  · rw [vH, gCoeff_arm2]
    simp
    omega
  · rw [vL₁, gCoeff_arm0]
    simp
  · simp only [gCoeff]
    positivity
  · have hi := i.isLt
    have h : (i : ℕ) < (t.B ++ [t.b₁]).length := by
      rw [List.length_append]; exact Nat.lt_add_right _ hi
    rw [vB, gCoeff_arm0, ite_eq_left h, List.drop_append_of_le_length hi, hb₁]
    exact chainDet_append_one_pos fun b hb => hB b (List.mem_of_mem_drop hb)
  · rw [vC, gCoeff_arm1]
    have := one_le_chainDet fun b hb => hC b (List.mem_of_mem_drop (i := i + 1) hb)
    positivity
  · rw [vL, gCoeff_arm2, ite_eq_left i.isLt]
    have := one_le_chainDet fun b hb => hL b (List.mem_of_mem_drop (i := i + 1) hb)
    positivity

/-- Item (a) of Theorem 4.11 in paper IV, the coefficients: under `(2a)` (in the form
`x d̃_Q = d_Λ d̃_D d̃₂ - 2` of the relation (Or10)) and `(2b)` (`A = w₁, w₂, …` with `w₁` a
`(-2)`-curve and `det [w₃, …, w_s] = x`), the divisor `G = U^* + d̃₂ D̃^*` with `U = w₂` has the
coefficients `gCoeff (B ++ [b₁, 2])`. -/
theorem pencilTwo_G (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1) (hA : ∀ b ∈ t.A, 2 ≤ b)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) :
    dualVec t.mat (t.vA ⟨1, by simp [hAeq]⟩) + chainDet t.C • dualVec t.mat t.vD =
      t.gCoeff (t.B ++ [t.b₁, 2]) := by
  have hF1 := t.chainDet_head_two bU A₃ hAeq hT hA hN1 hN2
  have harm : t.B ++ t.b₁ :: t.A = (t.B ++ [t.b₁, 2]) ++ (bU :: A₃) := by
    rw [hAeq]; simp
  have hq : tailDet (bU :: A₃) = t.x := by rw [tailDet_cons, hN2]
  have hF2 := t.centre_eq _ _ harm hT hF1 hq
  have key := t.neg_mat_mulVec_gCoeff _ _ harm ⟨t.B.length + 1 + 1, by simp [arm, hAeq]; omega⟩
    (by simp) hF1 hF2
  rw [eq_adjugate_mulVec (t.det_mat.trans hdet) key, mulVec_add, mulVec_smul]
  rfl

/-- Item (a) of Theorem 4.11 in paper IV, the support, and the part of item (c) about the
tree: the coefficient of `G` is `0` on `w₂, …, w_s`, at `D̃` and on `H`, `1` at `w₁`, `2` at `L̃₁`,
`d_Λ d̃₂` at `L̃₂`, and positive on `B`, `C`, `Λ`; `b₁ = 1`, and if `d̃₂ ≥ 2` (as it is for an
Orevkov map, Proposition 6.1 (b) of paper I), the chain `B` is not empty. Without `d̃₂ ≥ 2` the
chain `B` can be empty: `A = [2, 2]`, `B = C = Λ = H = []`, `b₁ = 1`, `b₂ = 2`, `bD = 0`. -/
theorem pencilTwo_G_support (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) (hD2 : 2 ≤ chainDet t.C) :
    let G := dualVec t.mat (t.vA ⟨1, by simp [hAeq]⟩) + chainDet t.C • dualVec t.mat t.vD
    (∀ i : Fin t.A.length, 1 ≤ (i : ℕ) → G (t.vA i) = 0) ∧ G t.vD = 0 ∧
      (∀ i, G (t.vH i) = 0) ∧ G (t.vA ⟨0, by simp [hAeq]⟩) = 1 ∧ G t.vL₁ = 2 ∧
      G none = chainDet t.L * chainDet t.C ∧ (∀ i, 0 < G (t.vB i)) ∧ (∀ i, 0 < G (t.vC i)) ∧
      (∀ i, 0 < G (t.vL i)) ∧ t.B ≠ [] ∧ t.b₁ = 1 := by
  intro G
  have hG : G = t.gCoeff (t.B ++ [t.b₁, 2]) :=
    t.pencilTwo_G bU A₃ hAeq hdet hT hA hN1 hN2
  have hF1 := t.chainDet_head_two bU A₃ hAeq hT hA hN1 hN2
  have hb₁ := t.b₁_eq_one_of_two bU A₃ hAeq hT hA hB hC hL hx hN1 hN2
  have hS := one_le_chainDet hL
  have hD := one_le_chainDet hC
  rw [hG]
  refine ⟨fun i hi => ?_, ?_, fun i => ?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_,
    hb₁⟩
  · rw [vA, gCoeff_arm0]
    simp
    omega
  · rw [vD, gCoeff_arm2]
    simp
  · rw [vH, gCoeff_arm2]
    simp
    omega
  · rw [vA, gCoeff_arm0, ite_eq_left (by simp), List.drop_eq_nil_of_le (by simp)]
    rfl
  · rw [vL₁, gCoeff_arm0]
    simp
  · rfl
  · have hi := i.isLt
    have h : (i : ℕ) < (t.B ++ [t.b₁, 2]).length := by
      rw [List.length_append]; exact Nat.lt_add_right _ hi
    rw [vB, gCoeff_arm0, ite_eq_left h, List.drop_append_of_le_length hi]
    refine chainDet_drop_append_pos (by simp) hB ?_ _ hi
    rw [hF1]
    positivity
  · rw [vC, gCoeff_arm1]
    have := one_le_chainDet fun b hb => hC b (List.mem_of_mem_drop (i := i + 1) hb)
    positivity
  · rw [vL, gCoeff_arm2, ite_eq_left i.isLt]
    have := one_le_chainDet fun b hb => hL b (List.mem_of_mem_drop (i := i + 1) hb)
    positivity
  · exact t.B_ne_nil_of_two bU A₃ hAeq hA hL hx hN1 hN2 hD2

end ReducedTree

end PlaneJacobian.Orevkov
