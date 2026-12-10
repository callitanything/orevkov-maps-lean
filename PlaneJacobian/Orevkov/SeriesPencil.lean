module

public import PlaneJacobian.Orevkov.Examples
public import PlaneJacobian.Orevkov.PencilSetting

/-!
# The pencil for the data `𝔖(e)`, for every `e`

Proposition 6.7 of paper IV identifies the pencil `|G|` of Theorem 1.2 of paper IV for an Orevkov
map with the data `𝔖(e)` of paper II (Definition 3.1 of paper II). This file checks the arithmetic
of its proof for every `e ≥ 1`.

In the Lean names, the chains `A`, `B`, `C`, `L`, `H` of a `ReducedTree` are the chains
`γ̃⁰_D`, `γ̃⁰_Q`, `γ̃⁰_2`, `Λ⁰`, `H⁰` of the boundary `∂X̃₀` of the contracted compactification
(Definition 3.3 of paper IV), each given by the self-intersections of its curves with the sign
changed. The arms `0` and `2` of `ReducedTree.arm` are `γ̃⁰_Q, L̃₁, γ̃⁰_D` and `Λ⁰, D̃, H⁰`, listed
from `L̃₂`. The name `x` stands for `-d_∞`, and `PP`, `PQ` are the polar divisors `(P)_∞`, `(Q)_∞`.

* `seriesTree e`, `seriesSetting e`: the boundary `∂X̃₀` for `𝔖(e)`, read from Figure 2 of paper II
  after the contractions of Lemma 3.2 (c) of paper IV: `γ̃⁰_D = [2, 2, 2]`, `γ̃⁰_Q = [2, …, 2, 5]`
  (`e - 1` times `2`, listed from `L̃₂`), `γ̃⁰_2 = [e + 1, 2, 2]`, `Λ⁰ = H⁰ = []`,
  `L̃₁² = L̃₂² = -1` and `D̃² = e`; with the canonical divisor and the polar divisors of `P` and
  `Q`, it is a `PencilSetting`.
* `seriesSetting_G`: the divisor `G = U^* + d̃₂ D̃^*` of Theorem 1.2 of paper IV has the
  coefficient `1` at `L̃₁`, `3e - 2 - 3j` at the vertex `j` of `γ̃⁰_Q` (counted from `L̃₂`),
  `3e + 1` at `L̃₂`, `3, 2, 1` on `γ̃⁰_2`, and `0` on `γ̃⁰_D` and at `D̃`; and `G · K = -2`, so the
  members of `|G|` have genus `0`. These are the numbers of the proof of Proposition 6.7 of
  paper IV.
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

/-- The boundary of the contracted compactification for the data `𝔖(e)`: `γ̃⁰_D = [2, 2, 2]`,
`γ̃⁰_Q = [2, …, 2, 5]` from `L̃₂` (the curves `C_{e-1}, …, C₁, C₀` of Figure 2 of paper II),
`γ̃⁰_2 = [e + 1, 2, 2]` (`T₃, T₂, T₁`), `Λ⁰ = H⁰ = []`, `L̃₁² = L̃₂² = -1`, `D̃² = e`. For `e = 1`
it is `tree₉`. -/
def seriesTree (e : ℕ) : ReducedTree :=
  ⟨[2, 2, 2], List.replicate (e - 1) 2 ++ [5], [(e : ℤ) + 1, 2, 2], [], [], 1, 1, -(e : ℤ)⟩

namespace SeriesTree

/-- The chain `2, …, 2, 5` (`k` times `2`) has determinant `4k + 5`. -/
private theorem chain_five (k : ℕ) :
    chainDet (List.replicate k 2 ++ [5]) = 4 * k + 5 ∧
      tailDet (List.replicate k 2 ++ [5]) = 4 * k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, chainDet_cons, tailDet_cons, ih.1, ih.2]
    push_cast
    constructor <;> ring

/-- The chain `2, …, 2, 5, 1` (`k` times `2`) has determinant `3k + 4`. -/
private theorem chain_five_one (k : ℕ) :
    chainDet (List.replicate k 2 ++ [5, 1]) = 3 * k + 4 ∧
      tailDet (List.replicate k 2 ++ [5, 1]) = 3 * k + 1 := by
  induction k with
  | zero => simp [chainDet_cons]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, chainDet_cons, tailDet_cons, ih.1, ih.2]
    push_cast
    constructor <;> ring

/-- The arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` has determinant `1`, and so has its part beyond the vertex next to
`L̃₂`. -/
private theorem chain_arm (k : ℕ) :
    chainDet (List.replicate k 2 ++ [5, 1, 2, 2, 2]) = 1 ∧
      tailDet (List.replicate k 2 ++ [5, 1, 2, 2, 2]) = 1 := by
  induction k with
  | zero => simp [chainDet_cons]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, chainDet_cons, tailDet_cons, ih.1, ih.2]
    norm_num

/-- The arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` of `seriesTree e`. -/
private theorem arm0 (e : ℕ) :
    (seriesTree e).B ++ (seriesTree e).b₁ :: (seriesTree e).A =
      List.replicate (e - 1) 2 ++ [5, 1, 2, 2, 2] := by
  simp [seriesTree]

/-- `det_branchL₁` of `seriesSetting`. -/
private theorem det_branchL₁ (e : ℕ) : Forest.det (seriesTree e).branchL₁ = 1 := by
  rw [ReducedTree.det_branchL₁, arm0, (chain_arm _).1]

/-- `det_eq` of `seriesSetting`. -/
private theorem det_eq (e : ℕ) : (seriesTree e).det = -1 := by
  simp only [ReducedTree.det, ReducedTree.branchL₁, ReducedTree.branchD, Forest.chainTo_ofChain,
    Forest.treeDet, Forest.det_append, Forest.del_append, Forest.det_ofChain, Forest.del_ofChain]
  rw [arm0, (chain_arm _).1, (chain_arm _).2]
  simp [seriesTree, chainDet_cons]
  ring

/-- `x_eq` of `seriesSetting`: `x = 3`. -/
private theorem x_eq (e : ℕ) : (seriesTree e).x = 3 := by
  have h := (seriesTree e).neg_x_eq (det_branchL₁ e)
  have h0 : (seriesTree e).arm 0 = List.replicate (e - 1) 2 ++ [5, 1, 2, 2, 2] := arm0 e
  rw [h0, (chain_arm _).2] at h
  simpa [seriesTree, chainDet_cons] using h

/-- The row of the matrix of a contracted boundary at a vertex of an arm, for any vector. -/
private theorem mat_mulVec_some (t : ReducedTree) (X : t.Vtx → ℤ) (i : Fin 3) (j : ℕ)
    (hj : j < (t.arm i).length) :
    (t.mat *ᵥ X) (some ⟨i, ⟨j, hj⟩⟩) = (t.arm i)[j] * X (some ⟨i, ⟨j, hj⟩⟩) -
      (if j = 0 then X none else X (some ⟨i, ⟨j - 1, by omega⟩⟩)) -
      (if h : j + 1 < (t.arm i).length then X (some ⟨i, ⟨j + 1, h⟩⟩) else 0) := by
  let ν : Fin 3 → ℕ → ℤ := fun i m =>
    if m = 0 then X none else if h : m - 1 < (t.arm i).length then X (some ⟨i, ⟨m - 1, h⟩⟩) else 0
  have h := spiderMat_mulVec_some t.b₂ t.arm ν X (fun _ => rfl) (fun i j => by
    simp [ν]) i ⟨j, hj⟩
  rw [ReducedTree.mat, h]
  simp only [ν]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The row of the matrix of a contracted boundary at the centre `L̃₂`, for any vector. -/
private theorem mat_mulVec_none (t : ReducedTree) (X : t.Vtx → ℤ) :
    (t.mat *ᵥ X) none = t.b₂ * X none -
      ∑ i, (if h : 0 < (t.arm i).length then X (some ⟨i, ⟨0, h⟩⟩) else 0) := by
  let ν : Fin 3 → ℕ → ℤ := fun i m =>
    if m = 0 then X none else if h : m - 1 < (t.arm i).length then X (some ⟨i, ⟨m - 1, h⟩⟩) else 0
  rw [ReducedTree.mat, spiderMat_mulVec_none t.b₂ t.arm ν X (fun i j => by simp [ν])]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ν]
  split_ifs <;> first | rfl | contradiction

/-- An entry of a chain that starts with `k` `(-2)`-curves. -/
private theorem getElem_replicate_append (k j : ℕ) (l : List ℤ)
    (hj : j < (List.replicate k 2 ++ l).length) :
    (List.replicate k 2 ++ l)[j] = if h : j < k then 2 else l[j - k]'(by simp at hj; omega) := by
  rw [List.getElem_append]
  split_ifs with h1 h2 h2 <;> simp only [List.length_replicate] at h1 <;>
    first | (exfalso; omega) | simp

/-- Minus the self-intersections along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` of `seriesTree e`. -/
private theorem arm0_get (e : ℕ) (he : 1 ≤ e) (j : ℕ)
    (hj : j < ((seriesTree e).arm 0).length) :
    ((seriesTree e).arm 0)[j] =
      if j + 1 < e then 2 else if j + 1 = e then 5 else if j = e then 1 else 2 := by
  have h0 : (seriesTree e).arm 0 = List.replicate (e - 1) 2 ++ [5, 1, 2, 2, 2] := arm0 e
  simp only [h0, getElem_replicate_append]
  have hj' : j < e + 4 := by rw [h0] at hj; simp at hj; omega
  rcases (show j + 1 < e ∨ j + 1 = e ∨ j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 by omega) with
    h | h | h | h | h | h
  · rw [dite_eq_left (by omega), ite_eq_left h]
  all_goals rw [dite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left h]
    simp [show j - (e - 1) = 0 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    simp [show j - (e - 1) = 1 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [show j - (e - 1) = 2 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [show j - (e - 1) = 3 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [show j - (e - 1) = 4 by omega]

/-- An entry of the list that `vecOf` reads along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D`. -/
private theorem getD_arm0 (e : ℕ) (f : ℕ → ℤ) (p q r s : ℤ) (j : ℕ) :
    ((List.range e).map f ++ [p, q, r, s]).getD j 0 =
      if j < e then f j else if j = e then p else if j = e + 1 then q else if j = e + 2 then r
      else if j = e + 3 then s else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < e
  · rw [List.getElem?_append_left (by simpa using h), ite_eq_left h]
    simp [h]
  · rw [List.getElem?_append_right (by simp; omega), ite_eq_right h]
    simp only [List.length_map, List.length_range]
    rcases (show j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 ∨ e + 3 < j by omega) with
      rfl | rfl | rfl | rfl | h'
    · simp
    · simp
    · simp
    · simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp (disch := omega) only [ite_eq_right, Option.getD_none]

/-- The arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` has `e + 4` vertices. -/
private theorem arm0_length (e : ℕ) (he : 1 ≤ e) : ((seriesTree e).arm 0).length = e + 4 := by
  have h0 : (seriesTree e).arm 0 = List.replicate (e - 1) 2 ++ [5, 1, 2, 2, 2] := arm0 e
  rw [h0]
  simp
  omega

/-- The diagonal of the matrix of a contracted boundary along an arm. -/
private theorem mat_diag (t : ReducedTree) (i : Fin 3) (j : ℕ) (hj : j < (t.arm i).length) :
    t.mat (some ⟨i, ⟨j, hj⟩⟩) (some ⟨i, ⟨j, hj⟩⟩) = (t.arm i)[j] := by
  simp [ReducedTree.mat, spiderMat]

/-- The rows along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` of `seriesTree e`, for a vector given along that
arm by `ν` (shifted by one: `ν 0` is the value at `L̃₂`). -/
private theorem row0 (e : ℕ) (he : 1 ≤ e) (X : (seriesTree e).Vtx → ℤ) (ν : ℕ → ℤ)
    (hc : X none = ν 0)
    (ha : ∀ j (hj : j < ((seriesTree e).arm 0).length), X (some ⟨0, ⟨j, hj⟩⟩) = ν (j + 1))
    (j : ℕ) (hj : j < ((seriesTree e).arm 0).length) :
    ((seriesTree e).mat *ᵥ X) (some ⟨0, ⟨j, hj⟩⟩) =
      (if j + 1 < e then 2 else if j + 1 = e then 5 else if j = e then 1 else 2) * ν (j + 1) -
        ν j - (if j + 1 < e + 4 then ν (j + 2) else 0) := by
  have hlen := arm0_length e he
  have e1 : (if j = 0 then X none else X (some ⟨0, ⟨j - 1, by omega⟩⟩)) = ν j := by
    rcases j with _ | j
    · simp [hc]
    · simp [ha]
  have e2 : (if h : j + 1 < ((seriesTree e).arm 0).length then X (some ⟨0, ⟨j + 1, h⟩⟩)
      else 0) = if j + 1 < e + 4 then ν (j + 2) else 0 := by
    by_cases h : j + 1 < e + 4
    · rw [dite_eq_left (by omega), ite_eq_left h, ha]
    · rw [dite_eq_right (by omega), ite_eq_right h]
  rw [mat_mulVec_some, arm0_get e he, ha, e1, e2]

/-- The canonical divisor of `seriesSetting`. -/
private def Kvec (e : ℕ) : (seriesTree e).Vtx → ℤ :=
  PencilSetting.vecOf (seriesTree e) (-(2 * (e : ℤ) + 2))
    [((List.range e).map fun j : ℕ => -(2 * (e : ℤ) + 1 - j)) ++
        [-4 * ((e : ℤ) + 1), -3 * ((e : ℤ) + 1), -2 * ((e : ℤ) + 1), -((e : ℤ) + 1)],
      [-3, -2, -1], [1]]

/-- `Kvec` along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D`, shifted by one. -/
private def νK (e m : ℕ) : ℤ :=
  if m ≤ e then -(2 * (e : ℤ) + 2 - m) else -((e : ℤ) + 1) * ((e : ℤ) + 5 - m)

/-- The three arms. -/
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- `Kvec` along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` is `νK`. -/
private theorem Kvec_arm0 (e : ℕ) (he : 1 ≤ e) (j : ℕ)
    (hj : j < ((seriesTree e).arm 0).length) : Kvec e (some ⟨0, ⟨j, hj⟩⟩) = νK e (j + 1) := by
  have hlen := arm0_length e he
  change ((List.range e).map _ ++ _).getD j 0 = _
  rw [getD_arm0, νK]
  rcases (show j < e ∨ j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 by omega) with
    h | rfl | rfl | rfl | rfl <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> push_cast <;> ring

/-- `adjunction` of `seriesSetting`. -/
private theorem adjunction_K (e : ℕ) (he : 1 ≤ e) (E : (seriesTree e).Vtx) :
    -((seriesTree e).mat *ᵥ Kvec e) E = (seriesTree e).mat E E - 2 := by
  have hlen := arm0_length e he
  rcases E with _ | ⟨i, ⟨j, hj⟩⟩
  · have hm : (seriesTree e).mat none none = 1 := rfl
    rw [mat_mulVec_none, Fin.sum_univ_three, dite_eq_left (by omega), Kvec_arm0 e he, hm]
    simp [Kvec, PencilSetting.vecOf, νK, seriesTree, ReducedTree.arm, he]
    ring
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [row0 e he _ (νK e) (by simp [Kvec, PencilSetting.vecOf, νK]) (Kvec_arm0 e he), mat_diag,
      arm0_get e he]
    simp only [νK]
    rcases (show j + 1 < e ∨ j + 1 = e ∨ j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 by omega) with
      h | h | rfl | rfl | rfl | rfl
    · simp (disch := omega) only [ite_eq_left]
      push_cast
      ring
    · obtain rfl : e = j + 1 := h.symm
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      push_cast
      ring
    all_goals simp (disch := omega) only [ite_eq_left, ite_eq_right]; push_cast; ring
  · have hj' : j < 3 := by simpa [ReducedTree.arm, seriesTree] using hj
    rw [mat_mulVec_some, mat_diag]
    interval_cases j <;> simp [Kvec, PencilSetting.vecOf, seriesTree, ReducedTree.arm]
    ring
  · have hj' : j < 1 := by simpa [ReducedTree.arm, seriesTree] using hj
    rw [mat_mulVec_some, mat_diag]
    interval_cases j
    simp [Kvec, PencilSetting.vecOf, seriesTree, ReducedTree.arm]
    ring

/-- Two vertices of the arms of a contracted boundary are equal if they have the same position. -/
private theorem vtx_eq_iff (t : ReducedTree) (i i' : Fin 3) (j j' : ℕ)
    (hj : j < (t.arm i).length) (hj' : j' < (t.arm i').length) :
    (some ⟨i, ⟨j, hj⟩⟩ : t.Vtx) = some ⟨i', ⟨j', hj'⟩⟩ ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, by simpa [Fin.ext_iff] using h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `L̃₁` is the vertex `e` of the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D`. -/
private theorem vL₁_eq (e : ℕ) (he : 1 ≤ e) :
    (seriesTree e).vL₁ = some ⟨0, ⟨e, by rw [arm0_length e he]; omega⟩⟩ := by
  rw [ReducedTree.vL₁, vtx_eq_iff]
  simp [seriesTree]
  omega

/-- `D̃` is the first vertex of the arm `Λ⁰, D̃, H⁰`. -/
private theorem vD_eq (e : ℕ) :
    (seriesTree e).vD = some ⟨2, ⟨0, by simp [ReducedTree.arm]⟩⟩ := rfl

/-- The polar divisor `(P)_∞` of `seriesSetting`. -/
private def PPvec (e : ℕ) : (seriesTree e).Vtx → ℤ :=
  PencilSetting.vecOf (seriesTree e) (4 * e * (3 * e + 1))
    [((List.range e).map fun j : ℕ => 4 * (e : ℤ) * (3 * e - 2 - 3 * j)) ++
        [4 * (e : ℤ), 3 * e, 2 * e, e],
      [12 * (e : ℤ), 8 * e, 4 * e], [0]]

/-- `PPvec` along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D`, shifted by one. -/
private def νP (e m : ℕ) : ℤ :=
  if m ≤ e then 4 * (e : ℤ) * (3 * e + 1 - 3 * m) else (e : ℤ) * ((e : ℤ) + 5 - m)

/-- `PPvec` along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` is `νP`. -/
private theorem PPvec_arm0 (e : ℕ) (he : 1 ≤ e) (j : ℕ)
    (hj : j < ((seriesTree e).arm 0).length) : PPvec e (some ⟨0, ⟨j, hj⟩⟩) = νP e (j + 1) := by
  have hlen := arm0_length e he
  change ((List.range e).map _ ++ _).getD j 0 = _
  rw [getD_arm0, νP]
  rcases (show j < e ∨ j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 by omega) with
    h | rfl | rfl | rfl | rfl <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> push_cast <;> ring

/-- `places_P` of `seriesSetting`, with `k_R = 3e` and `m d_D d₂ = 4e(3e + 1)`. -/
private theorem places_PP (e : ℕ) (he : 1 ≤ e) :
    -((seriesTree e).mat *ᵥ PPvec e) = (3 * (e : ℤ)) • Pi.single (seriesTree e).vL₁ 1 +
      (1 * (4 * (e : ℤ)) * (3 * e + 1)) • Pi.single (seriesTree e).vD 1 := by
  have hlen := arm0_length e he
  funext E
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    vL₁_eq e he, vD_eq]
  rcases E with _ | ⟨i, ⟨j, hj⟩⟩
  · rw [mat_mulVec_none, Fin.sum_univ_three, dite_eq_left (by omega), PPvec_arm0 e he]
    simp [PPvec, PencilSetting.vecOf, νP, seriesTree, ReducedTree.arm, he]
    ring
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [row0 e he _ (νP e) (by simp [PPvec, PencilSetting.vecOf, νP]) (PPvec_arm0 e he)]
    simp only [vtx_eq_iff]
    simp only [νP]
    rcases (show j + 1 < e ∨ j + 1 = e ∨ j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 by omega) with
      h | h | rfl | rfl | rfl | rfl
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      push_cast
      ring
    · obtain rfl : e = j + 1 := h.symm
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      push_cast
      ring
    all_goals
      simp (disch := omega) only [ite_eq_left, ite_eq_right, and_self, ite_true]
      push_cast
      ring
  · have hj' : j < 3 := by simpa [ReducedTree.arm, seriesTree] using hj
    rw [mat_mulVec_some]
    simp only [vtx_eq_iff]
    interval_cases j <;> simp [PPvec, PencilSetting.vecOf, seriesTree, ReducedTree.arm] <;> ring
  · have hj' : j < 1 := by simpa [ReducedTree.arm, seriesTree] using hj
    rw [mat_mulVec_some]
    simp only [vtx_eq_iff]
    interval_cases j
    simp [PPvec, PencilSetting.vecOf, seriesTree, ReducedTree.arm]

/-- The end `w₃` of `γ̃⁰_D` is the vertex `e + 3` of the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D`. -/
private theorem vAend_eq (e : ℕ) (he : 1 ≤ e) (h : 0 < (seriesTree e).A.length) :
    (seriesTree e).vAend h = some ⟨0, ⟨e + 3, by rw [arm0_length e he]; omega⟩⟩ := by
  rw [ReducedTree.vAend, ReducedTree.vA, vtx_eq_iff]
  simp [seriesTree]
  omega

/-- The polar divisor `(Q)_∞` of `seriesSetting`. -/
private def PQvec (e : ℕ) : (seriesTree e).Vtx → ℤ :=
  PencilSetting.vecOf (seriesTree e) (3 * (3 * e + 1))
    [((List.range e).map fun j : ℕ => 3 * (3 * (e : ℤ) - 2 - 3 * j)) ++ [3, 2, 1, 0],
      [9, 6, 3], [0]]

/-- `PQvec` along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D`, shifted by one (up to the end `w₃` of `γ̃⁰_D`). -/
private def νQ (e m : ℕ) : ℤ :=
  if m ≤ e then 3 * (3 * (e : ℤ) + 1 - 3 * m) else (e : ℤ) + 4 - m

/-- `PQvec` along the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` is `νQ`. -/
private theorem PQvec_arm0 (e : ℕ) (he : 1 ≤ e) (j : ℕ)
    (hj : j < ((seriesTree e).arm 0).length) : PQvec e (some ⟨0, ⟨j, hj⟩⟩) = νQ e (j + 1) := by
  have hlen := arm0_length e he
  change ((List.range e).map _ ++ _).getD j 0 = _
  rw [getD_arm0, νQ]
  rcases (show j < e ∨ j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 by omega) with
    h | rfl | rfl | rfl | rfl <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> push_cast <;> ring

/-- `places_Q` of `seriesSetting`, with `k_D = 2` and `m d_R d₂ = 3(3e + 1)`. -/
private theorem places_PQ (e : ℕ) (he : 1 ≤ e) (h : 0 < (seriesTree e).A.length) :
    -((seriesTree e).mat *ᵥ PQvec e) = Pi.single ((seriesTree e).vAend h) 1 +
      (2 : ℤ) • Pi.single (seriesTree e).vL₁ 1 +
      (1 * 3 * (3 * (e : ℤ) + 1)) • Pi.single (seriesTree e).vD 1 := by
  have hlen := arm0_length e he
  funext E
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    vL₁_eq e he, vD_eq, vAend_eq e he h]
  rcases E with _ | ⟨i, ⟨j, hj⟩⟩
  · rw [mat_mulVec_none, Fin.sum_univ_three, dite_eq_left (by omega), PQvec_arm0 e he]
    simp [PQvec, PencilSetting.vecOf, νQ, seriesTree, ReducedTree.arm, he]
    ring
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [row0 e he _ (νQ e) (by simp [PQvec, PencilSetting.vecOf, νQ]) (PQvec_arm0 e he)]
    simp only [vtx_eq_iff]
    simp only [νQ]
    rcases (show j + 1 < e ∨ j + 1 = e ∨ j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 by omega) with
      h | h | rfl | rfl | rfl | rfl
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      push_cast
      ring
    · obtain rfl : e = j + 1 := h.symm
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      push_cast
      ring
    all_goals
      simp (disch := omega) only [ite_eq_left, ite_eq_right, and_self, ite_true]
      push_cast
      ring
  · have hj' : j < 3 := by simpa [ReducedTree.arm, seriesTree] using hj
    rw [mat_mulVec_some]
    simp only [vtx_eq_iff]
    interval_cases j <;> simp [PQvec, PencilSetting.vecOf, seriesTree, ReducedTree.arm]
    ring
  · have hj' : j < 1 := by simpa [ReducedTree.arm, seriesTree] using hj
    rw [mat_mulVec_some]
    simp only [vtx_eq_iff]
    interval_cases j
    simp [PQvec, PencilSetting.vecOf, seriesTree, ReducedTree.arm]

/-- Dropping some of the leading `(-2)`-curves of a chain. -/
private theorem drop_replicate_append (k m : ℕ) (l : List ℤ) (h : m ≤ k) :
    (List.replicate k 2 ++ l).drop m = List.replicate (k - m) 2 ++ l := by
  rw [List.drop_append_of_le_length (by simpa using h), List.drop_replicate]

/-- The coefficients of `G = gCoeff (B ++ [b₁])` for `seriesTree e`. -/
private theorem gCoeff_eq (e : ℕ) (he : 1 ≤ e) :
    (seriesTree e).gCoeff ((seriesTree e).B ++ [(seriesTree e).b₁]) =
      PencilSetting.vecOf (seriesTree e) (3 * e + 1)
        [((List.range e).map fun j : ℕ => 3 * (e : ℤ) - 2 - 3 * j) ++ [1, 0, 0, 0],
          [3, 2, 1], [0]] := by
  have hlen := arm0_length e he
  have hB : (seriesTree e).B ++ [(seriesTree e).b₁] = List.replicate (e - 1) 2 ++ [5, 1] := by
    simp [seriesTree]
  funext v
  rcases v with _ | ⟨i, ⟨j, hj⟩⟩
  · simp [ReducedTree.gCoeff, seriesTree, PencilSetting.vecOf, chainDet_cons]
    ring
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [ReducedTree.gCoeff_arm0, hB]
    change _ = ((List.range e).map _ ++ _).getD j 0
    rw [getD_arm0]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    rcases (show j + 1 < e ∨ j + 1 = e ∨ j = e ∨ j = e + 1 ∨ j = e + 2 ∨ j = e + 3 by omega) with
      h | h | rfl | rfl | rfl | rfl
    · rw [drop_replicate_append _ _ _ (by omega), (chain_five_one _).1]
      simp (disch := omega) only [ite_eq_left]
      push_cast [show j + 1 ≤ e - 1 by omega, he]
      ring
    · obtain rfl : e = j + 1 := h.symm
      have hd : (List.replicate (j + 1 - 1) 2 ++ [5, 1] : List ℤ).drop (j + 1) = [1] := by
        simp [List.drop_append]
      rw [hd]
      simp (disch := omega) only [ite_eq_left]
      push_cast
      simp
      ring
    · rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rfl
    all_goals simp (disch := omega) only [ite_eq_right, ite_true]
  · have hj' : j < 3 := by simpa [ReducedTree.arm, seriesTree] using hj
    rw [ReducedTree.gCoeff_arm1]
    interval_cases j <;> simp [PencilSetting.vecOf, seriesTree, chainDet_cons]
  · have hj' : j < 1 := by simpa [ReducedTree.arm, seriesTree] using hj
    rw [ReducedTree.gCoeff_arm2]
    interval_cases j
    simp [PencilSetting.vecOf, seriesTree]

end SeriesTree

/-- The data `𝔖(e)` with the contracted boundary `seriesTree e`, the canonical divisor `K` and the
polar divisors `(P)_∞`, `(Q)_∞`, as a `PencilSetting`. On the arm `γ̃⁰_Q, L̃₁, γ̃⁰_D` (from `L̃₂`),
`K` is `-(2e + 1 - j)` at the vertex `j` of `γ̃⁰_Q`, then
`-4(e + 1), -3(e + 1), -2(e + 1), -(e + 1)`; `(P)_∞` is `4e (3e - 2 - 3j)`, then `4e, 3e, 2e, e`;
`(Q)_∞` is `3 (3e - 2 - 3j)`, then `3, 2, 1, 0`. -/
def seriesSetting (e : ℕ) (he : 1 ≤ e) : PencilSetting where
  d := (BoundaryData.seriesIII e (by exact_mod_cast he)).toOrevkovData
  t := seriesTree e
  K := PencilSetting.vecOf (seriesTree e) (-(2 * (e : ℤ) + 2))
    [((List.range e).map fun j : ℕ => -(2 * (e : ℤ) + 1 - j)) ++
        [-4 * ((e : ℤ) + 1), -3 * ((e : ℤ) + 1), -2 * ((e : ℤ) + 1), -((e : ℤ) + 1)],
      [-3, -2, -1], [1]]
  PP := PencilSetting.vecOf (seriesTree e) (4 * e * (3 * e + 1))
    [((List.range e).map fun j : ℕ => 4 * (e : ℤ) * (3 * e - 2 - 3 * j)) ++
        [4 * (e : ℤ), 3 * e, 2 * e, e],
      [12 * (e : ℤ), 8 * e, 4 * e], [0]]
  PQ := PencilSetting.vecOf (seriesTree e) (3 * (3 * e + 1))
    [((List.range e).map fun j : ℕ => 3 * (3 * (e : ℤ) - 2 - 3 * j)) ++ [3, 2, 1, 0],
      [9, 6, 3], [0]]
  det_eq := by exact SeriesTree.det_eq e
  det_branchL₁ := by exact SeriesTree.det_branchL₁ e
  A_ge := by simp [seriesTree]
  B_ge := by
    intro b hb
    simp only [seriesTree, List.mem_append, List.mem_replicate, List.mem_singleton] at hb
    omega
  C_ge := by simp [seriesTree]; omega
  L_ge := by simp [seriesTree]
  H_ge := by simp [seriesTree]
  det_A := by simp [seriesTree, BoundaryData.seriesIII, BoundaryData.toOrevkovData, chainDet_cons]
  det_B := by
    simp only [seriesTree, BoundaryData.seriesIII, BoundaryData.toOrevkovData]
    rw [(SeriesTree.chain_five _).1]
    push_cast [he]
    ring
  det_C := by
    simp [seriesTree, BoundaryData.seriesIII, BoundaryData.toOrevkovData, chainDet_cons]
    ring
  det_L := rfl
  det_H := rfl
  x_eq := by exact SeriesTree.x_eq e
  adjunction := by exact SeriesTree.adjunction_K e he
  places_P := by exact fun _ => SeriesTree.places_PP e he
  places_Q := by exact SeriesTree.places_PQ e he

/-- The hypotheses of `PencilSetting.pencil` hold for `𝔖(e)`: `d̃₁' = 1` and `d_H + n < d̃_D`. -/
theorem seriesSetting_hyp (e : ℕ) (he : 1 ≤ e) :
    (seriesSetting e he).d.td₁' = 1 ∧
      (seriesSetting e he).d.dH + (seriesSetting e he).d.n < (seriesSetting e he).d.tdD := by
  refine ⟨rfl, ?_⟩
  change (1 : ℤ) + 2 < 4
  norm_num

/-- The numbers of the proof of Proposition 6.7 of paper IV: the divisor `G = U^* + d̃₂ D̃^*`
with `U = w₁` has the coefficients `3e + 1` at `L̃₂`, `3e - 2 - 3j` at the vertex `j` of `γ̃⁰_Q`
(from `L̃₂`), `1` at `L̃₁`, `0` on `γ̃⁰_D`, `3, 2, 1` on `γ̃⁰_2` and `0` at `D̃`; and
`G · K = -2`. -/
theorem seriesSetting_G (e : ℕ) (he : 1 ≤ e) :
    let S := seriesSetting e he
    let G := dualVec S.t.mat (S.t.vA ⟨0, by simp [S, seriesSetting, seriesTree]⟩) +
      S.d.td₂ • dualVec S.t.mat S.t.vD
    G = PencilSetting.vecOf S.t (3 * e + 1)
        [((List.range e).map fun j : ℕ => 3 * (e : ℤ) - 2 - 3 * j) ++ [1, 0, 0, 0],
          [3, 2, 1], [0]] ∧
      S.t.inter G S.K = -2 := by
  intro S G
  obtain ⟨hS, hx⟩ := seriesSetting_hyp e he
  have hA0 : 0 < S.t.A.length := by simp [S, seriesSetting, seriesTree]
  constructor
  · have hN1 : S.t.x * chainDet S.t.B =
        chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - 1 := by
      rw [S.x_mul_det_B, hS]
    have hG := S.t.pencilOne_G S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge S.one_le_x hN1
      (S.x_lt_tdD hx) hA0
    rw [S.det_C] at hG
    rw [show G = _ from hG]
    exact SeriesTree.gCoeff_eq e he
  · obtain ⟨i, hi, -, -, -, -, hK, -, -⟩ := S.pencil (Or.inl hS) hx
    have hi' : (i : ℕ) = 0 := by rw [hS] at hi; omega
    have hi0 : i = ⟨0, hA0⟩ := Fin.ext hi'
    subst hi0
    rw [show G = _ from rfl, hK]
    change (S.d.td₂ - 1) * (1 - 1) - 2 = -2
    ring

end PlaneJacobian.Orevkov
