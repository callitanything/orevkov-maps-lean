module

public import PlaneJacobian.Orevkov.PencilSetting

/-!
# The canonical divisor at `D̃` and the relation (15)

The sum behind Orevkov's relation (15) ((Or15) in Proposition 6.1 of paper I;
its general form is (5.4) of Lemma 5.14 in paper I): let `K` be
the divisor supported on a reduced tree of determinant `-1` with `K · E = -2 - E²` for every
component `E` (adjunction). Then `K + ∂ = Σ_E (val E - 2) E^*`, and the coefficient at `D̃` is

  `K(D̃) + 1 = x - d_H + d_H (d_T - 1)(d̃₂ - 1)`,

where `d_T` is the determinant of the branch at `L̃₂` that contains `L̃₁`, `d_H = det H`,
`d̃₂ = det C`, and `-x` is the determinant of the branch at `D̃` that contains `L̃₂`. Only the
vertices of valency different from `2` contribute: `L̃₂` (`d_T d̃₂ d_H`), the end of the arm
`B, L̃₁, A` (`-d̃₂ d_H`), the end of `C` (`-d_T d_H`) and the end of the arm `Λ, D̃, H` (`x`). This
is (5.4) for the twigs of Corollary 5.16 in paper I (the twigs of determinant `1` are contracted
in the reduced tree, which does not change `K(D̃)`, `x`, `d_H`, `d_T`, `d̃₂`).

With `K(D̃) = n - 1` (Proposition 3.8 of paper I, Proposition 2.2 of [Orevkov2001]) and
`d_T = 1`, this is the relation (15), `x = d_H + n`; this is how paper I proves (15). The structure
`PencilSetting` contains (15) among the relations of `OrevkovData`, so there the formula runs the
other way: the canonical divisor given by adjunction has the coefficient `n - 1` at `D̃`, as
Proposition 3.8 of paper I says (`PencilSetting.K_vD`).

## Implementation notes

The column `D̃^*` of the adjugate is given explicitly (`ReducedTree.canVec`) and checked row by
row (`ReducedTree.mat_mulVec_canVec`), as `ReducedTree.lineVec` in
`PlaneJacobian.Orevkov.PencilDegree`. Then `K(D̃) = Σ_E D̃^*(E) (-E² - 2)` by the symmetry of the
matrix, and `spider_sum_diag` reduces the sum to the values of `D̃^*` at `L̃₂` and at the free ends
of the arms.
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

namespace ReducedTree

variable (t : ReducedTree)

/-! ### The column `D̃` of the adjugate -/

/-- The component that contains `L̃₂` of the tree minus `D̃` and the vertices of `Λ` from the
`n`-th one on (counted from `L̃₂`): the chain `Λ.take n`, listed from its far end, followed by
`L̃₂` with its other branches. For `n = Λ.length` it is the branch at `D̃` that contains `L̃₂`, of
determinant `-x`. -/
def canBranch (n : ℕ) : Forest :=
  Forest.chainTo (t.L.take n).reverse t.b₂ (Forest.append t.branchL₁ (Forest.ofChain t.C))

theorem canBranch_zero :
    t.canBranch 0 = Forest.cons t.b₂ (Forest.append t.branchL₁ (Forest.ofChain t.C)) .nil := by
  simp [canBranch, Forest.chainTo]

/-- One more vertex of `Λ` in `canBranch`. -/
theorem canBranch_succ (n : ℕ) (hn : n < t.L.length) :
    t.canBranch (n + 1) = Forest.cons t.L[n] (t.canBranch n) .nil := by
  rw [canBranch, canBranch, List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some,
    List.reverse_append, List.reverse_singleton, List.singleton_append, Forest.chainTo]

theorem det_canBranch_succ (n : ℕ) (hn : n < t.L.length) :
    Forest.det (t.canBranch (n + 1)) =
      t.L[n] * Forest.det (t.canBranch n) - Forest.del (t.canBranch n) ∧
    Forest.del (t.canBranch (n + 1)) = Forest.det (t.canBranch n) := by
  rw [t.canBranch_succ n hn, Forest.det_cons, Forest.del_cons]
  simp [Forest.treeDet]

theorem det_canBranch_length : Forest.det (t.canBranch t.L.length) = -t.x := by
  rw [canBranch, List.take_length, x, neg_neg]

/-- The entries of the column `D̃` of the adjugate along the three arms, shifted by one as in
`spiderMat_mulVec_some` (the value at `0` is that at `L̃₂`). With `d_H = det H`, `d_T` the
determinant of the branch `B, L̃₁, A` and `d̃₂ = det C`: on the arm `B, L̃₁, A`, `d_H d̃₂` times
the determinant of the part beyond the vertex; on `C`, `d_H d_T` times the determinant of the part
beyond the vertex; on `Λ`, `d_H` times the determinant of the component that contains `L̃₂` in
`canBranch`; from `D̃` on, `-x` times the determinant of the part beyond the vertex. -/
def canArm : Fin 3 → ℕ → ℤ :=
  ![armCoeff (t.arm 0) (chainDet t.H * chainDet t.C),
    armCoeff t.C (chainDet t.H * Forest.det t.branchL₁),
    fun n => if n ≤ t.L.length then chainDet t.H * Forest.del (t.canBranch n)
      else armCoeff (t.arm 2) (-t.x) n]

/-- The column `D̃` of the adjugate, explicitly (`mat_mulVec_canVec`). -/
def canVec : t.Vtx → ℤ
  | none => chainDet t.H * (Forest.det t.branchL₁ * chainDet t.C)
  | some ⟨i, j⟩ => t.canArm i (j + 1)

/-- `M canVec = det · δ_D̃`, for every tree of this shape. -/
theorem mat_mulVec_canVec : t.mat *ᵥ t.canVec = t.det • Pi.single t.vD 1 := by
  set dH := chainDet t.H with hdH'
  have h0 : t.arm 0 = t.B ++ t.b₁ :: t.A := rfl
  have h2 : t.arm 2 = t.L ++ t.bD :: t.H := rfl
  have hlen2 : (t.arm 2).length = t.L.length + 1 + t.H.length := by
    rw [h2]; simp; omega
  have g0 : t.canArm 0 = armCoeff (t.arm 0) (dH * chainDet t.C) := rfl
  have g1 : t.canArm 1 = armCoeff t.C (dH * Forest.det t.branchL₁) := rfl
  have v2le : ∀ n, n ≤ t.L.length → t.canArm 2 n = dH * Forest.del (t.canBranch n) := by
    intro n hn
    simp [canArm, hn, hdH']
  have v2gt : ∀ n, t.L.length < n → t.canArm 2 n = armCoeff (t.arm 2) (-t.x) n := by
    intro n hn
    simp [canArm, Nat.not_le.2 hn]
  have hdrop : ∀ k, (t.arm 2).drop (t.L.length + 1 + k) = t.H.drop k := by
    intro k
    rw [h2, add_assoc, List.drop_append]
    simp [Nat.add_comm 1 k]
  have a2 : ∀ k, t.L.length + 1 + k ≤ (t.arm 2).length →
      armCoeff (t.arm 2) (-t.x) (t.L.length + 1 + k) = -t.x * chainDet (t.H.drop k) := by
    intro k hk
    rw [armCoeff, ite_eq_left hk, hdrop]
  have hrest : Forest.det (Forest.append t.branchL₁ (Forest.ofChain t.C)) =
      Forest.det t.branchL₁ * chainDet t.C := by
    rw [Forest.det_append, Forest.det_ofChain]
  have hc : ∀ i, t.canArm i 0 = t.canVec none := by
    intro i
    fin_cases i
    · change armCoeff (t.arm 0) (dH * chainDet t.C) 0 = dH * (Forest.det t.branchL₁ * chainDet t.C)
      rw [armCoeff, ite_eq_left (Nat.zero_le _), List.drop_zero, h0, ← det_branchL₁]
      ring
    · change armCoeff t.C (dH * Forest.det t.branchL₁) 0 =
        dH * (Forest.det t.branchL₁ * chainDet t.C)
      rw [armCoeff, ite_eq_left (Nat.zero_le _), List.drop_zero]
      ring
    · change t.canArm 2 0 = dH * (Forest.det t.branchL₁ * chainDet t.C)
      rw [v2le 0 (Nat.zero_le _), canBranch_zero, Forest.del_cons]
      simp [hrest]
  have ha : ∀ i j, t.canVec (some ⟨i, j⟩) = t.canArm i (j + 1) := fun _ _ => rfl
  have r0 (j : Fin (t.arm 0).length) : (t.mat *ᵥ t.canVec) (some ⟨0, j⟩) =
      (t.det • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨0, j⟩) := by
    rw [mat, spiderMat_mulVec_some _ _ t.canArm _ hc ha, g0,
      armCoeff_row _ _ [] (List.append_nil _).symm _ j j.isLt]
    simp [vD, Nat.ne_of_lt j.isLt]
  have r1 (j : Fin (t.arm 1).length) : (t.mat *ᵥ t.canVec) (some ⟨1, j⟩) =
      (t.det • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨1, j⟩) := by
    have h1 : t.arm 1 = t.C ++ [] := (List.append_nil _).symm
    rw [mat, spiderMat_mulVec_some _ _ t.canArm _ hc ha, g1,
      armCoeff_row _ _ _ h1 _ j j.isLt]
    have := j.isLt
    simp [arm] at this
    simp [vD, Nat.ne_of_lt this]
  have r2 (j : Fin (t.arm 2).length) : (t.mat *ᵥ t.canVec) (some ⟨2, j⟩) =
      (t.det • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨2, j⟩) := by
    rw [mat, spiderMat_mulVec_some _ _ t.canArm _ hc ha]
    have hj := j.isLt
    have hget : (t.arm 2)[(j : ℕ)] = (t.L ++ t.bD :: t.H)[(j : ℕ)]'(by rw [← h2]; exact hj) :=
      List.getElem_of_eq h2 _
    simp only [Pi.smul_apply, Pi.single_apply, vD, Option.some.injEq, Sigma.mk.injEq,
      heq_eq_eq, true_and, Fin.ext_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases lt_trichotomy (j : ℕ) t.L.length with h | h | h
    · -- a vertex of `Λ`
      rw [hget, List.getElem_append_left h, ite_eq_right (Nat.ne_of_lt h),
        ite_eq_left (show (j : ℕ) + 1 < (t.arm 2).length by omega), v2le _ h.le,
        v2le _ (by omega), (t.det_canBranch_succ j h).2]
      have hnext : t.canArm 2 (j + 2) = dH * Forest.det (t.canBranch (j + 1)) := by
        rcases Nat.lt_or_ge ((j : ℕ) + 1) t.L.length with h' | h'
        · rw [v2le _ (by omega), (t.det_canBranch_succ (j + 1) h').2]
        · have hj1 : (j : ℕ) + 1 = t.L.length := by omega
          rw [v2gt _ (by omega), show (j : ℕ) + 2 = t.L.length + 1 + 0 by omega,
            a2 0 (by omega), List.drop_zero, hj1, det_canBranch_length]
          ring
      rw [hnext, (t.det_canBranch_succ j h).1]
      ring
    · -- `D̃`
      obtain ⟨j, hj'⟩ := j
      simp only at h hget hj ⊢
      subst h
      have he : (t.L ++ t.bD :: t.H)[t.L.length]'(by simp) = t.bD := by simp
      have hnext : (if t.L.length + 1 < (t.arm 2).length then t.canArm 2 (t.L.length + 2)
          else 0) = -t.x * tailDet t.H := by
        by_cases hH : t.H = []
        · simp [hlen2, hH]
        · have hHl := List.length_pos_of_ne_nil hH
          rw [ite_eq_left (by omega), v2gt _ (by omega),
            show t.L.length + 2 = t.L.length + 1 + 1 by omega, a2 1 (by omega), List.drop_one,
            tailDet_of_ne_nil hH]
      have hdetD : t.det = -t.x * (t.bD * dH - tailDet t.H) -
          Forest.del (t.canBranch t.L.length) * dH := by
        rw [det_eq_at_D, Forest.treeDet_append, Forest.treeDet, Forest.det_ofChain,
          Forest.del_ofChain, ← det_canBranch_length, canBranch, List.take_length]
      rw [hget, he, ite_eq_left rfl, hnext, v2le _ le_rfl, v2gt _ (by omega),
        a2 0 (by omega), List.drop_zero, hdetD]
      ring
    · -- a vertex of `H`
      rw [v2gt _ (by omega), v2gt _ (by omega), ite_eq_right (show ¬(j : ℕ) = t.L.length by omega)]
      have hrow := armCoeff_row (t.arm 2) (t.arm 2) [] (List.append_nil _).symm (-t.x) j hj
      rw [ite_eq_right (Nat.ne_of_lt hj)] at hrow
      rw [← hrow]
      congr 2
      rw [v2gt _ (by omega)]
  ext v
  rcases v with _ | ⟨i, j⟩
  · rw [mat, spiderMat_mulVec_none _ _ t.canArm _ ha, Fin.sum_univ_three, g0, g1,
      armCoeff_one _ _ [] (List.append_nil _).symm,
      armCoeff_one _ _ _ (show t.arm 1 = t.C ++ [] from (List.append_nil _).symm),
      ite_eq_left (show 0 < (t.arm 2).length by omega)]
    have hv1 : t.canArm 2 1 =
        dH * Forest.treeDet t.b₂ (Forest.append t.branchL₁ (Forest.ofChain t.C)) := by
      have hB0 : Forest.det (t.canBranch 0) =
          Forest.treeDet t.b₂ (Forest.append t.branchL₁ (Forest.ofChain t.C)) := by
        rw [canBranch_zero, Forest.det_cons, Forest.det_nil, mul_one]
      by_cases hL : t.L = []
      · have hL0 : t.L.length = 0 := by simp [hL]
        have hx := t.det_canBranch_length
        rw [hL0] at hx
        rw [v2gt _ (by omega), show (1 : ℕ) = t.L.length + 1 + 0 by omega, a2 0 (by omega),
          List.drop_zero, ← hx, hB0]
        ring
      · have hL1 := List.length_pos_of_ne_nil hL
        rw [v2le _ (by omega), show (1 : ℕ) = 0 + 1 from rfl,
          (t.det_canBranch_succ 0 (by omega)).2, hB0]
    rw [hv1]
    simp only [Pi.smul_apply, Pi.single_apply, vD, reduceCtorEq, ite_false, smul_eq_mul,
      mul_zero, canVec]
    rw [Forest.treeDet, hrest, Forest.del_append, Forest.det_ofChain, Forest.del_ofChain,
      det_branchL₁, branchL₁, Forest.chainTo_ofChain, Forest.del_ofChain,
      show t.C = t.arm 1 from rfl, h0]
    ring
  · fin_cases i
    exacts [r0 j, r1 j, r2 j]

/-- The coefficient at `D̃` of the canonical divisor given by adjunction on a reduced tree of
determinant `-1`. -/
theorem K_vD (hdet : t.det = -1) (K : t.Vtx → ℤ) (hK : ∀ E, -(t.mat *ᵥ K) E = t.mat E E - 2) :
    K t.vD + 1 =
      t.x - chainDet t.H + chainDet t.H * (Forest.det t.branchL₁ - 1) * (chainDet t.C - 1) := by
  have hmat : t.mat *ᵥ t.canVec = -Pi.single t.vD 1 := by
    rw [mat_mulVec_canVec, hdet, neg_one_smul]
  -- `K(D̃) = K · D̃^* = Σ_E D̃^*(E) (K · E) = Σ_E D̃^*(E) (-2 - E²)`, by the symmetry of `M`
  have h1 : K t.vD = ∑ v, t.canVec v * (t.mat v v - 2) := by
    have hs := dotProduct_mulVec_comm t.mat_transpose K t.canVec
    rw [hmat, dotProduct_neg, dotProduct_single, mul_one] at hs
    have hsum : ∑ v, t.canVec v * (t.mat v v - 2) = -(t.canVec ⬝ᵥ (t.mat *ᵥ K)) := by
      rw [← dotProduct_neg, dotProduct]
      exact Finset.sum_congr rfl fun v _ => by rw [← hK v, Pi.neg_apply]
    rw [hsum, ← hs, neg_neg]
  have h2 : t.canVec ⬝ᵥ (t.mat *ᵥ fun _ => 1) = -1 := by
    rw [dotProduct_mulVec_comm t.mat_transpose, hmat, dotProduct_neg, dotProduct_single]
    simp
  have hend : ∀ i : Fin 3, (∑ j : Fin (t.arm i).length,
      if (j : ℕ) + 1 = (t.arm i).length then t.canVec (some ⟨i, j⟩) else 0) =
      if 0 < (t.arm i).length then t.canArm i (t.arm i).length else 0 := by
    intro i
    change (∑ j : Fin (t.arm i).length,
      if (j : ℕ) + 1 = (t.arm i).length then t.canArm i (j + 1) else 0) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun j => if j + 1 = (t.arm i).length then t.canArm i (j + 1) else 0)]
    exact sum_range_ite_last _ _
  have hl0 : 0 < (t.arm 0).length := by simp [arm]
  have hl2 : 0 < (t.arm 2).length := by simp [arm]
  have e0 : t.canArm 0 (t.arm 0).length = chainDet t.H * chainDet t.C := by
    simp [canArm, armCoeff]
  have e1 : t.canArm 1 (t.arm 1).length = chainDet t.H * Forest.det t.branchL₁ := by
    simp [canArm, armCoeff, arm]
  have e2 : t.canArm 2 (t.arm 2).length = -t.x := by
    simp [canArm, armCoeff, arm]
  rw [h1, mat, spider_sum_diag, ← mat, h2, Fin.sum_univ_three, Fin.sum_univ_three, hend, hend,
    hend, ite_eq_left hl0, ite_eq_left hl2, ite_eq_left hl0, ite_eq_left hl2, e0, e2]
  simp only [canVec]
  by_cases hC : t.C = []
  · have hl1 : ¬ 0 < (t.arm 1).length := by simp [arm, hC]
    rw [ite_eq_right hl1, ite_eq_right hl1, hC, chainDet_nil]
    ring
  · have hl1 : 0 < (t.arm 1).length := by
      simpa [arm] using List.length_pos_of_ne_nil hC
    rw [ite_eq_left hl1, ite_eq_left hl1, e1]
    ring

end ReducedTree

/-- The canonical divisor of `PencilSetting` has the coefficient `n - 1` at `D̃`, in agreement
with `prop:O-canonical` in paper I. -/
theorem PencilSetting.K_vD (S : PencilSetting) : S.K S.t.vD = S.d.n - 1 := by
  have h := S.t.K_vD S.det_eq S.K S.adjunction
  rw [S.det_branchL₁, S.x_eq, S.det_H, S.d.x_eq] at h
  linear_combination h

end PlaneJacobian.Orevkov
