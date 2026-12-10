module

public import PlaneJacobian.Orevkov.Examples
public import PlaneJacobian.Orevkov.Pencil
public import PlaneJacobian.Orevkov.Semidefinite
public import PlaneJacobian.Orevkov.Relations

/-!
# The geometric input of the pencil, as hypotheses

The main theorem of paper IV (Theorem 1.2) is proved in Section 4 of paper IV from facts about
the contracted compactification `X̃₀` of the domain of an Orevkov map. Mathlib has no intersection
theory on surfaces, so this file collects the facts that the arithmetic part of the proof uses into
the structure `PencilSetting`, and proves the arithmetic part from them. A divisor supported on the
boundary `∂X̃₀` is a vector `t.Vtx → ℤ`, and the intersection number of two such divisors is
`-(g ⬝ᵥ t.mat *ᵥ h)` (`ReducedTree.inter`).

The fields of `PencilSetting`, and where paper IV and paper I prove them:

* `d`: the numerical data with Orevkov's relations (Proposition 6.1 of paper I, the structure
  `OrevkovData` of `PlaneJacobian.Orevkov.Relations`).
* `t`, `det_eq`, `det_branchL₁`, `*_ge`, `det_*`, `x_eq`: the boundary of `X̃₀` is a tree of the
  shape of `ReducedTree`, of determinant `-1`, whose unnamed curves have self-intersection at most
  `-2`, with the determinants of Definition 3.3 and Lemma 3.4 in paper IV.
* `K`, `adjunction`: a canonical divisor `K` of `X̃₀`, as a combination of the boundary components
  (every divisor class of `X̃₀` is one, Section 3.1 of paper IV), and `K · E = -2 - E²` for
  every boundary component `E` (adjunction; the components are smooth rational curves).
* `PP`, `PQ`, `places_P`, `places_Q`: the polar divisors `P_P`, `P_Q` of `P` and `Q` are supported
  on the boundary and are linearly equivalent to the closures `Z_P`, `Z_Q` of general level curves,
  whose intersection numbers with the boundary components are those of Lemma 3.6 of paper IV.

Items (a) and (b) of Lemma 4.8 of paper IV (no pole of `P`, `Q` along `D̃` and `H`, and the
coefficients `n₁ d_D`, `n₁ d_R` at `L̃₁`) are not hypotheses: they follow from the others
(`PencilSetting.orders`).

The conclusions (`PencilSetting.pencil`) are the arithmetic part of items (a)–(c) of Theorem 1.2:
the divisor `G = U^* + d̃₂ D̃^*` is effective, `G · U = 1`, `G · D̃ = d̃₂`, `G · E = 0` for the
other components, `G` vanishes at `U` and `D̃`, `G · K = (d̃₂ - 1)(d_Λ - 1) - 2` (so the genus
of the fibers, given by `2g - 2 = G · K`, is `(d̃₂ - 1)(d_Λ - 1)/2`), and `P_P`, `P_Q` have the
coefficients `d̃₁' k_R`, `d̃₁' k_D` at `U`. Moreover, on the support of `G`, `P_Q = n₁ d_R G` and
`P_P = n₁ d_D G` if `d̃₁' = 1` (item (c) of Theorem 4.9, `PencilSetting.polar_one`), and
`k_D P_P - k_R P_Q = -m ι_D ι₂ G` if `d̃₁' = 2` (the first step of the proof of item (d) of
Theorem 4.11, `PencilSetting.polar_two`). The rest of the proof of Theorem 1.2 (that `|G|` is
a pencil, through Lemmas 4.4, 4.5, 4.6 and 4.7) is in `PlaneJacobian.Orevkov.PencilGeometry`,
with these lemmas as the further hypotheses `PencilGeometry`. Item (d) of Theorem 1.2 (the degree
of the pencil) is in `PlaneJacobian.Orevkov.PencilDegree`, from the further hypotheses
`LineSetting`.

`PencilSetting.example₉` and `PencilSetting.example₁₂` are instances, built from the solutions of
Orevkov's relations with `N = 9` and `N = 12` (`d̃₁' = 1` and `2`), that satisfy the hypotheses
of `PencilSetting.pencil`. So the hypotheses are not contradictory.
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

namespace ReducedTree

variable (t : ReducedTree)

/-- The intersection number of two divisors supported on the boundary. -/
def inter (g h : t.Vtx → ℤ) : ℤ := -(g ⬝ᵥ (t.mat *ᵥ h))

/-- The end `w_s` of the chain `A`. -/
def vAend (h : 0 < t.A.length) : t.Vtx := t.vA ⟨t.A.length - 1, by omega⟩

end ReducedTree

/-- The facts about the contracted compactification of an Orevkov map that the arithmetic part of the
proof of Theorem 1.2 in paper IV uses. See the module docstring for the source of each field. -/
structure PencilSetting where
  /-- The numerical data. -/
  d : OrevkovData
  /-- The boundary of the contracted compactification. -/
  t : ReducedTree
  det_eq : t.det = -1
  det_branchL₁ : Forest.det t.branchL₁ = 1
  A_ge : ∀ b ∈ t.A, 2 ≤ b
  B_ge : ∀ b ∈ t.B, 2 ≤ b
  C_ge : ∀ b ∈ t.C, 2 ≤ b
  L_ge : ∀ b ∈ t.L, 2 ≤ b
  H_ge : ∀ b ∈ t.H, 2 ≤ b
  det_A : chainDet t.A = d.tdD
  det_B : chainDet t.B = d.tdQ
  det_C : chainDet t.C = d.td₂
  det_L : chainDet t.L = d.dΛ
  det_H : chainDet t.H = d.dH
  x_eq : t.x = d.x
  /-- The coefficients `o(E)` of the canonical divisor. -/
  K : t.Vtx → ℤ
  /-- The coefficients of the polar divisor `P_P`. -/
  PP : t.Vtx → ℤ
  /-- The coefficients of the polar divisor `P_Q`. -/
  PQ : t.Vtx → ℤ
  /-- Adjunction: `K · E = -2 - E²`. -/
  adjunction : ∀ E, -(t.mat *ᵥ K) E = t.mat E E - 2
  /-- `P_P · E = Z_P · E`, with `Z_P` as in item (b) of Lemma 3.6 in paper IV. -/
  places_P : 0 < t.A.length →
    -(t.mat *ᵥ PP) = d.kR • Pi.single t.vL₁ 1 + (d.m * d.dD * d.d₂) • Pi.single t.vD 1
  /-- `P_Q · E = Z_Q · E`, with `Z_Q` as in item (a) of Lemma 3.6 in paper IV. -/
  places_Q : ∀ h : 0 < t.A.length,
    -(t.mat *ᵥ PQ) = Pi.single (t.vAend h) 1 + d.kD • Pi.single t.vL₁ 1 +
      (d.m * d.dR * d.d₂) • Pi.single t.vD 1

/-! ### Symmetry and the diagonal of the spider matrix -/

/-- The spider matrix is symmetric. -/
theorem spiderMat_transpose {k : ℕ} (b : ℤ) (arms : Fin k → List ℤ) :
    (spiderMat b arms)ᵀ = spiderMat b arms := by
  ext u v
  rcases u with _ | ⟨i, j⟩ <;> rcases v with _ | ⟨i', j'⟩
  · rfl
  · rfl
  · rfl
  · simp only [transpose_apply, spiderMat, of_apply]
    by_cases hi : i = i'
    · subst hi
      by_cases hj : j = j'
      · subst hj; rfl
      · have h : (j : ℕ) ≠ j' := fun h => hj (Fin.ext h)
        simp [h, Ne.symm h, or_comm]
    · simp [hi, Ne.symm hi]

/-- For a symmetric matrix, `g ⬝ᵥ (M *ᵥ h) = h ⬝ᵥ (M *ᵥ g)`. -/
theorem dotProduct_mulVec_comm {V : Type*} [Fintype V] {M : Matrix V V ℤ} (hM : Mᵀ = M)
    (g h : V → ℤ) : g ⬝ᵥ (M *ᵥ h) = h ⬝ᵥ (M *ᵥ g) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- The sum of `g v (M v v - 2)` over the vertices of a spider: the term `g ⬝ᵥ (M *ᵥ 1)`, plus a
correction at the centre (its valency minus `2`) and at the free end of every arm (valency `1`). -/
theorem spider_sum_diag {k : ℕ} (b : ℤ) (arms : Fin k → List ℤ) (g : SpiderVert arms → ℤ) :
    ∑ v, g v * (spiderMat b arms v v - 2) =
      g ⬝ᵥ (spiderMat b arms *ᵥ fun _ => 1) +
        g none * ((∑ i, if 0 < (arms i).length then (1 : ℤ) else 0) - 2) -
        ∑ i, ∑ j : Fin (arms i).length,
          if (j : ℕ) + 1 = (arms i).length then g (some ⟨i, j⟩) else 0 := by
  have hone := spiderMat_mulVec_some b arms (fun _ _ => 1) (fun _ => (1 : ℤ)) (fun _ => rfl)
    (fun _ _ => rfl)
  have hnone := spiderMat_mulVec_none b arms (fun _ _ => 1) (fun _ => (1 : ℤ)) (fun _ _ => rfl)
  rw [dotProduct, Fintype.sum_option, Fintype.sum_option, Fintype.sum_sigma, Fintype.sum_sigma,
    hnone]
  have hs : ∀ (i : Fin k) (j : Fin (arms i).length),
      g (some ⟨i, j⟩) * (spiderMat b arms (some ⟨i, j⟩) (some ⟨i, j⟩) - 2) =
        g (some ⟨i, j⟩) * (spiderMat b arms *ᵥ fun _ => 1) (some ⟨i, j⟩) -
          if (j : ℕ) + 1 = (arms i).length then g (some ⟨i, j⟩) else 0 := by
    intro i j
    rw [hone]
    have hj := j.isLt
    simp only [spiderMat, of_apply, ite_true, Fin.getElem_fin]
    split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hs, Finset.sum_sub_distrib]
  simp only [spiderMat, of_apply]
  ring

/-- The sum of `F (j + 1)` over the last index `j` of `range n`. -/
theorem sum_range_ite_last (n : ℕ) (F : ℕ → ℤ) :
    ∑ j ∈ Finset.range n, (if j + 1 = n then F (j + 1) else 0) = if 0 < n then F n else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
      simp only [Finset.mem_range] at hj
      simp only [Nat.add_right_cancel_iff]
      exact ite_eq_right (by omega)]
    simp

namespace ReducedTree

variable (t : ReducedTree)

/-- The matrix of the contracted boundary is symmetric. -/
theorem mat_transpose : t.matᵀ = t.mat := spiderMat_transpose _ _

/-- The sum of `gCoeff` over the free end of an arm. -/
theorem sum_gCoeff_end (head : List ℤ) (i : Fin 3) :
    (∑ j : Fin (t.arm i).length,
      if (j : ℕ) + 1 = (t.arm i).length then t.gCoeff head (some ⟨i, j⟩) else 0) =
      if 0 < (t.arm i).length then t.gArm head i (t.arm i).length else 0 := by
  simp_rw [gCoeff_some]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if j + 1 = (t.arm i).length then t.gArm head i (j + 1) else 0)]
  exact sum_range_ite_last _ _

/-- The intersection number of `G = gCoeff head` with a divisor `K` that satisfies the adjunction
formula, from the equations `G · E` of `G`: only `L̃₂` (of valency `3`) and the free end of `C`
contribute, besides the sum of the right-hand sides of the equations. -/
theorem inter_gCoeff (head : List ℤ) (K : t.Vtx → ℤ)
    (hK : ∀ E, -(t.mat *ᵥ K) E = t.mat E E - 2) (hhead : head.length < (t.arm 0).length)
    (hC : t.C ≠ []) (u : t.Vtx) (c : ℤ)
    (heq : -(t.mat *ᵥ t.gCoeff head) = Pi.single u 1 + c • Pi.single t.vD 1) :
    t.inter (t.gCoeff head) K = -(1 + c) + chainDet t.L * chainDet t.C - chainDet t.L := by
  have h1 : t.inter (t.gCoeff head) K = ∑ v, t.gCoeff head v * (t.mat v v - 2) := by
    rw [inter, ← dotProduct_neg, dotProduct]
    exact Finset.sum_congr rfl fun v _ => by rw [← hK v, Pi.neg_apply]
  have h2 : t.gCoeff head ⬝ᵥ (t.mat *ᵥ fun _ => 1) = -(1 + c) := by
    rw [dotProduct_mulVec_comm t.mat_transpose, ← neg_neg (t.mat *ᵥ t.gCoeff head), heq,
      dotProduct_neg, dotProduct_add, dotProduct_smul, dotProduct_single, dotProduct_single]
    simp
  have hl0 : 0 < (t.arm 0).length := by simp [arm]
  have hl1 : 0 < (t.arm 1).length := by
    simp only [arm, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact List.length_pos_of_ne_nil hC
  have hl2 : 0 < (t.arm 2).length := by simp [arm]
  have e0 : t.gArm head 0 (t.arm 0).length = 0 := by
    simp only [gArm, Matrix.cons_val_zero, armCoeff]
    exact ite_eq_right (by omega)
  have e1 : t.gArm head 1 (t.arm 1).length = chainDet t.L := by
    simp [gArm, armCoeff, arm]
  have e2 : t.gArm head 2 (t.arm 2).length = 0 := by
    simp [gArm, armCoeff, arm]
  rw [h1, mat, spider_sum_diag, ← mat, h2, Fin.sum_univ_three, Fin.sum_univ_three,
    sum_gCoeff_end, sum_gCoeff_end, sum_gCoeff_end, ite_eq_left hl0, ite_eq_left hl1,
    ite_eq_left hl2, ite_eq_left hl0, ite_eq_left hl1, ite_eq_left hl2, e0, e1, e2]
  simp only [gCoeff]
  ring

end ReducedTree

/-! ### Vectors with prescribed equations along the spider -/

/-- `det l · tailDet (l ++ r) - tailDet l · det (l ++ r) = tailDet r` (from `chainProd_det`). -/
theorem chainDet_mul_tailDet_append (l r : List ℤ) :
    chainDet l * tailDet (l ++ r) - tailDet l * chainDet (l ++ r) = tailDet r := by
  have e1 : chainDet (l ++ r) =
      chainProd l 0 0 * chainProd r 0 0 + chainProd l 0 1 * chainProd r 1 0 := by
    rw [← chainProd_zero_zero, chainProd_append, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : tailDet (l ++ r) =
      chainProd l 1 0 * chainProd r 0 0 + chainProd l 1 1 * chainProd r 1 0 := by
    rw [← chainProd_one_zero, chainProd_append, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e1, e2, ← chainProd_zero_zero l, ← chainProd_one_zero l, ← chainProd_one_zero r]
  linear_combination chainProd r 1 0 * chainProd_det l

/-- The sum of two `armCoeff` along the same arm: `γ` times the determinants of the parts of the
whole arm `l` beyond each vertex, plus `armCoeff head c`. It satisfies the equation of the arm at
every vertex except the first vertex of `rest`, where it gives `-c` (as `armCoeff_row`). -/
theorem armCoeff_add_row (l head rest : List ℤ) (hl : l = head ++ rest) (γ c : ℤ) (j : ℕ)
    (hj : j < l.length) :
    l[j] * (armCoeff l γ (j + 1) + armCoeff head c (j + 1)) - (armCoeff l γ j + armCoeff head c j) -
        (if j + 1 < l.length then armCoeff l γ (j + 2) + armCoeff head c (j + 2) else 0) =
      if j = head.length then -c else 0 := by
  have hf := armCoeff_row l l [] (List.append_nil l).symm γ j hj
  have hg := armCoeff_row l head rest hl c j hj
  rw [ite_eq_right (Nat.ne_of_lt hj)] at hf
  by_cases h : j + 1 < l.length
  · simp only [ite_eq_left h] at hf hg ⊢
    linear_combination hf + hg
  · simp only [ite_eq_right h] at hf hg ⊢
    linear_combination hf + hg

namespace ReducedTree

variable (t : ReducedTree)

/-- The coefficients of `candVec` along the three arms, shifted by one as in
`spiderMat_mulVec_some`. -/
def candArm (head : List ℤ) (γ c cC cL : ℤ) : Fin 3 → ℕ → ℤ :=
  ![fun j => armCoeff (t.arm 0) γ j + armCoeff head c j, armCoeff t.C cC, armCoeff t.L cL]

/-- A vector on the contracted boundary built from `armCoeff`: on the arm `B, L̃₁, A`, `γ` times the
determinants of the parts of the arm beyond each vertex plus `armCoeff head c`; on `C`,
`armCoeff t.C cC`; on `Λ, D̃, H`, `armCoeff t.L cL` (so `0` at `D̃` and on `H`). The divisors
`P_P` and `k_R P_Q - k_D P_P` of `PencilSetting.orders` are of this form. -/
def candVec (head : List ℤ) (γ c cC cL : ℤ) : t.Vtx → ℤ
  | none => cL * chainDet t.L
  | some ⟨i, j⟩ => t.candArm head γ c cC cL i (j + 1)

/-- The equations of `candVec`: `-(mat *ᵥ candVec)` is `c` at the first vertex after `head` on the
arm `0`, `cL` at `D̃`, and `0` elsewhere, if the three arms agree at the centre and the equation
at the centre holds. -/
theorem neg_mat_mulVec_candVec (head rest : List ℤ) (harm : t.B ++ t.b₁ :: t.A = head ++ rest)
    (n : Fin (t.arm 0).length) (hn : (n : ℕ) = head.length) (γ c cC cL : ℤ)
    (e0 : γ * chainDet (t.arm 0) + c * chainDet head = cL * chainDet t.L)
    (e1 : cC * chainDet t.C = cL * chainDet t.L)
    (hF2 : t.b₂ * (cL * chainDet t.L) = γ * tailDet (t.arm 0) + c * tailDet head +
      cC * tailDet t.C + cL * tailDet t.L) :
    -(t.mat *ᵥ t.candVec head γ c cC cL) =
      c • Pi.single (some ⟨0, n⟩) 1 + cL • Pi.single t.vD 1 := by
  have hc : ∀ i, t.candArm head γ c cC cL i 0 = t.candVec head γ c cC cL none := by
    intro i
    fin_cases i <;> simp [candArm, candVec, armCoeff, e0, e1]
  have ha : ∀ i j, t.candVec head γ c cC cL (some ⟨i, j⟩) = t.candArm head γ c cC cL i (j + 1) :=
    fun _ _ => rfl
  have h0 : t.arm 0 = head ++ rest := harm
  have h1 : t.arm 1 = t.C ++ [] := (List.append_nil _).symm
  have h2 : t.arm 2 = t.L ++ t.bD :: t.H := rfl
  have g0 : t.candArm head γ c cC cL 0 = fun j => armCoeff (t.arm 0) γ j + armCoeff head c j := rfl
  have g1 : t.candArm head γ c cC cL 1 = armCoeff t.C cC := rfl
  have g2 : t.candArm head γ c cC cL 2 = armCoeff t.L cL := rfl
  have r0 (j : Fin (t.arm 0).length) : (-(t.mat *ᵥ t.candVec head γ c cC cL)) (some ⟨0, j⟩) =
      (c • Pi.single (some ⟨0, n⟩) 1 + cL • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨0, j⟩) := by
    rw [Pi.neg_apply, mat, spiderMat_mulVec_some _ _ (t.candArm head γ c cC cL) _ hc ha, g0]
    simp only []
    rw [armCoeff_add_row _ _ _ h0 γ c j j.isLt]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, vD, smul_eq_mul]
    simp [Fin.ext_iff, hn]
    split_ifs <;> simp
  have r1 (j : Fin (t.arm 1).length) : (-(t.mat *ᵥ t.candVec head γ c cC cL)) (some ⟨1, j⟩) =
      (c • Pi.single (some ⟨0, n⟩) 1 + cL • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨1, j⟩) := by
    rw [Pi.neg_apply, mat, spiderMat_mulVec_some _ _ (t.candArm head γ c cC cL) _ hc ha, g1,
      armCoeff_row _ _ _ h1 _ j j.isLt]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, vD, smul_eq_mul]
    have := j.isLt
    simp [arm] at this
    simp [Nat.ne_of_lt this]
  have r2 (j : Fin (t.arm 2).length) : (-(t.mat *ᵥ t.candVec head γ c cC cL)) (some ⟨2, j⟩) =
      (c • Pi.single (some ⟨0, n⟩) 1 + cL • Pi.single t.vD 1 : t.Vtx → ℤ) (some ⟨2, j⟩) := by
    rw [Pi.neg_apply, mat, spiderMat_mulVec_some _ _ (t.candArm head γ c cC cL) _ hc ha, g2,
      armCoeff_row _ _ _ h2 _ j j.isLt]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, vD, smul_eq_mul]
    simp [Fin.ext_iff]
    split_ifs <;> simp
  have hpos : 0 < (t.arm 0).length := by simp [arm]
  have a0 : (if 0 < (t.arm 0).length then t.candArm head γ c cC cL 0 1 else 0) =
      γ * tailDet (t.arm 0) + c * tailDet head := by
    have k1 := armCoeff_one (t.arm 0) (t.arm 0) [] (List.append_nil _).symm γ
    have k2 := armCoeff_one (t.arm 0) head rest h0 c
    rw [ite_eq_left hpos] at k1 k2 ⊢
    simp only [g0, k1, k2]
  ext v
  rcases v with _ | ⟨i, j⟩
  · rw [Pi.neg_apply, mat, spiderMat_mulVec_none _ _ (t.candArm head γ c cC cL) _ ha,
      Fin.sum_univ_three, a0, g1, g2, armCoeff_one _ _ _ h1, armCoeff_one _ _ _ h2]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, vD, reduceCtorEq, ite_false,
      smul_eq_mul, mul_zero, add_zero, candVec]
    linear_combination -hF2
  · fin_cases i
    exacts [r0 j, r1 j, r2 j]

/-- `candVec` vanishes at `D̃`. -/
theorem candVec_vD (head : List ℤ) (γ c cC cL : ℤ) : t.candVec head γ c cC cL t.vD = 0 := by
  simp [candVec, candArm, vD, armCoeff]

/-- `candVec` vanishes on `H`. -/
theorem candVec_vH (head : List ℤ) (γ c cC cL : ℤ) (i : Fin t.H.length) :
    t.candVec head γ c cC cL (t.vH i) = 0 := by
  simp [candVec, candArm, vH, armCoeff]
  omega

/-- `-x`, expanded at `L̃₂` along `Λ` (`x` is minus the determinant of the branch at `D̃` that
contains `L̃₂`). -/
theorem neg_x_eq (hT : Forest.det t.branchL₁ = 1) :
    -t.x = chainDet t.L * (t.b₂ * chainDet t.C - tailDet (t.arm 0) * chainDet t.C - tailDet t.C) -
      tailDet t.L * chainDet t.C := by
  have hb : t.branchL₁ = Forest.ofChain (t.arm 0) := by
    rw [branchL₁, Forest.chainTo_ofChain]
    rfl
  obtain ⟨h00, h01, -, -⟩ := chainProd_reverse t.L
  have hxd := (Forest.detPair_chainTo t.L.reverse t.b₂
    (Forest.append t.branchL₁ (Forest.ofChain t.C))).1
  rw [← neg_neg (Forest.det _), ← x, h00, h01, chainProd_zero_zero, chainProd_one_zero, hb] at hxd
  simp only [Forest.treeDet, Forest.det_append, Forest.del_append, Forest.det_ofChain,
    Forest.del_ofChain] at hxd
  rw [hb, Forest.det_ofChain] at hT
  rw [hT] at hxd
  linear_combination hxd

end ReducedTree

/-- Items (a) and (b) of Lemma 4.8 in paper IV, from the tree, Lemma 3.6 and the relations:
`P` and `Q` have no pole along `D̃` and the components of `H`, and the coefficients of `P_P` and
`P_Q` at `L̃₁` are `n₁ d_D` and `n₁ d_R`. -/
theorem PencilSetting.orders (S : PencilSetting) (hA : 0 < S.t.A.length) :
    S.PP S.t.vD = 0 ∧ S.PQ S.t.vD = 0 ∧ (∀ i, S.PP (S.t.vH i) = 0) ∧ (∀ i, S.PQ (S.t.vH i) = 0) ∧
      S.PP S.t.vL₁ = S.d.n₁ * S.d.dD ∧ S.PQ S.t.vL₁ = S.d.n₁ * S.d.dR := by
  -- `P_P = candVec B (n₁ ι_D) k_R (m d_D ι₂ d_Λ) (m d_D d₂)` and
  -- `k_R P_Q = k_D P_P + m ι_D ι₂ V` with
  -- `V = candVec (B, L̃₁, w₁, …, w_{s-1}) (d_Λ d̃₂ - x det(B, L̃₁, w₁, …, w_{s-1})) x d_Λ d̃₂`;
  -- `P_P` and `V` vanish at `D̃` and on `H`. The value of `P_Q` at `L̃₁` follows from
  -- `P_Q · P_P = P_P · P_Q`.
  have hdet : S.t.mat.det = -1 := S.t.det_mat.trans S.det_eq
  have hAne : S.t.A ≠ [] := List.ne_nil_of_length_pos hA
  have hT : chainDet (S.t.arm 0) = 1 := by
    have h := S.det_branchL₁
    rwa [ReducedTree.det_branchL₁] at h
  have hx := S.t.neg_x_eq S.det_branchL₁
  rw [S.det_C, S.det_L, S.x_eq] at hx
  have hkR : S.d.kR ≠ 0 := S.d.kR_pos.ne'
  -- `P_P`
  have eM : S.d.m * S.d.dD * S.d.ι₂ * S.d.dΛ * S.d.td₂ = S.d.n₁ * S.d.ιD + S.d.kR * S.d.tdQ := by
    linear_combination S.d.ιD * S.d.td₁'_mul + S.d.tdQ * S.d.x_mul -
      S.d.m * S.d.ιD * S.d.ι₂ * S.d.rel10' + S.d.m * S.d.dΛ * S.d.d₂ * S.d.rel11_dD +
      S.d.m * S.d.dΛ * (S.d.ιD * S.d.tdD - S.d.dD) * S.d.rel11_d₂
  have eD : S.d.m * S.d.dD * S.d.d₂ = S.d.m * S.d.dD * S.d.ι₂ * S.d.td₂ := by
    linear_combination S.d.m * S.d.dD * S.d.rel11_d₂
  have hcB : S.d.tdQ * tailDet (S.t.arm 0) - tailDet S.t.B * chainDet (S.t.arm 0) = S.d.tdD := by
    have h := chainDet_mul_tailDet_append S.t.B (S.t.b₁ :: S.t.A)
    rw [tailDet_cons, S.det_A, S.det_B] at h
    exact h
  have hPc : -(S.t.mat *ᵥ S.t.candVec S.t.B (S.d.n₁ * S.d.ιD) S.d.kR
      (S.d.m * S.d.dD * S.d.ι₂ * S.d.dΛ) (S.d.m * S.d.dD * S.d.d₂)) =
      S.d.kR • Pi.single S.t.vL₁ 1 + (S.d.m * S.d.dD * S.d.d₂) • Pi.single S.t.vD 1 :=
    S.t.neg_mat_mulVec_candVec S.t.B (S.t.b₁ :: S.t.A) rfl ⟨S.t.B.length, by
      simp [ReducedTree.arm]⟩ rfl _ _ _ _ (by
        rw [hT, S.det_B, S.det_L]
        linear_combination -eM - S.d.m * S.d.dD * S.d.dΛ * S.d.rel11_d₂) (by
        rw [S.det_C, S.det_L]
        linear_combination (-(S.d.m * S.d.dD * S.d.dΛ)) * S.d.rel11_d₂) (by
        rw [S.det_L]
        linear_combination (S.t.b₂ * S.d.dΛ - tailDet S.t.L) * eD -
          S.d.m * S.d.dD * S.d.ι₂ * hx + tailDet (S.t.arm 0) * eM + S.d.kR * hcB +
          S.d.kR * tailDet S.t.B * hT - S.d.tdD * S.d.x_mul -
          S.d.m * S.d.ι₂ * S.d.x * S.d.rel11_dD)
  have hPP : S.PP = S.t.candVec S.t.B (S.d.n₁ * S.d.ιD) S.d.kR
      (S.d.m * S.d.dD * S.d.ι₂ * S.d.dΛ) (S.d.m * S.d.dD * S.d.d₂) :=
    (eq_adjugate_mulVec hdet (S.places_P hA)).trans (eq_adjugate_mulVec hdet hPc).symm
  have hPPD : S.PP S.t.vD = 0 := by rw [hPP]; exact S.t.candVec_vD _ _ _ _ _
  have hPPH : ∀ i, S.PP (S.t.vH i) = 0 := fun i => by rw [hPP]; exact S.t.candVec_vH _ _ _ _ _ i
  have hPPL : S.PP S.t.vL₁ = S.d.n₁ * S.d.dD := by
    rw [hPP, S.d.rel11_dD, ← S.det_A]
    simp [ReducedTree.candVec, ReducedTree.candArm, ReducedTree.vL₁, armCoeff, ReducedTree.arm]
    ring
  have hPPend : S.PP (S.t.vAend hA) = S.d.n₁ * S.d.ιD := by
    rw [hPP]
    simp only [ReducedTree.candVec, ReducedTree.vAend, ReducedTree.vA, ReducedTree.arm,
      Fin.isValue, cons_val_zero, ReducedTree.candArm, armCoeff, List.length_append,
      List.length_cons, cons_val', Order.add_one_le_iff, cons_val_fin_one]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), List.drop_of_length_le (by simp; omega)]
    simp
  -- `V`
  have hsplit : S.t.B ++ S.t.b₁ :: S.t.A =
      (S.t.B ++ S.t.b₁ :: S.t.A.dropLast) ++ [S.t.A.getLast hAne] := by
    conv_lhs => rw [← List.dropLast_append_getLast hAne]
    simp
  have hcV : chainDet (S.t.B ++ S.t.b₁ :: S.t.A.dropLast) * tailDet (S.t.arm 0) -
      tailDet (S.t.B ++ S.t.b₁ :: S.t.A.dropLast) * chainDet (S.t.arm 0) = 1 := by
    have h := chainDet_mul_tailDet_append (S.t.B ++ S.t.b₁ :: S.t.A.dropLast) [S.t.A.getLast hAne]
    rw [← hsplit, tailDet_cons, chainDet_nil] at h
    exact h
  have hVc : -(S.t.mat *ᵥ S.t.candVec (S.t.B ++ S.t.b₁ :: S.t.A.dropLast)
      (S.d.dΛ * S.d.td₂ - S.d.x * chainDet (S.t.B ++ S.t.b₁ :: S.t.A.dropLast)) S.d.x S.d.dΛ
      S.d.td₂) = S.d.x • Pi.single (S.t.vAend hA) 1 + S.d.td₂ • Pi.single S.t.vD 1 :=
    S.t.neg_mat_mulVec_candVec _ _ hsplit ⟨S.t.B.length + 1 + (S.t.A.length - 1), by
      simp [ReducedTree.arm]; omega⟩ (by simp; omega) _ _ _ _ (by
        rw [hT, S.det_L]
        ring) (by
        rw [S.det_C, S.det_L]
        ring) (by
        rw [S.det_L]
        linear_combination -hx + S.d.x * hcV +
          S.d.x * tailDet (S.t.B ++ S.t.b₁ :: S.t.A.dropLast) * hT)
  set V := S.t.candVec (S.t.B ++ S.t.b₁ :: S.t.A.dropLast)
    (S.d.dΛ * S.d.td₂ - S.d.x * chainDet (S.t.B ++ S.t.b₁ :: S.t.A.dropLast)) S.d.x S.d.dΛ
    S.d.td₂
  -- `k_R P_Q = k_D P_P + m ι_D ι₂ V`
  have eQ : -(S.t.mat *ᵥ (S.d.kR • S.PQ)) = S.d.kR • (Pi.single (S.t.vAend hA) 1 +
      S.d.kD • Pi.single S.t.vL₁ 1 + (S.d.m * S.d.dR * S.d.d₂) • Pi.single S.t.vD 1) := by
    rw [mulVec_smul, ← smul_neg, S.places_Q hA]
  have eP : -(S.t.mat *ᵥ (S.d.kD • S.PP + (S.d.m * S.d.ιD * S.d.ι₂) • V)) =
      S.d.kR • (Pi.single (S.t.vAend hA) 1 + S.d.kD • Pi.single S.t.vL₁ 1 +
        (S.d.m * S.d.dR * S.d.d₂) • Pi.single S.t.vD 1) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, neg_add, ← smul_neg, ← smul_neg, S.places_P hA, hVc]
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (Pi.single (S.t.vAend hA) 1 : S.t.Vtx → ℤ) v * S.d.x_mul +
      (Pi.single S.t.vD 1 : S.t.Vtx → ℤ) v * (S.d.m * S.d.d₂ * (S.d.rel12_D - S.d.rel12_R) -
        S.d.m * S.d.ιD * S.d.rel11_d₂)
  have hkey : S.d.kR • S.PQ = S.d.kD • S.PP + (S.d.m * S.d.ιD * S.d.ι₂) • V :=
    (eq_adjugate_mulVec hdet eQ).trans (eq_adjugate_mulVec hdet eP).symm
  have hPQ0 : ∀ v, S.PP v = 0 → V v = 0 → S.PQ v = 0 := by
    intro v hP hV0
    have h := congrFun hkey v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP, hV0, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hkR
  have hPQD : S.PQ S.t.vD = 0 := hPQ0 _ hPPD (S.t.candVec_vD _ _ _ _ _)
  refine ⟨hPPD, hPQD, hPPH, fun i => hPQ0 _ (hPPH i) (S.t.candVec_vH _ _ _ _ _ i), hPPL, ?_⟩
  -- `P_Q · P_P = P_P · P_Q`
  have h := dotProduct_mulVec_comm S.t.mat_transpose S.PQ S.PP
  rw [← neg_neg (S.t.mat *ᵥ S.PP), ← neg_neg (S.t.mat *ᵥ S.PQ), S.places_P hA, S.places_Q hA]
    at h
  simp only [dotProduct_neg, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul,
    mul_one, hPQD, hPPD, hPPL, hPPend] at h
  refine mul_left_cancel₀ hkR ?_
  linear_combination -h + S.d.n₁ * (S.d.rel12_D - S.d.rel12_R)

namespace PencilSetting

variable (S : PencilSetting)

/-- Relation (10) with the determinants of the chains, the form of `(1a)` used in
`PlaneJacobian.Orevkov.Pencil`. -/
theorem x_mul_det_B :
    S.t.x * chainDet S.t.B = chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - S.d.td₁' := by
  rw [S.x_eq, S.det_B, S.det_L, S.det_A, S.det_C]
  exact S.d.rel10'

/-- `x ≥ 1`. -/
theorem one_le_x : 1 ≤ S.t.x := by
  rw [S.x_eq]; exact S.d.x_pos

/-- `(1b)`: `x < d̃_D`. -/
theorem x_lt_tdD (hx : S.d.dH + S.d.n < S.d.tdD) : S.t.x < chainDet S.t.A := by
  rw [S.x_eq, S.d.x_eq, S.det_A]; exact hx

/-- Under `(1b)` the chain `A` is not empty. -/
theorem A_length_pos (hx : S.d.dH + S.d.n < S.d.tdD) : 0 < S.t.A.length := by
  have h := S.x_lt_tdD hx
  have := S.one_le_x
  rcases hA : S.t.A with _ | ⟨b, l⟩
  · rw [hA, chainDet_nil] at h; omega
  · simp

/-- The parity lemma (Lemma 4.10 in paper IV) applied to the tree: if `d̃₁' = 2` and
`d_H + n < d̃_D`, then `A = 2, β, A₃` with `det A₃ = x`. -/
theorem A_eq_of_two (hS : S.d.td₁' = 2) (hx : S.d.dH + S.d.n < S.d.tdD) :
    ∃ bU A₃, S.t.A = 2 :: bU :: A₃ ∧ chainDet A₃ = S.t.x := by
  have hdet := S.det_eq
  have hcop := S.t.isCoprime hdet
  have hw := S.t.weights hdet S.det_branchL₁
  have hdHx : IsCoprime S.d.dH S.d.x := by
    rw [← S.det_H, ← S.x_eq]; exact hcop.2.2
  let w : Weights S.d := ⟨S.t.td₁₀, S.t.dA₀, by
    rw [← S.x_eq, ← S.det_L, ← S.det_H, ← S.det_C]; exact hw.1, by
    rw [← S.det_A, ← S.det_C, ← S.det_B]; exact hw.2⟩
  obtain ⟨b, A', hA⟩ : ∃ b A', S.t.A = b :: A' := by
    have := S.A_length_pos hx
    rcases h : S.t.A with _ | ⟨b, l⟩
    · rw [h] at this; simp at this
    · exact ⟨b, l, rfl⟩
  have hAge := S.A_ge
  rw [hA] at hAge
  have hb : 2 ≤ b := hAge b List.mem_cons_self
  have hA'ge : ∀ c ∈ A', 2 ≤ c := fun c hc => hAge c (List.mem_cons_of_mem _ hc)
  -- the expansion of `det ∂X̃₀ = -1` at `L̃₁` gives `q_A d̃₁⁰ ≡ 1 (mod d̃_D)`
  have hq : S.d.tdD ∣ chainDet A' * w.td₁₀ - 1 := by
    have h := (S.t.det_eq_at_L₁).symm.trans hdet
    rw [Forest.treeDet_append, Forest.treeDet, Forest.det_ofChain, Forest.del_ofChain] at h
    rw [← S.det_A]
    refine ⟨S.t.b₁ * w.td₁₀ - Forest.del (Forest.chainTo S.t.B.reverse S.t.b₂
      (Forest.append (Forest.ofChain S.t.C) S.t.branchD)), ?_⟩
    have e : w.td₁₀ = S.t.td₁₀ := rfl
    rw [e, ReducedTree.td₁₀]
    rw [hA] at h ⊢
    rw [tailDet_cons] at h
    linear_combination -h
  have hq₀ : 0 < chainDet A' := one_le_chainDet hA'ge
  have hq₁ : chainDet A' < S.d.tdD := by
    rw [← S.det_A, hA]; exact chainDet_tail_lt hAge
  have hxD : S.d.x < S.d.tdD := by rw [S.d.x_eq]; exact hx
  have h2 := w.two_mul_qA hS hdHx (chainDet A') hq hq₀ hq₁ hxD
  rw [← S.det_A, hA, chainDet_cons, ← S.x_eq] at h2
  have hx1 := S.one_le_x
  obtain ⟨hτ0, hτ1⟩ := tailDet_bounds hA'ge
  have hb2 : b = 2 := by
    by_contra hne
    have : 3 ≤ b := by omega
    nlinarith
  subst hb2
  have hτ : tailDet A' = S.t.x := by linarith
  rcases A' with _ | ⟨bU, A₃⟩
  · simp at hτ; omega
  · exact ⟨bU, A₃, hA, by rw [← hτ, tailDet_cons]⟩

/-- The common part of the two cases of `pencil`: the equations of `G`, `G · K`, and the
coefficients of `P_P` and `P_Q` at `U`, from the coefficients `gCoeff head` of `G`. -/
theorem pencil_core (i : Fin S.t.A.length) (head : List ℤ)
    (hG : dualVec S.t.mat (S.t.vA i) + S.d.td₂ • dualVec S.t.mat S.t.vD = S.t.gCoeff head)
    (hhead : head.length < (S.t.arm 0).length)
    (hL₁ : S.t.gCoeff head S.t.vL₁ = S.d.td₁')
    (hend : S.t.gCoeff head (S.t.vAend i.pos) = 0) (hD : S.t.gCoeff head S.t.vD = 0) :
    -(S.t.mat *ᵥ (dualVec S.t.mat (S.t.vA i) + S.d.td₂ • dualVec S.t.mat S.t.vD)) =
        Pi.single (S.t.vA i) 1 + S.d.td₂ • Pi.single S.t.vD 1 ∧
      S.t.inter (dualVec S.t.mat (S.t.vA i) + S.d.td₂ • dualVec S.t.mat S.t.vD) S.K =
        (S.d.td₂ - 1) * (S.d.dΛ - 1) - 2 ∧
      S.PP (S.t.vA i) = S.d.td₁' * S.d.kR ∧ S.PQ (S.t.vA i) = S.d.td₁' * S.d.kD := by
  have hdet : S.t.mat.det = -1 := S.t.det_mat.trans S.det_eq
  have heq : -(S.t.mat *ᵥ (dualVec S.t.mat (S.t.vA i) + S.d.td₂ • dualVec S.t.mat S.t.vD)) =
      Pi.single (S.t.vA i) 1 + S.d.td₂ • Pi.single S.t.vD 1 := by
    rw [mulVec_add, mulVec_smul, neg_add, ← smul_neg, mulVec_dualVec hdet, mulVec_dualVec hdet]
  have hC : S.t.C ≠ [] := by
    intro h
    have := S.d.two_le_td₂
    rw [← S.det_C, h, chainDet_nil] at this
    omega
  -- `X ⬝ᵥ (-(mat *ᵥ G)) = G ⬝ᵥ (-(mat *ᵥ X))`
  have hsymm : ∀ X : S.t.Vtx → ℤ,
      X ⬝ᵥ (-(S.t.mat *ᵥ S.t.gCoeff head)) = S.t.gCoeff head ⬝ᵥ (-(S.t.mat *ᵥ X)) := by
    intro X
    rw [dotProduct_neg, dotProduct_neg, dotProduct_mulVec_comm S.t.mat_transpose]
  rw [hG] at heq ⊢
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [S.t.inter_gCoeff head S.K S.adjunction hhead hC _ _ heq, S.det_L, S.det_C]
    ring
  · have h := hsymm S.PP
    rw [heq, S.places_P i.pos] at h
    simp only [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, hL₁, hD,
      (S.orders i.pos).1] at h
    linear_combination h
  · have h := hsymm S.PQ
    rw [heq, S.places_Q i.pos] at h
    simp only [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, hL₁, hD, hend,
      (S.orders i.pos).2.1] at h
    linear_combination h

/-- The arithmetic part of items (a)–(c) of Theorem 1.2 in paper IV. Under `d̃₁' ∈ {1, 2}` and
`d_H + n < d̃_D`, let `U = w_i` with `i = d̃₁'` (counted from `L̃₁`, starting at `1`) and
`G = U^* + d̃₂ D̃^*`. Then `G` is effective, `G · U = 1`, `G · D̃ = d̃₂`, `G · E = 0` for every
other boundary component `E`, `G` vanishes at `U` and `D̃`, `G · K = (d̃₂ - 1)(d_Λ - 1) - 2`, and
the coefficients of `P_P` and `P_Q` at `U` are `d̃₁' k_R` and `d̃₁' k_D`. -/
theorem pencil (hS : S.d.td₁' = 1 ∨ S.d.td₁' = 2) (hx : S.d.dH + S.d.n < S.d.tdD) :
    ∃ i : Fin S.t.A.length, (i : ℤ) + 1 = S.d.td₁' ∧
      let U := S.t.vA i
      let G := dualVec S.t.mat U + S.d.td₂ • dualVec S.t.mat S.t.vD
      (∀ v, 0 ≤ G v) ∧
      -(S.t.mat *ᵥ G) = Pi.single U 1 + S.d.td₂ • Pi.single S.t.vD 1 ∧
      G U = 0 ∧ G S.t.vD = 0 ∧
      S.t.inter G S.K = (S.d.td₂ - 1) * (S.d.dΛ - 1) - 2 ∧
      S.PP U = S.d.td₁' * S.d.kR ∧ S.PQ U = S.d.td₁' * S.d.kD := by
  have hA0 := S.A_length_pos hx
  have hdC : chainDet S.t.C = S.d.td₂ := S.det_C
  rcases hS with h1 | h2
  · have hN1 : S.t.x * chainDet S.t.B = chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - 1 := by
      rw [S.x_mul_det_B, h1]
    have hN2 := S.x_lt_tdD hx
    have hG := S.t.pencilOne_G S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge S.one_le_x hN1
      hN2 hA0
    have hsup := S.t.pencilOne_G_support S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge
      S.one_le_x hN1 hN2 hA0
    dsimp only at hsup
    rw [hdC] at hG hsup
    obtain ⟨hA, hD, hH, hL₁, hc, hB, hCc, hL⟩ := hsup
    obtain ⟨e1, e2, e3, e4⟩ := S.pencil_core ⟨0, hA0⟩ (S.t.B ++ [S.t.b₁]) hG
      (by simp [ReducedTree.arm]; omega) (by rw [← hG, hL₁, h1]) (by rw [← hG]; exact hA _)
      (by rw [← hG]; exact hD)
    refine ⟨⟨0, hA0⟩, by simp [h1], ?_⟩
    dsimp only
    refine ⟨fun v => ?_, e1, hA _, hD, e2, e3, e4⟩
    rcases S.t.vtx_cases v with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl |
      ⟨j, rfl⟩
    · exact hc.le
    · exact (hB j).le
    · rw [hL₁]; norm_num
    · rw [hA j]
    · exact (hCc j).le
    · exact (hL j).le
    · rw [hD]
    · rw [hH j]
  · obtain ⟨bU, A₃, hAeq, hA₃⟩ := S.A_eq_of_two h2 hx
    have hN1 : S.t.x * chainDet S.t.B = chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - 2 := by
      rw [S.x_mul_det_B, h2]
    have hD2 : 2 ≤ chainDet S.t.C := hdC ▸ S.d.two_le_td₂
    have hG := S.t.pencilTwo_G bU A₃ hAeq S.det_eq S.det_branchL₁ S.A_ge hN1 hA₃
    have hsup := S.t.pencilTwo_G_support bU A₃ hAeq S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge
      S.L_ge S.one_le_x hN1 hA₃ hD2
    dsimp only at hsup
    rw [hdC] at hG hsup
    obtain ⟨hA, hD, hH, hw₁, hL₁, hc, hB, hCc, hL, -, -⟩ := hsup
    have hlen : S.t.A.length = A₃.length + 2 := by simp [hAeq]
    obtain ⟨e1, e2, e3, e4⟩ := S.pencil_core ⟨1, by omega⟩ (S.t.B ++ [S.t.b₁, 2]) hG
      (by simp [ReducedTree.arm, hlen]) (by rw [← hG, hL₁, h2])
      (by rw [← hG]; exact hA _ (by simp only [hlen]; omega)) (by rw [← hG]; exact hD)
    refine ⟨⟨1, by omega⟩, by rw [h2]; norm_num, ?_⟩
    dsimp only
    refine ⟨fun v => ?_, e1, hA _ le_rfl, hD, e2, e3, e4⟩
    rcases S.t.vtx_cases v with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl |
      ⟨j, rfl⟩
    · rw [hc]
      have := one_le_chainDet S.L_ge
      have := S.d.td₂_pos
      exact mul_nonneg (by omega) (by omega)
    · exact (hB j).le
    · rw [hL₁]; norm_num
    · rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
      · have : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [this, hw₁]; norm_num
      · rw [hA j hj]
    · exact (hCc j).le
    · exact (hL j).le
    · rw [hD]
    · rw [hH j]

/-! ### Examples -/

/-- The data of `N = 12`: `d̃₁' = 2`, `d_H + n = 3 < d̃_D = 5`. -/
def data₁₂ : OrevkovData where
  n := 2
  m := 1
  n₁ := 2
  n₂ := 1
  m₁ := 6
  m₂ := 8
  ιQ := 4
  ιΛ := 2
  ιD := 1
  ι₂ := 1
  kR := 3
  kD := 1
  kQ := 2
  k₂ := 1
  dR := 2
  d₂' := 26
  dD := 5
  d₂ := 7
  dQ := 44
  dH := 1
  tdD := 5
  td₂ := 7
  tdQ := 11
  td₁' := 2
  dΛ := 1
  x := 3
  dT := 1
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
  dT_pos := by norm_num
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
  proclaim := fun _ => rfl

/-- The contracted boundary of `N = 9`. -/
def tree₉ : ReducedTree := ⟨[2, 2, 2], [5], [2, 2, 2], [], [], 1, 1, -1⟩

/-- The contracted boundary of `N = 12`. -/
def tree₁₂ : ReducedTree := ⟨[2, 2, 2, 2], [2, 6], [3, 2, 2], [], [], 1, 1, -2⟩

/-- A vector on the vertices of a contracted boundary, from its value at `L̃₂` and the lists of its
values along the three arms. -/
def vecOf (t : ReducedTree) (c : ℤ) (arms : List (List ℤ)) : t.Vtx → ℤ
  | none => c
  | some ⟨i, j⟩ => (arms.getD i []).getD j 0

/-- `N = 9` (the data `𝔖(1)` of paper II), an instance with `d̃₁' = 1`. -/
def example₉ : PencilSetting where
  d := (BoundaryData.seriesIII 1 le_rfl).toOrevkovData
  t := tree₉
  K := vecOf tree₉ (-4) [[-3, -8, -6, -4, -2], [-3, -2, -1], [1]]
  PP := vecOf tree₉ 16 [[4, 4, 3, 2, 1], [12, 8, 4], [0]]
  PQ := vecOf tree₉ 12 [[3, 3, 2, 1, 0], [9, 6, 3], [0]]
  det_eq := by decide
  det_branchL₁ := by decide
  A_ge := by decide
  B_ge := by decide
  C_ge := by decide
  L_ge := by decide
  H_ge := by decide
  det_A := by decide
  det_B := by decide
  det_C := by decide
  det_L := by decide
  det_H := by decide
  x_eq := by decide
  adjunction := by decide
  places_P := by intro _; funext E; revert E; decide
  places_Q := by intro h; funext E; revert E; revert h; decide

/-- `N = 12`, an instance with `d̃₁' = 2`. -/
def example₁₂ : PencilSetting where
  d := data₁₂
  t := tree₁₂
  K := vecOf tree₁₂ (-6) [[-5, -4, -15, -12, -9, -6, -3], [-3, -2, -1], [1]]
  PP := vecOf tree₁₂ 35 [[20, 5, 10, 8, 6, 4, 2], [15, 10, 5], [0]]
  PQ := vecOf tree₁₂ 14 [[8, 2, 4, 3, 2, 1, 0], [6, 4, 2], [0]]
  det_eq := by decide
  det_branchL₁ := by decide
  A_ge := by decide
  B_ge := by decide
  C_ge := by decide
  L_ge := by decide
  H_ge := by decide
  det_A := by decide
  det_B := by decide
  det_C := by decide
  det_L := by decide
  det_H := by decide
  x_eq := by decide
  adjunction := by decide
  places_P := by intro _; funext E; revert E; decide
  places_Q := by intro h; funext E; revert E; revert h; decide

/-- The examples satisfy the hypotheses of `PencilSetting.pencil`. -/
theorem examples_hyp :
    (example₉.d.td₁' = 1 ∧ example₉.d.dH + example₉.d.n < example₉.d.tdD) ∧
      (example₁₂.d.td₁' = 2 ∧ example₁₂.d.dH + example₁₂.d.n < example₁₂.d.tdD) := by
  decide

/-! ### The polar divisors on the support of `G` -/

/-- Item (c) of Theorem 4.9 in paper IV: if `d̃₁' = 1` and `d_H + n < d̃_D`, then on the
support `𝖲` of `G = w₁^* + d̃₂ D̃^*`, `P_Q = n₁ d_R G` and `P_P = n₁ d_D G`. So
`P_Q = n₁ d_R G + 𝒯_Q` and `P_P = n₁ d_D G + 𝒯_P` with `𝒯_Q`, `𝒯_P` supported on `A`. -/
theorem polar_one (hS : S.d.td₁' = 1) (hx : S.d.dH + S.d.n < S.d.tdD) (hA0 : 0 < S.t.A.length) :
    let G := dualVec S.t.mat (S.t.vA ⟨0, hA0⟩) + S.d.td₂ • dualVec S.t.mat S.t.vD
    ∀ v, S.t.supp (S.t.B.length + 1) v →
      S.PQ v = S.d.n₁ * S.d.dR * G v ∧ S.PP v = S.d.n₁ * S.d.dD * G v := by
  intro G v hv
  classical
  have hN1 : S.t.x * chainDet S.t.B = chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - 1 := by
    rw [S.x_mul_det_B, hS]
  have hN2 := S.x_lt_tdD hx
  have hlen : S.t.B.length + 1 < (S.t.arm 0).length := by
    simp [ReducedTree.arm]; omega
  obtain ⟨i, hi, hrest⟩ := S.pencil (Or.inl hS) hx
  have hi0 : i = ⟨0, hA0⟩ := Fin.ext (show (i : ℕ) = 0 by rw [hS] at hi; omega)
  subst hi0
  obtain ⟨-, -, -, -, -, hPPU, hPQU⟩ := hrest
  obtain ⟨hPPD, hPQD, -, -, hPPL, hPQL⟩ := S.orders hA0
  have hU : (some ⟨0, ⟨S.t.B.length + 1, hlen⟩⟩ : S.t.Vtx) = S.t.vA ⟨0, hA0⟩ := rfl
  have hend : ∀ w, S.t.supp (S.t.B.length + 1) w → w ≠ S.t.vAend hA0 := fun w hw e => by
    rw [e, ReducedTree.vAend, ReducedTree.supp_vA] at hw
    omega
  have hDw : ∀ w, S.t.supp (S.t.B.length + 1) w → w ≠ S.t.vD := fun w hw e =>
    S.t.not_supp_vD _ (e ▸ hw)
  -- a divisor whose equations on `𝖲` are those of `c` times `L̃₁^*`, with the coefficient `c` at
  -- `w₁` and `0` at `D̃`, is `P(L̃₁) G` on `𝖲`
  have key : ∀ (P : S.t.Vtx → ℤ) (c : ℤ),
      (∀ w, S.t.supp (S.t.B.length + 1) w →
        (S.t.mat *ᵥ P) w = -(c * if w = S.t.vL₁ then 1 else 0)) →
      P (S.t.vA ⟨0, hA0⟩) = c → P S.t.vD = 0 → P v = P S.t.vL₁ * G v := by
    intro P c hP hPU hPD
    have hker := S.t.kernel_one S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge S.one_le_x
      hN1 hN2 hA0 (fun w => if S.t.supp (S.t.B.length + 1) w then P w else 0)
      (fun w hw => by simp [hw]) (fun w hw => by
        rw [S.t.mulVec_restrict _ (by omega) hlen P w hw, S.t.mat_vL₁_next hlen w hw, hU, hPU,
          hPD, hP w hw]
        split_ifs <;> ring)
    have h := congrFun hker v
    simp only [Pi.smul_apply, smul_eq_mul, hv, ite_true,
      ite_eq_left ((S.t.supp_vL₁ (S.t.B.length + 1)).2 (by omega)), S.det_C] at h
    exact h
  have hProw : ∀ (P : S.t.Vtx → ℤ) (c : ℤ) (e : S.t.Vtx → ℤ),
      -(S.t.mat *ᵥ P) = c • Pi.single S.t.vL₁ 1 + e →
      (∀ w, S.t.supp (S.t.B.length + 1) w → e w = 0) →
      ∀ w, S.t.supp (S.t.B.length + 1) w →
        (S.t.mat *ᵥ P) w = -(c * if w = S.t.vL₁ then 1 else 0) := by
    intro P c e hP he w hw
    have h := congrFun hP w
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, he w hw,
      add_zero] at h
    rw [← h, neg_neg]
  constructor
  · rw [key S.PQ S.d.kD (hProw _ _ (Pi.single (S.t.vAend hA0) 1 +
      (S.d.m * S.d.dR * S.d.d₂) • Pi.single S.t.vD 1) ((S.places_Q hA0).trans (by abel))
      fun w hw => by
      simp [hend w hw, hDw w hw]) (by rw [hPQU, hS, one_mul]) hPQD, hPQL]
  · rw [key S.PP S.d.kR (hProw _ _ _ (S.places_P hA0) fun w hw => by
      simp [hDw w hw]) (by rw [hPPU, hS, one_mul]) hPPD, hPPL]

/-- The first step of the proof of item (d) of Theorem 4.11 in paper IV: if `d̃₁' = 2` and
`d_H + n < d̃_D`, then on the support `𝖲⁺` of `G = w₂^* + d̃₂ D̃^*`,
`k_D P_P - k_R P_Q = -m ι_D ι₂ G`. -/
theorem polar_two (hS : S.d.td₁' = 2) (hx : S.d.dH + S.d.n < S.d.tdD) (h1 : 1 < S.t.A.length) :
    let G := dualVec S.t.mat (S.t.vA ⟨1, h1⟩) + S.d.td₂ • dualVec S.t.mat S.t.vD
    ∀ v, S.t.supp (S.t.B.length + 2) v →
      S.d.kD * S.PP v - S.d.kR * S.PQ v = -(S.d.m * S.d.ιD * S.d.ι₂) * G v := by
  intro G v hv
  classical
  obtain ⟨bU, A₃, hAeq, hA₃⟩ := S.A_eq_of_two hS hx
  have hN1 : S.t.x * chainDet S.t.B = chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - 2 := by
    rw [S.x_mul_det_B, hS]
  have hA0 : 0 < S.t.A.length := by omega
  have hlen : S.t.B.length + 2 < (S.t.arm 0).length := by
    simp [ReducedTree.arm]; omega
  obtain ⟨i, hi, hrest⟩ := S.pencil (Or.inr hS) hx
  have hi1 : i = ⟨1, h1⟩ := Fin.ext (show (i : ℕ) = 1 by rw [hS] at hi; omega)
  subst hi1
  obtain ⟨-, -, -, -, -, hPPU, hPQU⟩ := hrest
  obtain ⟨hPPD, hPQD, -, -, hPPL, hPQL⟩ := S.orders hA0
  have hU : (some ⟨0, ⟨S.t.B.length + 2, hlen⟩⟩ : S.t.Vtx) = S.t.vA ⟨1, h1⟩ := rfl
  have hend : ∀ w, S.t.supp (S.t.B.length + 2) w → w ≠ S.t.vAend hA0 := fun w hw e => by
    rw [e, ReducedTree.vAend, ReducedTree.supp_vA] at hw
    simp only at hw
    omega
  have hDw : ∀ w, S.t.supp (S.t.B.length + 2) w → w ≠ S.t.vD := fun w hw e =>
    S.t.not_supp_vD _ (e ▸ hw)
  set R : S.t.Vtx → ℤ := S.d.kD • S.PP - S.d.kR • S.PQ with hR
  have hRv : ∀ w, R w = S.d.kD * S.PP w - S.d.kR * S.PQ w := fun w => rfl
  -- `R · E = 0` for every `E` in `𝖲⁺`
  have hRrow : ∀ w, S.t.supp (S.t.B.length + 2) w → (S.t.mat *ᵥ R) w = 0 := by
    intro w hw
    have hP := congrFun (S.places_P hA0) w
    have hQ := congrFun (S.places_Q hA0) w
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      hend w hw, hDw w hw, ite_false, mul_zero, add_zero, zero_add] at hP hQ
    rw [hR, mulVec_sub, mulVec_smul, mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    linear_combination -(S.d.kD * hP) + S.d.kR * hQ
  have hker := S.t.kernel_two bU A₃ hAeq S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge hN1
    hA₃ (fun w => if S.t.supp (S.t.B.length + 2) w then R w else 0) (fun w hw => by simp [hw])
    (fun w hw => by
      rw [S.t.mulVec_restrict _ (by omega) hlen R w hw, hRrow w hw, hU, hRv, hRv, hPPU, hPQU,
        hPPD, hPQD]
      ring)
  have h := congrFun hker v
  simp only [Pi.smul_apply, smul_eq_mul, hv, ite_true,
    ite_eq_left ((S.t.supp_vL₁ (S.t.B.length + 2)).2 (by omega)), S.det_C, hRv, hPPL, hPQL] at h
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  linear_combination h + S.d.n₁ * G v * (S.d.rel12_D - S.d.rel12_R) +
    S.d.ιD * G v * (S.d.td₁'_mul - S.d.m * S.d.ι₂ * hS)

end PencilSetting

end PlaneJacobian.Orevkov
