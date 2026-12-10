module

public import Mathlib.RingTheory.Coprime.Lemmas
public import PlaneJacobian.Orevkov.Pencil

/-!
# The multiplicities of `G` around `L̃₂`

Lemma 5.1 of paper IV: the support of the divisor
`G` of Theorem 4.9 (b) and Theorem 4.11 (a), minus `L̃₂`, consists of the arms that start
at the first vertices of the three arms of the spider `ReducedTree.arm`. Let `M` be the
coefficient of `G` at `L̃₂` and `M₁`, `M₂`, `M₃` its coefficients at the vertices of the arms
`B, L̃₁, A`, `C`, `Λ, D̃, H` that meet `L̃₂`. Then `M = d_Λ d̃₂`, `M` and `M₁` are coprime,
`gcd(M, M₂) = d_Λ`, `gcd(M, M₃) = d̃₂` (if `Λ` is not empty), and `d_Λ`, `d̃₂` are coprime. The
proofs of paper IV use these through the covering of `L̃₂` in the limit curve (Theorem 1.3).

## Main results

* `ReducedTree.multiplicities_one`: under the hypotheses of `ReducedTree.pencilOne_G`.
* `ReducedTree.multiplicities_two`: under the hypotheses of `ReducedTree.pencilTwo_G`.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

namespace ReducedTree

variable (t : ReducedTree)

/-- The vertex of the arm `B, L̃₁, A` that meets `L̃₂`: the first vertex of `B`, or `L̃₁` if `B` is
empty. -/
def vArm₀ : t.Vtx := some ⟨0, ⟨0, by simp [arm]⟩⟩

/-- The determinant of a chain is prime to that of its tail (from `chainProd_det`). -/
theorem isCoprime_chainDet_tailDet (l : List ℤ) : IsCoprime (chainDet l) (tailDet l) := by
  have h := chainProd_det l
  rw [chainProd_zero_zero, chainProd_one_zero] at h
  exact ⟨chainProd l 1 1, -chainProd l 0 1, by linear_combination h⟩

/-- `gcd(c q, c q') = c` if `q` and `q'` are coprime and `c ≥ 0`. -/
theorem gcd_mul_of_isCoprime {c q q' : ℤ} (hc : 0 ≤ c) (h : IsCoprime q q') :
    (Int.gcd (c * q) (c * q') : ℤ) = c := by
  rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp h, mul_one, Int.natAbs_of_nonneg hc]

/-- The common part of `multiplicities_one` and `multiplicities_two`, for `G = gCoeff head`, from
`det head = d_Λ d̃₂` and the equation at the centre `L̃₂`. -/
theorem multiplicities_gCoeff (head : List ℤ) (hhead : head ≠ [])
    (hC : ∀ b ∈ t.C, 2 ≤ b) (hL : ∀ b ∈ t.L, 2 ≤ b)
    (hF1 : chainDet head = chainDet t.L * chainDet t.C)
    (hF2 : t.b₂ * (chainDet t.L * chainDet t.C) =
      tailDet head + chainDet t.L * tailDet t.C + chainDet t.C * tailDet t.L) :
    let G := t.gCoeff head
    G none = chainDet t.L * chainDet t.C ∧ IsCoprime (G none) (G t.vArm₀) ∧
      (∀ h : 0 < t.C.length, (Int.gcd (G none) (G (t.vC ⟨0, h⟩)) : ℤ) = chainDet t.L) ∧
      (∀ h : 0 < t.L.length, (Int.gcd (G none) (G (t.vL ⟨0, h⟩)) : ℤ) = chainDet t.C) ∧
      IsCoprime (chainDet t.L) (chainDet t.C) := by
  intro G
  have hnone : G none = chainDet t.L * chainDet t.C := rfl
  have hS := one_le_chainDet hL
  have hD := one_le_chainDet hC
  have hdrop : ∀ l : List ℤ, l ≠ [] → chainDet (l.drop (0 + 1)) = tailDet l := fun l hl => by
    rw [tailDet_of_ne_nil hl, zero_add, List.drop_one]
  have harm : G t.vArm₀ = tailDet head := by
    rw [vArm₀, show G = t.gCoeff head from rfl, gCoeff_arm0,
      ite_eq_left (List.length_pos_of_ne_nil hhead)]
    exact hdrop head hhead
  have hcop : IsCoprime (G none) (G t.vArm₀) := by
    rw [hnone, harm, ← hF1]
    exact isCoprime_chainDet_tailDet head
  refine ⟨hnone, hcop, fun h => ?_, fun h => ?_, ?_⟩
  · rw [hnone, vC, show G = t.gCoeff head from rfl, gCoeff_arm1]
    have hne : t.C ≠ [] := List.ne_nil_of_length_pos h
    rw [show ((⟨0, _⟩ : Fin _) : ℕ) = 0 from rfl, hdrop _ hne]
    exact gcd_mul_of_isCoprime (by omega) (isCoprime_chainDet_tailDet _)
  · rw [hnone, vL, show G = t.gCoeff head from rfl, gCoeff_arm2, ite_eq_left (by simpa using h),
      mul_comm (chainDet t.L)]
    have hne : t.L ≠ [] := List.ne_nil_of_length_pos h
    rw [show ((⟨0, _⟩ : Fin _) : ℕ) = 0 from rfl, hdrop _ hne]
    exact gcd_mul_of_isCoprime (by omega) (isCoprime_chainDet_tailDet _)
  · obtain ⟨u, v, huv⟩ := hcop
    rw [hnone, harm] at huv
    exact ⟨u * chainDet t.C + v * t.b₂ * chainDet t.C - v * tailDet t.C, -(v * tailDet t.L), by
      linear_combination huv + v * hF2⟩

/-- Lemma 5.1 in paper IV for `d̃₁' = 1`, with `G = w₁^* + d̃₂ D̃^*`. -/
theorem multiplicities_one (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 1)
    (hN2 : t.x < chainDet t.A) (hA0 : 0 < t.A.length) :
    let G := dualVec t.mat (t.vA ⟨0, hA0⟩) + chainDet t.C • dualVec t.mat t.vD
    G none = chainDet t.L * chainDet t.C ∧ IsCoprime (G none) (G t.vArm₀) ∧
      (∀ h : 0 < t.C.length, (Int.gcd (G none) (G (t.vC ⟨0, h⟩)) : ℤ) = chainDet t.L) ∧
      (∀ h : 0 < t.L.length, (Int.gcd (G none) (G (t.vL ⟨0, h⟩)) : ℤ) = chainDet t.C) ∧
      IsCoprime (chainDet t.L) (chainDet t.C) := by
  intro G
  have hG : G = t.gCoeff (t.B ++ [t.b₁]) := t.pencilOne_G hdet hT hA hB hC hL hx hN1 hN2 hA0
  have hq := t.qA_eq_and_b₁_eq_one hT hA hB hC hL hx hN1 hN2
  have hAne : t.A ≠ [] := by
    rintro h
    simp [h] at hA0
  have hqA : tailDet t.A = t.x := (tailDet_of_ne_nil hAne).trans hq.1
  have hF1 := t.chainDet_head_one hT hA hN1 hqA
  have hF2 := t.centre_eq _ _ (show t.B ++ t.b₁ :: t.A = (t.B ++ [t.b₁]) ++ t.A by simp) hT hF1
    hqA
  rw [hG]
  exact t.multiplicities_gCoeff _ (by simp) hC hL hF1 hF2

/-- Lemma 5.1 in paper IV for `d̃₁' = 2`, with `G = w₂^* + d̃₂ D̃^*`. -/
theorem multiplicities_two (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1) (hA : ∀ b ∈ t.A, 2 ≤ b)
    (hC : ∀ b ∈ t.C, 2 ≤ b) (hL : ∀ b ∈ t.L, 2 ≤ b)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) :
    let G := dualVec t.mat (t.vA ⟨1, by simp [hAeq]⟩) + chainDet t.C • dualVec t.mat t.vD
    G none = chainDet t.L * chainDet t.C ∧ IsCoprime (G none) (G t.vArm₀) ∧
      (∀ h : 0 < t.C.length, (Int.gcd (G none) (G (t.vC ⟨0, h⟩)) : ℤ) = chainDet t.L) ∧
      (∀ h : 0 < t.L.length, (Int.gcd (G none) (G (t.vL ⟨0, h⟩)) : ℤ) = chainDet t.C) ∧
      IsCoprime (chainDet t.L) (chainDet t.C) := by
  intro G
  have hG : G = t.gCoeff (t.B ++ [t.b₁, 2]) := t.pencilTwo_G bU A₃ hAeq hdet hT hA hN1 hN2
  have hF1 := t.chainDet_head_two bU A₃ hAeq hT hA hN1 hN2
  have hq : tailDet (bU :: A₃) = t.x := by rw [tailDet_cons, hN2]
  have hF2 := t.centre_eq _ _ (show t.B ++ t.b₁ :: t.A = (t.B ++ [t.b₁, 2]) ++ (bU :: A₃) by
    rw [hAeq]; simp) hT hF1 hq
  rw [hG]
  exact t.multiplicities_gCoeff _ (by simp) hC hL hF1 hF2

end ReducedTree

end PlaneJacobian.Orevkov
