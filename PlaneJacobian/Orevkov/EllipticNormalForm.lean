module

public import PlaneJacobian.Orevkov.EllipticForms
public import PlaneJacobian.Orevkov.EllipticResidues
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Paper II, Section 6: the normal form and Theorem 6.10

The two-variable layer of Section 6 of paper II. Statement and equation numbers refer to paper II.
The geometry of paper II (the elliptic surface, its plane model and the critical curve) ends in the
normal form (6.1), (5.5): in affine coordinates `(α, ρ)` of the plane,

  `t = ρα² + α(2y₀ρ² + 2c₁ρ - μ₃) + φ₀(ρ)`,
  `φ₀(ρ) = ρ(y₀ρ + c₁)² - μ₃(y₀ρ + c₁) - ρ(ρ + λ)² - (s/2)(ρ + λ)`,
  `J(g, t) = 2εΨ`, `Ψ = αψ(β) - c₀`, `β = α³ρ - μ₃α² - μ₂α`,

with `ψ` monic of degree `e`, `ε ≠ 0`, `c₀ ≠ 0`, `y₀ ≠ ±1` and `deg g ≤ d_D = 4e`. The structure
`NormalForm` collects these facts; each of them is stated in paper II:

* `t`: Lemma 5.5 (a) with `μ₃ = (q₁ - q₂)/2` of (5.3);
* `y₀ ≠ ±1`: the definition of `y₀` in Section 5.2;
* `J(g, t) = 2εΨ`, `ψ`, `ε`, `c₀`: Proposition 5.7 and (5.5);
* `deg g ≤ d_D`: Lemma 5.4 (b).

From them, this file proves Theorem 6.10 for `e = 3r + 1` (`NormalForm.false_of_one_mod_three`)
by the comparisons of homogeneous parts of Section 6, which reduce to the one-variable statements
of `EllipticPeriod` and `EllipticResidues`, through the forms of `EllipticForms`.

In the Lean names, the coordinates `α` and `β` are `xi` and `eta`, `λ` is `l`, and `nu` stands for
`d_D` (as in `degree_nu_part`).
-/

@[expose] public section

namespace PlaneJacobian.Orevkov.Elliptic

variable {K : Type*} [Field K] [CharZero K]

/-! ### The normal form -/

/-- The polynomial `t` of (6.1). -/
noncomputable def tStd (y₀ c₁ l μ₃ s : K) : MvPolynomial (Fin 2) K :=
  rho * xi ^ 2
    + xi * (MvPolynomial.C (2 * y₀) * rho ^ 2 + MvPolynomial.C (2 * c₁) * rho - MvPolynomial.C μ₃)
    + (rho * (MvPolynomial.C y₀ * rho + MvPolynomial.C c₁) ^ 2
      - MvPolynomial.C μ₃ * (MvPolynomial.C y₀ * rho + MvPolynomial.C c₁)
      - rho * (rho + MvPolynomial.C l) ^ 2 - MvPolynomial.C (s / 2) * (rho + MvPolynomial.C l))

/-- `β = α³ρ - μ₃α² - μ₂α`. -/
noncomputable def eta (μ₂ μ₃ : K) : MvPolynomial (Fin 2) K :=
  xi ^ 3 * rho - MvPolynomial.C μ₃ * xi ^ 2 - MvPolynomial.C μ₂ * xi

/-- `Ψ = αψ(β) - c₀`. -/
noncomputable def Psi (ψ : Polynomial K) (μ₂ μ₃ c₀ : K) : MvPolynomial (Fin 2) K :=
  xi * Polynomial.aeval (eta μ₂ μ₃) ψ - MvPolynomial.C c₀

/-- The normal form of Proposition 5.7 and (5.5), with the facts of paper II listed in the module
docstring. The letter `l` stands for `λ`. -/
structure NormalForm (K : Type*) [Field K] (e : ℕ) where
  y₀ : K
  c₁ : K
  l : K
  μ₂ : K
  μ₃ : K
  s : K
  ε : K
  c₀ : K
  ψ : Polynomial K
  g : MvPolynomial (Fin 2) K
  ψ_monic : ψ.Monic
  ψ_natDegree : ψ.natDegree = e
  ε_ne_zero : ε ≠ 0
  c₀_ne_zero : c₀ ≠ 0
  y₀_sq_ne_one : y₀ ^ 2 ≠ 1
  g_totalDegree : g.totalDegree ≤ 4 * e
  jac_eq : jac g (tStd y₀ c₁ l μ₃ s) = MvPolynomial.C (2 * ε) * Psi ψ μ₂ μ₃ c₀


/-! ### Helper lemmas: the Jacobian determinant and homogeneous components -/

-- Several helper lemmas hold without `CharZero K`; we keep the section variable for simplicity.
set_option linter.unusedSectionVars false

section Helpers

open MvPolynomial Finset

theorem nf_jac_add_left (f₁ f₂ h : MvPolynomial (Fin 2) K) :
    jac (f₁ + f₂) h = jac f₁ h + jac f₂ h := by
  simp only [jac, map_add]; ring

theorem nf_jac_sub_left (f₁ f₂ h : MvPolynomial (Fin 2) K) :
    jac (f₁ - f₂) h = jac f₁ h - jac f₂ h := by
  simp only [jac, map_sub]; ring

theorem nf_jac_C_mul_left (c : K) (f h : MvPolynomial (Fin 2) K) :
    jac (C c * f) h = C c * jac f h := by
  simp only [jac, pderiv_C_mul]; ring

theorem nf_jac_C_left (c : K) (h : MvPolynomial (Fin 2) K) : jac (C c) h = 0 := by
  simp [jac]

theorem nf_jac_sum_left {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin 2) K)
    (h : MvPolynomial (Fin 2) K) : jac (∑ i ∈ s, F i) h = ∑ i ∈ s, jac (F i) h := by
  simp only [jac, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem nf_jac_sum_right {ι : Type*} (s : Finset ι) (f : MvPolynomial (Fin 2) K)
    (H : ι → MvPolynomial (Fin 2) K) : jac f (∑ i ∈ s, H i) = ∑ i ∈ s, jac f (H i) := by
  simp only [jac, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem nf_jac_pow_self (f : MvPolynomial (Fin 2) K) (m : ℕ) : jac (f ^ m) f = 0 := by
  simp only [jac, pderiv_pow]; ring

/-- The Jacobian determinant of forms of degrees `a` and `b` is a form of degree `a + b - 2`. -/
theorem nf_isHomogeneous_jac {F H : MvPolynomial (Fin 2) K} {a b : ℕ} (hF : F.IsHomogeneous a)
    (hH : H.IsHomogeneous b) : (jac F H).IsHomogeneous (a + b - 2) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨c, rfl⟩ : ∃ c, F = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hF.totalDegree_le)⟩
    rw [nf_jac_C_left]; exact isHomogeneous_zero _ _ _
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨c, rfl⟩ : ∃ c, H = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hH.totalDegree_le)⟩
    simp only [jac, pderiv_C, mul_zero, sub_zero]; exact isHomogeneous_zero _ _ _
  have e : a + b - 2 = (a - 1) + (b - 1) := by omega
  rw [e]
  exact (hF.pderiv.mul hH.pderiv).sub (hF.pderiv.mul hH.pderiv)

/-- A polynomial of total degree `≤ m` is the sum of its homogeneous components of degree `≤ m`. -/
theorem nf_sum_hc {f : MvPolynomial (Fin 2) K} {m : ℕ} (hf : f.totalDegree ≤ m) :
    f = ∑ a ∈ range (m + 1), homogeneousComponent a f := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  apply Finset.sum_subset
  · intro a ha; simp only [mem_range] at ha ⊢; omega
  · intro a _ ha
    simp only [mem_range, not_lt] at ha
    exact homogeneousComponent_eq_zero a f (by omega)

theorem nf_sum_ite (m d b : ℕ) (hd : 1 ≤ d) {M : Type*} [AddCommMonoid M] (T : ℕ → M) :
    ∑ a ∈ range (m + 1), (if d = a + b - 2 then T a else 0)
      = if b ≤ d + 2 ∧ d + 2 - b ≤ m then T (d + 2 - b) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (d + 2 - b)]
    · rw [ite_eq_left (by omega)]
    · intro a _ ha; rw [ite_eq_right (by omega)]
    · intro ha; simp only [mem_range] at ha; omega
  · apply Finset.sum_eq_zero
    intro a ha
    simp only [mem_range] at ha
    rw [ite_eq_right (by omega)]

/-- The homogeneous component of degree `d ≥ 1` of `J(f, h)`, for `deg f ≤ m` and `h` a sum of
forms of degrees `0, 1, 2, 3`. -/
theorem nf_hc_jac (f : MvPolynomial (Fin 2) K) {m : ℕ} (hf : f.totalDegree ≤ m)
    (H : ℕ → MvPolynomial (Fin 2) K) (hH : ∀ b, (H b).IsHomogeneous b) {d : ℕ} (hd : 1 ≤ d) :
    homogeneousComponent d (jac f (∑ b ∈ range 4, H b))
      = ∑ b ∈ range 4,
          if b ≤ d + 2 ∧ d + 2 - b ≤ m then jac (homogeneousComponent (d + 2 - b) f) (H b)
          else 0 := by
  conv_lhs => rw [nf_sum_hc hf]
  rw [nf_jac_sum_left, map_sum]
  simp_rw [nf_jac_sum_right, map_sum]
  have : ∀ a b, homogeneousComponent d (jac (homogeneousComponent a f) (H b))
      = if d = a + b - 2 then jac (homogeneousComponent a f) (H b) else 0 := fun a b =>
    homogeneousComponent_of_mem
      (nf_isHomogeneous_jac (homogeneousComponent_isHomogeneous a f) (hH b))
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact nf_sum_ite m d b hd (fun a => jac (homogeneousComponent a f) (H b))


/-! ### Dehomogenization and the bracket of two forms -/

theorem nf_dehom_add (y₀ : K) (f h : MvPolynomial (Fin 2) K) :
    dehom y₀ (f + h) = dehom y₀ f + dehom y₀ h := map_add _ _ _

theorem nf_dehom_sub (y₀ : K) (f h : MvPolynomial (Fin 2) K) :
    dehom y₀ (f - h) = dehom y₀ f - dehom y₀ h := map_sub _ _ _

theorem nf_dehom_zero (y₀ : K) : dehom y₀ (0 : MvPolynomial (Fin 2) K) = 0 := map_zero _

theorem nf_dehom_C_mul (y₀ c : K) (f : MvPolynomial (Fin 2) K) :
    dehom y₀ (C c * f) = Polynomial.C c * dehom y₀ f := by
  simp [dehom]

theorem nf_dehom_pderiv_xi (y₀ : K) (G : MvPolynomial (Fin 2) K) :
    dehom y₀ (pderiv 0 G) = Polynomial.derivative (dehom y₀ G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [dehom]
  | add p q hp hq => simp only [dehom, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [dehom] at *
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, ← hp]
    fin_cases i
    · simp only [Fin.zero_eta, pderiv_X_self, map_one, mul_one, aeval_X, Matrix.cons_val_zero,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
      ring
    · simp

theorem nf_dehom_pderiv_rho (y₀ : K) {k : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous k) :
    dehom y₀ (pderiv 1 G) = (k : Polynomial K) * dehom y₀ G
      - (Polynomial.X - Polynomial.C y₀) * Polynomial.derivative (dehom y₀ G) := by
  have h := congrArg (dehom y₀) hG.sum_X_mul_pderiv
  rw [← nf_dehom_pderiv_xi]
  simp only [Fin.sum_univ_two, dehom, map_add, map_mul, map_nsmul, aeval_X] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
    nsmul_eq_mul] at h
  linear_combination h

/-- The bracket of two forms: `J(ρ^k 𝒜, ρ^{k'} ℬ) = ρ^{k+k'-2}(k' 𝒜' ℬ - k 𝒜 ℬ')`. -/
theorem nf_dehom_jac (y₀ : K) {G H : MvPolynomial (Fin 2) K} {k k' : ℕ} (hG : G.IsHomogeneous k)
    (hH : H.IsHomogeneous k') :
    dehom y₀ (jac G H) = (k' : Polynomial K) * Polynomial.derivative (dehom y₀ G) * dehom y₀ H
      - (k : Polynomial K) * dehom y₀ G * Polynomial.derivative (dehom y₀ H) := by
  have e : dehom y₀ (jac G H) = dehom y₀ (pderiv 0 G) * dehom y₀ (pderiv 1 H)
      - dehom y₀ (pderiv 1 G) * dehom y₀ (pderiv 0 H) := by
    simp only [jac, dehom, map_sub, map_mul]
  rw [e, nf_dehom_pderiv_xi, nf_dehom_pderiv_xi, nf_dehom_pderiv_rho y₀ hG,
    nf_dehom_pderiv_rho y₀ hH]
  ring

theorem nf_dehom_mono (y₀ c : K) (a b : ℕ) :
    dehom y₀ (C c * (xi ^ a * rho ^ b))
      = Polynomial.C c * (Polynomial.X - Polynomial.C y₀) ^ a := by
  simp [dehom]

theorem nf_isHomogeneous_mono (c : K) (a b : ℕ) :
    (C c * (xi ^ a * rho ^ b) : MvPolynomial (Fin 2) K).IsHomogeneous (a + b) := by
  have := ((isHomogeneous_X_pow (R := K) (0 : Fin 2) a).mul (isHomogeneous_X_pow 1 b)).C_mul c
  simpa using this

theorem nf_hc_mono (c : K) (a b d : ℕ) :
    homogeneousComponent d (C c * (xi ^ a * rho ^ b) : MvPolynomial (Fin 2) K)
      = if d = a + b then C c * (xi ^ a * rho ^ b) else 0 :=
  homogeneousComponent_of_mem (nf_isHomogeneous_mono c a b)

theorem nf_mono_ne_zero {c : K} (hc : c ≠ 0) (a b : ℕ) :
    (C c * (xi ^ a * rho ^ b) : MvPolynomial (Fin 2) K) ≠ 0 :=
  mul_ne_zero (by simpa using hc)
    (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)))

/-! ### The homogeneous parts of `t` -/

/-- The homogeneous part of degree `b` of the polynomial `t` of (6.1). -/
noncomputable def nfT (y₀ c₁ l μ₃ s : K) : ℕ → MvPolynomial (Fin 2) K
  | 0 => C (-(μ₃ * c₁) - s / 2 * l)
  | 1 => C (-μ₃) * xi + C (c₁ ^ 2 - μ₃ * y₀ - l ^ 2 - s / 2) * rho
  | 2 => C (2 * c₁) * xi * rho + C (2 * y₀ * c₁ - 2 * l) * rho ^ 2
  | 3 => t3 y₀
  | _ => 0

theorem nf_tStd_eq (y₀ c₁ l μ₃ s : K) :
    tStd y₀ c₁ l μ₃ s = ∑ b ∈ range 4, nfT y₀ c₁ l μ₃ s b := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nfT, tStd, t3,
    map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

theorem nf_isHomogeneous_t3 (y₀ : K) : (t3 y₀).IsHomogeneous 3 := by
  have hx : (xi + C y₀ * rho : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    (isHomogeneous_X K 0).add (isHomogeneous_C_mul_X y₀ 1)
  have h2 : ((xi + C y₀ * rho) ^ 2 - rho ^ 2 : MvPolynomial (Fin 2) K).IsHomogeneous 2 :=
    (hx.pow 2).sub (isHomogeneous_X_pow 1 2)
  exact (isHomogeneous_X K 1).mul h2

theorem nf_isHomogeneous_nfT (y₀ c₁ l μ₃ s : K) (b : ℕ) :
    (nfT y₀ c₁ l μ₃ s b).IsHomogeneous b := by
  match b with
  | 0 => exact isHomogeneous_C _ _
  | 1 => exact (isHomogeneous_C_mul_X _ 0).add (isHomogeneous_C_mul_X _ 1)
  | 2 => exact ((isHomogeneous_C_mul_X _ 0).mul (isHomogeneous_X K 1)).add
            ((isHomogeneous_X_pow 1 2).C_mul _)
  | 3 => exact nf_isHomogeneous_t3 y₀
  | n + 4 => exact isHomogeneous_zero _ _ _

theorem nf_dehom_t3 (y₀ : K) : dehom y₀ (t3 y₀) = Polynomial.X ^ 2 - 1 := by
  simp [dehom, t3]

theorem nf_dehom_nfT1 (y₀ c₁ l μ₃ s : K) :
    dehom y₀ (nfT y₀ c₁ l μ₃ s 1) = Polynomial.C (-μ₃) * Polynomial.X
      + Polynomial.C (c₁ ^ 2 - l ^ 2 - s / 2) := by
  simp only [nfT, dehom, map_add, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, map_sub, map_neg,
    map_pow]
  ring

theorem nf_dehom_nfT2 (y₀ c₁ l μ₃ s : K) :
    dehom y₀ (nfT y₀ c₁ l μ₃ s 2) = Polynomial.C (2 * c₁) * Polynomial.X
      - Polynomial.C (2 * l) := by
  simp only [nfT, dehom, map_add, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, map_sub,
    map_pow, one_pow, map_ofNat]
  ring

/-- `op` through the bracket with `t₃`. -/
theorem nf_dehom_jac_t3 (y₀ : K) {k : ℕ} {G : MvPolynomial (Fin 2) K} (hG : G.IsHomogeneous k) :
    dehom y₀ (jac G (t3 y₀)) = op (k : K) (dehom y₀ G) := by
  rw [nf_dehom_jac y₀ hG (nf_isHomogeneous_t3 y₀), nf_dehom_t3, op]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one]
  simp only [map_natCast]
  push_cast
  ring

/-! ### Total degrees -/

theorem nf_td_mul {a b : MvPolynomial (Fin 2) K} {m n : ℕ} (ha : a.totalDegree ≤ m)
    (hb : b.totalDegree ≤ n) : (a * b).totalDegree ≤ m + n :=
  (totalDegree_mul a b).trans (add_le_add ha hb)

theorem nf_td_pow {a : MvPolynomial (Fin 2) K} {m : ℕ} (ha : a.totalDegree ≤ m) (k : ℕ) :
    (a ^ k).totalDegree ≤ k * m :=
  (totalDegree_pow a k).trans (Nat.mul_le_mul_left k ha)

theorem nf_td_add {a b : MvPolynomial (Fin 2) K} {m : ℕ} (ha : a.totalDegree ≤ m)
    (hb : b.totalDegree ≤ m) : (a + b).totalDegree ≤ m :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem nf_td_sub {a b : MvPolynomial (Fin 2) K} {m : ℕ} (ha : a.totalDegree ≤ m)
    (hb : b.totalDegree ≤ m) : (a - b).totalDegree ≤ m :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem nf_td_C (c : K) {m : ℕ} : (C c : MvPolynomial (Fin 2) K).totalDegree ≤ m := by
  rw [totalDegree_C]; exact Nat.zero_le _

theorem nf_td_natCast (n : ℕ) {m : ℕ} : ((n : MvPolynomial (Fin 2) K)).totalDegree ≤ m := by
  rw [← map_natCast (C : K →+* MvPolynomial (Fin 2) K)]; exact nf_td_C _

theorem nf_td_X (i : Fin 2) : (X i : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem nf_td_smul (c : K) {a : MvPolynomial (Fin 2) K} {m : ℕ} (ha : a.totalDegree ≤ m) :
    (c • a).totalDegree ≤ m :=
  (totalDegree_smul_le c a).trans ha

theorem nf_td_mono (a b : ℕ) : (xi ^ a * rho ^ b : MvPolynomial (Fin 2) K).totalDegree ≤ a + b :=
  ((isHomogeneous_X_pow (R := K) (0 : Fin 2) a).mul (isHomogeneous_X_pow 1 b)).totalDegree_le

/-! ### The expansion of `α β^j` -/

/-- `β = r + α³ρ`, with `r = -μ₃α² - μ₂α` of degree `≤ 2`. -/
noncomputable def nfR (μ₂ μ₃ : K) : MvPolynomial (Fin 2) K := -(C μ₃ * xi ^ 2 + C μ₂ * xi)

theorem nf_eta_eq (μ₂ μ₃ : K) : eta μ₂ μ₃ = nfR μ₂ μ₃ + xi ^ 3 * rho := by
  simp only [eta, nfR]; ring

theorem nf_td_nfR (μ₂ μ₃ : K) : (nfR μ₂ μ₃).totalDegree ≤ 2 := by
  rw [nfR, totalDegree_neg]
  refine nf_td_add ?_ ?_
  · simpa using nf_td_mul (nf_td_C μ₃ (m := 0)) (nf_td_pow (nf_td_X (K := K) 0) 2)
  · simpa using (nf_td_mul (nf_td_C μ₂ (m := 1)) (nf_td_X (K := K) 0)).trans (by norm_num)

theorem nf_td_eta (μ₂ μ₃ : K) : (eta μ₂ μ₃).totalDegree ≤ 4 := by
  rw [nf_eta_eq]
  exact nf_td_add ((nf_td_nfR μ₂ μ₃).trans (by norm_num)) (by simpa using nf_td_mono (K := K) 3 1)

/-- `β^{j+1} = (α³ρ)^{j+1} + (j + 1) r (α³ρ)^j + S` with `deg S ≤ 4j`. -/
theorem nf_eta_pow (μ₂ μ₃ : K) (j : ℕ) : ∃ S : MvPolynomial (Fin 2) K, S.totalDegree ≤ 4 * j ∧
    eta μ₂ μ₃ ^ (j + 1) = (xi ^ 3 * rho) ^ (j + 1)
      + ((j + 1 : ℕ) : MvPolynomial (Fin 2) K) * nfR μ₂ μ₃ * (xi ^ 3 * rho) ^ j + S := by
  have key : eta μ₂ μ₃ ^ (j + 1) = (xi ^ 3 * rho) ^ (j + 1)
      + ((j + 1 : ℕ) : MvPolynomial (Fin 2) K) * nfR μ₂ μ₃ * (xi ^ 3 * rho) ^ j
      + ∑ k ∈ range j, nfR μ₂ μ₃ ^ (k + 1 + 1) * (xi ^ 3 * rho) ^ (j + 1 - (k + 1 + 1))
          * ((j + 1).choose (k + 1 + 1) : MvPolynomial (Fin 2) K) := by
    rw [nf_eta_eq, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add, pow_zero, pow_one,
      Nat.sub_zero, Nat.cast_one, mul_one, one_mul, Nat.add_sub_cancel]
    ring
  refine ⟨_, ?_, key⟩
  apply totalDegree_finsetSum_le
  intro k hk
  simp only [mem_range] at hk
  refine (nf_td_mul (nf_td_mul (nf_td_pow (nf_td_nfR μ₂ μ₃) _)
    (nf_td_pow (by simpa using nf_td_mono (K := K) 3 1) _)) (nf_td_natCast _ (m := 0))).trans ?_
  omega

theorem nf_aeval_monic {ψ : Polynomial K} (hm : ψ.Monic) {n : ℕ} (hd : ψ.natDegree = n)
    (x : MvPolynomial (Fin 2) K) :
    Polynomial.aeval x ψ = x ^ n + ∑ i ∈ range n, ψ.coeff i • x ^ i := by
  rw [Polynomial.aeval_eq_sum_range' (n := n + 1) (by omega), Finset.sum_range_succ, add_comm,
    ← hd, hm.coeff_natDegree, one_smul]

theorem nf_td_low (p : Polynomial K) (μ₂ μ₃ : K) (n : ℕ) :
    (∑ i ∈ range (n + 1), p.coeff i • eta μ₂ μ₃ ^ i).totalDegree ≤ 4 * n := by
  apply totalDegree_finsetSum_le
  intro i hi
  simp only [mem_range] at hi
  exact (nf_td_smul _ (nf_td_pow (nf_td_eta μ₂ μ₃) i)).trans (by omega)

/-- The top homogeneous parts of `Ψ`, for `e = e' + 1`: degrees `4e + 1`, `4e - 1` and `4e - 2`;
the rest has degree `≤ 4e - 3`. -/
theorem nf_Psi_decomp {ψ : Polynomial K} (hm : ψ.Monic) {e' : ℕ} (hd : ψ.natDegree = e' + 1)
    (μ₂ μ₃ c₀ : K) : ∃ R : MvPolynomial (Fin 2) K, R.totalDegree ≤ 4 * e' + 1 ∧
    Psi ψ μ₂ μ₃ c₀ = C 1 * (xi ^ (3 * e' + 4) * rho ^ (e' + 1))
      + C (-(((e' : K) + 1) * μ₃)) * (xi ^ (3 * e' + 3) * rho ^ e')
      + C (-(((e' : K) + 1) * μ₂)) * (xi ^ (3 * e' + 2) * rho ^ e') + R := by
  obtain ⟨S, hS, hpow⟩ := nf_eta_pow μ₂ μ₃ e'
  refine ⟨xi * S + xi * ∑ i ∈ range (e' + 1), ψ.coeff i • eta μ₂ μ₃ ^ i - C c₀, ?_, ?_⟩
  · refine nf_td_sub (nf_td_add ?_ ?_) (nf_td_C _)
    · exact (nf_td_mul (nf_td_X 0) hS).trans (by omega)
    · exact (nf_td_mul (nf_td_X 0) (nf_td_low ψ μ₂ μ₃ e')).trans (by omega)
  · rw [Psi, nf_aeval_monic hm hd, hpow, nfR]
    simp only [map_neg, map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
    ring

/-- The leading form of `α p(β)` is `lc(p) α^{3j+1} ρ^j`, `j = deg p`. -/
theorem nf_xi_aeval_eta (p : Polynomial K) (μ₂ μ₃ : K) : ∃ R : MvPolynomial (Fin 2) K,
    R.totalDegree < 4 * p.natDegree + 1 ∧
    xi * Polynomial.aeval (eta μ₂ μ₃) p
      = C p.leadingCoeff * (xi ^ (3 * p.natDegree + 1) * rho ^ p.natDegree) + R := by
  rcases h : p.natDegree with _ | j
  · refine ⟨0, by simp, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C, Polynomial.leadingCoeff_C,
      MvPolynomial.algebraMap_eq]
    ring
  · obtain ⟨S, hS, hpow⟩ := nf_eta_pow μ₂ μ₃ j
    refine ⟨xi * ∑ i ∈ range (j + 1), p.coeff i • eta μ₂ μ₃ ^ i
      + C p.leadingCoeff * xi * (((j + 1 : ℕ) : MvPolynomial (Fin 2) K) * nfR μ₂ μ₃
        * (xi ^ 3 * rho) ^ j + S), ?_, ?_⟩
    · refine Nat.lt_succ_of_le (nf_td_add ?_ ?_)
      · exact (nf_td_mul (nf_td_X 0) (nf_td_low p μ₂ μ₃ j)).trans (by omega)
      · refine (nf_td_mul (nf_td_mul (nf_td_C _ (m := 0)) (nf_td_X 0)) (nf_td_add
          (nf_td_mul (nf_td_mul (nf_td_natCast _ (m := 0)) (nf_td_nfR μ₂ μ₃))
            (nf_td_pow (by simpa using nf_td_mono (K := K) 3 1) j)) (hS.trans ?_))).trans ?_
        · omega
        · omega
    · rw [Polynomial.aeval_eq_sum_range, h, Finset.sum_range_succ, hpow, Polynomial.leadingCoeff,
        h, smul_eq_C_mul _ (p.coeff (j + 1))]
      ring

/-! ### The substitutions `α ↦ -α` and `(α, ρ) ↦ (-α, -ρ)` -/

theorem nf_pderiv_flipXi (f : MvPolynomial (Fin 2) K) :
    pderiv 0 (flipXi f) = -flipXi (pderiv 0 f) ∧ pderiv 1 (flipXi f) = flipXi (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [flipXi]
  | add p q hp hq =>
    simp only [flipXi, map_add] at *
    rw [hp.1, hq.1, hp.2, hq.2]
    exact ⟨by ring, rfl⟩
  | mul_X p i hp =>
    simp only [flipXi] at *
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp.1, hp.2]
    fin_cases i
    · simp; ring
    · simp

theorem nf_flipXi_jac (f h : MvPolynomial (Fin 2) K) :
    flipXi (jac f h) = -jac (flipXi f) (flipXi h) := by
  simp only [jac, (nf_pderiv_flipXi f).1, (nf_pderiv_flipXi f).2, (nf_pderiv_flipXi h).1,
    (nf_pderiv_flipXi h).2]
  simp only [flipXi, map_sub, map_mul]
  ring

theorem nf_isHomogeneous_flipXi {F : MvPolynomial (Fin 2) K} {k : ℕ} (hF : F.IsHomogeneous k) :
    (flipXi F).IsHomogeneous k := by
  have := hF.aeval (n := 1) ![-xi, rho] (fun i => by
    fin_cases i
    · exact (isHomogeneous_X K 0).neg
    · exact isHomogeneous_X K 1)
  simpa [flipXi] using this

theorem nf_hc_eq_of_sum {f : MvPolynomial (Fin 2) K} (F : ℕ → MvPolynomial (Fin 2) K)
    (hF : ∀ a, (F a).IsHomogeneous a) {m : ℕ} (hf : f = ∑ a ∈ range (m + 1), F a) (d : ℕ) :
    homogeneousComponent d f = if d < m + 1 then F d else 0 := by
  rw [hf, map_sum]
  simp_rw [homogeneousComponent_of_mem (hF _)]
  rw [Finset.sum_ite_eq]
  simp only [mem_range]

theorem nf_hc_flipXi (d : ℕ) (f : MvPolynomial (Fin 2) K) :
    homogeneousComponent d (flipXi f) = flipXi (homogeneousComponent d f) := by
  have hs := nf_sum_hc (le_refl f.totalDegree)
  have h1 : flipXi f = ∑ a ∈ range (f.totalDegree + 1), flipXi (homogeneousComponent a f) := by
    conv_lhs => rw [hs]
    simp only [flipXi, map_sum]
  rw [nf_hc_eq_of_sum _ (fun a => nf_isHomogeneous_flipXi
    (homogeneousComponent_isHomogeneous a f)) h1]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero d f (by omega)]; simp [flipXi]

/-- The substitution `(α, ρ) ↦ (-α, -ρ)`. -/
noncomputable def nfFlip (F : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval ![-xi, -rho] F

theorem nf_pderiv_nfFlip (f : MvPolynomial (Fin 2) K) :
    pderiv 0 (nfFlip f) = -nfFlip (pderiv 0 f) ∧ pderiv 1 (nfFlip f) = -nfFlip (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [nfFlip]
  | add p q hp hq =>
    simp only [nfFlip, map_add] at *
    rw [hp.1, hq.1, hp.2, hq.2]
    exact ⟨by ring, by ring⟩
  | mul_X p i hp =>
    simp only [nfFlip] at *
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp.1, hp.2]
    fin_cases i <;> simp <;> ring

theorem nf_nfFlip_jac (f h : MvPolynomial (Fin 2) K) :
    nfFlip (jac f h) = jac (nfFlip f) (nfFlip h) := by
  simp only [jac, (nf_pderiv_nfFlip f).1, (nf_pderiv_nfFlip f).2, (nf_pderiv_nfFlip h).1,
    (nf_pderiv_nfFlip h).2]
  simp only [nfFlip, map_sub, map_mul]
  ring

theorem nf_nfFlip_hom {F : MvPolynomial (Fin 2) K} {k : ℕ} (hF : F.IsHomogeneous k) :
    nfFlip F = C ((-1 : K) ^ k) * F := by
  have e : (![-xi, -rho] : Fin 2 → MvPolynomial (Fin 2) K) = (-1 : K) • X := by
    funext i; fin_cases i <;> simp
  rw [nfFlip, e, hF.aeval_smul, aeval_X_left_apply, smul_eq_C_mul]

theorem nf_hc_nfFlip (d : ℕ) (f : MvPolynomial (Fin 2) K) :
    homogeneousComponent d (nfFlip f) = C ((-1 : K) ^ d) * homogeneousComponent d f := by
  have hs := nf_sum_hc (le_refl f.totalDegree)
  have h1 : nfFlip f = ∑ a ∈ range (f.totalDegree + 1),
      C ((-1 : K) ^ a) * homogeneousComponent a f := by
    conv_lhs => rw [hs]
    simp only [nfFlip, map_sum]
    exact Finset.sum_congr rfl fun a _ => nf_nfFlip_hom (homogeneousComponent_isHomogeneous a f)
  rw [nf_hc_eq_of_sum _ (fun a => (homogeneousComponent_isHomogeneous a f).C_mul _) h1]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero d f (by omega), mul_zero]

/-- A polynomial `h` with `h(-α, -ρ) = -h` has no homogeneous part of even degree. -/
theorem nf_hc_even_eq_zero {h : MvPolynomial (Fin 2) K} (hh : nfFlip h = -h) {n : ℕ}
    (hn : Even n) : homogeneousComponent n h = 0 := by
  have := nf_hc_nfFlip n h
  rw [hh, map_neg, hn.neg_one_pow, map_one, one_mul] at this
  have h2 : (2 : K) • homogeneousComponent n h = 0 := by
    rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Homogeneous parts of `J(f, t)` and of `Ψ` -/

theorem nf_hc_jac_top (f : MvPolynomial (Fin 2) K) {m : ℕ} (hf : f.totalDegree ≤ m)
    (H : ℕ → MvPolynomial (Fin 2) K) (hH : ∀ b, (H b).IsHomogeneous b) :
    homogeneousComponent (m + 1) (jac f (∑ b ∈ range 4, H b))
      = jac (homogeneousComponent m f) (H 3) := by
  rw [nf_hc_jac f hf H hH (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show m + 1 + 2 - 3 = m by omega]
  split_ifs <;> first | omega | simp

theorem nf_hc_jac_above (f : MvPolynomial (Fin 2) K) {m : ℕ} (hf : f.totalDegree ≤ m)
    (H : ℕ → MvPolynomial (Fin 2) K) (hH : ∀ b, (H b).IsHomogeneous b) {d : ℕ} (hd : m + 1 < d) :
    homogeneousComponent d (jac f (∑ b ∈ range 4, H b)) = 0 := by
  rw [nf_hc_jac f hf H hH (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  split_ifs <;> first | omega | simp

theorem nf_hc_jac_nu (f : MvPolynomial (Fin 2) K) {m : ℕ} (hf : f.totalDegree ≤ m) (hm : 1 ≤ m)
    (H : ℕ → MvPolynomial (Fin 2) K) (hH : ∀ b, (H b).IsHomogeneous b) :
    homogeneousComponent m (jac f (∑ b ∈ range 4, H b))
      = jac (homogeneousComponent m f) (H 2) + jac (homogeneousComponent (m - 1) f) (H 3) := by
  rw [nf_hc_jac f hf H hH hm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show m + 2 - 3 = m - 1 by omega, show m + 2 - 2 = m by omega]
  split_ifs <;> first | omega | simp

theorem nf_hc_jac_nu1 (f : MvPolynomial (Fin 2) K) {m : ℕ} (hf : f.totalDegree ≤ m) (hm : 2 ≤ m)
    (H : ℕ → MvPolynomial (Fin 2) K) (hH : ∀ b, (H b).IsHomogeneous b) :
    homogeneousComponent (m - 1) (jac f (∑ b ∈ range 4, H b))
      = jac (homogeneousComponent m f) (H 1) + jac (homogeneousComponent (m - 1) f) (H 2)
        + jac (homogeneousComponent (m - 2) f) (H 3) := by
  rw [nf_hc_jac f hf H hH (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show m - 1 + 2 - 3 = m - 2 by omega, show m - 1 + 2 - 2 = m - 1 by omega,
    show m - 1 + 2 - 1 = m by omega]
  split_ifs <;> first | omega | simp [add_assoc]

theorem nf_hc_Psi {ψ : Polynomial K} (hm : ψ.Monic) {e' : ℕ} (hd : ψ.natDegree = e' + 1)
    (μ₂ μ₃ c₀ : K) {d : ℕ} (hd' : 4 * e' + 2 ≤ d) :
    homogeneousComponent d (Psi ψ μ₂ μ₃ c₀)
      = (if d = 4 * e' + 5 then C 1 * (xi ^ (3 * e' + 4) * rho ^ (e' + 1)) else 0)
        + (if d = 4 * e' + 3 then C (-(((e' : K) + 1) * μ₃)) * (xi ^ (3 * e' + 3) * rho ^ e')
          else 0)
        + (if d = 4 * e' + 2 then C (-(((e' : K) + 1) * μ₂)) * (xi ^ (3 * e' + 2) * rho ^ e')
          else 0) := by
  obtain ⟨R, hR, hPsi⟩ := nf_Psi_decomp hm hd μ₂ μ₃ c₀
  rw [hPsi, map_add, map_add, map_add, nf_hc_mono, nf_hc_mono, nf_hc_mono,
    homogeneousComponent_eq_zero d R (by omega), add_zero,
    show 3 * e' + 4 + (e' + 1) = 4 * e' + 5 by ring, show 3 * e' + 3 + e' = 4 * e' + 3 by ring,
    show 3 * e' + 2 + e' = 4 * e' + 2 by ring]

theorem nf_hc_Psi_top {ψ : Polynomial K} (hm : ψ.Monic) {e' : ℕ} (hd : ψ.natDegree = e' + 1)
    (μ₂ μ₃ c₀ : K) :
    homogeneousComponent (4 * e' + 5) (Psi ψ μ₂ μ₃ c₀)
      = C 1 * (xi ^ (3 * e' + 4) * rho ^ (e' + 1)) := by
  rw [nf_hc_Psi hm hd μ₂ μ₃ c₀ (by omega)]
  split_ifs <;> first | omega | simp

theorem nf_hc_Psi_nu {ψ : Polynomial K} (hm : ψ.Monic) {e' : ℕ} (hd : ψ.natDegree = e' + 1)
    (μ₂ μ₃ c₀ : K) : homogeneousComponent (4 * e' + 4) (Psi ψ μ₂ μ₃ c₀) = 0 := by
  rw [nf_hc_Psi hm hd μ₂ μ₃ c₀ (by omega)]
  split_ifs <;> first | omega | simp

theorem nf_hc_Psi_nu1 {ψ : Polynomial K} (hm : ψ.Monic) {e' : ℕ} (hd : ψ.natDegree = e' + 1)
    (μ₂ μ₃ c₀ : K) : homogeneousComponent (4 * e' + 3) (Psi ψ μ₂ μ₃ c₀)
      = C (-(((e' : K) + 1) * μ₃)) * (xi ^ (3 * e' + 3) * rho ^ e') := by
  rw [nf_hc_Psi hm hd μ₂ μ₃ c₀ (by omega)]
  split_ifs <;> first | omega | simp

theorem nf_hc_Psi_nu2 {ψ : Polynomial K} (hm : ψ.Monic) {e' : ℕ} (hd : ψ.natDegree = e' + 1)
    (μ₂ μ₃ c₀ : K) : homogeneousComponent (4 * e' + 2) (Psi ψ μ₂ μ₃ c₀)
      = C (-(((e' : K) + 1) * μ₂)) * (xi ^ (3 * e' + 2) * rho ^ e') := by
  rw [nf_hc_Psi hm hd μ₂ μ₃ c₀ (by omega)]
  split_ifs <;> first | omega | simp

theorem nf_hc_Psi_above {ψ : Polynomial K} (hm : ψ.Monic) {e' : ℕ} (hd : ψ.natDegree = e' + 1)
    (μ₂ μ₃ c₀ : K) {d : ℕ} (hd' : 4 * e' + 5 < d) :
    homogeneousComponent d (Psi ψ μ₂ μ₃ c₀) = 0 := by
  rw [nf_hc_Psi hm hd μ₂ μ₃ c₀ (by omega)]
  split_ifs <;> first | omega | simp
end Helpers

/-! ### One-variable facts about `op` -/

section OneVar

open Polynomial

theorem nf_op_add_C_mul (k c : K) (A B : K[X]) : op k (A + C c * B) = op k A + C c * op k B := by
  simp only [op, derivative_add, derivative_C_mul]; ring

theorem nf_op_lin (k a b : K) (A B : K[X]) :
    op k (C a * A + C b * B) = C a * op k A + C b * op k B := by
  simp only [op, derivative_add, derivative_C_mul]; ring

/-- Differentiating `op k A`: `op (k - 2) A' = (op k A)' + 2k A - 2y A'`. -/
theorem nf_op_derivative (k : K) (A : K[X]) :
    op (k - 2) (derivative A) = derivative (op k A) + C (2 * k) * A - 2 * X * derivative A := by
  simp only [op, derivative_mul, derivative_X_pow, derivative_one, derivative_C,
    derivative_X, derivative_ofNat, map_sub, map_mul, map_ofNat]
  push_cast
  simp only [map_ofNat]
  ring

/-- If `op k A` has no terms of even degree, then `A` has no terms of odd degree. -/
theorem nf_odd_coeff (k : K) (A : K[X]) (h : ∀ n, (op k A).coeff (2 * n) = 0) :
    ∀ n, A.coeff (2 * n + 1) = 0 := by
  intro n
  induction n with
  | zero =>
    have h0 := h 0
    rw [mul_zero, coeff_op_zero] at h0
    have : (3 : K) * A.coeff 1 = 0 := by linear_combination -h0
    simpa using this
  | succ n ih =>
    have h1 := h (n + 1)
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, coeff_op_succ, ih, mul_zero, zero_sub] at h1
    have hne : (3 : K) * (((2 * n + 1 : ℕ) : K) + 2) ≠ 0 := by
      have : ((3 * (2 * n + 3) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at this ⊢; convert this using 1; ring
    have := (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left hne
    rwa [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring] at this

/-- Lemma 6.1, using only the coefficients of even degree: if the terms of even degree of
`3(y² - 1)𝒜' - 2k y 𝒜` are `c y^{2j}` with `c ≠ 0`, we get a contradiction. -/
theorem nf_op_even (k j : ℕ) {c : K} (hc : c ≠ 0) (A : K[X])
    (h : ∀ n, (op (k : K) A).coeff (2 * n) = (C c * X ^ (2 * j)).coeff (2 * n)) : False := by
  set t := j
  have hcoef : ∀ n : ℕ, n % 2 = 0 → (op (k : K) A).coeff n = if n = t + t then c else 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [h, coeff_C_mul_X_pow, show 2 * t = t + t by ring]
  have hrec : ∀ n : ℕ, n % 2 = 1 → n + 1 ≠ t + t →
      ((3 : K) * n - 2 * k) * A.coeff n = 3 * (n + 2) * A.coeff (n + 2) := by
    intro n hn1 hn
    have := hcoef (n + 1) (by omega)
    rw [coeff_op_succ, ite_eq_right hn] at this
    linear_combination this
  have hodd : ∀ n : ℕ, n % 2 = 1 → (3 : K) * n - 2 * k ≠ 0 := by
    intro n hn h0
    have : ((3 * n : ℕ) : K) = ((2 * k : ℕ) : K) := by push_cast; linear_combination h0
    have := Nat.cast_injective this
    omega
  have hstart : A.coeff (t + t + 1) ≠ 0 := by
    rcases t with _ | t
    · have := hcoef 0 (by omega)
      rw [coeff_op_zero, ite_eq_left rfl] at this
      intro h0; simp only [zero_add] at h0
      rw [h0] at this; exact hc (by linear_combination -this)
    · have hz : ∀ s : ℕ, s ≤ t → A.coeff (2 * s + 1) = 0 := by
        intro s
        induction s with
        | zero =>
          intro _
          have := hcoef 0 (by omega)
          rw [coeff_op_zero, ite_eq_right (by omega)] at this
          simpa using this
        | succ s ih =>
          intro hs
          have h1 := hrec (2 * s + 1) (by omega) (by omega)
          rw [ih (by omega), mul_zero] at h1
          have h2 : (3 : K) * (((2 * s + 1 : ℕ) : K) + 2) ≠ 0 := by
            have e : (3 : K) * (((2 * s + 1 : ℕ) : K) + 2) = ((3 * (2 * s + 3) : ℕ) : K) := by
              push_cast; ring
            rw [e]
            exact Nat.cast_ne_zero.mpr (by omega)
          have := (mul_eq_zero.mp h1.symm).resolve_left h2
          rwa [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by ring] at this
      have h1 := hcoef (2 * t + 1 + 1) (by omega)
      rw [coeff_op_succ, ite_eq_left (by omega), hz t le_rfl, mul_zero, zero_sub] at h1
      intro h0
      rw [show 2 * t + 1 + 2 = t + 1 + (t + 1) + 1 by ring, h0, mul_zero, neg_zero] at h1
      exact hc h1.symm
  have hall : ∀ m : ℕ, A.coeff (t + t + 1 + 2 * m) ≠ 0 := by
    intro m
    induction m with
    | zero => simpa using hstart
    | succ m ih =>
      have h1 := hrec (t + t + 1 + 2 * m) (by omega) (by omega)
      have h2 : ((3 : K) * ((t + t + 1 + 2 * m : ℕ) : K) - 2 * k)
          * A.coeff (t + t + 1 + 2 * m) ≠ 0 :=
        mul_ne_zero (hodd _ (by omega)) ih
      rw [h1] at h2
      rw [show t + t + 1 + 2 * (m + 1) = t + t + 1 + 2 * m + 2 by ring]
      exact right_ne_zero_of_mul h2
  exact hall A.natDegree (coeff_eq_zero_of_natDegree_lt (by omega))

/-- The hypothesis of Lemma 6.3 for `b₀ = -d_D/3 - 1`. -/
theorem nf_periodOK {e : ℕ} (h3 : ¬ 3 ∣ e) : PeriodOK (-(((4 * e : ℕ) : K)) / 3 - 1) := by
  intro j hj
  have h : ((3 * j : ℕ) : K) = ((8 * e : ℕ) : K) := by
    push_cast at hj ⊢; linear_combination 3 * hj
  have := Nat.cast_injective h
  omega

end OneVar

/-! ### Further helpers for Proposition 6.8 and Proposition 6.5 -/

section Helpers2

open MvPolynomial Finset

/-- If the part of degree `n ≥ 1` of `h` vanishes and `deg h ≤ n`, then `deg h ≤ n - 1`. -/
theorem nf_td_pred {h : MvPolynomial (Fin 2) K} {n : ℕ} (hdeg : h.totalDegree ≤ n)
    (hG : homogeneousComponent n h = 0) (hn : 1 ≤ n) : h.totalDegree ≤ n - 1 := by
  rw [nf_sum_hc hdeg, Finset.sum_range_succ, hG, add_zero]
  apply totalDegree_finsetSum_le
  intro a ha
  simp only [mem_range] at ha
  exact (homogeneousComponent_isHomogeneous a h).totalDegree_le.trans (by omega)

/-- The part of degree `deg f` of `f` is not `0`, if `deg f ≥ 1`. -/
theorem nf_hc_top_ne_zero {f : MvPolynomial (Fin 2) K} (hf : 1 ≤ f.totalDegree) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  intro h
  have := nf_td_pred le_rfl h hf
  omega

theorem nf_hc_pow_top3 {F L : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous 3)
    (hL : L.totalDegree ≤ 2) {m : ℕ} (hm : 1 ≤ m) :
    homogeneousComponent (3 * m) ((F + L) ^ m) = F ^ m := by
  have key : (F + L) ^ m = F ^ m + ∑ k ∈ range m, L ^ (k + 1) * F ^ (m - (k + 1))
      * (m.choose (k + 1) : MvPolynomial (Fin 2) K) := by
    rw [add_comm F L, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
    ring
  rw [key, map_add, homogeneousComponent_of_mem (hF.pow m), ite_eq_left rfl,
    homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt (totalDegree_finsetSum_le (d := 3 * m - 1)
      fun k hk => ?_) (by omega)), add_zero]
  simp only [mem_range] at hk
  exact (nf_td_mul (nf_td_mul (nf_td_pow hL _) (nf_td_pow hF.totalDegree_le _))
    (nf_td_natCast _ (m := 0))).trans (by omega)

theorem nf_jac_neg_right (f h : MvPolynomial (Fin 2) K) : jac f (-h) = -jac f h := by
  simp only [jac, map_neg]; ring

theorem nf_nfFlip_C_mul (c : K) (f : MvPolynomial (Fin 2) K) :
    nfFlip (C c * f) = C c * nfFlip f := by
  simp [nfFlip]

theorem nf_nfFlip_nfFlip (f : MvPolynomial (Fin 2) K) : nfFlip (nfFlip f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [nfFlip]
  | add p q hp hq => simp only [nfFlip, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [nfFlip, map_mul] at *
    rw [hp]
    fin_cases i <;> simp

theorem nf_coeff_zero_Psi (ψ : Polynomial K) (μ₂ μ₃ c₀ : K) :
    homogeneousComponent 0 (Psi ψ μ₂ μ₃ c₀) = C (-c₀) := by
  rw [homogeneousComponent_zero]
  congr 1
  simp [Psi, coeff_X_mul']

/-- With `μ₂ = 0`, the polynomial `Ψ + c₀ = αψ(β)` is odd under `(α, ρ) ↦ (-α, -ρ)`. -/
theorem nf_nfFlip_Psi (ψ : Polynomial K) (μ₃ c₀ : K) :
    nfFlip (Psi ψ 0 μ₃ c₀ + C c₀) = -(Psi ψ 0 μ₃ c₀ + C c₀) := by
  have he : nfFlip (eta 0 μ₃) = (eta 0 μ₃ : MvPolynomial (Fin 2) K) := by
    simp [nfFlip, eta]; ring
  have h1 : nfFlip (Polynomial.aeval (eta 0 μ₃) ψ) = Polynomial.aeval (eta 0 μ₃) ψ := by
    conv_rhs => rw [← he]
    unfold nfFlip
    exact (Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![-xi, -rho]) _ ψ).symm
  rw [Psi, sub_add_cancel]
  unfold nfFlip at h1 ⊢
  rw [map_mul, h1]
  simp

theorem nf_hc_zero_xi_mul (f : MvPolynomial (Fin 2) K) (a : K) :
    homogeneousComponent 0 (xi * f - C a) = C (-a) := by
  rw [homogeneousComponent_zero]
  congr 1
  simp [coeff_X_mul']

theorem nf_flipXi_flipXi (f : MvPolynomial (Fin 2) K) : flipXi (flipXi f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [flipXi]
  | add p q hp hq => simp only [flipXi, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [flipXi, map_mul] at *
    rw [hp]
    fin_cases i <;> simp

theorem nf_flipXi_C_mul (c : K) (f : MvPolynomial (Fin 2) K) :
    flipXi (C c * f) = C c * flipXi f := by
  simp [flipXi]

end Helpers2

section OneVar2

open Polynomial

/-- The end of the proof of Proposition 6.8: `Π'_{d₂-2}(y₀) = 0`, `Π_{d₂}(y₀; b₀) = 0` and
Lemma 6.3 give `y₀ = 0`. -/
theorem nf_period_step (e' : ℕ) (h3 : ¬ 3 ∣ e' + 1) {y₀ c : K} (hy : y₀ ^ 2 ≠ 1) (hc : c ≠ 0)
    {A : K[X]} (hA : op ((4 * e' + 1 : ℕ) : K) A = C c * (X - C y₀) ^ (3 * e' + 2))
    (hPi : Pi (-(((4 * (e' + 1) : ℕ) : K)) / 3 - 1) y₀ (3 * (e' + 1) + 1) = 0) : y₀ = 0 := by
  have hb := nf_periodOK (K := K) h3
  set b : K := -(((4 * (e' + 1) : ℕ) : K)) / 3 - 1 with hbdef
  have hk : C ((4 * e' + 1 : ℕ) : K) = -(C 3 * (C b + 2)) := by
    rw [← map_ofNat C 2, ← map_add, ← map_mul, ← map_neg, hbdef]
    congr 1
    push_cast
    field_simp
    ring
  have e1 : op ((4 * e' + 1 : ℕ) : K) A
      = C 3 * ((X ^ 2 - 1) * derivative A + 2 * (C b + 2) * X * A) := by
    rw [op, hk]
    simp only [map_ofNat]
    ring
  have h0 := period'_vanishes hb A
  have h1 : period b ((X ^ 2 - 1) * (X - C y₀) ^ (3 * e' + 2)) = 0 := by
    have h2 : period b ((X ^ 2 - 1) * op ((4 * e' + 1 : ℕ) : K) A) = 0 := by
      rw [e1, mul_left_comm, period_C_mul, h0, mul_zero]
    rw [hA, mul_left_comm, period_C_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc
  have hr := Pi'_relation hb y₀ (j := 3 * e' + 4) (by omega)
  rw [show 3 * e' + 4 - 2 = 3 * e' + 2 by omega, h1, mul_zero,
    show 3 * e' + 4 - 1 = 3 * e' + 3 by omega] at hr
  rw [show 3 * (e' + 1) + 1 = 3 * e' + 4 by ring] at hPi
  have hne := Pi_pred_ne_zero hb hy (j := 3 * e' + 4) (by omega) hPi
  rw [show 3 * e' + 4 - 1 = 3 * e' + 3 by omega] at hne
  rw [hPi, zero_add] at hr
  have hb1 : b + 1 ≠ 0 := by
    rw [hbdef]
    have : ((4 * (e' + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    intro h; apply this; linear_combination -3 * h
  have : (b + 1) * y₀ * Pi b y₀ (3 * e' + 3) = 0 := by linear_combination hr / 2
  rcases mul_eq_zero.mp this with h | h
  · exact (mul_eq_zero.mp h).resolve_left hb1
  · exact absurd h hne

end OneVar2
namespace NormalForm

variable {e : ℕ} (N : NormalForm K e)

open MvPolynomial in
theorem t_eq : tStd N.y₀ N.c₁ N.l N.μ₃ N.s = ∑ b ∈ Finset.range 4, nfT N.y₀ N.c₁ N.l N.μ₃ N.s b :=
  nf_tStd_eq _ _ _ _ _

open MvPolynomial in
/-- The part of degree `d_D + 1` of (5.5). -/
theorem jac_top {e' : ℕ} (N : NormalForm K (e' + 1)) :
    jac (homogeneousComponent (4 * (e' + 1)) N.g) (t3 N.y₀)
      = C (2 * N.ε) * (C 1 * (xi ^ (3 * e' + 4) * rho ^ (e' + 1))) := by
  have h1 := congrArg (homogeneousComponent (4 * (e' + 1) + 1)) N.jac_eq
  have hz : homogeneousComponent (4 * (e' + 1) + 1) (Psi N.ψ N.μ₂ N.μ₃ N.c₀)
      = C 1 * (xi ^ (3 * e' + 4) * rho ^ (e' + 1)) := by
    rw [show 4 * (e' + 1) + 1 = 4 * e' + 5 by ring]
    exact nf_hc_Psi_top N.ψ_monic N.ψ_natDegree _ _ _
  rw [N.t_eq, nf_hc_jac_top N.g N.g_totalDegree _ (nf_isHomogeneous_nfT _ _ _ _ _),
    homogeneousComponent_C_mul, hz] at h1
  exact h1

open MvPolynomial in
/-- The part of degree `d_D` of (5.5). -/
theorem jac_nu {e' : ℕ} (N : NormalForm K (e' + 1)) :
    jac (homogeneousComponent (4 * (e' + 1)) N.g) (nfT N.y₀ N.c₁ N.l N.μ₃ N.s 2)
      + jac (homogeneousComponent (4 * (e' + 1) - 1) N.g) (t3 N.y₀) = 0 := by
  have h1 := congrArg (homogeneousComponent (4 * (e' + 1))) N.jac_eq
  have hz : homogeneousComponent (4 * (e' + 1)) (Psi N.ψ N.μ₂ N.μ₃ N.c₀) = 0 := by
    rw [show 4 * (e' + 1) = 4 * e' + 4 by ring]
    exact nf_hc_Psi_nu N.ψ_monic N.ψ_natDegree _ _ _
  rw [N.t_eq, nf_hc_jac_nu N.g N.g_totalDegree (by omega) _ (nf_isHomogeneous_nfT _ _ _ _ _),
    homogeneousComponent_C_mul, hz, mul_zero] at h1
  exact h1


/-- Lemma 6.4, the equation: the leading form `g_{d_D} = ρ^{d_D} 𝒬(y)` satisfies
`3(y² - 1)𝒬' - 2d_D y 𝒬 = 2ε(y - y₀)^{d₂}`. -/
theorem weight0 (he : 1 ≤ e) :
    op ((4 * e : ℕ) : K) (dehom N.y₀ (MvPolynomial.homogeneousComponent (4 * e) N.g))
      = Polynomial.C (2 * N.ε) * (Polynomial.X - Polynomial.C N.y₀) ^ (3 * e + 1) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h := congrArg (dehom N.y₀) (jac_top N)
  rw [nf_dehom_jac_t3 _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)] at h
  rw [h, show 3 * (e' + 1) + 1 = 3 * e' + 4 by ring]
  simp [dehom]

/-- Lemma 6.4, the consequence: if `y₀ = 0`, then `e` is even. -/
theorem even_of_y₀_eq_zero (he : 1 ≤ e) (h3 : ¬ 3 ∣ e) (h : N.y₀ = 0) : Even e := by
  have hP := Pi_eq_zero_of_op (4 * e) (3 * e + 1) (nf_periodOK h3)
    (mul_ne_zero two_ne_zero N.ε_ne_zero) (N.weight0 he)
  rw [h, Pi, map_zero, sub_zero, period_X_pow] at hP
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨q, rfl⟩ := hodd
  rw [show 3 * (2 * q + 1) + 1 = 2 * (3 * q + 2) by ring] at hP
  exact moment_even_ne_zero (nf_periodOK h3) _ hP


open MvPolynomial in
/-- The part of degree `d_D - 1` of (5.5). -/
theorem jac_nu1 {e' : ℕ} (N : NormalForm K (e' + 1)) :
    jac (homogeneousComponent (4 * (e' + 1)) N.g) (nfT N.y₀ N.c₁ N.l N.μ₃ N.s 1)
      + jac (homogeneousComponent (4 * (e' + 1) - 1) N.g) (nfT N.y₀ N.c₁ N.l N.μ₃ N.s 2)
      + jac (homogeneousComponent (4 * (e' + 1) - 2) N.g) (t3 N.y₀)
      = C (2 * N.ε) * (C (-(((e' : K) + 1) * N.μ₃)) * (xi ^ (3 * e' + 3) * rho ^ e')) := by
  have h1 := congrArg (homogeneousComponent (4 * (e' + 1) - 1)) N.jac_eq
  have hz : homogeneousComponent (4 * (e' + 1) - 1) (Psi N.ψ N.μ₂ N.μ₃ N.c₀)
      = C (-(((e' : K) + 1) * N.μ₃)) * (xi ^ (3 * e' + 3) * rho ^ e') := by
    rw [show 4 * (e' + 1) - 1 = 4 * e' + 3 by omega]
    exact nf_hc_Psi_nu1 N.ψ_monic N.ψ_natDegree _ _ _
  rw [N.t_eq, nf_hc_jac_nu1 N.g N.g_totalDegree (by omega) _ (nf_isHomogeneous_nfT _ _ _ _ _),
    homogeneousComponent_C_mul, hz] at h1
  exact h1

/-- `degree_nu_part`, proved here so that `μ₃_eq_zero` can use it. -/
theorem degree_nu_part_aux (he : 1 ≤ e) :
    2 * (2 * (Polynomial.C N.c₁ * Polynomial.X - Polynomial.C N.l)
        * Polynomial.derivative (dehom N.y₀ (MvPolynomial.homogeneousComponent (4 * e) N.g))
      - Polynomial.C (((4 * e : ℕ) : K) * N.c₁)
        * dehom N.y₀ (MvPolynomial.homogeneousComponent (4 * e) N.g))
      + op ((4 * e - 1 : ℕ) : K) (dehom N.y₀ (MvPolynomial.homogeneousComponent (4 * e - 1) N.g))
      = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h := congrArg (dehom N.y₀) (jac_nu N)
  rw [nf_dehom_add, nf_dehom_zero,
    nf_dehom_jac N.y₀ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
    (nf_isHomogeneous_nfT _ _ _ _ _ 2), nf_dehom_nfT2,
    nf_dehom_jac_t3 _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)] at h
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
    sub_zero] at h
  simp only [map_mul, map_natCast, map_ofNat] at h ⊢
  linear_combination h

-- The proof of `not_symmetric` does not use `e ≥ 1`.
set_option linter.unusedVariables false in
/-- Proposition 6.5: the case `y₀ = 0`, `c₁ = 0`, `q₁ = q₂` (that is, `μ₃ = 0`) does not occur. -/
theorem not_symmetric (he : 1 ≤ e) : ¬ (N.y₀ = 0 ∧ N.c₁ = 0 ∧ N.μ₃ = 0) := by
  rintro ⟨hy, hc, hμ⟩
  set t := tStd N.y₀ N.c₁ N.l N.μ₃ N.s with ht
  have htd : t = ∑ b ∈ Finset.range 4, nfT N.y₀ N.c₁ N.l N.μ₃ N.s b := N.t_eq
  have hH := nf_isHomogeneous_nfT N.y₀ N.c₁ N.l N.μ₃ N.s
  -- `t` is even in `α`.
  have hte : flipXi t = t := by
    rw [ht, hy, hc, hμ]
    simp only [flipXi, tStd, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_zero, mul_zero, zero_mul, add_zero, sub_zero]
    ring
  -- The odd part `g⁻` of `g`.
  set gm := MvPolynomial.C (1 / 2 : K) * (N.g - flipXi N.g) with hgmdef
  have hgm : flipXi gm = -gm := by
    rw [hgmdef, nf_flipXi_C_mul]
    unfold flipXi
    rw [map_sub]
    have := nf_flipXi_flipXi N.g
    unfold flipXi at this
    rw [this]
    ring
  set η := eta N.μ₂ N.μ₃ with hη
  have hηo : flipXi η = -η := by
    rw [hη, hμ]
    simp only [flipXi, eta, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_zero, zero_mul, sub_zero]
    ring
  set p := N.ψ - N.ψ.comp (-Polynomial.X) with hp
  -- The even part of (5.5): `J(g⁻, t) = 2ε(α ψ_od(β) - c₀)`.
  have hJ : jac gm t = MvPolynomial.C N.ε * (xi * Polynomial.aeval η p
      - MvPolynomial.C (2 * N.c₀)) := by
    have hfP : flipXi (Psi N.ψ N.μ₂ N.μ₃ N.c₀)
        = -(xi * Polynomial.aeval η (N.ψ.comp (-Polynomial.X))) - MvPolynomial.C N.c₀ := by
      have h1 : flipXi (Polynomial.aeval η N.ψ) = Polynomial.aeval (-η) N.ψ := by
        rw [← hηo]
        unfold flipXi
        exact (Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![-xi, rho]) _ N.ψ).symm
      rw [Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X, ← h1, Psi, ← hη]
      unfold flipXi
      simp
    have h1 : jac (flipXi N.g) t
        = -(MvPolynomial.C (2 * N.ε) * flipXi (Psi N.ψ N.μ₂ N.μ₃ N.c₀)) := by
      have := nf_flipXi_jac N.g t
      rw [hte, N.jac_eq, nf_flipXi_C_mul] at this
      linear_combination this
    rw [hgmdef, nf_jac_C_mul_left, nf_jac_sub_left, N.jac_eq, h1, hfP, Psi, ← hη, hp,
      map_sub]
    have : (MvPolynomial.C (1 / 2 : K) * MvPolynomial.C (2 * N.ε) : MvPolynomial (Fin 2) K)
        = MvPolynomial.C N.ε := by rw [← map_mul]; congr 1; ring
    simp only [map_mul, map_ofNat] at this ⊢
    linear_combination (xi * Polynomial.aeval η N.ψ
      - xi * Polynomial.aeval η (N.ψ.comp (-Polynomial.X)) - 2 * MvPolynomial.C N.c₀) * this
  -- `g⁻ ≠ 0`, with leading form `G` of degree `k ≥ 1`.
  set k := gm.totalDegree with hk
  have hk1 : 1 ≤ k := by
    by_contra hk0
    obtain ⟨a, ha⟩ : ∃ a, gm = MvPolynomial.C a :=
      ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
    rw [ha, nf_jac_C_left] at hJ
    have h0 := congrArg (MvPolynomial.homogeneousComponent 0) hJ
    rw [map_zero, MvPolynomial.homogeneousComponent_C_mul, nf_hc_zero_xi_mul, ← map_mul] at h0
    exact mul_ne_zero N.ε_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero N.c₀_ne_zero))
      (MvPolynomial.C_eq_zero.mp h0.symm)
  set G := MvPolynomial.homogeneousComponent k gm with hGdef
  have hGne : G ≠ 0 := nf_hc_top_ne_zero hk1
  have hGhom : G.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k gm
  have hGodd : flipXi G = -G := by rw [hGdef, ← nf_hc_flipXi, hgm, map_neg]
  have hJ3 : jac G (t3 N.y₀) ≠ 0 := by
    intro h0
    rw [hy] at h0
    exact hGne (eq_zero_of_jac_t3_eq_zero_of_odd hGhom hGodd h0)
  have htop : MvPolynomial.homogeneousComponent (k + 1) (jac gm t) = jac G (t3 N.y₀) := by
    rw [htd]; exact nf_hc_jac_top gm le_rfl _ hH
  have habove : ∀ d, k + 1 < d → MvPolynomial.homogeneousComponent d (jac gm t) = 0 :=
    fun d hd => by rw [htd]; exact nf_hc_jac_above gm le_rfl _ hH hd
  -- The leading form of the right-hand side.
  obtain ⟨R, hR, hxR⟩ := nf_xi_aeval_eta p N.μ₂ N.μ₃
  rw [← hη] at hxR
  set j := p.natDegree with hj
  have hRHS : ∀ d, 1 ≤ d → MvPolynomial.homogeneousComponent d (jac gm t)
      = MvPolynomial.C N.ε * ((if d = 3 * j + 1 + j then MvPolynomial.C p.leadingCoeff
          * (xi ^ (3 * j + 1) * rho ^ j) else 0)
        + MvPolynomial.homogeneousComponent d R) := by
    intro d hd
    rw [hJ, MvPolynomial.homogeneousComponent_C_mul, map_sub, hxR, map_add, nf_hc_mono,
      MvPolynomial.homogeneousComponent_eq_zero d (MvPolynomial.C (2 * N.c₀))
        (by rw [MvPolynomial.totalDegree_C]; omega), sub_zero]
  have hRz : ∀ d, 4 * j + 1 ≤ d → MvPolynomial.homogeneousComponent d R = 0 :=
    fun d hd => MvPolynomial.homogeneousComponent_eq_zero d R (by omega)
  have hkj : k + 1 = 4 * j + 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := habove (4 * j + 1) hlt
      rw [hRHS _ (by omega), ite_eq_left (by ring), hRz _ le_rfl, add_zero] at h1
      have hp0 : p ≠ 0 := by
        intro hp0
        rw [hj, hp0, Polynomial.natDegree_zero] at hlt
        omega
      exact mul_ne_zero (by simpa using N.ε_ne_zero)
        (nf_mono_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) _ _) h1
    · apply hJ3
      rw [← htop, hRHS _ (by omega), ite_eq_right (by omega), hRz _ (by omega), add_zero, mul_zero]
  have hEq : jac G (t3 N.y₀) = MvPolynomial.C (N.ε * p.leadingCoeff)
      * (xi ^ (3 * j + 1) * rho ^ j) := by
    rw [← htop, hRHS _ (by omega), ite_eq_left (by omega), hRz _ (by omega), add_zero, ← mul_assoc,
      ← map_mul]
  have hlc : p.leadingCoeff ≠ 0 := by
    intro h0; apply hJ3; rw [hEq, h0, mul_zero, map_zero, zero_mul]
  -- `j` is odd, since `p = ψ(Y) - ψ(-Y)` is odd.
  have hjodd : ¬ Even j := by
    intro hev
    apply hlc
    rw [Polynomial.leadingCoeff, ← hj, hp, Polynomial.coeff_sub, res_coeff_comp_neg_X,
      hev.neg_one_pow, mul_one, sub_self]
  have hA := congrArg (dehom N.y₀) hEq
  rw [nf_dehom_jac_t3 _ hGhom, nf_dehom_mono, hy, map_zero, sub_zero] at hA
  exact op_ne_C_mul_X_pow k (j := 3 * j + 1) (by
    obtain ⟨q, hq⟩ := Nat.odd_iff.mpr (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hjodd))
    exact ⟨3 * q + 2, by omega⟩) (mul_ne_zero N.ε_ne_zero hlc) _ hA

/-- Proposition 6.6: if `y₀ = 0` and `c₁ = 0`, then `q₁ = q₂`, that is, `μ₃ = 0`. -/
theorem μ₃_eq_zero (he : 1 ≤ e) (h3 : ¬ 3 ∣ e) (hy : N.y₀ = 0) (hc : N.c₁ = 0) : N.μ₃ = 0 := by
  have hev := N.even_of_y₀_eq_zero he h3 hy
  have E1 := N.weight0 he
  have E2 := N.degree_nu_part_aux he
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨q, hq⟩ := hev
  have E3 := congrArg (dehom N.y₀) (jac_nu1 N)
  rw [nf_dehom_add, nf_dehom_add,
    nf_dehom_jac N.y₀ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      (nf_isHomogeneous_nfT _ _ _ _ _ 1),
    nf_dehom_jac N.y₀ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      (nf_isHomogeneous_nfT _ _ _ _ _ 2), nf_dehom_nfT1, nf_dehom_nfT2,
    nf_dehom_jac_t3 _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _), nf_dehom_C_mul,
    nf_dehom_mono] at E3
  rw [hy] at E1 E2 E3
  rw [hc] at E2 E3
  generalize dehom 0 (MvPolynomial.homogeneousComponent (4 * (e' + 1)) N.g) = Q at E1 E2 E3
  generalize dehom 0 (MvPolynomial.homogeneousComponent (4 * (e' + 1) - 1) N.g) = A₁ at E2 E3
  generalize dehom 0 (MvPolynomial.homogeneousComponent (4 * (e' + 1) - 2) N.g) = A₂ at E3
  simp only [map_zero, sub_zero, mul_zero, zero_mul, zero_sub, Polynomial.derivative_add,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C, Polynomial.derivative_neg, neg_zero,
    add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at E1 E2 E3
  -- (1) `𝒬` is even.
  have hQ : ∀ n, Q.coeff (2 * n + 1) = 0 := by
    refine nf_odd_coeff ((4 * (e' + 1) : ℕ) : K) Q fun n => ?_
    rw [E1, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  -- (2) the odd part of `𝒜₁` vanishes.
  have E2' : op ((4 * (e' + 1) - 1 : ℕ) : K) A₁
      = Polynomial.C (4 * N.l) * Polynomial.derivative Q := by
    simp only [map_mul, map_ofNat]
    linear_combination E2
  have hA₁ : ∀ n, A₁.coeff (2 * n + 1) = 0 := by
    refine nf_odd_coeff ((4 * (e' + 1) - 1 : ℕ) : K) A₁ fun n => ?_
    rw [E2', Polynomial.coeff_C_mul, Polynomial.coeff_derivative, hQ, zero_mul, mul_zero]
  -- (3) the part of degree `d_D - 1`.
  have hk : ((4 * (e' + 1) - 2 : ℕ) : K) = ((4 * (e' + 1) : ℕ) : K) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have D : op ((4 * (e' + 1) - 2 : ℕ) : K) (Polynomial.derivative Q)
      = Polynomial.derivative (op ((4 * (e' + 1) : ℕ) : K) Q)
        + Polynomial.C (2 * ((4 * (e' + 1) : ℕ) : K)) * Q
        - 2 * Polynomial.X * Polynomial.derivative Q := by
    rw [hk]; exact nf_op_derivative _ Q
  rw [E1, Polynomial.derivative_C_mul_X_pow, show 3 * (e' + 1) + 1 - 1 = 3 * e' + 3 by omega] at D
  have key : op ((4 * (e' + 1) - 2 : ℕ) : K)
        (Polynomial.C 2 * A₂ + Polynomial.C N.μ₃ * Polynomial.derivative Q)
      = Polynomial.C (2 * N.ε * N.μ₃ * ((e' : K) + 2)) * Polynomial.X ^ (3 * e' + 3)
        + (Polynomial.C (2 * (N.l ^ 2 + N.s / 2)) * Polynomial.derivative Q
          + Polynomial.C (8 * N.l) * Polynomial.derivative A₁) := by
    rw [nf_op_lin, D]
    simp only [map_mul, map_add, map_neg, map_sub, map_natCast, map_ofNat, map_pow, map_one,
      Nat.cast_ofNat,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at E3 ⊢
    linear_combination 2 * E3
  rw [show 3 * e' + 3 = 2 * (3 * q) by omega] at key
  by_contra hμ
  have hne : 2 * N.ε * N.μ₃ * ((e' : K) + 2) ≠ 0 := by
    have : ((e' + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero N.ε_ne_zero) hμ) this
  refine nf_op_even (4 * (e' + 1) - 2) (3 * q) hne
    (Polynomial.C 2 * A₂ + Polynomial.C N.μ₃ * Polynomial.derivative Q) (fun n => ?_)
  rw [key]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, hQ, hA₁]
  simp

/-- Proposition 6.7: `(y₀, c₁) ≠ (0, 0)`. -/
theorem y₀_c₁_ne_zero (he : 1 ≤ e) (h3 : ¬ 3 ∣ e) : ¬ (N.y₀ = 0 ∧ N.c₁ = 0) :=
  fun ⟨hy, hc⟩ => N.not_symmetric he ⟨hy, hc, N.μ₃_eq_zero he h3 hy hc⟩

open MvPolynomial in
/-- The proof of Proposition 6.8: if `c₁ = λ = 0`, then `y₀ = 0`. -/
theorem y₀_eq_zero_of_c₁_l {e' : ℕ} (N : NormalForm K (e' + 1)) (h3 : ¬ 3 ∣ e' + 1)
    (hc : N.c₁ = 0) (hl : N.l = 0) : N.y₀ = 0 := by
  set t := tStd N.y₀ N.c₁ N.l N.μ₃ N.s with ht
  have htd : t = ∑ b ∈ Finset.range 4, nfT N.y₀ N.c₁ N.l N.μ₃ N.s b := N.t_eq
  have hH := nf_isHomogeneous_nfT N.y₀ N.c₁ N.l N.μ₃ N.s
  -- `t` has only terms of odd degree.
  have hto : nfFlip t = -t := by
    rw [ht, hc, hl]
    simp only [nfFlip, tStd, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_zero, mul_zero, add_zero]
    ring
  set Ps := Psi N.ψ N.μ₂ N.μ₃ N.c₀ with hPs
  set P := C N.ε * (Ps + nfFlip Ps) with hPdef
  -- `J(g_od, t)` is the part of even degree of `2εΨ`.
  have hP : jac (C (1 / 2) * (N.g - nfFlip N.g)) t = P := by
    have h1 : jac (nfFlip N.g) t = -(C (2 * N.ε) * nfFlip Ps) := by
      have := nf_nfFlip_jac N.g t
      rw [hto, nf_jac_neg_right, N.jac_eq, nf_nfFlip_C_mul] at this
      linear_combination this
    rw [nf_jac_C_mul_left, nf_jac_sub_left, N.jac_eq, h1, hPdef]
    have : (C (1 / 2 : K) * C (2 * N.ε) : MvPolynomial (Fin 2) K) = C N.ε := by
      rw [← map_mul]; congr 1; ring
    linear_combination (Ps + nfFlip Ps) * this
  have hPc : ∀ d, Even d → homogeneousComponent d P = C (2 * N.ε) * homogeneousComponent d Ps := by
    intro d hd
    rw [hPdef, homogeneousComponent_C_mul, map_add, nf_hc_nfFlip, hd.neg_one_pow, map_one,
      one_mul, map_mul, map_ofNat]
    ring
  have hP0 : homogeneousComponent 0 P ≠ 0 := by
    rw [hPc 0 ⟨0, rfl⟩, nf_coeff_zero_Psi, ← map_mul, Ne, MvPolynomial.C_eq_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero N.ε_ne_zero) (neg_ne_zero.mpr N.c₀_ne_zero)
  have hPi := Pi_eq_zero_of_op (4 * (e' + 1)) (3 * (e' + 1) + 1) (nf_periodOK h3)
    (mul_ne_zero two_ne_zero N.ε_ne_zero) (N.weight0 (by omega))
  -- The descent on the degree of `g_od`.
  have main : ∀ n, ∀ h : MvPolynomial (Fin 2) K, h.totalDegree ≤ n → nfFlip h = -h →
      jac h t = P → N.y₀ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro h hdeg hodd hJ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨a, rfl⟩ : ∃ a, h = C a :=
        ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)⟩
      rw [nf_jac_C_left] at hJ
      exact absurd (by rw [← hJ, map_zero]) hP0
    by_cases hG : homogeneousComponent n h = 0
    · exact ih (n - 1) (by omega) h (nf_td_pred hdeg hG hn) hodd hJ
    have hnodd : n % 2 = 1 := by
      by_contra hne
      exact hG (nf_hc_even_eq_zero hodd (Nat.even_iff.mpr (by omega)))
    have htop : homogeneousComponent (n + 1) (jac h t)
        = jac (homogeneousComponent n h) (t3 N.y₀) := by
      rw [htd]; exact nf_hc_jac_top h hdeg _ hH
    have habove : ∀ d, n + 1 < d → homogeneousComponent d (jac h t) = 0 := fun d hd => by
      rw [htd]; exact nf_hc_jac_above h hdeg _ hH hd
    by_cases hJ3 : jac (homogeneousComponent n h) (t3 N.y₀) = 0
    · obtain ⟨θ, ⟨h3n, hGθ⟩ | hG0⟩ :=
        eq_of_jac_t3_eq_zero N.y₀ (homogeneousComponent_isHomogeneous n h) hJ3
      · obtain ⟨m, rfl⟩ := h3n
        rw [show 3 * m / 3 = m by omega] at hGθ
        have hm : Odd m := Nat.odd_iff.mpr (by omega)
        have htL : t = t3 N.y₀ + (nfT N.y₀ N.c₁ N.l N.μ₃ N.s 0 + nfT N.y₀ N.c₁ N.l N.μ₃ N.s 1
            + nfT N.y₀ N.c₁ N.l N.μ₃ N.s 2) := by
          rw [htd]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          simp only [nfT]; ring
        have hL : (nfT N.y₀ N.c₁ N.l N.μ₃ N.s 0 + nfT N.y₀ N.c₁ N.l N.μ₃ N.s 1
            + nfT N.y₀ N.c₁ N.l N.μ₃ N.s 2).totalDegree ≤ 2 :=
          nf_td_add (nf_td_add ((hH 0).totalDegree_le.trans (by omega))
            ((hH 1).totalDegree_le.trans (by omega))) (hH 2).totalDegree_le
        have htdeg : t.totalDegree ≤ 3 := by
          rw [htL]; exact nf_td_add (nf_isHomogeneous_t3 _).totalDegree_le (hL.trans (by omega))
        apply ih (3 * m - 1) (by omega) (h - C θ * t ^ m)
        · apply nf_td_pred (nf_td_sub hdeg ((nf_td_mul (nf_td_C θ (m := 0))
            (nf_td_pow htdeg m)).trans (by omega))) _ (by omega)
          rw [map_sub, homogeneousComponent_C_mul, htL,
            nf_hc_pow_top3 (nf_isHomogeneous_t3 _) hL (by omega), ← hGθ, sub_self]
        · have h1 : nfFlip (C θ * t ^ m) = -(C θ * t ^ m) := by
            rw [nf_nfFlip_C_mul]
            unfold nfFlip at hto ⊢
            rw [map_pow, hto, hm.neg_pow]
            ring
          unfold nfFlip at h1 hodd ⊢
          rw [map_sub, h1, hodd]
          ring
        · rw [nf_jac_sub_left, nf_jac_C_mul_left, nf_jac_pow_self, mul_zero, sub_zero, hJ]
      · exact absurd hG0 hG
    have hEq : jac (homogeneousComponent n h) (t3 N.y₀)
        = C (2 * N.ε) * homogeneousComponent (n + 1) Ps := by
      rw [← htop, hJ, hPc (n + 1) (Nat.even_iff.mpr (by omega))]
    by_cases hμ : N.μ₂ = 0
    · exfalso
      apply hJ3
      have h1 := nf_hc_even_eq_zero (nf_nfFlip_Psi N.ψ N.μ₃ N.c₀) (n := n + 1)
        (Nat.even_iff.mpr (by omega))
      rw [map_add, homogeneousComponent_eq_zero (n + 1) (C N.c₀) (by rw [totalDegree_C]; omega),
        add_zero] at h1
      rw [hEq, hPs, hμ, h1, mul_zero]
    have hd2 : homogeneousComponent (4 * e' + 2) Ps
        = C (-(((e' : K) + 1) * N.μ₂)) * (xi ^ (3 * e' + 2) * rho ^ e') :=
      nf_hc_Psi_nu2 N.ψ_monic N.ψ_natDegree _ _ _
    have hn2 : n + 1 = 4 * e' + 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := habove (4 * e' + 2) hlt
        rw [hJ, hPc _ (Nat.even_iff.mpr (by omega)), hd2, ← mul_assoc, ← map_mul] at h1
        refine nf_mono_ne_zero ?_ _ _ h1
        have : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at this
        exact mul_ne_zero (mul_ne_zero two_ne_zero N.ε_ne_zero) (neg_ne_zero.mpr
          (mul_ne_zero this hμ))
      · apply hJ3
        rw [hEq]
        rcases (show n + 1 = 4 * e' + 4 ∨ 4 * e' + 5 < n + 1 by omega) with h4 | h5
        · rw [h4, nf_hc_Psi_nu N.ψ_monic N.ψ_natDegree, mul_zero]
        · rw [nf_hc_Psi_above N.ψ_monic N.ψ_natDegree _ _ _ h5, mul_zero]
    have hn : n = 4 * e' + 1 := by omega
    have hA := congrArg (dehom N.y₀) hEq
    rw [hn2, hd2, nf_dehom_jac_t3 _ (homogeneousComponent_isHomogeneous _ _), nf_dehom_C_mul,
      nf_dehom_mono, hn, ← mul_assoc, ← map_mul] at hA
    refine nf_period_step e' h3 N.y₀_sq_ne_one ?_ hA hPi
    have : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this
    exact mul_ne_zero (mul_ne_zero two_ne_zero N.ε_ne_zero) (neg_ne_zero.mpr (mul_ne_zero this hμ))
  refine main _ (C (1 / 2) * (N.g - nfFlip N.g)) le_rfl ?_ hP
  rw [nf_nfFlip_C_mul]
  unfold nfFlip
  rw [map_sub]
  have := nf_nfFlip_nfFlip N.g
  unfold nfFlip at this
  rw [this]
  ring

/-- Proposition 6.8: the parameters `c₁` and `λ` are not both `0`. -/
theorem c₁_l_ne_zero (he : 1 ≤ e) (h3 : ¬ 3 ∣ e) : ¬ (N.c₁ = 0 ∧ N.l = 0) := by
  rintro ⟨hc, hl⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  exact N.y₀_c₁_ne_zero he h3 ⟨y₀_eq_zero_of_c₁_l N h3 hc hl, hc⟩

/-- The part of degree `d_D` of (5.5), as used in the proof of Proposition 6.9 (a): with
`g_{d_D} = ρ^{d_D} 𝒬(y)` and `g_{d_D-1} = ρ^{d_D-1} 𝒜₁(y)`,
`2(2(c₁y - λ)𝒬' - d_D c₁ 𝒬) + 3(y² - 1)𝒜₁' - 2(d_D - 1)y 𝒜₁ = 0`. -/
theorem degree_nu_part (he : 1 ≤ e) :
    2 * (2 * (Polynomial.C N.c₁ * Polynomial.X - Polynomial.C N.l)
        * Polynomial.derivative (dehom N.y₀ (MvPolynomial.homogeneousComponent (4 * e) N.g))
      - Polynomial.C (((4 * e : ℕ) : K) * N.c₁)
        * dehom N.y₀ (MvPolynomial.homogeneousComponent (4 * e) N.g))
      + op ((4 * e - 1 : ℕ) : K) (dehom N.y₀ (MvPolynomial.homogeneousComponent (4 * e - 1) N.g))
      = 0 :=
  N.degree_nu_part_aux he

/-- Theorem 6.10: for `e = 3r + 1`, there is no normal form. -/
theorem false_of_one_mod_three {r : ℕ} (N : NormalForm K (3 * r + 1)) : False := by
  have he : 1 ≤ 3 * r + 1 := by omega
  have h3 : ¬ 3 ∣ 3 * r + 1 := by omega
  have hQ := N.weight0 he
  have hA := N.degree_nu_part he
  rw [show 4 * (3 * r + 1) = 12 * r + 4 by ring, show 3 * (3 * r + 1) + 1 = 9 * r + 4 by ring]
    at hQ
  rw [show 4 * (3 * r + 1) = 12 * r + 4 by ring, show 12 * r + 4 - 1 = 12 * r + 3 by omega] at hA
  have h := residues_linear r N.ε_ne_zero hQ hA
  obtain ⟨h1, h2⟩ := c1_lambda_eq_zero r N.y₀_sq_ne_one h.1 h.2
  exact N.c₁_l_ne_zero he h3 ⟨h1, h2⟩

end NormalForm

end PlaneJacobian.Orevkov.Elliptic
