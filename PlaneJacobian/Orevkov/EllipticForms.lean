module

public import PlaneJacobian.Orevkov.EllipticPeriod
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Data.Fin.VecNotation

/-!
# Paper II, Section 6: forms in `(α, ρ)` and Lemma 6.2

Forms (homogeneous polynomials) in the affine coordinates `(α, ρ)` of the plane model of paper II,
the Jacobian determinant `J = J_{(α,ρ)}`, the leading form `t₃ = ρ((α + y₀ρ)² - ρ²)` of `t`, and
Lemma 6.2 of paper II. A form `G` of degree `k` corresponds to the polynomial
`𝒜(y) = G(y - y₀, 1)` in `y = α/ρ + y₀` (`dehom`), so that `G = ρ^k 𝒜(y)`. In the Lean names, the
coordinate `α` is `xi` (`flipXi`).
-/

@[expose] public section

namespace PlaneJacobian.Orevkov.Elliptic

variable {K : Type*} [Field K] [CharZero K]

open MvPolynomial in
/-- The coordinate `α`. -/
noncomputable abbrev xi : MvPolynomial (Fin 2) K := X 0

open MvPolynomial in
/-- The coordinate `ρ`. -/
noncomputable abbrev rho : MvPolynomial (Fin 2) K := X 1

/-- The Jacobian determinant `J = J_{(α,ρ)}`. -/
noncomputable def jac (f g : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g
    - MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g

/-- The leading form `t₃ = ρ((α + y₀ρ)² - ρ²)` of `t`. -/
noncomputable def t3 (y₀ : K) : MvPolynomial (Fin 2) K :=
  rho * ((xi + MvPolynomial.C y₀ * rho) ^ 2 - rho ^ 2)

/-- A form `G(α, ρ)` of degree `k` as the polynomial `𝒜(y) = G(y - y₀, 1)`, so that
`G = ρ^k 𝒜(α/ρ + y₀)`. -/
noncomputable def dehom (y₀ : K) (G : MvPolynomial (Fin 2) K) : Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X - Polynomial.C y₀, 1] G

/-- The substitution `α ↦ -α`. A polynomial `F` is odd in `α` if `flipXi F = -F`. -/
noncomputable def flipXi (F : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval ![-xi, rho] F

/-! ### Helper lemmas -/

-- Several helper lemmas hold without `CharZero K`; we keep the section variable for simplicity.
set_option linter.unusedSectionVars false

open MvPolynomial in
/-- `t₃` is a form of degree `3`. -/
theorem isHomogeneous_t3 (y₀ : K) : (t3 y₀).IsHomogeneous 3 := by
  have hx : (xi + C y₀ * rho : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    (isHomogeneous_X K 0).add (isHomogeneous_C_mul_X y₀ 1)
  have h2 : ((xi + C y₀ * rho) ^ 2 - rho ^ 2 : MvPolynomial (Fin 2) K).IsHomogeneous 2 :=
    (hx.pow 2).sub (isHomogeneous_X_pow 1 2)
  exact (isHomogeneous_X K 1).mul h2

open MvPolynomial in
theorem dehom_t3 (y₀ : K) : dehom y₀ (t3 y₀) = Polynomial.X ^ 2 - 1 := by
  simp [dehom, t3]

open MvPolynomial in
/-- `dehom (∂_α G) = (dehom G)'`, for every polynomial `G`. -/
theorem dehom_pderiv_xi (y₀ : K) (G : MvPolynomial (Fin 2) K) :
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

open MvPolynomial in
/-- Euler's formula after dehomogenization: `dehom (∂_ρ G) = k 𝒜 - (y - y₀) 𝒜'`. -/
theorem dehom_pderiv_rho (y₀ : K) {k : ℕ} {G : MvPolynomial (Fin 2) K} (hG : G.IsHomogeneous k) :
    dehom y₀ (pderiv 1 G) = (k : Polynomial K) * dehom y₀ G
      - (Polynomial.X - Polynomial.C y₀) * Polynomial.derivative (dehom y₀ G) := by
  have h := congrArg (dehom y₀) hG.sum_X_mul_pderiv
  rw [← dehom_pderiv_xi]
  simp only [Fin.sum_univ_two, dehom, map_add, map_mul, map_nsmul, aeval_X] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
    nsmul_eq_mul] at h
  linear_combination h

open Polynomial in
theorem op_sub_C_mul (k θ : K) (A B : K[X]) : op k (A - C θ * B) = op k A - C θ * op k B := by
  simp only [op, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

open Polynomial in
/-- A solution of `op k A = 0` is determined by its constant coefficient. -/
theorem eq_zero_of_op_eq_zero_of_coeff_zero (k : K) {A : K[X]} (h : op k A = 0)
    (h0 : A.coeff 0 = 0) : A = 0 := by
  have key : ∀ n, A.coeff n = 0 ∧ A.coeff (n + 1) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨h0, ?_⟩
      have h1 := coeff_op_zero k A
      rw [h, coeff_zero] at h1
      have h3 : (3 : K) ≠ 0 := by norm_num
      have : -3 * A.coeff 1 = 0 := h1.symm
      simpa [h3] using this
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := coeff_op_succ k A n
      rw [h, coeff_zero, ih.1, mul_zero, zero_sub] at h1
      have hne : (3 * ((n : K) + 2)) ≠ 0 := by
        have : ((3 * (n + 2) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact_mod_cast this
      have : 3 * ((n : K) + 2) * A.coeff (n + 2) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left hne
  ext n
  exact (key n).1

open Polynomial in
/-- The degree of a non-zero solution of `op k A = 0` is `2k/3`. -/
theorem three_mul_natDegree_of_op_eq_zero (k : ℕ) {A : K[X]} (h : op (k : K) A = 0)
    (hA : A ≠ 0) : 3 * A.natDegree = 2 * k := by
  have h1 := coeff_op_succ (k : K) A A.natDegree
  rw [h, coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < A.natDegree + 2),
    mul_zero, sub_zero] at h1
  have hl : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hA
  have h2 : (3 * (A.natDegree : K) - 2 * k) = 0 := (mul_eq_zero.mp h1.symm).resolve_right hl
  have h3 : ((3 * A.natDegree : ℕ) : K) = ((2 * k : ℕ) : K) := by
    push_cast; linear_combination h2
  exact_mod_cast h3

open Polynomial in
theorem op_X_sq_sub_one_pow (m : ℕ) : op ((3 * m : ℕ) : K) ((X ^ 2 - 1) ^ m) = 0 := by
  rcases m with _ | m
  · simp [op]
  · have hd : derivative ((X ^ 2 - 1 : K[X]) ^ (m + 1))
        = C ((m : K) + 1) * (X ^ 2 - 1) ^ m * (2 * X) := by
      rw [derivative_pow]
      simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero,
        Nat.add_sub_cancel, map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one]
      norm_num
    rw [op, hd]
    push_cast
    simp only [map_add, map_mul, map_natCast, map_one, map_ofNat C]
    ring

open Polynomial in
/-- The solutions of `3(y² - 1)𝒜' = 2k y 𝒜`: `𝒜 = 0`, or `3 ∣ k` and `𝒜 = θ (y² - 1)^{k/3}`. -/
theorem eq_of_op_eq_zero (k : ℕ) {A : K[X]} (h : op (k : K) A = 0) :
    A = 0 ∨ (3 ∣ k ∧ ∃ θ : K, A = C θ * (X ^ 2 - 1) ^ (k / 3)) := by
  by_cases hA : A = 0
  · exact Or.inl hA
  right
  have h3 : 3 ∣ k := by
    have := three_mul_natDegree_of_op_eq_zero k h hA
    omega
  refine ⟨h3, A.coeff 0 / (-1) ^ (k / 3), ?_⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_op_eq_zero_of_coeff_zero (k : K)
  · rw [op_sub_C_mul, h]
    have := op_X_sq_sub_one_pow (K := K) (k / 3)
    rw [Nat.mul_div_cancel' h3] at this
    rw [this, mul_zero, sub_zero]
  · have hne : ((-1 : K) ^ (k / 3)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [coeff_sub, coeff_C_mul, coeff_zero_eq_eval_zero ((X ^ 2 - 1) ^ (k / 3))]
    simp only [eval_pow, eval_sub, eval_X, eval_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub]
    rw [div_mul_cancel₀ _ hne, sub_self]

/-- Lemma 6.2 (a): for a form `G = ρ^k 𝒜(y)` of degree `k`,
`J(G, t₃) = ρ^{k+1}(3(y² - 1)𝒜' - 2k y 𝒜)`. -/
theorem dehom_jac_t3 (y₀ : K) {k : ℕ} {G : MvPolynomial (Fin 2) K} (hG : G.IsHomogeneous k) :
    (jac G (t3 y₀)).IsHomogeneous (k + 1)
      ∧ dehom y₀ (jac G (t3 y₀)) = op (k : K) (dehom y₀ G) := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨c, rfl⟩ : ∃ c, G = MvPolynomial.C c :=
        ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hG.totalDegree_le)⟩
      simp only [jac, MvPolynomial.pderiv_C, zero_mul, sub_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have h2 : ∀ i, (MvPolynomial.pderiv i (t3 y₀)).IsHomogeneous 2 :=
        fun i => (isHomogeneous_t3 y₀).pderiv
      have hk' : k + 1 = (k - 1) + 2 := by omega
      rw [hk']
      exact (hG.pderiv.mul (h2 1)).sub (hG.pderiv.mul (h2 0))
  · have e1 := dehom_pderiv_rho y₀ hG
    have e2 := dehom_pderiv_rho y₀ (isHomogeneous_t3 y₀)
    have e3 := dehom_pderiv_xi y₀ G
    have e4 := dehom_pderiv_xi y₀ (t3 y₀)
    rw [dehom_t3] at e2 e4
    simp only [jac, dehom, map_sub, map_mul] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]
    simp only [op, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      ← Polynomial.C_eq_natCast]
    simp only [Nat.cast_ofNat, map_ofNat Polynomial.C]
    ring

/-- A form is determined by its dehomogenization. -/
theorem eq_zero_of_dehom_eq_zero (y₀ : K) {k : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous k) (h : dehom y₀ G = 0) : G = 0 := by
  set p : Polynomial K := MvPolynomial.aeval ![Polynomial.X, 1] G with hp
  have hcomp : dehom y₀ G = p.comp (Polynomial.X - Polynomial.C y₀) := by
    rw [hp, Polynomial.comp_eq_aeval, MvPolynomial.comp_aeval_apply, dehom]
    congr 2
    funext i
    fin_cases i <;> simp
  have hp0 : p = 0 := by
    have := congrArg (fun q => q.comp (Polynomial.X + Polynomial.C y₀)) (hcomp.symm.trans h)
    simpa [Polynomial.comp_assoc] using this
  rw [← Polynomial.homogenize_eq_of_isHomogeneous hG hp.symm, hp0, Polynomial.homogenize_zero]

/-- Lemma 6.2 (b): a form `G` of degree `k` with `J(G, t₃) = 0` is `θ t₃^{k/3}`; in
particular `G = 0` if `3 ∤ k`. -/
theorem eq_of_jac_t3_eq_zero (y₀ : K) {k : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous k) (h : jac G (t3 y₀) = 0) :
    ∃ θ : K, 3 ∣ k ∧ G = MvPolynomial.C θ * t3 y₀ ^ (k / 3) ∨ G = 0 := by
  have h1 := (dehom_jac_t3 y₀ hG).2
  rw [h, show dehom y₀ 0 = 0 from map_zero _] at h1
  rcases eq_of_op_eq_zero k h1.symm with hA | ⟨h3, θ, hA⟩
  · exact ⟨0, Or.inr (eq_zero_of_dehom_eq_zero y₀ hG hA)⟩
  · refine ⟨θ, Or.inl ⟨h3, ?_⟩⟩
    have hT : (MvPolynomial.C θ * t3 y₀ ^ (k / 3)).IsHomogeneous k := by
      have := ((isHomogeneous_t3 y₀).pow (k / 3)).C_mul θ
      rwa [Nat.mul_div_cancel' h3] at this
    rw [← sub_eq_zero]
    apply eq_zero_of_dehom_eq_zero y₀ (hG.sub hT)
    have e : dehom y₀ (MvPolynomial.C θ * t3 y₀ ^ (k / 3))
        = Polynomial.C θ * (Polynomial.X ^ 2 - 1) ^ (k / 3) := by
      rw [← dehom_t3 y₀]
      simp only [dehom, map_mul, map_pow, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    rw [show dehom y₀ (G - MvPolynomial.C θ * t3 y₀ ^ (k / 3))
        = dehom y₀ G - dehom y₀ (MvPolynomial.C θ * t3 y₀ ^ (k / 3)) from map_sub _ _ _, e, hA,
      sub_self]

/-- Lemma 6.2 (b), the odd case: if `y₀ = 0`, a form that is odd in `α` and satisfies
`J(G, t₃) = 0` is `0`. -/
theorem eq_zero_of_jac_t3_eq_zero_of_odd {k : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous k) (hodd : flipXi G = -G) (h : jac G (t3 (0 : K)) = 0) : G = 0 := by
  obtain ⟨θ, ⟨-, hθ⟩ | h0⟩ := eq_of_jac_t3_eq_zero 0 hG h
  · have heven : flipXi G = G := by
      rw [hθ]
      simp [flipXi, t3]
    have hGG : G = -G := heven.symm.trans hodd
    exact self_eq_neg.mp hGG
  · exact h0

end PlaneJacobian.Orevkov.Elliptic
