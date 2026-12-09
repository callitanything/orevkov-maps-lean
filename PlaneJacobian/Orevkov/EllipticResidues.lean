module

public import PlaneJacobian.Orevkov.EllipticPeriod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Paper II, Section 6: the residues at `y = ±1`

The one-variable layer of Section 6 of paper II, continued from `EllipticPeriod`. Statement numbers
refer to paper II.

* Proposition 6.9: the residues `I_±(j)` at `y = ±1`, the two linear equations (a)
  (`residues_linear`), and the determinant (b) (`residue_det`), for `e = 3r + 1`.
* the last step of Theorem 6.10: the two equations force `c₁ = λ = 0` (`c1_lambda_eq_zero`).

Residues are written as finite sums of coefficients: for a polynomial `f`,
`Res_{y=1} f(y) (y² - 1)^{-m} dy` is the coefficient of `u^{m-1}` in `f(1 + u) (2 + u)^{-m}`, and
`Res_{y=-1}` the coefficient of `u^{m-1}` in `f(u - 1) (u - 2)^{-m}`.

For `e = 3r + 1` the numbers of paper II are `d_D = 4e = 12r + 4`, `d₂ = 3e + 1 = 9r + 4`,
`w = (4e - 1)/3 = 4r + 1`, and the order of the pole in `I_±(j)` is `w + 2 = 4r + 3`. In the Lean
names, `λ` is `l`.
-/

@[expose] public section

open Polynomial

namespace PlaneJacobian.Orevkov.Elliptic

variable {K : Type*} [Field K] [CharZero K]

/-! ### Residues at `y = ±1` -/

/-- `Res_{y=1} f(y) (y² - 1)^{-m} dy`. -/
noncomputable def resPlus (m : ℕ) (f : K[X]) : K :=
  ∑ i ∈ Finset.range m,
    (f.comp (X + 1)).coeff (m - 1 - i) * ((-1) ^ i * ((m + i - 1).choose i : K) / 2 ^ (m + i))

/-- `Res_{y=-1} f(y) (y² - 1)^{-m} dy`. -/
noncomputable def resMinus (m : ℕ) (f : K[X]) : K :=
  ∑ i ∈ Finset.range m,
    (f.comp (X - 1)).coeff (m - 1 - i) * ((-1) ^ m * ((m + i - 1).choose i : K) / 2 ^ (m + i))

/-! ### Residues as coefficients of power series -/

/-- The power series `(2 + u)^{-m-1}`. -/
noncomputable def invSeries (m : ℕ) : PowerSeries K :=
  PowerSeries.mk fun i => (-1) ^ i * ((m + i).choose i : K) / 2 ^ (m + 1 + i)

theorem invSeries_succ_mul (m : ℕ) :
    invSeries (K := K) (m + 1) * (PowerSeries.X + PowerSeries.C 2) = invSeries m := by
  ext n
  rw [mul_add, map_add, PowerSeries.coeff_mul_C]
  cases n with
  | zero =>
    simp only [invSeries, PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mk]
    simp
    field_simp
    ring
  | succ k =>
    rw [PowerSeries.coeff_succ_mul_X]
    simp only [invSeries, PowerSeries.coeff_mk]
    have h : ((m + 1 + (k + 1)).choose (k + 1) : K)
        = ((m + 1 + k).choose k : K) + ((m + (k + 1)).choose (k + 1) : K) := by
      rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, Nat.choose_succ_succ,
        show m + (k + 1) = m + 1 + k by omega]
      push_cast; ring
    rw [h]
    field_simp
    ring

theorem derivative_invSeries (m : ℕ) :
    PowerSeries.derivative (invSeries (K := K) m)
      = PowerSeries.C (-((m : K) + 1)) * invSeries (m + 1) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [invSeries, PowerSeries.coeff_mk]
  have h : ((m + (n + 1)).choose (n + 1) : K) * ((n : K) + 1)
      = ((m : K) + 1) * ((m + 1 + n).choose n : K) := by
    have h1 := Nat.add_one_mul_choose_eq (m + n) n
    have h2 := Nat.choose_mul_succ_eq (m + n) n
    rw [show m + n + 1 - n = m + 1 by omega] at h2
    rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega]
    have : ((m + n + 1).choose (n + 1) * (n + 1) : ℕ) = (m + 1) * (m + n + 1).choose n := by
      rw [← h1, mul_comm, h2, mul_comm]
    exact_mod_cast this
  rw [show (-1 : K) ^ (n + 1) * ((m + (n + 1)).choose (n + 1) : K) / 2 ^ (m + 1 + (n + 1))
      * ((n : K) + 1) = (-1) ^ (n + 1) * (((m + (n + 1)).choose (n + 1) : K) * ((n : K) + 1))
        / 2 ^ (m + 1 + (n + 1)) by ring, h]
  field_simp
  ring


omit [CharZero K] in
theorem resPlus_succ_eq (m : ℕ) (f : K[X]) :
    resPlus (m + 1) f
      = PowerSeries.coeff m ((f.comp (X + 1) : PowerSeries K) * invSeries m) := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, resPlus]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Prod.swap_prod_mk, Polynomial.coeff_coe, invSeries, PowerSeries.coeff_mk]
  rw [show m + 1 - 1 - i = m - i by omega, show m + 1 + i - 1 = m + i by omega]

omit [CharZero K] in
theorem resPlus_succ_add (m : ℕ) (f g : K[X]) :
    resPlus (m + 1) (f + g) = resPlus (m + 1) f + resPlus (m + 1) g := by
  simp only [resPlus_succ_eq, add_comp, Polynomial.coe_add, add_mul, map_add]

omit [CharZero K] in
theorem resPlus_succ_C_mul (m : ℕ) (c : K) (f : K[X]) :
    resPlus (m + 1) (C c * f) = c * resPlus (m + 1) f := by
  simp only [resPlus_succ_eq, mul_comp, C_comp, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc,
    PowerSeries.coeff_C_mul]

/-- `resPlus (m + 1)` as a linear map. -/
noncomputable def resPlusL (m : ℕ) : K[X] →ₗ[K] K where
  toFun := resPlus (m + 1)
  map_add' := resPlus_succ_add m
  map_smul' c f := by
    simp only [smul_eq_C_mul, resPlus_succ_C_mul, smul_eq_mul, RingHom.id_apply]

omit [CharZero K] in
theorem resPlusL_apply (m : ℕ) (f : K[X]) : resPlusL m f = resPlus (m + 1) f := rfl

omit [CharZero K] in
theorem res_sq_sub_one_comp : ((X ^ 2 - 1 : K[X]).comp (X + 1)) = X * (X + C 2) := by
  simp only [sub_comp, pow_comp, X_comp, one_comp, map_ofNat]
  ring

/-- `Res (y² - 1) f (y² - 1)^{-m-2} = Res f (y² - 1)^{-m-1}`. -/
theorem resPlus_sq_sub_one_mul (m : ℕ) (f : K[X]) :
    resPlus (m + 2) ((X ^ 2 - 1) * f) = resPlus (m + 1) f := by
  rw [resPlus_succ_eq, resPlus_succ_eq, mul_comp, res_sq_sub_one_comp]
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  rw [show PowerSeries.X * (PowerSeries.X + PowerSeries.C 2) * (f.comp (X + 1) : PowerSeries K)
      * invSeries (m + 1) = ((f.comp (X + 1) : PowerSeries K)
        * (invSeries (m + 1) * (PowerSeries.X + PowerSeries.C 2))) * PowerSeries.X by ring,
    invSeries_succ_mul, PowerSeries.coeff_succ_mul_X]

/-- The residues of a derivative vanish: `d/dy (𝒜 (y² - 1)^{-m}) =
(y² - 1)^{-m-1} ((y² - 1)𝒜' - 2m y 𝒜)`. -/
theorem resPlus_deriv (m : ℕ) (A : K[X]) :
    resPlus (m + 1) ((X ^ 2 - 1) * derivative A - 2 * (m : K[X]) * X * A) = 0 := by
  cases m with
  | zero =>
    rw [resPlus_succ_eq]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, mul_comp, res_sq_sub_one_comp,
      Polynomial.coe_mul, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [resPlus_succ_eq]
    set a := A.comp (X + 1) with ha
    have hcomp : ((X ^ 2 - 1) * derivative A - 2 * ((k + 1 : ℕ) : K[X]) * X * A).comp (X + 1)
        = X * (X + C 2) * derivative a - C ((k : K) + 1) * (X + X + C 2) * a := by
      rw [ha, derivative_comp]
      simp only [sub_comp, mul_comp, pow_comp, one_comp, X_comp, natCast_comp, ofNat_comp,
        derivative_add, derivative_X, derivative_one, add_zero, one_mul]
      simp only [map_add, map_natCast, map_one, map_ofNat]
      push_cast
      ring
    rw [hcomp]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_X,
      Polynomial.coe_C]
    set h := (a : PowerSeries K) * invSeries k with hh
    have hd : PowerSeries.derivative h = (derivative a : PowerSeries K) * invSeries k
        + (a : PowerSeries K) * (PowerSeries.C (-((k : K) + 1)) * invSeries (k + 1)) := by
      rw [hh, Derivation.leibniz, derivative_invSeries, ← PowerSeries.derivative_coe]
      simp only [smul_eq_mul]
      ring
    have key : (PowerSeries.X * (PowerSeries.X + PowerSeries.C 2) * (derivative a : PowerSeries K)
        - PowerSeries.C ((k : K) + 1) * (PowerSeries.X + PowerSeries.X + PowerSeries.C 2)
          * (a : PowerSeries K)) * invSeries (k + 1)
        = PowerSeries.X * PowerSeries.derivative h - PowerSeries.C ((k : K) + 1) * h := by
      rw [hd, hh, ← invSeries_succ_mul k, map_neg]
      ring
    rw [key, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul]
    ring


omit [CharZero K] in
theorem res_coeff_comp_neg_X (p : K[X]) (n : ℕ) : (p.comp (-X)).coeff n = p.coeff n * (-1) ^ n := by
  rw [show (-X : K[X]) = C (-1) * X by simp]
  exact comp_C_mul_X_coeff

/-- The substitution `y ↦ -y` exchanges the residues at `y = 1` and `y = -1`. -/
theorem resMinus_eq_neg_resPlus (m : ℕ) (f : K[X]) :
    resMinus m f = -resPlus m (f.comp (-X)) := by
  rw [resMinus, resPlus, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i < m := Finset.mem_range.mp hi
  have hc : (f.comp (-X)).comp (X + 1) = (f.comp (X - 1)).comp (-X) := by
    rw [comp_assoc, comp_assoc]
    congr 1
    simp only [neg_comp, X_comp, sub_comp, one_comp]
    ring
  rw [hc, res_coeff_comp_neg_X]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hp : (-1 : K) ^ (k + 1 - 1 - i) * (-1) ^ i = (-1) ^ k := by
    rw [← pow_add, show k + 1 - 1 - i + i = k by omega]
  rw [pow_succ]
  linear_combination ((f.comp (X - 1)).coeff (k + 1 - 1 - i) * ((k + 1 + i - 1).choose i : K)
    / 2 ^ (k + 1 + i)) * hp

theorem resMinus_succ_add (m : ℕ) (f g : K[X]) :
    resMinus (m + 1) (f + g) = resMinus (m + 1) f + resMinus (m + 1) g := by
  simp only [resMinus_eq_neg_resPlus, add_comp, resPlus_succ_add, neg_add]

theorem resMinus_succ_C_mul (m : ℕ) (c : K) (f : K[X]) :
    resMinus (m + 1) (C c * f) = c * resMinus (m + 1) f := by
  simp only [resMinus_eq_neg_resPlus, mul_comp, C_comp, resPlus_succ_C_mul, mul_neg]

/-- `resMinus (m + 1)` as a linear map. -/
noncomputable def resMinusL (m : ℕ) : K[X] →ₗ[K] K where
  toFun := resMinus (m + 1)
  map_add' := resMinus_succ_add m
  map_smul' c f := by
    simp only [smul_eq_C_mul, resMinus_succ_C_mul, smul_eq_mul, RingHom.id_apply]

theorem resMinusL_apply (m : ℕ) (f : K[X]) : resMinusL m f = resMinus (m + 1) f := rfl

theorem resMinus_sq_sub_one_mul (m : ℕ) (f : K[X]) :
    resMinus (m + 2) ((X ^ 2 - 1) * f) = resMinus (m + 1) f := by
  rw [resMinus_eq_neg_resPlus, resMinus_eq_neg_resPlus, mul_comp,
    show (X ^ 2 - 1 : K[X]).comp (-X) = X ^ 2 - 1 by simp, resPlus_sq_sub_one_mul]


theorem resMinus_deriv (m : ℕ) (A : K[X]) :
    resMinus (m + 1) ((X ^ 2 - 1) * derivative A - 2 * (m : K[X]) * X * A) = 0 := by
  rw [resMinus_eq_neg_resPlus]
  have h : ((X ^ 2 - 1) * derivative A - 2 * (m : K[X]) * X * A).comp (-X)
      = C (-1) * ((X ^ 2 - 1) * derivative (A.comp (-X)) - 2 * (m : K[X]) * X * A.comp (-X)) := by
    rw [derivative_comp]
    simp only [sub_comp, mul_comp, pow_comp, X_comp, one_comp, natCast_comp, ofNat_comp,
      derivative_X, map_neg, map_one]
    ring
  rw [h, resPlus_succ_C_mul, resPlus_deriv]
  simp



/-- `I_+(j) = Res_{y=1} (y - y₀)^{d₂} y^j (y² - 1)^{-w-2} dy` for `e = 3r + 1`. -/
noncomputable def Iplus (r : ℕ) (y₀ : K) (j : ℕ) : K :=
  resPlus (4 * r + 3) ((X - C y₀) ^ (9 * r + 4) * X ^ j)

/-- `I_-(j) = Res_{y=-1} (y - y₀)^{d₂} y^j (y² - 1)^{-w-2} dy` for `e = 3r + 1`. -/
noncomputable def Iminus (r : ℕ) (y₀ : K) (j : ℕ) : K :=
  resMinus (4 * r + 3) ((X - C y₀) ^ (9 * r + 4) * X ^ j)

omit [CharZero K] in
theorem res_linearMap_C_mul (R : K[X] →ₗ[K] K) (c : K) (f : K[X]) : R (C c * f) = c * R f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The argument of Proposition 6.9 (a) for a pair of linear functionals with the two properties of
the residues used there. -/
theorem residues_linear_aux (r : ℕ) (R1 R2 : K[X] →ₗ[K] K)
    (hshift : ∀ f, R2 ((X ^ 2 - 1) * f) = R1 f)
    (hd2 : ∀ A : K[X],
      R2 ((X ^ 2 - 1) * derivative A - 2 * ((4 * r + 2 : ℕ) : K[X]) * X * A) = 0)
    (hd1 : ∀ A : K[X],
      R1 ((X ^ 2 - 1) * derivative A - 2 * ((4 * r + 1 : ℕ) : K[X]) * X * A) = 0)
    {y₀ c₁ l ε : K} (hε : ε ≠ 0) {Q A₁ : K[X]}
    (hQ : op ((12 * r + 4 : ℕ) : K) Q = C (2 * ε) * (X - C y₀) ^ (9 * r + 4))
    (hA : 2 * (2 * (C c₁ * X - C l) * derivative Q - C ((12 * r + 4 : ℕ) * c₁) * Q)
      + op ((12 * r + 3 : ℕ) : K) A₁ = 0) :
    c₁ * R2 ((X - C y₀) ^ (9 * r + 4) * X ^ 1) - l * R2 ((X - C y₀) ^ (9 * r + 4) * X ^ 0)
      = 0 := by
  set L : K[X] := C c₁ * X - C l with hL
  set P := (X - C y₀) ^ (9 * r + 4) with hP
  have hdL : derivative L = C c₁ := by
    rw [hL, derivative_sub, derivative_C_mul_X, derivative_C, sub_zero]
  have e1 : (X ^ 2 - 1) * derivative (L * Q) - 2 * ((4 * r + 2 : ℕ) : K[X]) * X * (L * Q)
      = C c₁ * ((X ^ 2 - 1) * Q) + (X ^ 2 - 1) * (L * derivative Q)
        - C (2 * ((4 * r + 2 : ℕ) : K)) * (X * (L * Q)) := by
    rw [derivative_mul, hdL]
    simp only [map_mul, map_natCast, map_ofNat]
    ring
  have i1 := hd2 (L * Q)
  rw [e1, map_sub, map_add, res_linearMap_C_mul, res_linearMap_C_mul, hshift, hshift] at i1
  have e2 : L * op ((12 * r + 4 : ℕ) : K) Q
      = C 3 * ((X ^ 2 - 1) * (L * derivative Q))
        - C (2 * ((12 * r + 4 : ℕ) : K)) * (X * (L * Q)) := by
    simp only [op, map_mul, map_ofNat]
    ring
  have e2' : L * op ((12 * r + 4 : ℕ) : K) Q
      = C (2 * ε) * (C c₁ * (P * X ^ 1) - C l * (P * X ^ 0)) := by
    rw [hQ, hL]
    simp only [pow_one, pow_zero, mul_one]
    ring
  have i2 := congrArg R2 (e2.symm.trans e2')
  rw [map_sub, res_linearMap_C_mul, res_linearMap_C_mul, hshift, res_linearMap_C_mul, map_sub,
    res_linearMap_C_mul, res_linearMap_C_mul] at i2
  have e3 : 2 * (2 * L * derivative Q - C ((12 * r + 4 : ℕ) * c₁) * Q)
        + op ((12 * r + 3 : ℕ) : K) A₁
      = C 4 * (L * derivative Q) - C (2 * ((12 * r + 4 : ℕ) * c₁)) * Q
        + C 3 * ((X ^ 2 - 1) * derivative A₁ - 2 * ((4 * r + 1 : ℕ) : K[X]) * X * A₁) := by
    simp only [op, map_mul, map_ofNat, map_natCast]
    push_cast
    ring
  have i3 := congrArg R1 (e3.symm.trans hA)
  rw [map_add, map_sub, res_linearMap_C_mul, res_linearMap_C_mul, res_linearMap_C_mul, hd1,
    map_zero] at i3
  have hm : (2 * ε * ((4 * r + 2 : ℕ) : K)) ≠ 0 := by
    have : ((4 * r + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 4 * r + 2 ≠ 0)
    exact mul_ne_zero (mul_ne_zero two_ne_zero hε) this
  have key : (2 * ε * ((4 * r + 2 : ℕ) : K))
      * (c₁ * R2 (P * X ^ 1) - l * R2 (P * X ^ 0)) = 0 := by
    push_cast at i1 i2 i3 ⊢
    linear_combination (-(4 * (r : K) + 2)) * i2 + (12 * (r : K) + 4) * i1 + (1 / 2 : K) * i3
  exact (mul_eq_zero.mp key).resolve_left hm


/-- Proposition 6.9 (a), for `e = 3r + 1`. The hypotheses are Lemma 6.4 (`hQ`, with
`d_D = 12r + 4`, `d₂ = 9r + 4`) and the part of degree `d_D` of (5.5) after division by `ρ^{d_D}`
(`hA`, with `d_D - 1 = 12r + 3`). -/
theorem residues_linear (r : ℕ) {y₀ c₁ l ε : K} (hε : ε ≠ 0) {Q A₁ : K[X]}
    (hQ : op ((12 * r + 4 : ℕ) : K) Q = C (2 * ε) * (X - C y₀) ^ (9 * r + 4))
    (hA : 2 * (2 * (C c₁ * X - C l) * derivative Q - C ((12 * r + 4 : ℕ) * c₁) * Q)
      + op ((12 * r + 3 : ℕ) : K) A₁ = 0) :
    c₁ * Iplus r y₀ 1 - l * Iplus r y₀ 0 = 0 ∧ c₁ * Iminus r y₀ 1 - l * Iminus r y₀ 0 = 0 :=
  ⟨residues_linear_aux r (resPlusL (4 * r + 1)) (resPlusL (4 * r + 2))
      (fun f => resPlus_sq_sub_one_mul (4 * r + 1) f) (fun A => resPlus_deriv (4 * r + 2) A)
      (fun A => resPlus_deriv (4 * r + 1) A) hε hQ hA,
    residues_linear_aux r (resMinusL (4 * r + 1)) (resMinusL (4 * r + 2))
      (fun f => resMinus_sq_sub_one_mul (4 * r + 1) f) (fun A => resMinus_deriv (4 * r + 2) A)
      (fun A => resMinus_deriv (4 * r + 1) A) hε hQ hA⟩

/-! ### The residues `ϱ_±(k)` of the powers of `y` -/

/-- `Res_{y=1} y^{2j+1} (y² - 1)^{-m-1} dy = 0` for `j < m`. -/
theorem resPlus_X_pow_odd (m : ℕ) : ∀ j, j < m → resPlus (m + 1) (X ^ (2 * j + 1) : K[X]) = 0 := by
  intro j
  induction j with
  | zero =>
    intro hm
    have h := resPlus_deriv m (1 : K[X])
    rw [show (X ^ 2 - 1) * derivative (1 : K[X]) - 2 * (m : K[X]) * X * 1
        = C (-(2 * (m : K))) * X ^ (2 * 0 + 1) by
      simp only [derivative_one, map_neg, map_mul, map_natCast, map_ofNat]; ring,
      resPlus_succ_C_mul] at h
    have hm' : -(2 * (m : K)) ≠ 0 := by
      have : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero this)
    exact (mul_eq_zero.mp h).resolve_left hm'
  | succ j ih =>
    intro hj
    have h := resPlus_deriv m (X ^ (2 * j + 2) : K[X])
    rw [show (X ^ 2 - 1) * derivative (X ^ (2 * j + 2) : K[X])
          - 2 * (m : K[X]) * X * X ^ (2 * j + 2)
        = C (((2 * j + 2 : ℕ) : K) - 2 * (m : K)) * X ^ (2 * (j + 1) + 1)
          + C (-((2 * j + 2 : ℕ) : K)) * X ^ (2 * j + 1) by
      rw [derivative_X_pow, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
      simp only [map_sub, map_neg, map_mul, map_natCast, map_ofNat]
      ring,
      resPlus_succ_add, resPlus_succ_C_mul, resPlus_succ_C_mul, ih (by omega), mul_zero,
      add_zero] at h
    have hne : ((2 * j + 2 : ℕ) : K) - 2 * (m : K) ≠ 0 := by
      intro h0
      have h1 : ((2 * j + 2 : ℕ) : K) = ((2 * m : ℕ) : K) := by
        push_cast at h0 ⊢; linear_combination h0
      exact absurd (Nat.cast_injective h1) (by omega)
    exact (mul_eq_zero.mp h).resolve_left hne

/-- `Res_{y=1} y^{2m+1} (y² - 1)^{-m-1} dy = 1/2`. -/
theorem resPlus_X_pow_top (m : ℕ) : resPlus (m + 1) (X ^ (2 * m + 1) : K[X]) = 1 / 2 := by
  induction m with
  | zero => simp [resPlus]
  | succ m ih =>
    have e : (X ^ (2 * (m + 1) + 1) : K[X]) = (X ^ 2 - 1) * X ^ (2 * m + 1) + X ^ (2 * m + 1) := by
      ring
    rw [e, resPlus_succ_add, resPlus_sq_sub_one_mul, ih, resPlus_X_pow_odd (m + 1) m (by omega),
      add_zero]

theorem resPlus_one_ne_zero (m : ℕ) : resPlus (m + 1) (X ^ 0 : K[X]) ≠ 0 := by
  rw [resPlus_succ_eq, pow_zero, one_comp, Polynomial.coe_one, one_mul, invSeries,
    PowerSeries.coeff_mk]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_)
    (pow_ne_zero _ two_ne_zero)
  exact_mod_cast (Nat.choose_pos (by omega)).ne'

theorem resMinus_X_pow (m k : ℕ) :
    resMinus (m + 1) (X ^ k : K[X]) = (-1) ^ (k + 1) * resPlus (m + 1) (X ^ k) := by
  rw [resMinus_eq_neg_resPlus, X_pow_comp,
    show (-X : K[X]) ^ k = C ((-1) ^ k) * X ^ k by rw [neg_pow, map_pow, map_neg, map_one],
    resPlus_succ_C_mul, pow_succ]
  ring

omit [CharZero K] in
/-- Expansion of `(y - y₀)^n` in powers of `y` under a linear functional. -/
theorem res_linearMap_expand (R : K[X] →ₗ[K] K) (n j : ℕ) (y : K) :
    R ((X - C y) ^ n * X ^ j)
      = ∑ i ∈ Finset.range (n + 1), (n.choose i : K) * (-y) ^ (n - i) * R (X ^ (i + j)) := by
  rw [show (X - C y : K[X]) = X + C (-y) by rw [map_neg, sub_eq_add_neg], add_pow,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show X ^ i * C (-y) ^ (n - i) * (n.choose i : K[X]) * X ^ j
      = C ((n.choose i : K) * (-y) ^ (n - i)) * X ^ (i + j) by
    rw [map_mul, map_pow, map_natCast, pow_add]; ring, res_linearMap_C_mul]


/-! ### Divisibility of `I_±(j)` -/

omit [CharZero K] in
/-- A coefficient of low index of `(X + a)^n g` is divisible by a high power of `a`. -/
theorem res_coeff_X_add_C_pow_mul_dvd (n k N : ℕ) (hk : k + N ≤ n) (g : K[X]) :
    ∃ U : K[X], ∀ a : K, ((X + C a) ^ n * g).coeff k = a ^ N * U.eval a := by
  refine ⟨∑ p ∈ Finset.antidiagonal k, C ((n.choose p.1 : K) * g.coeff p.2) * X ^ (n - p.1 - N),
    fun a => ?_⟩
  rw [coeff_mul, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  have ha : a ^ (n - p.1) = a ^ N * a ^ (n - p.1 - N) := by
    rw [← pow_add]; congr 1; omega
  rw [coeff_X_add_C_pow, eval_mul, eval_C, eval_pow, eval_X, ha]
  ring

theorem Iplus_dvd (r j : ℕ) :
    ∃ U : K[X], ∀ y : K, Iplus r y j = (1 - y) ^ (5 * r + 2) * U.eval (1 - y) := by
  have h : ∀ i : ℕ, ∃ U : K[X], ∀ a : K,
      ((X + C a) ^ (9 * r + 4) * (X + C 1) ^ j).coeff (4 * r + 3 - 1 - i)
        = a ^ (5 * r + 2) * U.eval a :=
    fun i => res_coeff_X_add_C_pow_mul_dvd _ _ _ (by omega) _
  choose U hU using h
  refine ⟨∑ i ∈ Finset.range (4 * r + 3),
    C ((-1) ^ i * ((4 * r + 3 + i - 1).choose i : K) / 2 ^ (4 * r + 3 + i)) * U i, fun y => ?_⟩
  rw [Iplus, resPlus, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ((X - C y) ^ (9 * r + 4) * X ^ j).comp (X + 1)
      = (X + C (1 - y)) ^ (9 * r + 4) * (X + C 1) ^ j := by
    simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_sub, map_one]
    ring
  rw [hc, hU, eval_mul, eval_C]
  ring

/-- The substitution `y ↦ -y` relates `I_-` to `I_+`. -/
theorem Iminus_eq_Iplus (r j : ℕ) (y : K) :
    Iminus r y j = -(-1) ^ (9 * r + 4 + j) * Iplus r (-y) j := by
  rw [Iminus, Iplus, resMinus_eq_neg_resPlus]
  have hc : ((X - C y) ^ (9 * r + 4) * X ^ j).comp (-X)
      = C ((-1) ^ (9 * r + 4 + j)) * ((X - C (-y)) ^ (9 * r + 4) * X ^ j) := by
    simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_neg, pow_add]
    rw [show -X - C y = (-1) * (X - -C y) by ring, mul_pow, show (-X : K[X]) = (-1) * X by ring,
      mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hc, resPlus_succ_C_mul]
  ring

theorem Iminus_dvd (r j : ℕ) :
    ∃ U : K[X], ∀ y : K, Iminus r y j = (1 + y) ^ (5 * r + 2) * U.eval (1 + y) := by
  obtain ⟨U, hU⟩ := Iplus_dvd (K := K) r j
  refine ⟨C (-(-1) ^ (9 * r + 4 + j)) * U, fun y => ?_⟩
  rw [Iminus_eq_Iplus, hU, eval_mul, eval_C, sub_neg_eq_add]
  ring

/-- The determinant of Proposition 6.9 (b) is `(y₀² - 1)^{(5e+1)/3}` times a polynomial. -/
theorem det_dvd (r : ℕ) :
    ∃ W : K[X], ∀ y : K, Iplus r y 0 * Iminus r y 1 - Iplus r y 1 * Iminus r y 0
      = (y ^ 2 - 1) ^ (5 * r + 2) * W.eval y := by
  obtain ⟨P0, hP0⟩ := Iplus_dvd (K := K) r 0
  obtain ⟨P1, hP1⟩ := Iplus_dvd (K := K) r 1
  obtain ⟨M0, hM0⟩ := Iminus_dvd (K := K) r 0
  obtain ⟨M1, hM1⟩ := Iminus_dvd (K := K) r 1
  refine ⟨C ((-1) ^ (5 * r + 2)) * (P0.comp (1 - X) * M1.comp (1 + X)
    - P1.comp (1 - X) * M0.comp (1 + X)), fun y => ?_⟩
  have hp : (1 - y) ^ (5 * r + 2) * (1 + y) ^ (5 * r + 2)
      = (-1) ^ (5 * r + 2) * (y ^ 2 - 1) ^ (5 * r + 2) := by
    rw [← mul_pow, ← mul_pow]
    ring
  simp only [hP0, hP1, hM0, hM1, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_one,
    eval_X]
  linear_combination (eval (1 - y) P0 * eval (1 + y) M1 - eval (1 - y) P1 * eval (1 + y) M0) * hp


/-! ### The degree of the determinant -/

/-- `ϱ_+(k) = Res_{y=1} y^k (y² - 1)^{-w-2} dy` for `e = 3r + 1`. -/
noncomputable def resRho (r k : ℕ) : K := resPlus (4 * r + 3) (X ^ k)

theorem rho_odd (r j : ℕ) (hj : j < 4 * r + 2) : resRho (K := K) r (2 * j + 1) = 0 :=
  resPlus_X_pow_odd (4 * r + 2) j hj

theorem rho_top (r : ℕ) : resRho (K := K) r (8 * r + 5) = 1 / 2 := by
  rw [resRho, show 8 * r + 5 = 2 * (4 * r + 2) + 1 by ring]
  exact resPlus_X_pow_top (4 * r + 2)

theorem rho_zero_ne (r : ℕ) : resRho (K := K) r 0 ≠ 0 :=
  resPlus_one_ne_zero (4 * r + 2)

omit [CharZero K] in
theorem Iplus_expand (r : ℕ) (y : K) (j : ℕ) :
    Iplus r y j = ∑ i ∈ Finset.range (9 * r + 4 + 1),
      ((9 * r + 4).choose i : K) * (-y) ^ (9 * r + 4 - i) * resRho r (i + j) :=
  res_linearMap_expand (resPlusL (4 * r + 2)) (9 * r + 4) j y

theorem Iminus_expand (r : ℕ) (y : K) (j : ℕ) :
    Iminus r y j = ∑ i ∈ Finset.range (9 * r + 4 + 1),
      ((9 * r + 4).choose i : K) * (-y) ^ (9 * r + 4 - i)
        * ((-1) ^ (i + j + 1) * resRho r (i + j)) := by
  rw [show Iminus r y j = resMinusL (4 * r + 2) ((X - C y) ^ (9 * r + 4) * X ^ j) from rfl,
    res_linearMap_expand]
  simp only [resMinusL_apply, resMinus_X_pow]
  rfl

/-- The term `binom(d₂, i) (-y₀)^{d₂-i} c` as a polynomial in `y₀`. -/
noncomputable def resTerm (r : ℕ) (c : K) (i : ℕ) : K[X] :=
  C (c * ((9 * r + 4).choose i : K) * (-1) ^ (9 * r + 4 - i)) * X ^ (9 * r + 4 - i)

omit [CharZero K] in
theorem eval_resTerm (r : ℕ) (c : K) (i : ℕ) (y : K) :
    (resTerm r c i).eval y = ((9 * r + 4).choose i : K) * (-y) ^ (9 * r + 4 - i) * c := by
  rw [resTerm, eval_mul, eval_C, eval_pow, eval_X, neg_pow]
  ring

omit [CharZero K] in
theorem resTerm_zero (r i : ℕ) : resTerm (K := K) r 0 i = 0 := by simp [resTerm]

omit [CharZero K] in
theorem coeff_resTerm (r : ℕ) (c : K) (i n : ℕ) :
    (resTerm r c i).coeff n
      = if n = 9 * r + 4 - i then c * ((9 * r + 4).choose i : K) * (-1) ^ (9 * r + 4 - i)
        else 0 :=
  coeff_C_mul_X_pow _ _ _

/-- The terms of `I_+(0)` with `i` even, as a polynomial in `y₀`. -/
noncomputable def polE (r : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (9 * r + 4 + 1) with Even i, resTerm r (resRho r i) i

/-- The terms of `I_+(0)` with `i` odd. -/
noncomputable def polF (r : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (9 * r + 4 + 1) with ¬Even i, resTerm r (resRho r i) i

/-- The terms of `I_+(1)` with `i` odd. -/
noncomputable def polA (r : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (9 * r + 4 + 1) with ¬Even i, resTerm r (resRho r (i + 1)) i

/-- The terms of `I_+(1)` with `i` even. -/
noncomputable def polB (r : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (9 * r + 4 + 1) with Even i, resTerm r (resRho r (i + 1)) i

omit [CharZero K] in
theorem Iplus_zero_eq (r : ℕ) (y : K) :
    Iplus r y 0 = (polE r).eval y + (polF r).eval y := by
  rw [Iplus_expand, ← Finset.sum_filter_add_sum_filter_not _ (fun i => Even i)]
  simp only [polE, polF, eval_finsetSum, eval_resTerm, add_zero]

omit [CharZero K] in
theorem Iplus_one_eq (r : ℕ) (y : K) :
    Iplus r y 1 = (polA r).eval y + (polB r).eval y := by
  rw [Iplus_expand, ← Finset.sum_filter_add_sum_filter_not _ (fun i => Even i), add_comm]
  simp only [polA, polB, eval_finsetSum, eval_resTerm]

theorem Iminus_zero_eq (r : ℕ) (y : K) :
    Iminus r y 0 = -(polE r).eval y + (polF r).eval y := by
  rw [Iminus_expand, ← Finset.sum_filter_add_sum_filter_not _ (fun i => Even i)]
  simp only [polE, polF, eval_finsetSum, eval_resTerm, add_zero, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_succ, (Finset.mem_filter.mp hi).2.neg_one_pow]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_succ, (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2).neg_one_pow]
    ring

theorem Iminus_one_eq (r : ℕ) (y : K) :
    Iminus r y 1 = (polB r).eval y - (polA r).eval y := by
  rw [Iminus_expand, ← Finset.sum_filter_add_sum_filter_not _ (fun i => Even i), sub_eq_add_neg,
    add_comm ((polB r).eval y)]
  simp only [polA, polB, eval_finsetSum, eval_resTerm, ← Finset.sum_neg_distrib]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_succ, pow_succ, (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2).neg_one_pow]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_succ, pow_succ, (Finset.mem_filter.mp hi).2.neg_one_pow]
    ring


theorem rho_succ_of_even (r i : ℕ) (he : Even i) (hi : i < 8 * r + 4) :
    resRho (K := K) r (i + 1) = 0 := by
  obtain ⟨j, rfl⟩ := he
  rw [show j + j + 1 = 2 * j + 1 by ring]
  exact rho_odd r j (by omega)

theorem rho_of_not_even (r i : ℕ) (he : ¬Even i) (hi : i < 8 * r + 4) :
    resRho (K := K) r i = 0 := by
  obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp he
  exact rho_odd r j (by omega)

omit [CharZero K] in
theorem natDegree_polE (r : ℕ) : (polE (K := K) r).natDegree ≤ 9 * r + 4 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

omit [CharZero K] in
theorem coeff_polE (r : ℕ) :
    (polE (K := K) r).coeff (9 * r + 4) = resRho r 0 * (-1) ^ (9 * r + 4) := by
  rw [polE, finsetSum_coeff, Finset.sum_eq_single 0]
  · rw [coeff_resTerm, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    simp
  · intro i hi h0
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [coeff_resTerm, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩⟩) h

theorem natDegree_polB (r : ℕ) : (polB (K := K) r).natDegree ≤ r := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' := Finset.mem_filter.mp hi
  have hr := Finset.mem_range.mp hi'.1
  by_cases h : i < 8 * r + 4
  · rw [rho_succ_of_even r i hi'.2 h, resTerm_zero, natDegree_zero]
    exact Nat.zero_le _
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_polB (r : ℕ) :
    (polB (K := K) r).coeff r
      = 1 / 2 * ((9 * r + 4).choose (8 * r + 4) : K) * (-1) ^ (9 * r + 4 - (8 * r + 4)) := by
  rw [polB, finsetSum_coeff, Finset.sum_eq_single (8 * r + 4)]
  · rw [coeff_resTerm, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      show 8 * r + 4 + 1 = 8 * r + 5 by ring, rho_top]
  · intro i hi h0
    have hi' := Finset.mem_filter.mp hi
    have hr := Finset.mem_range.mp hi'.1
    by_cases h : i < 8 * r + 4
    · rw [rho_succ_of_even r i hi'.2 h, resTerm_zero, coeff_zero]
    · rw [coeff_resTerm, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨4 * r + 2, by ring⟩⟩) h

theorem natDegree_polF (r : ℕ) : (polF (K := K) r).natDegree ≤ 9 * r + 4 - (8 * r + 5) := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' := Finset.mem_filter.mp hi
  by_cases h : i < 8 * r + 4
  · rw [rho_of_not_even r i hi'.2 h, resTerm_zero, natDegree_zero]
    exact Nat.zero_le _
  · have h1 : i ≠ 8 * r + 4 := fun h1 => hi'.2 ⟨4 * r + 2, by omega⟩
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

omit [CharZero K] in
theorem natDegree_polA (r : ℕ) : (polA (K := K) r).natDegree ≤ 9 * r + 3 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' := Finset.mem_filter.mp hi
  have h1 : i ≠ 0 := fun h1 => hi'.2 (h1 ▸ ⟨0, rfl⟩)
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The determinant as a polynomial in `y₀`, in the form
`½((I_+(0) - I_-(0))(I_+(1) + I_-(1)) - (I_+(1) - I_-(1))(I_+(0) + I_-(0)))` of the proof of
Proposition 6.9 (b), whose four factors are `2 polE`, `2 polB`, `2 polA`, `2 polF`. -/
noncomputable def detPoly (r : ℕ) : K[X] :=
  C 2 * (polE r * polB r - polF r * polA r)

theorem eval_detPoly (r : ℕ) (y : K) :
    (detPoly r).eval y = Iplus r y 0 * Iminus r y 1 - Iplus r y 1 * Iminus r y 0 := by
  rw [Iplus_zero_eq, Iplus_one_eq, Iminus_zero_eq, Iminus_one_eq, detPoly]
  simp only [eval_mul, eval_sub, eval_C]
  ring

theorem natDegree_detPoly (r : ℕ) : (detPoly (K := K) r).natDegree ≤ 10 * r + 4 := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
  · have := natDegree_polE (K := K) r
    have := natDegree_polB (K := K) r
    exact natDegree_mul_le.trans (by omega)
  · have := natDegree_polF (K := K) r
    have := natDegree_polA (K := K) r
    exact natDegree_mul_le.trans (by omega)

theorem coeff_detPoly_ne_zero (r : ℕ) : (detPoly (K := K) r).coeff (10 * r + 4) ≠ 0 := by
  have hEB : (polE (K := K) r * polB r).coeff (10 * r + 4)
      = (polE r).coeff (9 * r + 4) * (polB r).coeff r := by
    rw [show 10 * r + 4 = 9 * r + 4 + r by ring]
    exact coeff_mul_add_eq_of_natDegree_le (natDegree_polE r) (natDegree_polB r)
  have hFA : (polF (K := K) r * polA r).coeff (10 * r + 4) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := natDegree_polF (K := K) r
    have := natDegree_polA (K := K) r
    omega
  rw [detPoly, coeff_C_mul, coeff_sub, hEB, hFA, sub_zero, coeff_polE, coeff_polB]
  have hc : ((9 * r + 4).choose (8 * r + 4) : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have := rho_zero_ne (K := K) r
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
    or_false, div_eq_zero_iff, h2, hc, this, not_false_eq_true]

theorem residue_det_aux (r : ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ y₀ : K,
      Iplus r y₀ 0 * Iminus r y₀ 1 - Iplus r y₀ 1 * Iminus r y₀ 0
        = c * (y₀ ^ 2 - 1) ^ (5 * r + 2) := by
  obtain ⟨W, hW⟩ := det_dvd (K := K) r
  have hD : detPoly (K := K) r = (X ^ 2 - 1) ^ (5 * r + 2) * W := by
    refine Polynomial.funext fun y => ?_
    rw [eval_detPoly, hW, eval_mul, eval_pow, eval_sub, eval_pow, eval_X, eval_one]
  have hD0 : detPoly (K := K) r ≠ 0 := fun h => coeff_detPoly_ne_zero (K := K) r (by
    rw [h, coeff_zero])
  have hW0 : W ≠ 0 := fun h => hD0 (by rw [hD, h, mul_zero])
  have hq : ((X ^ 2 - 1 : K[X]) ^ (5 * r + 2)).natDegree = 10 * r + 4 := by
    rw [natDegree_pow, show (X ^ 2 - 1 : K[X]) = X ^ 2 - C 1 by rw [map_one],
      natDegree_X_pow_sub_C]
    ring
  have hq0 : ((X ^ 2 - 1 : K[X]) ^ (5 * r + 2)) ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hq; omega
  have hdeg := natDegree_detPoly (K := K) r
  rw [hD, natDegree_mul hq0 hW0, hq] at hdeg
  have hW' := eq_C_of_natDegree_eq_zero (show W.natDegree = 0 by omega)
  refine ⟨W.coeff 0, fun h => hW0 (by rw [hW', h, map_zero]), fun y => ?_⟩
  rw [hW, hW', eval_C, coeff_C_zero, mul_comm]

/-- Proposition 6.9 (b), for `e = 3r + 1`: as a polynomial in `y₀`, the determinant
`I_+(0) I_-(1) - I_+(1) I_-(0)` is a non-zero constant multiple of `(y₀² - 1)^{(5e+1)/3}`. -/
theorem residue_det (r : ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ y₀ : K,
      Iplus r y₀ 0 * Iminus r y₀ 1 - Iplus r y₀ 1 * Iminus r y₀ 0
        = c * (y₀ ^ 2 - 1) ^ (5 * r + 2) :=
  residue_det_aux r

/-- The last step of Theorem 6.10: if `y₀ ≠ ±1`, the two equations of Proposition 6.9 (a)
force `c₁ = λ = 0`. -/
theorem c1_lambda_eq_zero (r : ℕ) {y₀ c₁ l : K} (hy : y₀ ^ 2 ≠ 1)
    (hp : c₁ * Iplus r y₀ 1 - l * Iplus r y₀ 0 = 0)
    (hm : c₁ * Iminus r y₀ 1 - l * Iminus r y₀ 0 = 0) :
    c₁ = 0 ∧ l = 0 := by
  obtain ⟨c, hc, hdet⟩ := residue_det (K := K) r
  have hD : Iplus r y₀ 0 * Iminus r y₀ 1 - Iplus r y₀ 1 * Iminus r y₀ 0 ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hc (pow_ne_zero _ (sub_ne_zero.mpr hy))
  have h1 : c₁ * (Iplus r y₀ 0 * Iminus r y₀ 1 - Iplus r y₀ 1 * Iminus r y₀ 0) = 0 := by
    linear_combination Iplus r y₀ 0 * hm - Iminus r y₀ 0 * hp
  have h2 : l * (Iplus r y₀ 0 * Iminus r y₀ 1 - Iplus r y₀ 1 * Iminus r y₀ 0) = 0 := by
    linear_combination Iplus r y₀ 1 * hm - Iminus r y₀ 1 * hp
  exact ⟨(mul_eq_zero.mp h1).resolve_right hD, (mul_eq_zero.mp h2).resolve_right hD⟩

end PlaneJacobian.Orevkov.Elliptic
