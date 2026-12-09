module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Paper II, Section 6: the operator and the moment functional

Section 6 of paper II proves its main theorem by comparing homogeneous parts of the Jacobian
equation `J(g, t) = 2εΨ` of the normal form. Each comparison ends in an equation for polynomials in
one variable `y = α/ρ + y₀`. This file and `EllipticResidues` prove the statements about these
one-variable polynomials. Statement and equation numbers refer to paper II. This file has:

* Lemma 6.1: the operator `𝒜 ↦ 3(y² - 1)𝒜' - 2k y 𝒜` of Lemma 6.2 (a) does not reach a
  non-zero multiple of an even power of `y` (`op_ne_C_mul_X_pow`).
* Lemma 6.3: the moment functional `𝓛_b` of (6.2), the polynomials `Π_j(y; b)`, their
  recurrence, and the functional `𝓛'` of (c).
* the step of Lemma 6.4 that gives `Π_{d₂}(y₀; b₀) = 0` (`Pi_eq_zero_of_op`, with an exponent
  `M` in place of `d₂`).
-/

@[expose] public section

open Polynomial

namespace PlaneJacobian.Orevkov.Elliptic

variable {K : Type*} [Field K] [CharZero K]

-- Several statements below hold without `CharZero K`. We keep the hypothesis in their signatures
-- rather than `omit` it, so that the statements stay as they were fixed before the proofs.
set_option linter.unusedSectionVars false

/-! ### The operator of Lemma 6.2 (a) -/

/-- The operator `𝒜 ↦ 3(y² - 1)𝒜' - 2k y 𝒜` of Lemma 6.2 (a). -/
noncomputable def op (k : K) (A : K[X]) : K[X] :=
  3 * (X ^ 2 - 1) * derivative A - 2 * C k * X * A

omit [CharZero K] in
/-- `op` with the constants moved into `C`, in the form used to read off coefficients. -/
theorem op_eq (k : K) (A : K[X]) :
    op k A = X ^ 2 * (C 3 * derivative A) - C 3 * derivative A - C (2 * k) * (X * A) := by
  simp only [op, map_mul, map_ofNat]; ring

omit [CharZero K] in
/-- The constant coefficient of `op k A`. -/
theorem coeff_op_zero (k : K) (A : K[X]) : (op k A).coeff 0 = -3 * A.coeff 1 := by
  simp only [op_eq, coeff_sub, coeff_X_pow_mul', coeff_C_mul, coeff_X_mul_zero, coeff_derivative]
  simp

omit [CharZero K] in
/-- The coefficient recurrence of Lemma 6.1:
`[y^{n+1}] op k A = (3n - 2k) a_n - 3(n + 2) a_{n+2}`. -/
theorem coeff_op_succ (k : K) (A : K[X]) (n : ℕ) :
    (op k A).coeff (n + 1) = (3 * n - 2 * k) * A.coeff n - 3 * (n + 2) * A.coeff (n + 2) := by
  simp only [op_eq, coeff_sub, coeff_X_pow_mul', coeff_C_mul, coeff_X_mul]
  rcases n with _ | n
  · simp [coeff_derivative]
    ring
  · simp only [show 2 ≤ n + 1 + 1 by omega, ite_true, show n + 1 + 1 - 2 = n by omega,
      coeff_derivative]
    push_cast
    ring

/-- Lemma 6.1: for an integer `k ≥ 0` and an even `j`, no polynomial `𝒜` satisfies
`3(y² - 1)𝒜' - 2k y 𝒜 = c y^j` with `c ≠ 0`. -/
theorem op_ne_C_mul_X_pow (k : ℕ) {j : ℕ} (hj : Even j) {c : K} (hc : c ≠ 0) (A : K[X]) :
    op (k : K) A ≠ C c * X ^ j := by
  intro h
  obtain ⟨t, rfl⟩ := hj
  have hcoef : ∀ n : ℕ, (op (k : K) A).coeff n = if n = t + t then c else 0 := by
    intro n; rw [h, coeff_C_mul_X_pow]
  -- the recurrence for odd indices `n` with `n + 1 ≠ j`
  have hrec : ∀ n : ℕ, n + 1 ≠ t + t →
      ((3 : K) * n - 2 * k) * A.coeff n = 3 * (n + 2) * A.coeff (n + 2) := by
    intro n hn
    have := hcoef (n + 1)
    rw [coeff_op_succ, ite_eq_right hn] at this
    linear_combination this
  have hodd : ∀ n : ℕ, n % 2 = 1 → (3 : K) * n - 2 * k ≠ 0 := by
    intro n hn h0
    have : ((3 * n : ℕ) : K) = ((2 * k : ℕ) : K) := by push_cast; linear_combination h0
    have := Nat.cast_injective this
    omega
  have hstart : A.coeff (t + t + 1) ≠ 0 := by
    rcases t with _ | t
    · have := hcoef 0
      rw [coeff_op_zero, ite_eq_left rfl] at this
      intro h0; simp only [zero_add] at h0
      rw [h0] at this; exact hc (by linear_combination -this)
    · have hz : ∀ s : ℕ, s ≤ t → A.coeff (2 * s + 1) = 0 := by
        intro s
        induction s with
        | zero =>
          intro _
          have := hcoef 0
          rw [coeff_op_zero, ite_eq_right (by omega)] at this
          simpa using this
        | succ s ih =>
          intro hs
          have h1 := hrec (2 * s + 1) (by omega)
          rw [ih (by omega), mul_zero] at h1
          have h2 : (3 : K) * (((2 * s + 1 : ℕ) : K) + 2) ≠ 0 := by
            have e : (3 : K) * (((2 * s + 1 : ℕ) : K) + 2) = ((3 * (2 * s + 3) : ℕ) : K) := by
              push_cast; ring
            rw [e]
            exact Nat.cast_ne_zero.mpr (by omega)
          have := (mul_eq_zero.mp h1.symm).resolve_left h2
          rwa [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by ring] at this
      have h1 := hcoef (2 * t + 1 + 1)
      rw [coeff_op_succ, ite_eq_left (by omega), hz t le_rfl, mul_zero, zero_sub] at h1
      intro h0
      rw [show 2 * t + 1 + 2 = t + 1 + (t + 1) + 1 by ring, h0, mul_zero, neg_zero] at h1
      exact hc h1.symm
  have hall : ∀ m : ℕ, A.coeff (t + t + 1 + 2 * m) ≠ 0 := by
    intro m
    induction m with
    | zero => simpa using hstart
    | succ m ih =>
      have h1 := hrec (t + t + 1 + 2 * m) (by omega)
      have h2 : ((3 : K) * ((t + t + 1 + 2 * m : ℕ) : K) - 2 * k)
          * A.coeff (t + t + 1 + 2 * m) ≠ 0 :=
        mul_ne_zero (hodd _ (by omega)) ih
      rw [h1] at h2
      rw [show t + t + 1 + 2 * (m + 1) = t + t + 1 + 2 * m + 2 by ring]
      exact right_ne_zero_of_mul h2
  exact hall A.natDegree (coeff_eq_zero_of_natDegree_lt (by omega))

/-! ### The moment functional of (6.2) -/

/-- The moments `𝓛_b(Y^n)` of (6.2): `𝓛_b(1) = 1`, `𝓛_b(Y) = 0` and
`𝓛_b(Y^{j+1}) = j/(j + 2b + 2) · 𝓛_b(Y^{j-1})`. -/
noncomputable def moment (b : K) : ℕ → K
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n : K) + 1) / ((n : K) + 1 + 2 * b + 2) * moment b n

/-- The moment functional `𝓛_b` on `K[Y]`. -/
noncomputable def period (b : K) (p : K[X]) : K :=
  p.sum fun n a => a * moment b n

/-- `Π_j(y; b) = 𝓛_b((Y - y)^j)`. -/
noncomputable def Pi (b y : K) (j : ℕ) : K :=
  period b ((X - C y) ^ j)

/-- The hypothesis of Lemma 6.3: `2b + 2` is not an integer `≤ 0`. -/
def PeriodOK (b : K) : Prop :=
  ∀ j : ℕ, (j : K) + 2 * b + 2 ≠ 0

theorem period_add (b : K) (p q : K[X]) : period b (p + q) = period b p + period b q := by
  unfold period
  exact sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem period_C_mul (b c : K) (p : K[X]) : period b (C c * p) = c * period b p := by
  unfold period
  rw [← smul_eq_C_mul, sum_smul_index _ _ _ (fun _ => zero_mul _), Polynomial.sum, Polynomial.sum,
    Finset.mul_sum]
  simp only [mul_assoc]

theorem period_X_pow (b : K) (n : ℕ) : period b (X ^ n) = moment b n := by
  unfold period
  rw [← monomial_one_right_eq_X_pow,
    sum_monomial_index (f := fun n a => a * moment b n) _ (zero_mul _),
    one_mul]

/-- `𝓛_b(Y^j) = 0` for odd `j`. -/
theorem moment_odd (b : K) (n : ℕ) : moment b (2 * n + 1) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, moment, ih, mul_zero]

/-- `𝓛_b(Y^j) ≠ 0` for even `j`. -/
theorem moment_even_ne_zero {b : K} (hb : PeriodOK b) (n : ℕ) : moment b (2 * n) ≠ 0 := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, moment]
    have h1 : ((2 * n : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
    have h2 := hb (2 * n + 1)
    push_cast at h2 h1 ⊢
    exact mul_ne_zero (div_ne_zero h1 h2) ih

/-- `𝓛_b` vanishes on `(Y² - 1)G' + 2(b + 1)Y G`. -/
theorem period_vanishes {b : K} (hb : PeriodOK b) (G : K[X]) :
    period b ((X ^ 2 - 1) * derivative G + 2 * (C b + 1) * X * G) = 0 := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, show ∀ u v w z : K[X],
        u * (v + w) + z * (p + q) = (u * v + z * p) + (u * w + z * q)
      from fun u v w z => by ring, period_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow]
    rcases n with _ | m
    · have e : (X ^ 2 - 1) * C (a * ((0 : ℕ) : K)) * X ^ (0 - 1) + 2 * (C b + 1) * X * (C a * X ^ 0)
          = C (2 * (b + 1) * a) * X ^ 1 := by
        simp only [Nat.cast_zero, mul_zero, map_zero, mul_zero, zero_mul, zero_add, pow_zero,
          mul_one, pow_one, map_mul, map_add, map_one, map_ofNat]
        ring
      rw [← mul_assoc, e, period_C_mul, period_X_pow]
      simp [moment]
    · have e : (X ^ 2 - 1) * C (a * ((m + 1 : ℕ) : K)) * X ^ (m + 1 - 1)
            + 2 * (C b + 1) * X * (C a * X ^ (m + 1))
          = C (a * ((m : K) + 1 + 2 * b + 2)) * X ^ (m + 2) + C (-(a * ((m : K) + 1))) * X ^ m := by
        simp only [Nat.add_sub_cancel, map_mul, map_add, map_neg, map_natCast, map_one, map_ofNat,
          Nat.cast_add, Nat.cast_one]
        ring
      rw [← mul_assoc, e, period_add, period_C_mul, period_C_mul, period_X_pow, period_X_pow,
        moment]
      have h := hb (m + 1)
      push_cast at h
      field_simp
      ring

theorem Pi_zero (b y : K) : Pi b y 0 = 1 := by
  rw [Pi, pow_zero, ← pow_zero (X : K[X]), period_X_pow]
  rfl

/-- Lemma 6.3 (a). -/
theorem Pi_recurrence {b : K} (hb : PeriodOK b) (y : K) {j : ℕ} (hj : 1 ≤ j) :
    ((j : K) + 2 * b + 2) * Pi b y (j + 1) + 2 * y * ((j : K) + b + 1) * Pi b y j
      + (j : K) * (y ^ 2 - 1) * Pi b y (j - 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := period_vanishes hb ((X - C y) ^ (m + 1))
  have e : (X ^ 2 - 1) * derivative ((X - C y) ^ (m + 1)) + 2 * (C b + 1) * X * (X - C y) ^ (m + 1)
      = C (((m + 1 : ℕ) : K) + 2 * b + 2) * (X - C y) ^ (m + 1 + 1)
        + C (2 * y * (((m + 1 : ℕ) : K) + b + 1)) * (X - C y) ^ (m + 1)
        + C (((m + 1 : ℕ) : K) * (y ^ 2 - 1)) * (X - C y) ^ m := by
    rw [derivative_X_sub_C_pow, Nat.add_sub_cancel]
    simp only [map_mul, map_add, map_sub, map_pow, map_natCast, map_one, map_ofNat]
    ring
  rw [e, period_add, period_add, period_C_mul, period_C_mul, period_C_mul] at h
  simpa only [Pi, Nat.add_sub_cancel] using h

/-- Lemma 6.3 (b). -/
theorem Pi_pred_ne_zero {b : K} (hb : PeriodOK b) {y : K} (hy : y ^ 2 ≠ 1) {j : ℕ} (hj : 1 ≤ j)
    (h : Pi b y j = 0) : Pi b y (j - 1) ≠ 0 := by
  have key : ∀ i : ℕ, Pi b y (i + 1) = 0 → Pi b y i = 0 → Pi b y 0 = 0 := by
    intro i
    induction i with
    | zero => intro _ h0; exact h0
    | succ i ih =>
      intro h2 h1
      have r := Pi_recurrence hb y (j := i + 1) (by omega)
      rw [h2, h1, Nat.add_sub_cancel] at r
      have hy' : (y ^ 2 - 1) ≠ 0 := sub_ne_zero.mpr hy
      have hi : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      have : ((i + 1 : ℕ) : K) * (y ^ 2 - 1) * Pi b y i = 0 := by linear_combination r
      exact ih h1 ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hi hy'))
  intro h'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel] at h'
  have := key m h h'
  rw [Pi_zero] at this
  exact one_ne_zero this

/-- Lemma 6.3 (c), first statement: `𝓛'(φ) = 𝓛_b((Y² - 1)φ)` vanishes on
`(Y² - 1)G' + 2(b + 2)Y G`. -/
theorem period'_vanishes {b : K} (hb : PeriodOK b) (G : K[X]) :
    period b ((X ^ 2 - 1) * ((X ^ 2 - 1) * derivative G + 2 * (C b + 2) * X * G)) = 0 := by
  have e : (X ^ 2 - 1) * ((X ^ 2 - 1) * derivative G + 2 * (C b + 2) * X * G)
      = (X ^ 2 - 1) * derivative ((X ^ 2 - 1) * G) + 2 * (C b + 1) * X * ((X ^ 2 - 1) * G) := by
    rw [derivative_mul]
    simp only [derivative_sub, derivative_X_pow, derivative_one, Nat.cast_ofNat, map_ofNat]
    ring
  rw [e]
  exact period_vanishes hb _

/-- Lemma 6.3 (c), second statement: `(j - 1)Π'_{j-2}(y) = -2(b + 1)(Π_j(y) + yΠ_{j-1}(y))`. -/
theorem Pi'_relation {b : K} (hb : PeriodOK b) (y : K) {j : ℕ} (hj : 2 ≤ j) :
    ((j : K) - 1) * period b ((X ^ 2 - 1) * (X - C y) ^ (j - 2))
      = -2 * (b + 1) * (Pi b y j + y * Pi b y (j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have e : (X ^ 2 - 1) * (X - C y) ^ m
      = (X - C y) ^ (m + 2) + C (2 * y) * (X - C y) ^ (m + 1) + C (y ^ 2 - 1) * (X - C y) ^ m := by
    simp only [map_mul, map_sub, map_pow, map_one, map_ofNat]
    ring
  have r := Pi_recurrence hb y (j := m + 1) (by omega)
  rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, e, period_add, period_add,
    period_C_mul, period_C_mul]
  rw [Nat.add_sub_cancel] at r
  unfold Pi at r ⊢
  push_cast at r ⊢
  linear_combination r

/-- The step of Lemma 6.4: with `b = -k/3 - 1`, the functional `𝓛_b` vanishes on the image
of the operator `op k`. So `op k 𝒬 = c (y - y₀)^M` with `c ≠ 0` gives `Π_M(y₀; b) = 0`. -/
theorem Pi_eq_zero_of_op (k M : ℕ) (hb : PeriodOK (-(k : K) / 3 - 1)) {c y₀ : K} (hc : c ≠ 0)
    {Q : K[X]} (hQ : op (k : K) Q = C c * (X - C y₀) ^ M) :
    Pi (-(k : K) / 3 - 1) y₀ M = 0 := by
  set b : K := -(k : K) / 3 - 1 with hbdef
  have e : op (k : K) Q
      = C 3 * ((X ^ 2 - 1) * derivative Q + 2 * (C b + 1) * X * Q) := by
    have hk : C (k : K) = -(C 3 * (C b + 1)) := by
      rw [← map_one C, ← map_add, ← map_mul, ← map_neg, hbdef]
      congr 1
      field_simp
      ring
    rw [op, hk]
    simp only [map_ofNat]
    ring
  have h := congrArg (period b) hQ
  rw [e, period_C_mul, period_vanishes hb, mul_zero, period_C_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

end PlaneJacobian.Orevkov.Elliptic
