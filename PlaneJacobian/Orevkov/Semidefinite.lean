module

public import PlaneJacobian.Orevkov.Pencil

/-!
# The intersection form on the support of `G`

Lemma 4.2 of paper IV: on the support `𝖲` of the
divisor `G` of Theorem 4.9 (b) (resp. `𝖲⁺` of Theorem 4.11 (a)), the intersection form is
negative semidefinite with radical `ℚ G`. As in paper IV, it is proved from the tree alone,
without the Hodge index theorem: since the coefficients `μ` of `G` are positive on its support and
`G · E = 0` there, the intersection number of a divisor `X` supported on the support with itself
is `-Σ μ_u μ_v (X_u/μ_u - X_v/μ_v)²`, the sum over the edges of the support.

Divisors supported on the boundary are vectors `t.Vtx → ℤ`, and `t.mat` is minus the intersection
matrix, so `X ⬝ᵥ (t.mat *ᵥ X) ≥ 0` says that `X² ≤ 0`.

## Main definitions

* `ReducedTree.supp n`: the centre `L̃₂`, the first `n` vertices of the arm `B, L̃₁, A`, the chain
  `C` and the chain `Λ`. With `n = |B| + 1` this is `𝖲`, with `n = |B| + 2` it is `𝖲⁺`.

## Main results

* `ReducedTree.semidefinite_one`, `ReducedTree.kernel_one`: for `𝖲`, under the hypotheses of
  `ReducedTree.pencilOne_G`.
* `ReducedTree.semidefinite_two`, `ReducedTree.kernel_two`: for `𝖲⁺`, under the hypotheses of
  `ReducedTree.pencilTwo_G`.
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

/-! ### A quadratic form with a positive vector in its kernel -/

/-- The identity behind Lemma 4.2: if `m` is symmetric and `y u · Σ_v m u v μ v = 0` for
every `u`, then `Σ_{u,v} m u v (μ u y u) (μ v y v) = -½ Σ_{u,v} m u v μ u μ v (y u - y v)²`. -/
theorem sum_quad_eq {V : Type*} [Fintype V] (m : V → V → ℚ) (hm : ∀ u v, m u v = m v u)
    (μ y : V → ℚ) (h : ∀ u, y u * ∑ v, m u v * μ v = 0) :
    ∑ u, ∑ v, m u v * (μ u * y u) * (μ v * y v) =
      -(1 / 2) * ∑ u, ∑ v, m u v * μ u * μ v * (y u - y v) ^ 2 := by
  have h1 : ∑ u, ∑ v, m u v * μ u * μ v * y u ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    calc ∑ v, m u v * μ u * μ v * y u ^ 2 = μ u * y u * (y u * ∑ v, m u v * μ v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := by rw [h u, mul_zero]
  have h2 : ∑ u, ∑ v, m u v * μ u * μ v * y v ^ 2 = 0 := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hm]; ring
  have e : ∀ u v, m u v * μ u * μ v * (y u - y v) ^ 2 =
      m u v * μ u * μ v * y u ^ 2 + m u v * μ u * μ v * y v ^ 2 -
        2 * (m u v * (μ u * y u) * (μ v * y v)) := fun u v => by ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, ← Finset.mul_sum]
  ring

/-- `sum_quad_eq` for an integer matrix, with `y = X / μ`: if `X` vanishes where `μ` does and
`(M *ᵥ μ) u = 0` wherever `μ u ≠ 0`, then `X ⬝ᵥ (M *ᵥ X)` is
`-½ Σ M u v μ u μ v (X u/μ u - X v/μ v)²`. -/
theorem dotProduct_mulVec_cast {V : Type*} [Fintype V] (M : Matrix V V ℤ)
    (hM : ∀ u v, M u v = M v u)
    (μ X : V → ℤ) (hX : ∀ u, μ u = 0 → X u = 0) (hμM : ∀ u, μ u ≠ 0 → (M *ᵥ μ) u = 0) :
    ((X ⬝ᵥ (M *ᵥ X) : ℤ) : ℚ) = -(1 / 2) * ∑ u, ∑ v, (M u v : ℚ) * μ u * μ v *
      ((X u : ℚ) / μ u - (X v : ℚ) / μ v) ^ 2 := by
  have hXy : ∀ u, (μ u : ℚ) * ((X u : ℚ) / μ u) = X u := by
    intro u
    by_cases h : μ u = 0
    · simp [h, hX u h]
    · exact mul_div_cancel₀ _ (by exact_mod_cast h)
  rw [← sum_quad_eq (fun u v => (M u v : ℚ)) (fun u v => by rw [hM]) (fun u => (μ u : ℚ))
    (fun u => (X u : ℚ) / μ u)]
  · simp only [hXy, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  · intro u
    by_cases h : μ u = 0
    · simp [h]
    · have := hμM u h
      simp only [mulVec, dotProduct] at this
      have hc : (∑ v, (M u v : ℚ) * μ v) = 0 := by exact_mod_cast this
      rw [hc, mul_zero]

/-- A term of the sum in `dotProduct_mulVec_cast` is `≤ 0` if `M` is `≤ 0` off the diagonal and
`μ ≥ 0`. -/
theorem quad_term_nonpos {V : Type*} (M : Matrix V V ℤ)
    (hoff : ∀ u v, u ≠ v → M u v ≤ 0) (μ X : V → ℤ) (hμ : ∀ u, 0 ≤ μ u) (u v : V) :
    (M u v : ℚ) * μ u * μ v * ((X u : ℚ) / μ u - (X v : ℚ) / μ v) ^ 2 ≤ 0 := by
  by_cases huv : u = v
  · subst huv; simp
  · have h1 : (M u v : ℚ) ≤ 0 := by exact_mod_cast hoff u v huv
    have h2 : (0 : ℚ) ≤ μ u * μ v * ((X u : ℚ) / μ u - (X v : ℚ) / μ v) ^ 2 :=
      mul_nonneg (mul_nonneg (by exact_mod_cast hμ u) (by exact_mod_cast hμ v)) (sq_nonneg _)
    have := mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith [this]

/-- A matrix that is `≤ 0` off the diagonal and kills a vector `μ ≥ 0` on its support is positive
semidefinite on the vectors supported on the support of `μ`. -/
theorem quad_nonneg {V : Type*} [Fintype V] (M : Matrix V V ℤ) (hM : ∀ u v, M u v = M v u)
    (hoff : ∀ u v, u ≠ v → M u v ≤ 0) (μ X : V → ℤ) (hμ : ∀ u, 0 ≤ μ u)
    (hX : ∀ u, μ u = 0 → X u = 0) (hμM : ∀ u, μ u ≠ 0 → (M *ᵥ μ) u = 0) :
    0 ≤ X ⬝ᵥ (M *ᵥ X) := by
  have h := dotProduct_mulVec_cast M hM μ X hX hμM
  have hs : ∑ u, ∑ v, (M u v : ℚ) * μ u * μ v * ((X u : ℚ) / μ u - (X v : ℚ) / μ v) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun v _ => quad_term_nonpos M hoff μ X hμ u v
  have : (0 : ℚ) ≤ ((X ⬝ᵥ (M *ᵥ X) : ℤ) : ℚ) := by rw [h]; linarith
  exact_mod_cast this

/-- In the situation of `quad_nonneg`, if `X ⬝ᵥ (M *ᵥ X) = 0`, then `X / μ` takes the same value at
the two ends `u`, `v` of every edge (`M u v ≠ 0`) of the support of `μ`. -/
theorem quad_edge {V : Type*} [Fintype V] (M : Matrix V V ℤ) (hM : ∀ u v, M u v = M v u)
    (hoff : ∀ u v, u ≠ v → M u v ≤ 0) (μ X : V → ℤ) (hμ : ∀ u, 0 ≤ μ u)
    (hX : ∀ u, μ u = 0 → X u = 0) (hμM : ∀ u, μ u ≠ 0 → (M *ᵥ μ) u = 0)
    (h0 : X ⬝ᵥ (M *ᵥ X) = 0) (u v : V) (huv : M u v ≠ 0) (hu : μ u ≠ 0) (hv : μ v ≠ 0) :
    X u * μ v = X v * μ u := by
  have h := dotProduct_mulVec_cast M hM μ X hX hμM
  rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at h
  have hs := h.resolve_left (by norm_num)
  have hnp := fun u v => quad_term_nonpos M hoff μ X hμ u v
  rw [Finset.sum_eq_zero_iff_of_nonpos fun u _ => Finset.sum_nonpos fun v _ => hnp u v] at hs
  have hu' := hs u (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonpos fun v _ => hnp u v] at hu'
  have huv' := hu' v (Finset.mem_univ _)
  have hu'' : (μ u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hv'' : (μ v : ℚ) ≠ 0 := by exact_mod_cast hv
  have huv'' : (M u v : ℚ) ≠ 0 := by exact_mod_cast huv
  simp only [mul_eq_zero, huv'', hu'', hv'', false_or, pow_eq_zero_iff, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, sub_eq_zero] at huv'
  rw [div_eq_div_iff hu'' hv''] at huv'
  exact_mod_cast huv'

/-- The spider matrix is symmetric (entrywise; `spiderMat_transpose` in
`PlaneJacobian.Orevkov.PencilSetting` is the same fact for the transpose, but that file imports this
one). -/
theorem spiderMat_comm {k : ℕ} (b : ℤ) (arms : Fin k → List ℤ) (u v : SpiderVert arms) :
    spiderMat b arms u v = spiderMat b arms v u := by
  rcases u with _ | ⟨i, j⟩ <;> rcases v with _ | ⟨i', j'⟩
  · rfl
  · rfl
  · rfl
  · simp only [spiderMat, of_apply]
    by_cases hi : i = i'
    · subst hi
      by_cases hj : j = j'
      · subst hj; rfl
      · have h : (j : ℕ) ≠ j' := fun h => hj (Fin.ext h)
        simp [h, Ne.symm h, or_comm]
    · simp [hi, Ne.symm hi]

/-- The entries of the spider matrix off the diagonal are `-1` or `0`. -/
theorem spiderMat_offdiag {k : ℕ} (b : ℤ) (arms : Fin k → List ℤ) (u v : SpiderVert arms)
    (h : u ≠ v) : spiderMat b arms u v ≤ 0 := by
  rcases u with _ | ⟨i, j⟩ <;> rcases v with _ | ⟨i', j'⟩
  · exact absurd rfl h
  · simp only [spiderMat, of_apply]; split_ifs <;> norm_num
  · simp only [spiderMat, of_apply]; split_ifs <;> norm_num
  · simp only [spiderMat, of_apply]
    split_ifs with hi hj
    · subst hi
      exact absurd (by rw [Fin.ext hj]) h
    all_goals norm_num

namespace ReducedTree

variable (t : ReducedTree)

/-- The centre `L̃₂`, the first `n` vertices of the arm `B, L̃₁, A`, the chain `C` and the chain
`Λ` (that is, all vertices except the rest of the arm `B, L̃₁, A`, `D̃` and `H`). -/
def supp (n : ℕ) : t.Vtx → Prop
  | none => True
  | some ⟨i, j⟩ => if i = 0 then (j : ℕ) < n else if i = 1 then True else (j : ℕ) < t.L.length

/-! ### The support -/

/-- `B` lies in `supp n` as far as `n` reaches. -/
theorem supp_vB (n : ℕ) (i : Fin t.B.length) : t.supp n (t.vB i) ↔ (i : ℕ) < n := by
  simp [supp, vB]

/-- `L̃₁` lies in `supp n` iff `n > |B|`. -/
theorem supp_vL₁ (n : ℕ) : t.supp n t.vL₁ ↔ t.B.length < n := by
  simp [supp, vL₁]

/-- `w_{i+1}` lies in `supp n` iff `|B| + 1 + i < n`. -/
theorem supp_vA (n : ℕ) (i : Fin t.A.length) : t.supp n (t.vA i) ↔ t.B.length + 1 + i < n := by
  simp [supp, vA]

/-- `C` lies in `supp n`. -/
theorem supp_vC (n : ℕ) (i : Fin t.C.length) : t.supp n (t.vC i) := by
  simp [supp, vC]

/-- `Λ` lies in `supp n`. -/
theorem supp_vL (n : ℕ) (i : Fin t.L.length) : t.supp n (t.vL i) := by
  simp [supp, vL]

/-- `D̃` does not lie in `supp n`. -/
theorem not_supp_vD (n : ℕ) : ¬ t.supp n t.vD := by
  simp [supp, vD]

/-- `H` does not lie in `supp n`. -/
theorem not_supp_vH (n : ℕ) (i : Fin t.H.length) : ¬ t.supp n (t.vH i) := by
  simp [supp, vH]
  omega

/-- `supp n` is closed towards the centre along each arm. -/
theorem supp_pred (n : ℕ) (i : Fin 3) (j : ℕ) (hj : j + 1 < (t.arm i).length)
    (h : t.supp n (some ⟨i, ⟨j + 1, hj⟩⟩)) : t.supp n (some ⟨i, ⟨j, by omega⟩⟩) := by
  revert h
  simp only [supp]
  split_ifs
  exacts [fun h => by omega, id, fun h => by omega]

/-- If `X / μ` agrees at the ends of every edge of `supp n` and `μ ≠ 0` on `supp n`, then it agrees
with its value at the centre on all of `supp n` (`supp n` is connected). -/
theorem eq_of_supp (n : ℕ) (X μ : t.Vtx → ℤ) (hpos : ∀ v, t.supp n v → μ v ≠ 0)
    (hedge : ∀ u v, t.supp n u → t.supp n v → t.mat u v ≠ 0 → X u * μ v = X v * μ u) :
    ∀ v, t.supp n v → X v * μ none = X none * μ v := by
  intro v hv
  rcases v with _ | ⟨i, ⟨j, hj⟩⟩
  · ring
  induction j with
  | zero => exact hedge _ _ hv trivial (by simp [mat, spiderMat])
  | succ j ih =>
    have hv' := t.supp_pred n i j hj hv
    have e1 := ih (by omega) hv'
    have e2 := hedge _ _ hv hv' (by simp [mat, spiderMat])
    refine mul_left_cancel₀ (hpos _ hv') ?_
    linear_combination μ none * e2 + μ (some ⟨i, ⟨j + 1, hj⟩⟩) * e1

/-- The vertices outside `supp n` adjacent to `supp n` are the vertex `n` of the arm `B, L̃₁, A` and
`D̃`. -/
theorem neighbour (n : ℕ) (hn : 1 ≤ n) (hn' : n < (t.arm 0).length) (v w : t.Vtx)
    (hv : t.supp n v) (hw : ¬ t.supp n w) (hM : t.mat v w ≠ 0) :
    w = some ⟨0, ⟨n, hn'⟩⟩ ∨ w = t.vD := by
  rcases v with _ | ⟨i, ⟨j, hj⟩⟩ <;> rcases w with _ | ⟨i', ⟨j', hj'⟩⟩
  · exact absurd trivial hw
  · simp only [mat, spiderMat, of_apply] at hM
    split_ifs at hM with h0
    · subst h0
      fin_cases i'
      · simp [supp] at hw; omega
      · simp [supp] at hw
      · simp [supp] at hw
        right
        simp [vD, hw]
    · exact absurd rfl hM
  · exact absurd trivial hw
  · simp only [mat, spiderMat, of_apply] at hM
    split_ifs at hM with hi hj1 hj2
    · subst hi
      have : j = j' := hj1
      subst this
      exact absurd hv hw
    · subst hi
      fin_cases i
      · simp [supp] at hv hw
        left
        simp
        omega
      · simp [supp] at hw
      · simp [supp] at hv hw
        right
        simp [vD]
        omega
    all_goals exact absurd rfl hM

/-- `G · E` for `G = U^* + c D̃^*`, when the determinant is `-1`. -/
theorem neg_mat_mulVec_G (hdet : t.det = -1) (U : t.Vtx) (c : ℤ) :
    -(t.mat *ᵥ (dualVec t.mat U + c • dualVec t.mat t.vD)) =
      Pi.single U 1 + c • Pi.single t.vD 1 := by
  have h := t.det_mat.trans hdet
  rw [mulVec_add, mulVec_smul, neg_add, ← smul_neg, mulVec_dualVec h, mulVec_dualVec h]

/-- The hypotheses of `quad_nonneg` for `μ = G`, if `G` is positive on `supp n`, vanishes outside,
and `G · E` is supported on `U` and `D̃`, with `U` outside `supp n`. -/
theorem quad_hyps (n : ℕ) (G : t.Vtx → ℤ) (U : t.Vtx) (c : ℤ)
    (hMG : -(t.mat *ᵥ G) = Pi.single U 1 + c • Pi.single t.vD 1)
    (hpos : ∀ v, t.supp n v → 0 < G v) (hzero : ∀ v, ¬ t.supp n v → G v = 0)
    (hU : ¬ t.supp n U) (X : t.Vtx → ℤ) (hX : ∀ v, ¬ t.supp n v → X v = 0) :
    (∀ u, 0 ≤ G u) ∧ (∀ u, G u = 0 → X u = 0) ∧ (∀ u, G u ≠ 0 → (t.mat *ᵥ G) u = 0) := by
  have hs : ∀ u, G u ≠ 0 → t.supp n u := fun u hu => by
    by_contra h
    exact hu (hzero u h)
  refine ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · by_cases h : t.supp n u
    · exact (hpos u h).le
    · exact (hzero u h).ge
  · by_cases h : t.supp n u
    · exact absurd hu (hpos u h).ne'
    · exact hX u h
  · have h := hs u hu
    have hUu : u ≠ U := fun e => hU (e ▸ h)
    have hDu : u ≠ t.vD := fun e => t.not_supp_vD n (e ▸ h)
    have e := congrFun hMG u
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, hUu, hDu, ite_false,
      smul_eq_mul, mul_zero, add_zero, neg_eq_zero] at e
    exact e

/-- Lemma 4.2, the semidefiniteness, from the properties of `G` in `quad_hyps`. -/
theorem semidef_of (n : ℕ) (G : t.Vtx → ℤ) (U : t.Vtx) (c : ℤ)
    (hMG : -(t.mat *ᵥ G) = Pi.single U 1 + c • Pi.single t.vD 1)
    (hpos : ∀ v, t.supp n v → 0 < G v) (hzero : ∀ v, ¬ t.supp n v → G v = 0)
    (hU : ¬ t.supp n U) (X : t.Vtx → ℤ) (hX : ∀ v, ¬ t.supp n v → X v = 0) :
    0 ≤ X ⬝ᵥ (t.mat *ᵥ X) := by
  obtain ⟨h1, h2, h3⟩ := t.quad_hyps n G U c hMG hpos hzero hU X hX
  exact quad_nonneg t.mat (spiderMat_comm _ _) (fun u v => spiderMat_offdiag _ _ u v) G X h1 h2 h3

/-- Lemma 4.2, the radical, from the properties of `G` in `quad_hyps`: a divisor `X`
supported on `supp n` with `X · E = 0` for every `E` in `supp n` is proportional to `G`. -/
theorem kernel_of (n : ℕ) (G : t.Vtx → ℤ) (U : t.Vtx) (c : ℤ)
    (hMG : -(t.mat *ᵥ G) = Pi.single U 1 + c • Pi.single t.vD 1)
    (hpos : ∀ v, t.supp n v → 0 < G v) (hzero : ∀ v, ¬ t.supp n v → G v = 0)
    (hU : ¬ t.supp n U) (X : t.Vtx → ℤ) (hX : ∀ v, ¬ t.supp n v → X v = 0)
    (hker : ∀ v, t.supp n v → (t.mat *ᵥ X) v = 0) (w : t.Vtx) (hw : t.supp n w) (v : t.Vtx) :
    X v * G w = X w * G v := by
  obtain ⟨h1, h2, h3⟩ := t.quad_hyps n G U c hMG hpos hzero hU X hX
  have h0 : X ⬝ᵥ (t.mat *ᵥ X) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h : t.supp n u
    · rw [hker u h, mul_zero]
    · rw [hX u h, zero_mul]
  have hedge : ∀ u u', t.supp n u → t.supp n u' → t.mat u u' ≠ 0 → X u * G u' = X u' * G u :=
    fun u u' hu hu' hM => quad_edge t.mat (spiderMat_comm _ _)
      (fun u v => spiderMat_offdiag _ _ u v) G X h1 h2 h3 h0 u u' hM (hpos u hu).ne'
      (hpos u' hu').ne'
  have hc := t.eq_of_supp n X G (fun v hv => (hpos v hv).ne') hedge
  by_cases hv : t.supp n v
  · have ev := hc v hv
    have ew := hc w hw
    refine mul_left_cancel₀ (hpos none trivial).ne' ?_
    linear_combination G w * ev - G v * ew
  · rw [hX v hv, hzero v hv]
    ring

/-- Under `(1b)` the chain `A` is not empty. -/
theorem A_length_pos_of (hx : 1 ≤ t.x) (hN2 : t.x < chainDet t.A) : 0 < t.A.length := by
  rcases h : t.A with _ | ⟨b, l⟩
  · rw [h, chainDet_nil] at hN2; omega
  · simp

/-- The support of `G` in Theorem 4.9 is `𝖲 = supp (|B| + 1)`. -/
theorem supp_one_G (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 1)
    (hN2 : t.x < chainDet t.A) (hA0 : 0 < t.A.length) :
    (∀ v, t.supp (t.B.length + 1) v →
      0 < (dualVec t.mat (t.vA ⟨0, hA0⟩) + chainDet t.C • dualVec t.mat t.vD) v) ∧
    (∀ v, ¬ t.supp (t.B.length + 1) v →
      (dualVec t.mat (t.vA ⟨0, hA0⟩) + chainDet t.C • dualVec t.mat t.vD) v = 0) := by
  have hsup := t.pencilOne_G_support hdet hT hA hB hC hL hx hN1 hN2 hA0
  dsimp only at hsup
  obtain ⟨hAz, hD, hH, hL₁, hc, hBp, hCp, hLp⟩ := hsup
  constructor
  · intro v hv
    rcases t.vtx_cases v with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact hc
    · exact hBp j
    · rw [hL₁]; norm_num
    · rw [supp_vA] at hv; omega
    · exact hCp j
    · exact hLp j
    · exact absurd hv (t.not_supp_vD _)
    · exact absurd hv (t.not_supp_vH _ j)
  · intro v hv
    rcases t.vtx_cases v with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact absurd trivial hv
    · exact absurd ((t.supp_vB _ j).2 (by omega)) hv
    · exact absurd ((t.supp_vL₁ _).2 (by omega)) hv
    · exact hAz j
    · exact absurd (t.supp_vC _ j) hv
    · exact absurd (t.supp_vL _ j) hv
    · exact hD
    · exact hH j

/-! ### Lemma 4.2 -/

/-- Lemma 4.2 for `𝖲`: the intersection form is negative semidefinite on the divisors
supported on `𝖲`. -/
theorem semidefinite_one (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 1)
    (hN2 : t.x < chainDet t.A) (X : t.Vtx → ℤ)
    (hX : ∀ v, ¬ t.supp (t.B.length + 1) v → X v = 0) :
    0 ≤ X ⬝ᵥ (t.mat *ᵥ X) := by
  have hA0 := t.A_length_pos_of hx hN2
  obtain ⟨hpos, hzero⟩ := t.supp_one_G hdet hT hA hB hC hL hx hN1 hN2 hA0
  exact t.semidef_of _ _ _ _ (t.neg_mat_mulVec_G hdet _ _) hpos hzero
    (by rw [supp_vA]; omega) X hX

/-- Lemma 4.2 for `𝖲`: a divisor `X` supported on `𝖲` with `X · E = 0` for every
component `E` of `𝖲` is `X(L̃₁) G`, where `G = w₁^* + d̃₂ D̃^*` (whose coefficient at `L̃₁` is
`1`). -/
theorem kernel_one (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 1)
    (hN2 : t.x < chainDet t.A) (hA0 : 0 < t.A.length) (X : t.Vtx → ℤ)
    (hX : ∀ v, ¬ t.supp (t.B.length + 1) v → X v = 0)
    (hker : ∀ v, t.supp (t.B.length + 1) v → (t.mat *ᵥ X) v = 0) :
    X = X t.vL₁ • (dualVec t.mat (t.vA ⟨0, hA0⟩) + chainDet t.C • dualVec t.mat t.vD) := by
  obtain ⟨hpos, hzero⟩ := t.supp_one_G hdet hT hA hB hC hL hx hN1 hN2 hA0
  have hL₁ := (t.pencilOne_G_support hdet hT hA hB hC hL hx hN1 hN2 hA0).2.2.2.1
  funext v
  have h := t.kernel_of _ _ _ _ (t.neg_mat_mulVec_G hdet _ _) hpos hzero
    (by rw [supp_vA]; omega) X hX hker t.vL₁ ((t.supp_vL₁ _).2 (by omega)) v
  rw [hL₁, mul_one] at h
  rw [Pi.smul_apply, smul_eq_mul, h]

/-- The support of `G` in Theorem 4.11 is `𝖲⁺ = supp (|B| + 2)`, and `G(L̃₁) = 2`. Unlike
`pencilTwo_G_support`, this does not need `x ≥ 1` or `d̃₂ ≥ 2`. -/
theorem supp_two_G (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1) (hA : ∀ b ∈ t.A, 2 ≤ b)
    (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b) (hL : ∀ b ∈ t.L, 2 ≤ b)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) :
    (∀ v, t.supp (t.B.length + 2) v →
      0 < (dualVec t.mat (t.vA ⟨1, by simp [hAeq]⟩) + chainDet t.C • dualVec t.mat t.vD) v) ∧
    (∀ v, ¬ t.supp (t.B.length + 2) v →
      (dualVec t.mat (t.vA ⟨1, by simp [hAeq]⟩) + chainDet t.C • dualVec t.mat t.vD) v = 0) ∧
    (dualVec t.mat (t.vA ⟨1, by simp [hAeq]⟩) + chainDet t.C • dualVec t.mat t.vD) t.vL₁ = 2 := by
  rw [t.pencilTwo_G bU A₃ hAeq hdet hT hA hN1 hN2]
  have hF1 := t.chainDet_head_two bU A₃ hAeq hT hA hN1 hN2
  have hS := one_le_chainDet hL
  have hD := one_le_chainDet hC
  have hlen : t.A.length = A₃.length + 2 := by simp [hAeq]
  refine ⟨fun v hv => ?_, fun v hv => ?_, by rw [vL₁, gCoeff_arm0]; simp⟩
  · rcases t.vtx_cases v with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · simp only [gCoeff]
      positivity
    · have hi := j.isLt
      have h : (j : ℕ) < (t.B ++ [t.b₁, 2]).length := by
        rw [List.length_append]; exact Nat.lt_add_right _ hi
      rw [vB, gCoeff_arm0, ite_eq_left h, List.drop_append_of_le_length hi]
      refine chainDet_drop_append_pos (by simp) hB ?_ _ hi
      rw [hF1]
      positivity
    · rw [vL₁, gCoeff_arm0]
      simp
    · rw [supp_vA] at hv
      have hj0 : (j : ℕ) = 0 := by omega
      rw [vA, gCoeff_arm0]
      simp only [hj0, add_zero]
      rw [ite_eq_left (by simp), List.drop_eq_nil_of_le (by simp)]
      simp
    · rw [vC, gCoeff_arm1]
      have := one_le_chainDet fun b hb => hC b (List.mem_of_mem_drop (i := j + 1) hb)
      positivity
    · rw [vL, gCoeff_arm2, ite_eq_left j.isLt]
      have := one_le_chainDet fun b hb => hL b (List.mem_of_mem_drop (i := j + 1) hb)
      positivity
    · exact absurd hv (t.not_supp_vD _)
    · exact absurd hv (t.not_supp_vH _ j)
  · rcases t.vtx_cases v with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact absurd trivial hv
    · exact absurd ((t.supp_vB _ j).2 (by omega)) hv
    · exact absurd ((t.supp_vL₁ _).2 (by omega)) hv
    · rw [supp_vA] at hv
      rw [vA, gCoeff_arm0]
      simp
      omega
    · exact absurd (t.supp_vC _ j) hv
    · exact absurd (t.supp_vL _ j) hv
    · rw [vD, gCoeff_arm2]
      simp
    · rw [vH, gCoeff_arm2]
      simp
      omega

/-- Lemma 4.2 for `𝖲⁺`: the intersection form is negative semidefinite on the divisors
supported on `𝖲⁺`. -/
theorem semidefinite_two (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1) (hA : ∀ b ∈ t.A, 2 ≤ b)
    (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b) (hL : ∀ b ∈ t.L, 2 ≤ b)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) (X : t.Vtx → ℤ)
    (hX : ∀ v, ¬ t.supp (t.B.length + 2) v → X v = 0) :
    0 ≤ X ⬝ᵥ (t.mat *ᵥ X) := by
  obtain ⟨hpos, hzero, -⟩ := t.supp_two_G bU A₃ hAeq hdet hT hA hB hC hL hN1 hN2
  exact t.semidef_of _ _ _ _ (t.neg_mat_mulVec_G hdet _ _) hpos hzero
    (by rw [supp_vA]; simp) X hX

/-- Lemma 4.2 for `𝖲⁺`: a divisor `X` supported on `𝖲⁺` with `X · E = 0` for every
component `E` of `𝖲⁺` satisfies `2 X = X(L̃₁) G`, where `G = w₂^* + d̃₂ D̃^*` (whose coefficient at
`L̃₁` is `2`). -/
theorem kernel_two (bU : ℤ) (A₃ : List ℤ) (hAeq : t.A = 2 :: bU :: A₃)
    (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1) (hA : ∀ b ∈ t.A, 2 ≤ b)
    (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b) (hL : ∀ b ∈ t.L, 2 ≤ b)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 2)
    (hN2 : chainDet A₃ = t.x) (X : t.Vtx → ℤ)
    (hX : ∀ v, ¬ t.supp (t.B.length + 2) v → X v = 0)
    (hker : ∀ v, t.supp (t.B.length + 2) v → (t.mat *ᵥ X) v = 0) :
    (2 : ℤ) • X =
      X t.vL₁ • (dualVec t.mat (t.vA ⟨1, by simp [hAeq]⟩) + chainDet t.C • dualVec t.mat t.vD) := by
  obtain ⟨hpos, hzero, hL₁⟩ := t.supp_two_G bU A₃ hAeq hdet hT hA hB hC hL hN1 hN2
  funext v
  have h := t.kernel_of _ _ _ _ (t.neg_mat_mulVec_G hdet _ _) hpos hzero
    (by rw [supp_vA]; simp) X hX hker t.vL₁ ((t.supp_vL₁ _).2 (by omega)) v
  rw [hL₁] at h
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← h]
  ring

/-! ### Restriction to the support -/

/-- On `𝖲`, the column of the matrix at `w₁` (the vertex `|B| + 1` of the arm `B, L̃₁, A`) is `-1`
at `L̃₁` and `0` elsewhere. -/
theorem mat_vL₁_next (h : t.B.length + 1 < (t.arm 0).length) (v : t.Vtx)
    (hv : t.supp (t.B.length + 1) v) :
    t.mat v (some ⟨0, ⟨t.B.length + 1, h⟩⟩) = if v = t.vL₁ then -1 else 0 := by
  rcases v with _ | ⟨i, ⟨j, hj⟩⟩
  · simp [mat, spiderMat, vL₁]
  · fin_cases i
    · simp [supp] at hv
      by_cases hjB : j = t.B.length
      · subst hjB; simp [mat, spiderMat, vL₁]
      · simp [mat, spiderMat, vL₁, hjB]; omega
    · simp [mat, spiderMat, vL₁]
    · simp [mat, spiderMat, vL₁]

/-- On `supp n`, the equations of the restriction of `P` to `supp n` differ from those of `P` only
by the contributions of the two outside neighbours of `supp n` (`neighbour`). -/
theorem mulVec_restrict (n : ℕ) [DecidablePred (t.supp n)] (hn : 1 ≤ n)
    (hn' : n < (t.arm 0).length) (P : t.Vtx → ℤ) (v : t.Vtx) (hv : t.supp n v) :
    (t.mat *ᵥ fun w => if t.supp n w then P w else 0) v =
      (t.mat *ᵥ P) v - t.mat v (some ⟨0, ⟨n, hn'⟩⟩) * P (some ⟨0, ⟨n, hn'⟩⟩) -
        t.mat v t.vD * P t.vD := by
  have hUD : (some ⟨0, ⟨n, hn'⟩⟩ : t.Vtx) ≠ t.vD := by simp [vD]
  have hUs : ¬ t.supp n (some ⟨0, ⟨n, hn'⟩⟩) := by simp [supp]
  have key : (t.mat *ᵥ P) v - (t.mat *ᵥ fun w => if t.supp n w then P w else 0) v =
      ∑ w, t.mat v w * (if t.supp n w then 0 else P w) := by
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_eq_add _ _ hUD (fun w _ hw => ?_) (by simp) (by simp), ite_eq_right hUs,
    ite_eq_right (t.not_supp_vD n)] at key
  · linarith
  · by_cases hs : t.supp n w
    · simp [hs]
    · have : t.mat v w = 0 := by
        by_contra hne
        rcases t.neighbour n hn hn' v w hv hs hne with h | h
        exacts [hw.1 h, hw.2 h]
      simp [this]

end ReducedTree

end PlaneJacobian.Orevkov
