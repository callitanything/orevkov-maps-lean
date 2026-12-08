module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Determinants of linear chains

A linear chain of smooth rational curves with self-intersections `-b₁, …, -bᵣ` has the
intersection matrix with diagonal `-bᵢ` and entries `1` next to the diagonal. Its *determinant*,
in the convention of [Orevkov, *Counterexamples to the "Jacobian conjecture at infinity"*, §1], is
the determinant of minus this matrix. It is the continuant of `b₁, …, bᵣ`; here it is defined by
the recurrence (`chainDet`) and shown to be the determinant of the matrix (`det_chainMatrix`).

The file proves the facts about chains that the papers use: the items of the determinant lemma
(`lem:det` in paper I, `paper/orevkov-boundary/determinants.tex`) for chains, namely the splitting
formula at an edge, the invariance under blow-ups, and the inequalities and the uniqueness for
chains with all `bᵢ ≥ 2`; the invariance under reversal; and the recurrence for the multiplicities
of the pull-back of a curve through the end (`lem:multiplicity` in paper IV,
`paper/boundary-pencil/recap.tex`).

## Main definitions

* `chainDet l`: the determinant of the chain with weights `l`.
* `chainMatrix l`: minus the intersection matrix of the chain.

## Main results

* `det_chainMatrix`: `(chainMatrix l).det = chainDet l`.
* `chainDet_append`: the edge formula on a chain.
* `chainDet_reverse`: reversing the chain does not change the determinant.
* `chainDet_blowUp_end`, `chainDet_blowUp_edge`: invariance under blow-ups.
* `chainDet_tail_lt`, `one_le_chainDet`, `chainDet_eq_one_iff`: chains with all weights `≥ 2`.
* `chain_ext_of_chainDet`: such a chain is determined by its determinant and the determinant of
  its tail.
* `isCoprime_chainDet_tail`: the determinant of a chain is prime to that of its tail.

## Implementation notes

The statements about concatenation (`chainDet_append`, `chainDet_concat`, the blow-ups) are proved
through the transfer matrices `chainStep b = !![b, -1; 1, 0]`, whose product along the chain
(`chainProd`) has first column `(chainDet l, tailDet l)`. `det_chainMatrix` goes through
`triMatrix`, the same matrix indexed by `Fin n`, where the induction on the size is easier to set
up.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

/-- The determinant of the linear chain with self-intersections `-b₁, …, -bᵣ`, where
`l = [b₁, …, bᵣ]`: the determinant of minus the intersection matrix. -/
def chainDet : List ℤ → ℤ
  | [] => 1
  | [b] => b
  | b :: c :: l => b * chainDet (c :: l) - chainDet l

@[simp] theorem chainDet_nil : chainDet [] = 1 := rfl

@[simp] theorem chainDet_singleton (b : ℤ) : chainDet [b] = b := rfl

/-- The recurrence along the first vertex. For an empty tail it fails (`chainDet [b] = b`), which
is why the statements below ask for non-empty chains where they cut one. -/
theorem chainDet_cons_cons (b c : ℤ) (l : List ℤ) :
    chainDet (b :: c :: l) = b * chainDet (c :: l) - chainDet l := rfl

/-- The determinant of the tail, with the convention that the tail of the empty chain has
determinant `0` (not `chainDet [].tail = 1`): with it the recurrence `chainDet_cons` holds for
every chain, and `0 ≤ tailDet l < chainDet l` for chains with all weights `≥ 2`. -/
def tailDet : List ℤ → ℤ
  | [] => 0
  | _ :: l => chainDet l

@[simp] theorem tailDet_nil : tailDet [] = 0 := rfl

@[simp] theorem tailDet_cons (b : ℤ) (l : List ℤ) : tailDet (b :: l) = chainDet l := rfl

theorem tailDet_of_ne_nil {l : List ℤ} (h : l ≠ []) : tailDet l = chainDet l.tail := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- The recurrence along the first vertex, for every tail. -/
theorem chainDet_cons (b : ℤ) (l : List ℤ) : chainDet (b :: l) = b * chainDet l - tailDet l := by
  cases l with
  | nil => simp
  | cons c l => rfl

/-! ### Transfer matrices

The vector `(chainDet l, tailDet l)` is obtained from `(1, 0)` by the product of the matrices
`!![b, -1; 1, 0]` over the weights; the product turns concatenation of chains into
multiplication, which gives the edge formula, the recurrence along the last vertex and the
invariance under blow-ups at once. -/

/-- The transfer matrix of a vertex of weight `b`. -/
def chainStep (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![b, -1; 1, 0]

/-- The product of the transfer matrices along the chain. -/
def chainProd (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ := (l.map chainStep).prod

@[simp] theorem chainProd_nil : chainProd [] = 1 := rfl

theorem chainProd_cons (b : ℤ) (l : List ℤ) : chainProd (b :: l) = chainStep b * chainProd l := by
  simp [chainProd]

theorem chainProd_append (l₁ l₂ : List ℤ) :
    chainProd (l₁ ++ l₂) = chainProd l₁ * chainProd l₂ := by
  simp [chainProd]

/-- The first column of the product is `(chainDet l, tailDet l)`. -/
theorem chainProd_col_zero (l : List ℤ) :
    chainProd l 0 0 = chainDet l ∧ chainProd l 1 0 = tailDet l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [chainProd_cons, chainDet_cons, tailDet_cons, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, ih.1, ih.2]
    simp [chainStep]
    ring

theorem chainProd_zero_zero (l : List ℤ) : chainProd l 0 0 = chainDet l :=
  (chainProd_col_zero l).1

theorem chainProd_one_zero (l : List ℤ) : chainProd l 1 0 = tailDet l :=
  (chainProd_col_zero l).2

theorem chainProd_concat_zero_one (l : List ℤ) (b : ℤ) :
    chainProd (l ++ [b]) 0 1 = -chainDet l := by
  rw [chainProd_append, Matrix.mul_apply, Fin.sum_univ_two, ← chainProd_zero_zero]
  simp [chainProd, chainStep]

theorem chainProd_zero_one {l : List ℤ} (h : l ≠ []) : chainProd l 0 1 = -chainDet l.dropLast := by
  conv_lhs => rw [← List.dropLast_append_getLast h]
  exact chainProd_concat_zero_one _ _

/-- The determinant of a concatenation depends on the second chain only through the first column
of its transfer matrix. -/
theorem chainDet_append_eq_mul (l₁ l₂ : List ℤ) :
    chainDet (l₁ ++ l₂) = chainProd l₁ 0 0 * chainDet l₂ + chainProd l₁ 0 1 * tailDet l₂ := by
  rw [← chainProd_zero_zero, chainProd_append, Matrix.mul_apply, Fin.sum_univ_two,
    chainProd_zero_zero, chainProd_zero_zero, chainProd_one_zero]

/-- Minus the intersection matrix of the chain: `bᵢ` on the diagonal, `-1` next to it. -/
def chainMatrix (l : List ℤ) : Matrix (Fin l.length) (Fin l.length) ℤ :=
  Matrix.of fun i j =>
    if i = j then l.get i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

/-- The matrix `chainMatrix` for weights given by a function on `Fin n`; the induction on the size
is easier to state for it than for lists. -/
def triMatrix {n : ℕ} (f : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then f i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

theorem triMatrix_submatrix_succ {n : ℕ} (f : Fin (n + 1) → ℤ) :
    (triMatrix f).submatrix Fin.succ Fin.succ = triMatrix (f ∘ Fin.succ) := by
  ext i j
  simp [triMatrix, Fin.succ_inj]

/-- Expanding along the first row, and then the second minor along its first column. -/
theorem det_triMatrix_succ_succ {n : ℕ} (f : Fin (n + 2) → ℤ) :
    (triMatrix f).det =
      f 0 * (triMatrix (f ∘ Fin.succ)).det - (triMatrix (f ∘ Fin.succ ∘ Fin.succ)).det := by
  have hB : ((triMatrix f).submatrix Fin.succ (Fin.succAbove 1)).det =
      -(triMatrix (f ∘ Fin.succ ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h2 : ((triMatrix f).submatrix Fin.succ (Fin.succAbove 1)).submatrix
        (Fin.succAbove 0) Fin.succ = triMatrix (f ∘ Fin.succ ∘ Fin.succ) := by
      ext i j
      simp [triMatrix, Fin.succAbove]
    rw [h2]
    simp [triMatrix, Fin.succAbove]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, hB, Fin.succAbove_zero, triMatrix_submatrix_succ]
  rw [Finset.sum_eq_zero fun i _ => by simp [triMatrix, (Fin.succ_ne_zero _).symm]]
  simp [triMatrix]
  ring

theorem det_triMatrix : ∀ l : List ℤ, (triMatrix l.get).det = chainDet l
  | [] => by simp
  | [b] => by simp [triMatrix]
  | b :: c :: t => by
    rw [chainDet_cons_cons, ← det_triMatrix (c :: t), ← det_triMatrix t]
    exact det_triMatrix_succ_succ (n := t.length) _

/-- `chainDet` is the determinant of minus the intersection matrix. -/
theorem det_chainMatrix (l : List ℤ) : (chainMatrix l).det = chainDet l :=
  det_triMatrix l

/-- The edge formula on a chain: cutting the chain between `l₁` and `l₂`. -/
theorem chainDet_append {l₁ l₂ : List ℤ} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    chainDet (l₁ ++ l₂) =
      chainDet l₁ * chainDet l₂ - chainDet l₁.dropLast * chainDet l₂.tail := by
  rw [chainDet_append_eq_mul, chainProd_zero_zero, chainProd_zero_one h₁, tailDet_of_ne_nil h₂]
  ring

/-- The recurrence along the last vertex. -/
theorem chainDet_concat {l : List ℤ} (h : l ≠ []) (b : ℤ) :
    chainDet (l ++ [b]) = b * chainDet l - chainDet l.dropLast := by
  rw [chainDet_append h (List.cons_ne_nil b [])]
  simp
  ring

/-- Reversing a chain does not change its determinant. -/
theorem chainDet_reverse : ∀ l : List ℤ, chainDet l.reverse = chainDet l
  | [] => rfl
  | [_] => rfl
  | b :: c :: t => by
    have hd : (c :: t).reverse.dropLast = t.reverse := by
      rw [List.reverse_cons, List.dropLast_concat]
    rw [List.reverse_cons, chainDet_concat (by simp), hd, chainDet_reverse (c :: t),
      chainDet_reverse t, chainDet_cons_cons]

/-- Blowing up a point of the last curve that lies on no other curve of the chain. -/
theorem chainDet_blowUp_end (l : List ℤ) (b : ℤ) :
    chainDet (l ++ [b + 1, 1]) = chainDet (l ++ [b]) := by
  rw [chainDet_append_eq_mul, chainDet_append_eq_mul]
  simp [chainDet_cons_cons]

/-- Blowing up the intersection point of two consecutive curves of the chain. -/
theorem chainDet_blowUp_edge (l₁ l₂ : List ℤ) (b c : ℤ) :
    chainDet (l₁ ++ [b + 1, 1, c + 1] ++ l₂) = chainDet (l₁ ++ [b, c] ++ l₂) := by
  have h : chainProd [b + 1, 1, c + 1] = chainProd [b, c] := by
    simp only [chainProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      chainStep]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [← chainProd_zero_zero, ← chainProd_zero_zero, chainProd_append, chainProd_append,
    chainProd_append, chainProd_append, h]

/-- The determinants of a chain and of its tail are coprime. -/
theorem isCoprime_chainDet_tail (b : ℤ) (l : List ℤ) :
    IsCoprime (chainDet (b :: l)) (chainDet l) := by
  induction l generalizing b with
  | nil => exact isCoprime_one_right
  | cons c l ih =>
    obtain ⟨u, v, huv⟩ := ih c
    rw [chainDet_cons_cons]
    exact ⟨-v, u + v * b, by linear_combination huv⟩

/-- For a chain with all weights `≥ 2`, `0 ≤ tailDet l < chainDet l`. -/
theorem tailDet_bounds {l : List ℤ} (h : ∀ b ∈ l, 2 ≤ b) :
    0 ≤ tailDet l ∧ tailDet l < chainDet l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h0, h1⟩ := ih fun c hc => h c (List.mem_cons_of_mem b hc)
    have hb := h b List.mem_cons_self
    rw [tailDet_cons, chainDet_cons]
    constructor <;> nlinarith

/-- For a chain with all weights `≥ 2`, the determinant is at least `1`. -/
theorem one_le_chainDet {l : List ℤ} (h : ∀ b ∈ l, 2 ≤ b) : 1 ≤ chainDet l := by
  have := tailDet_bounds h
  omega

/-- For a chain with all weights `≥ 2`, the determinant of the tail is smaller. -/
theorem chainDet_tail_lt {b : ℤ} {l : List ℤ} (h : ∀ c ∈ b :: l, 2 ≤ c) :
    chainDet l < chainDet (b :: l) :=
  (tailDet_bounds h).2

/-- A chain with all weights `≥ 2` has determinant `1` only if it is empty. -/
theorem chainDet_eq_one_iff {l : List ℤ} (h : ∀ b ∈ l, 2 ≤ b) : chainDet l = 1 ↔ l = [] := by
  refine ⟨fun h1 => ?_, fun h1 => h1 ▸ chainDet_nil⟩
  cases l with
  | nil => rfl
  | cons b l =>
    have := chainDet_tail_lt h
    have := one_le_chainDet fun c hc => h c (List.mem_cons_of_mem b hc)
    omega

/-- A chain with all weights `≥ 2` is determined by its determinant and the determinant of its
tail. -/
theorem chain_ext_of_chainDet {l l' : List ℤ} (h : ∀ b ∈ l, 2 ≤ b) (h' : ∀ b ∈ l', 2 ≤ b)
    (hd : chainDet l = chainDet l') (ht : chainDet l.tail = chainDet l'.tail) : l = l' := by
  induction l generalizing l' with
  | nil =>
    exact ((chainDet_eq_one_iff h').1 (hd.symm.trans chainDet_nil)).symm
  | cons b t ih =>
    cases l' with
    | nil => exact absurd ((chainDet_eq_one_iff h).1 hd) (List.cons_ne_nil b t)
    | cons c t' =>
      have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx => h x (List.mem_cons_of_mem b hx)
      have ht2' : ∀ x ∈ t', 2 ≤ x := fun x hx => h' x (List.mem_cons_of_mem c hx)
      simp only [List.tail_cons] at ht
      have hb := tailDet_bounds ht2
      have hc := tailDet_bounds ht2'
      rw [chainDet_cons, chainDet_cons, ht] at hd
      rw [ht] at hb
      -- `b` and `c` are both determined by `chainDet t` and the remainder in `[0, chainDet t)`.
      have hbc : b = c := by
        rcases lt_trichotomy b c with hlt | heq | hgt
        · nlinarith
        · exact heq
        · nlinarith
      subst hbc
      have hr : tailDet t = tailDet t' := by linarith
      by_cases h0 : t = []
      · subst h0
        have : t' = [] := (chainDet_eq_one_iff ht2').1 (by simpa using ht.symm)
        rw [this]
      · have h0' : t' ≠ [] := by
          rintro rfl
          exact h0 ((chainDet_eq_one_iff ht2).1 (by simpa using ht))
        rw [tailDet_of_ne_nil h0, tailDet_of_ne_nil h0'] at hr
        rw [ih ht2 ht2' ht hr]

/-- The multiplicities `μᵢ = det[bᵢ₊₁, …, bᵣ]` satisfy `μᵢ₋₁ − bᵢ μᵢ + μᵢ₊₁ = 0` for `i < r`: this
is the recurrence for the coefficients of the pull-back of a curve that meets the first curve of a
chain contracted to a smooth point. At the last vertex the equation reads `μᵣ₋₁ − bᵣ μᵣ = 0`
(`chainDet_drop_last`). -/
theorem chainDet_drop_recurrence (l : List ℤ) (i : ℕ) (hi : i + 1 < l.length) :
    chainDet (l.drop i) - l[i] * chainDet (l.drop (i + 1)) + chainDet (l.drop (i + 2)) = 0 := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi, chainDet_cons_cons,
    ← List.drop_eq_getElem_cons hi]
  ring

/-- The equation `μᵣ₋₁ − bᵣ μᵣ = 0` at the last vertex. -/
theorem chainDet_drop_last (l : List ℤ) (i : ℕ) (hi : i + 1 = l.length) :
    chainDet (l.drop i) - l[i] * chainDet (l.drop (i + 1)) = 0 := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
  simp

end PlaneJacobian.Orevkov
