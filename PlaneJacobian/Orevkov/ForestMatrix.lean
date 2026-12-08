module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PlaneJacobian.Orevkov.Forest

/-!
# The determinant of a forest is the determinant of its matrix

`Forest.det` is defined in `PlaneJacobian.Orevkov.Forest` by the vertex formula. This file defines
minus the intersection matrix of the forest of curves, `Forest.mat`, and proves that its
determinant is `Forest.det`. Together with `Forest.det_cons` this is the vertex formula for
matrices, item (a) of the determinant lemma (`lem:det` in paper I,
`paper/orevkov-boundary/determinants.tex`).

The vertices of a forest are indexed by a type defined by recursion: the vertices of
`cons b ch sib` are the root of the first tree, the vertices of `ch` and the vertices of `sib`.
The matrix has the weights `b` on the diagonal (the curve has self-intersection `-b`), the entry
`-1` for two vertices that are joined by an edge (the curves meet in one point), that is, a
vertex and the root of one of the trees below it, and `0` elsewhere.

## Main definitions

* `Forest.Vert f`: the vertices of `f`.
* `Forest.mat f`: minus the intersection matrix of `f`.

## Main results

* `Forest.det_mat`: `(mat f).det = f.det`.
* `Forest.det_mat_tree`: for the tree with root of weight `b` and branches `f`, the determinant of
  the matrix is `treeDet b f`.
* `Forest.rootRow_adjugate`: `f.del` is the sum of the entries of the adjugate of `mat f` at the
  pairs of roots of trees of `f`.
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

/-! ### Bordered and block diagonal matrices over a commutative ring

The Schur complement lemmas of Mathlib need the block to be invertible; the matrices of trees
need not be. The two facts below are first proved when the determinant is a non-zero-divisor (by
multiplying with an explicit matrix and cancelling), then in general by the argument of
`Matrix.adjugate_mul_distrib`: replace `A` by `X • 1 + A` over `R[X]`, whose determinant is monic,
and set `X = 0`. -/

section Bordered

open Polynomial

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- `det_bordered` when `det A` is a non-zero-divisor. -/
theorem det_bordered_of_isLeftRegular (b : R) (r c : n → R) (A : Matrix n n R)
    (hA : IsLeftRegular A.det) :
    (fromBlocks (of fun _ _ => b) (of fun _ => r) (of fun v _ => c v) A :
      Matrix (Unit ⊕ n) (Unit ⊕ n) R).det = b * A.det - r ⬝ᵥ (A.adjugate *ᵥ c) := by
  set M : Matrix (Unit ⊕ n) (Unit ⊕ n) R :=
    fromBlocks (of fun _ _ => b) (of fun _ => r) (of fun v _ => c v) A
  set N : Matrix (Unit ⊕ n) (Unit ⊕ n) R :=
    fromBlocks (of fun _ _ => A.det) (of fun _ => -(r ᵥ* A.adjugate)) 0 1
  have hNM : N * M = fromBlocks (of fun _ _ => A.det * b - r ⬝ᵥ (A.adjugate *ᵥ c)) 0
      (of fun v _ => c v) A := by
    simp only [N, M, fromBlocks_multiply]
    have key : (r ᵥ* A.adjugate) ᵥ* A = A.det • r := by
      rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
    congr 1
    · ext
      rw [dotProduct_mulVec]
      simp [Matrix.mul_apply, vecMul, dotProduct, sub_eq_add_neg]
    · ext i j
      have := congrFun key j
      simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      simp [Matrix.mul_apply, vecMul, dotProduct, this]
    · ext; simp
    · ext; simp
  have hN : N.det = A.det := by
    simp [N, det_fromBlocks_zero₂₁, det_unique]
  have h := congrArg Matrix.det hNM
  rw [det_mul, hN, det_fromBlocks_zero₁₂, det_unique (of fun _ _ => _)] at h
  apply hA
  simp only [of_apply] at h
  change A.det * M.det = A.det * _
  rw [h]
  ring

/-- The determinant of `X • 1 + A` over `R[X]` is monic, hence a non-zero-divisor. -/
theorem isLeftRegular_det_X_one_add_C (A : Matrix n n R) :
    IsLeftRegular ((X : R[X]) • (1 : Matrix n n R[X]) + A.map C).det :=
  (show Monic _ from leadingCoeff_det_X_one_add_C A).isRegular.left

/-- `X • 1 + A` is `A` at `X = 0`. -/
theorem evalRingHom_zero_mapMatrix_X_one_add_C (A : Matrix n n R) :
    (evalRingHom 0).mapMatrix ((X : R[X]) • (1 : Matrix n n R[X]) + A.map C) = A := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The determinant of `A` bordered by a corner `b`, a row `r` and a column `c`. -/
theorem det_bordered (b : R) (r c : n → R) (A : Matrix n n R) :
    (fromBlocks (of fun _ _ => b) (of fun _ => r) (of fun v _ => c v) A :
      Matrix (Unit ⊕ n) (Unit ⊕ n) R).det = b * A.det - r ⬝ᵥ (A.adjugate *ᵥ c) := by
  set A' : Matrix n n R[X] := (X : R[X]) • (1 : Matrix n n R[X]) + A.map C
  have h := congrArg (evalRingHom (0 : R))
    (det_bordered_of_isLeftRegular (C b) (C ∘ r) (C ∘ c) A' (isLeftRegular_det_X_one_add_C A))
  have hA : (evalRingHom 0).mapMatrix A' = A := evalRingHom_zero_mapMatrix_X_one_add_C A
  rw [RingHom.map_det, map_sub, map_mul, RingHom.map_det, hA, RingHom.map_dotProduct] at h
  convert h using 2
  · rw [RingHom.mapMatrix_apply, fromBlocks_map]
    congr 1
    · ext; simp
    · ext; simp
    · ext; simp
    · exact hA.symm
  · simp
  · congr 1
    · ext; simp
    · ext i
      rw [Function.comp_apply, RingHom.map_mulVec, ← RingHom.mapMatrix_apply,
        RingHom.map_adjugate, hA]
      congr 1
      ext; simp

/-- The entry of the adjugate of a bordered matrix at the corner is `det A`. -/
theorem adjugate_bordered_inl (b : R) (r c : n → R) (A : Matrix n n R) :
    (fromBlocks (of fun _ _ => b) (of fun _ => r) (of fun v _ => c v) A :
      Matrix (Unit ⊕ n) (Unit ⊕ n) R).adjugate (Sum.inl ()) (Sum.inl ()) = A.det := by
  rw [adjugate_apply]
  have : (fromBlocks (of fun _ _ => b) (of fun _ => r) (of fun v _ => c v) A :
      Matrix (Unit ⊕ n) (Unit ⊕ n) R).updateRow (Sum.inl ()) (Pi.single (Sum.inl ()) 1) =
      fromBlocks (of fun _ _ => 1) 0 (of fun v _ => c v) A := by
    ext (i | i) (j | j) <;> simp [updateRow_apply]
  rw [this, det_fromBlocks_zero₁₂, det_unique (of fun _ _ => _)]
  simp

/-- `adjugate_fromBlocks_zero` when `det A` and `det D` are non-zero-divisors. -/
theorem adjugate_fromBlocks_zero_of_isLeftRegular (A : Matrix m m R) (D : Matrix n n R)
    (hA : IsLeftRegular A.det) (hD : IsLeftRegular D.det) :
    (fromBlocks A 0 0 D).adjugate = fromBlocks (D.det • A.adjugate) 0 0 (A.det • D.adjugate) := by
  have hM : IsLeftRegular (fromBlocks A 0 0 D).det := by
    rw [det_fromBlocks_zero₂₁]
    exact hA.mul hD
  apply (isRegular_of_isLeftRegular_det hM).left
  simp only
  rw [mul_adjugate, fromBlocks_multiply, det_fromBlocks_zero₂₁]
  simp [Matrix.mul_smul, mul_adjugate, smul_smul, ← fromBlocks_one, fromBlocks_smul, mul_comm]

/-- The adjugate of a block diagonal matrix. -/
theorem adjugate_fromBlocks_zero (A : Matrix m m R) (D : Matrix n n R) :
    (fromBlocks A 0 0 D).adjugate = fromBlocks (D.det • A.adjugate) 0 0 (A.det • D.adjugate) := by
  have h := congrArg (evalRingHom (0 : R)).mapMatrix
    (adjugate_fromBlocks_zero_of_isLeftRegular _ _ (isLeftRegular_det_X_one_add_C A)
      (isLeftRegular_det_X_one_add_C D))
  set A' : Matrix m m R[X] := (X : R[X]) • (1 : Matrix m m R[X]) + A.map C
  set D' : Matrix n n R[X] := (X : R[X]) • (1 : Matrix n n R[X]) + D.map C
  have hA : (evalRingHom 0).mapMatrix A' = A := evalRingHom_zero_mapMatrix_X_one_add_C A
  have hD : (evalRingHom 0).mapMatrix D' = D := evalRingHom_zero_mapMatrix_X_one_add_C D
  have hM : (evalRingHom 0).mapMatrix (fromBlocks A' 0 0 D') = fromBlocks A 0 0 D := by
    rw [RingHom.mapMatrix_apply, fromBlocks_map, ← RingHom.mapMatrix_apply, hA,
      ← RingHom.mapMatrix_apply, hD]
    simp
  have hadjA : (evalRingHom 0).mapMatrix (adjugate A') = adjugate A := by
    rw [RingHom.map_adjugate, hA]
  have hadjD : (evalRingHom 0).mapMatrix (adjugate D') = adjugate D := by
    rw [RingHom.map_adjugate, hD]
  rw [RingHom.map_adjugate, hM] at h
  rw [h]
  ext (i | i) (j | j)
  · rw [RingHom.mapMatrix_apply, map_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₁,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, RingHom.map_det, hD]
    exact congrArg _ (congrFun₂ hadjA i j)
  · simp
  · simp
  · rw [RingHom.mapMatrix_apply, map_apply, fromBlocks_apply₂₂, fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, RingHom.map_det, hA]
    exact congrArg _ (congrFun₂ hadjD i j)

omit [DecidableEq m] [DecidableEq n] in
/-- A quadratic form `v ⬝ᵥ N *ᵥ v` does not change when the indices are renamed. -/
theorem dotProduct_mulVec_submatrix (e : m ≃ n) (N : Matrix n n R) (v : n → R) :
    (v ∘ e) ⬝ᵥ (N.submatrix e e *ᵥ (v ∘ e)) = v ⬝ᵥ (N *ᵥ v) := by
  rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  exact dotProduct_comp_equiv_symm .. |>.symm.trans (by simp)

end Bordered

namespace Forest

/-- The vertices of a forest: for `cons b ch sib`, the root of the first tree, then the vertices
of `ch`, then the vertices of `sib`. -/
def Vert : Forest → Type
  | nil => Empty
  | cons _ ch sib => Unit ⊕ Vert ch ⊕ Vert sib

instance instFintypeVert : (f : Forest) → Fintype (Vert f)
  | nil => inferInstanceAs (Fintype Empty)
  | cons _ ch sib =>
    haveI := instFintypeVert ch
    haveI := instFintypeVert sib
    inferInstanceAs (Fintype (Unit ⊕ Vert ch ⊕ Vert sib))

instance instDecidableEqVert : (f : Forest) → DecidableEq (Vert f)
  | nil => inferInstanceAs (DecidableEq Empty)
  | cons _ ch sib =>
    haveI := instDecidableEqVert ch
    haveI := instDecidableEqVert sib
    inferInstanceAs (DecidableEq (Unit ⊕ Vert ch ⊕ Vert sib))

/-- The vector with `-1` at the roots of the trees of the forest and `0` at the other vertices:
the entries of the matrix between a curve and the trees attached to it. -/
def rootRow : (f : Forest) → Vert f → ℤ
  | nil => fun v => nomatch v
  | cons _ _ sib => Sum.elim (fun _ => -1) (Sum.elim (fun _ => 0) (rootRow sib))

/-- Minus the intersection matrix of the forest. -/
def mat : (f : Forest) → Matrix (Vert f) (Vert f) ℤ
  | nil => fun v => nomatch v
  | cons b ch sib =>
    Matrix.fromBlocks (fun _ _ => b) (fun _ => Sum.elim (rootRow ch) (fun _ => 0))
      (fun v _ => Sum.elim (rootRow ch) (fun _ => 0) v)
      (Matrix.fromBlocks (mat ch) 0 0 (mat sib))

/-- The vertices of `cons b ch sib`, regrouped as the vertices of the first tree, then those of
`sib`. -/
def consEquiv (b : ℤ) (ch sib : Forest) : (Unit ⊕ Vert ch) ⊕ Vert sib ≃ Vert (cons b ch sib) :=
  Equiv.sumAssoc _ _ _

/-- After regrouping the vertices, the matrix of `cons b ch sib` is block diagonal: the matrix of
the first tree (`mat ch` bordered by the root) and `mat sib`. -/
theorem mat_cons_submatrix (b : ℤ) (ch sib : Forest) :
    (mat (cons b ch sib)).submatrix (consEquiv b ch sib) (consEquiv b ch sib) =
      fromBlocks (fromBlocks (of fun _ _ => b) (of fun _ => rootRow ch)
        (of fun v _ => rootRow ch v) (mat ch)) 0 0 (mat sib) := by
  ext ((u | i) | i) ((u | j) | j) <;> rfl

/-- `rootRow` after regrouping the vertices as in `mat_cons_submatrix`. -/
theorem rootRow_cons_comp (b : ℤ) (ch sib : Forest) :
    rootRow (cons b ch sib) ∘ consEquiv b ch sib =
      Sum.elim (Sum.elim (fun _ => -1) 0) (rootRow sib) := by
  ext ((u | i) | i) <;> rfl

/-- `det_mat` and `rootRow_adjugate` together, by induction on the forest. -/
theorem det_mat_and_rootRow_adjugate (f : Forest) :
    (mat f).det = f.det ∧ rootRow f ⬝ᵥ (mat f).adjugate *ᵥ rootRow f = f.del := by
  induction f with
  | nil =>
    have : IsEmpty (Vert nil) := inferInstanceAs (IsEmpty Empty)
    exact ⟨det_isEmpty, by simp⟩
  | cons b ch sib ihc ihs =>
    set e := consEquiv b ch sib
    have hT : (fromBlocks (of fun _ _ => b) (of fun _ => rootRow ch) (of fun v _ => rootRow ch v)
        (mat ch) : Matrix (Unit ⊕ Vert ch) (Unit ⊕ Vert ch) ℤ).det = treeDet b ch := by
      rw [det_bordered, ihc.1, ihc.2]
      rfl
    have hsub := mat_cons_submatrix b ch sib
    constructor
    · rw [← det_submatrix_equiv_self e, hsub, det_fromBlocks_zero₂₁, hT, ihs.1, det_cons]
    · rw [← dotProduct_mulVec_submatrix e, ← adjugate_submatrix_equiv_self, hsub,
        rootRow_cons_comp, adjugate_fromBlocks_zero, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      have hcorner (P : Matrix (Unit ⊕ Vert ch) (Unit ⊕ Vert ch) ℤ) :
          Sum.elim (fun _ => -1) 0 ⬝ᵥ (P *ᵥ Sum.elim (fun _ => -1) 0) =
            P (Sum.inl ()) (Sum.inl ()) := by
        simp [dotProduct, mulVec, Fintype.sum_sum_type]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero,
        smul_mulVec, dotProduct_smul, smul_eq_mul, hcorner,
        adjugate_bordered_inl, ihc.1, ihs.1, ihs.2, hT, del_cons]
      ring

/-- The determinant defined by the vertex formula is the determinant of minus the intersection
matrix. -/
theorem det_mat (f : Forest) : (mat f).det = f.det := by
  exact (det_mat_and_rootRow_adjugate f).1

/-- `del` in terms of the matrix: the sum of the entries of the adjugate at the pairs of roots of
trees of the forest. -/
theorem rootRow_adjugate (f : Forest) :
    rootRow f ⬝ᵥ (mat f).adjugate *ᵥ rootRow f = f.del := by
  exact (det_mat_and_rootRow_adjugate f).2

/-- The determinant of the matrix of the tree whose root has weight `b` and whose branches are the
trees of `f`. -/
theorem det_mat_tree (b : ℤ) (f : Forest) : (mat (cons b f nil)).det = treeDet b f := by
  rw [det_mat, det_cons, det_nil, mul_one]

end Forest

end PlaneJacobian.Orevkov
