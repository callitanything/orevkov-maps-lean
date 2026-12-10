module

public import PlaneJacobian.Orevkov.ForestMatrix
public import PlaneJacobian.Orevkov.Reduced

/-!
# Relabelling the vertices of a forest

`Forest.mat` indexes the vertices of a forest by the recursive type `Forest.Vert`. Matrices written
out entry by entry (a chain indexed by `Fin n`, a spider indexed by a sigma type) are related to it
by `Forest.Models`: a bijection of the index types under which the matrix and the row of the roots
agree with those of the forest. Then the determinant and the sum of the adjugate entries at the
roots are `Forest.det` and `Forest.del` (`Forest.Models.det`, `Forest.Models.del`).

## Main results

* `Forest.Models.append`: the forest `append f g` is modelled by the block diagonal matrix.
* `Forest.models_ofChain`: the chain `ofChain l` is modelled by the tridiagonal matrix `chainMat l`.
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

/-- The tridiagonal matrix of the chain `l` (minus its intersection matrix), indexed by
`Fin l.length`, written with the same `if`s as `spiderMat`. -/
def chainMat (l : List ℤ) : Matrix (Fin l.length) (Fin l.length) ℤ :=
  Matrix.of fun j j' =>
    if (j : ℕ) = j' then l[j] else if (j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j then -1 else 0

/-- The row of the root of the chain `l`: `-1` at the first vertex, `0` elsewhere. -/
def chainRoot (l : List ℤ) : Fin l.length → ℤ := fun j => if (j : ℕ) = 0 then -1 else 0

namespace Forest

instance : IsEmpty (Vert nil) := inferInstanceAs (IsEmpty Empty)

/-- `M` and `r`, indexed by `ι`, are the matrix and the row of the roots of `F` after relabelling
the vertices by a bijection. -/
def Models (F : Forest) {ι : Type*} (A : Matrix ι ι ℤ) (r : ι → ℤ) : Prop :=
  ∃ e : ι ≃ F.Vert, A = (mat F).submatrix e e ∧ r = rootRow F ∘ e

namespace Models

variable {F : Forest} {ι κ : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {r : ι → ℤ}

/-- The determinant of a model is that of the forest. -/
theorem det (h : Models F A r) : A.det = F.det := by
  obtain ⟨e, rfl, rfl⟩ := h
  rw [det_submatrix_equiv_self, det_mat]

/-- The sum of the adjugate entries at the roots of a model is `del` of the forest. -/
theorem del (h : Models F A r) : r ⬝ᵥ (A.adjugate *ᵥ r) = F.del := by
  obtain ⟨e, rfl, rfl⟩ := h
  rw [adjugate_submatrix_equiv_self, dotProduct_mulVec_submatrix e, rootRow_adjugate]

omit [Fintype ι] [DecidableEq ι] in
/-- Relabelling a model by a bijection gives a model. -/
theorem reindex (h : Models F A r) (σ : κ ≃ ι) : Models F (A.submatrix σ σ) (r ∘ σ) := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨σ.trans e, by simp [submatrix_submatrix], rfl⟩

end Models

/-- The vertices of `append f g` are those of `f` and those of `g`. -/
def appendEquiv : (f g : Forest) → Vert f ⊕ Vert g ≃ Vert (append f g)
  | nil, g => Equiv.emptySum (Vert nil) (Vert g)
  | cons _ _ sib, g =>
    (Equiv.sumAssoc _ _ _).trans <| Equiv.sumCongr (Equiv.refl Unit) <|
      (Equiv.sumAssoc _ _ _).trans <| Equiv.sumCongr (Equiv.refl _) (appendEquiv sib g)

/-- Through `appendEquiv`, the matrix of `append f g` is block diagonal and its row of the roots
is that of `f` followed by that of `g`. -/
theorem mat_append_appendEquiv (f g : Forest) :
    (∀ x y, mat (append f g) (appendEquiv f g x) (appendEquiv f g y) =
      fromBlocks (mat f) 0 0 (mat g) x y) ∧
    ∀ x, rootRow (append f g) (appendEquiv f g x) = Sum.elim (rootRow f) (rootRow g) x := by
  induction f with
  | nil =>
    refine ⟨?_, ?_⟩
    · rintro (x | x) (y | y)
      · exact isEmptyElim x
      · exact isEmptyElim x
      · exact isEmptyElim y
      · rfl
    · rintro (x | x)
      · exact isEmptyElim x
      · rfl
  | cons b ch sib _ ih =>
    obtain ⟨ihm, ihr⟩ := ih
    refine ⟨?_, ?_⟩
    · rintro ((u | c | s) | y) ((u' | c' | s') | y')
      all_goals first
        | rfl
        | exact ihm (Sum.inl _) (Sum.inl _)
        | exact ihm (Sum.inl _) (Sum.inr _)
        | exact ihm (Sum.inr _) (Sum.inl _)
        | exact ihm (Sum.inr _) (Sum.inr _)
    · rintro ((u | c | s) | y)
      all_goals first
        | rfl
        | exact ihr (Sum.inl _)
        | exact ihr (Sum.inr _)

/-- `append f g` is modelled by the block diagonal matrix of models of `f` and `g`. -/
theorem Models.append {f g : Forest} {ι κ : Type*} {A : Matrix ι ι ℤ} {r : ι → ℤ}
    {B : Matrix κ κ ℤ} {s : κ → ℤ} (hf : Models f A r) (hg : Models g B s) :
    Models (append f g) (fromBlocks A 0 0 B) (Sum.elim r s) := by
  obtain ⟨e₁, rfl, rfl⟩ := hf
  obtain ⟨e₂, rfl, rfl⟩ := hg
  obtain ⟨hm, hr⟩ := mat_append_appendEquiv f g
  refine ⟨(Equiv.sumCongr e₁ e₂).trans (appendEquiv f g), ?_, ?_⟩
  · ext (i | i) (j | j) <;> simp [hm]
  · ext (i | i) <;> simp [hr]

/-- The vertices of the chain `b :: l`: the first vertex, and those of the chain `l`. -/
def ofChainConsEquiv (b : ℤ) (l : List ℤ) (e : Fin l.length ≃ Vert (ofChain l)) :
    Fin (b :: l).length ≃ Vert (ofChain (b :: l)) where
  toFun j := Fin.cases (motive := fun _ => Vert (ofChain (b :: l))) (Sum.inl ())
    (fun j => Sum.inr (Sum.inl (e j))) (j : Fin (l.length + 1))
  invFun := Sum.elim (fun _ => (0 : Fin (l.length + 1)))
    (Sum.elim (fun v => (e.symm v).succ) (fun v => isEmptyElim v))
  left_inv j := by
    induction (j : Fin (l.length + 1)) using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Fin.succ (e.symm_apply_apply i)
  right_inv := by
    rintro (u | v | v)
    · rfl
    · exact congrArg (fun w => Sum.inr (Sum.inl w)) (e.apply_symm_apply v)
    · exact isEmptyElim v

/-- The chain `ofChain l` is modelled by `chainMat l` and `chainRoot l`. -/
theorem models_ofChain : ∀ l : List ℤ, Models (ofChain l) (chainMat l) (chainRoot l)
  | [] => by
    have : IsEmpty (Fin ([] : List ℤ).length) := inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (Vert (ofChain [])) := inferInstanceAs (IsEmpty Empty)
    exact ⟨Equiv.equivOfIsEmpty _ _, by ext i; exact isEmptyElim i,
      by ext i; exact isEmptyElim i⟩
  | b :: l => by
    obtain ⟨e, hA, hr⟩ := models_ofChain l
    refine ⟨ofChainConsEquiv b l e, ?_, ?_⟩
    · ext i j
      change Fin (l.length + 1) at i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · change chainMat (b :: l) 0 0 = b
        simp [chainMat]
      · rename_i j
        change chainMat (b :: l) 0 j.succ = rootRow (ofChain l) (e j)
        rw [← Function.comp_apply (f := rootRow (ofChain l)), ← hr]
        simp [chainMat, chainRoot]
      · rename_i i
        change chainMat (b :: l) i.succ 0 = rootRow (ofChain l) (e i)
        rw [← Function.comp_apply (f := rootRow (ofChain l)), ← hr]
        simp [chainMat, chainRoot]
      · rename_i i j
        change chainMat (b :: l) i.succ j.succ = mat (ofChain l) (e i) (e j)
        rw [← submatrix_apply (A := mat (ofChain l)), ← hA]
        simp [chainMat]
    · ext i
      change Fin (l.length + 1) at i
      induction i using Fin.cases
      · rfl
      · rename_i i
        change chainRoot (b :: l) i.succ = 0
        simp [chainRoot]

end Forest

end PlaneJacobian.Orevkov
