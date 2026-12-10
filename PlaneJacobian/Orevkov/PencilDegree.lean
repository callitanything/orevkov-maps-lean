module

public import Mathlib.Algebra.Polynomial.Roots
public import PlaneJacobian.Orevkov.PencilSetting

/-!
# The degrees of the pencil and of the components

Item (d) of Theorem 1.2 in paper IV (proved in Section 4.4) and Remark 3.8: in
polynomial coordinates of the domain in which `P` has two points at infinity, the polynomial `ρ`
of Theorem 1.2 has degree `d̃₂ (2 d_H + n)`, and
`deg P = k_R d̃_D d̃₂ + m d_H d_D d₂ = m d_D d₂ (n + 2 d_H)`,
`deg Q = k_D d̃_D d̃₂ + d̃₂ + m d_H d_R d₂ = m d_R d₂ (n + 2 d_H)`.

The degree of a polynomial in these coordinates is minus its order along the proper transform `l̃`
of the line at infinity. The surface `X̃₀^l` of Remark 3.9 lies over `X̃₀` and has `l̃` as a
boundary component; its boundary is the tree

  `A − L̃₁ − B − L̃₂ − E − l̃ − F − D̃ − H`,  `L̃₂ − C`,

a `ReducedTree` whose chain `Λ` is `E ++ [e] ++ F`, with `A`, `C`, `H` as on `X̃₀`, of determinant
`-1`, and with both branches at `l̃` of determinant `1`. The orders along `l̃` are the coefficients
at `l̃` of the pull-backs to `X̃₀^l` of the polar divisors `G`, `P_P`, `P_Q` (the proof of item (d)
of Theorem 1.2, and Remark 3.8), and the pull-back of the dual `E^*` of a boundary component
`E` of `X̃₀` is the dual `Ẽ^*` of its proper transform (Lemma 3.7 (a), on `X̃₀^l` as in
Remark 4.12). The structure `LineSetting` collects these facts as hypotheses. The
coefficient at `l̃` of the pull-back is the field `pull`; the fields `pull_vA`, `pull_vL₁`,
`pull_vD` give it on the duals of the components that the computation uses.

The numbers `ℓ(u, l̃)` of Lemma 3.7 (b) are entries of the adjugate of minus the intersection
matrix of `X̃₀^l`: the product of the determinants of the components of the tree minus the path
from `u` to `l̃` (`ReducedTree.dual_vD_line`, `ReducedTree.dual_vL₁_line`,
`ReducedTree.dual_vA_line`). These hold for every reduced tree, without hypotheses.

## Implementation notes

The vector `ReducedTree.lineVec` of the numbers `ℓ(l̃, v)` satisfies `mat *ᵥ lineVec = det • δ_l̃`
for every tree (`ReducedTree.mat_mulVec_lineVec`, checked row by row as in
`ReducedTree.neg_mat_mulVec_gCoeff`), so it is the column `l̃` of the adjugate when the determinant
is not zero. The condition is removed by increasing every weight by `k` (`ReducedTree.shift`): the
matrix becomes `k • 1 + mat`, both sides of each lemma are polynomials in `k`, and they agree at
every `k` at which the monic polynomial `det (X • 1 + mat)` does not vanish
(`dualVec_eq_of_poly`). Re-rooting the tree at `l̃` and relabelling the vertices as a
`Forest` (as `det_spiderMat` does at `L̃₂`) would avoid the polynomials, but needs an explicit
bijection between the spider and the re-rooted forest.

The field `pull` of the instances is `ReducedTree.pullOf c` for an explicit vector `c`: on a tree
of determinant `-1` it sends `u^*` to `c(u)`.

## Main results

* `LineSetting.degree_rho`: the coefficient at `l̃` of the pull-back of `G = U^* + d̃₂ D̃^*` is
  `d̃₂ (2 d_H + n)` (item (d) of Theorem 1.2).
* `LineSetting.degree_P`, `LineSetting.degree_Q`: the coefficients at `l̃` of the pull-backs of
  `P_P` and `P_Q` (Remark 3.8).
* `LineSetting.example₉`, `LineSetting.example₁₂`: instances over `PencilSetting.example₉` and
  `PencilSetting.example₁₂`, with the trees of `X̃₀^l` written out.
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

/-! ### The polynomial argument -/

section Poly

open Polynomial

/-- The entry of `dualVec`: the column `u` of the adjugate, at `v`. -/
theorem dualVec_apply {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ) (u v : V) :
    dualVec M u v = M.adjugate v u := by
  simp [dualVec]

/-- The polynomial argument. Let `Φ` be a polynomial function of `k`. If the entry `(v, u)` of the
adjugate of `k • 1 + M` is `Φ k` whenever the determinant of `k • 1 + M` is not zero, it is `Φ 0`
for `M` itself: both sides are polynomials in `k` (the determinant of `X • 1 + M` is monic, so it
vanishes at finitely many `k` only). -/
theorem dualVec_eq_of_poly {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ) (u v : V)
    (Φ : ℤ → ℤ) (hΦ : ∃ q : ℤ[X], ∀ k, Φ k = q.eval k)
    (h : ∀ k : ℤ, (k • (1 : Matrix V V ℤ) + M).det ≠ 0 →
      dualVec (k • (1 : Matrix V V ℤ) + M) u v = Φ k) :
    dualVec M u v = Φ 0 := by
  obtain ⟨q, hq⟩ := hΦ
  set A : Matrix V V ℤ[X] := (X : ℤ[X]) • (1 : Matrix V V ℤ[X]) + M.map C with hAdef
  have hA : ∀ k : ℤ, (evalRingHom k).mapMatrix A = k • (1 : Matrix V V ℤ) + M := by
    intro k
    ext i j
    simp only [hAdef, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  have hadj : ∀ k : ℤ, dualVec (k • (1 : Matrix V V ℤ) + M) u v = (A.adjugate v u).eval k := by
    intro k
    rw [dualVec_apply, ← hA, ← RingHom.map_adjugate]
    rfl
  have hdet : ∀ k : ℤ, (k • (1 : Matrix V V ℤ) + M).det = A.det.eval k := by
    intro k
    rw [← hA, ← RingHom.map_det]
    rfl
  have hA0 : A.det ≠ 0 := (show Monic A.det from leadingCoeff_det_X_one_add_C M).ne_zero
  have hP : A.adjugate v u = q := by
    apply eq_of_infinite_eval_eq
    refine ((finite_setOfPred_isRoot hA0).infinite_compl).mono fun k hk => ?_
    have hk' : (k • (1 : Matrix V V ℤ) + M).det ≠ 0 := by
      rw [hdet]; exact hk
    simp only [Set.mem_ofPred_eq]
    rw [← hadj, h k hk', hq]
  have h0 := hadj 0
  rw [zero_smul, zero_add] at h0
  rw [h0, hP, hq]

namespace Forest

/-- The forest with every weight increased by `k`. -/
def shift (k : ℤ) : Forest → Forest
  | nil => nil
  | cons b ch sib => cons (b + k) (shift k ch) (shift k sib)

theorem shift_ofChain (k : ℤ) : ∀ l : List ℤ, (ofChain l).shift k = ofChain (l.map (· + k))
  | [] => rfl
  | b :: l => by simp [ofChain, shift, shift_ofChain k l]

theorem shift_chainTo (k b : ℤ) (g : Forest) : ∀ l : List ℤ,
    (chainTo l b g).shift k = chainTo (l.map (· + k)) (b + k) (g.shift k)
  | [] => rfl
  | c :: l => by simp [chainTo, shift, shift_chainTo k b g l]

theorem shift_append (k : ℤ) (g : Forest) :
    ∀ f : Forest, (append f g).shift k = append (f.shift k) (g.shift k)
  | nil => rfl
  | cons b ch sib => by simp [append, shift, shift_append k g sib]

theorem shift_zero : ∀ f : Forest, f.shift 0 = f
  | nil => rfl
  | cons b ch sib => by simp [shift, shift_zero ch, shift_zero sib]

/-- `det` and `del` of the shifted forest are polynomials in the shift. -/
theorem exists_poly_shift : ∀ f : Forest,
    ∃ p q : ℤ[X], ∀ k, (f.shift k).det = p.eval k ∧ (f.shift k).del = q.eval k
  | nil => ⟨1, 0, fun k => by simp [shift]⟩
  | cons b ch sib => by
    obtain ⟨p₁, q₁, h₁⟩ := exists_poly_shift ch
    obtain ⟨p₂, q₂, h₂⟩ := exists_poly_shift sib
    refine ⟨((C b + X) * p₁ - q₁) * p₂, p₁ * p₂ + ((C b + X) * p₁ - q₁) * q₂, fun k => ?_⟩
    simp only [shift, det_cons, del_cons, treeDet, (h₁ k).1, (h₁ k).2, (h₂ k).1, (h₂ k).2]
    simp

theorem exists_poly_det_shift (f : Forest) : ∃ p : ℤ[X], ∀ k, (f.shift k).det = p.eval k := by
  obtain ⟨p, _, h⟩ := f.exists_poly_shift
  exact ⟨p, fun k => (h k).1⟩

end Forest

/-- The determinant of the shifted chain is a polynomial in the shift. -/
theorem exists_poly_chainDet (l : List ℤ) :
    ∃ p : ℤ[X], ∀ k, chainDet (l.map (· + k)) = p.eval k := by
  obtain ⟨p, h⟩ := (Forest.ofChain l).exists_poly_det_shift
  exact ⟨p, fun k => by rw [← Forest.det_ofChain, ← Forest.shift_ofChain, h]⟩

end Poly

/-! ### The column `l̃` of the adjugate -/

namespace ReducedTree

variable (t : ReducedTree)

/-- The branches at `L̃₂` other than the one that contains `D̃`. -/
def restL₂ : Forest := Forest.append t.branchL₁ (Forest.ofChain t.C)

/-- With `Λ = E ++ [e] ++ F`: the component that contains `L̃₂` of the tree minus `l̃` and the
vertices of `E` from the `n`-th one on (counted from `L̃₂`). It is the chain `E.take n`, listed
from its far end, followed by `L̃₂` with its other branches; for `n = E.length` it is the branch
at `l̃` that contains `L̃₂`. -/
def lineBranch (E : List ℤ) (n : ℕ) : Forest :=
  Forest.chainTo (E.take n).reverse t.b₂ t.restL₂

/-- The numbers `ℓ(l̃, v)` along the three arms, shifted by one as in `spiderMat_mulVec_some`
(the value at `0` is that at `L̃₂`). With `β_D = det(F, D̃, H)` and `β_L` the determinant of the
branch at `l̃` that contains `L̃₂`: on the arm `B, L̃₁, A`, `β_D d̃₂` times the determinant of the
part beyond the vertex; on `C`, `β_D det(B, L̃₁, A)` times the determinant of the part beyond the
vertex; on `Λ` before `l̃`, `β_D` times the determinant of the component that contains `L̃₂`; from
`l̃` on, `β_L` times the determinant of the part beyond the vertex. -/
def lineArm (E F : List ℤ) : Fin 3 → ℕ → ℤ :=
  ![armCoeff (t.arm 0) (chainDet (F ++ t.bD :: t.H) * chainDet t.C),
    armCoeff t.C (chainDet (F ++ t.bD :: t.H) * Forest.det t.branchL₁),
    fun n => if n ≤ E.length then chainDet (F ++ t.bD :: t.H) * Forest.del (t.lineBranch E n)
      else armCoeff (t.arm 2) (Forest.det (t.lineBranch E E.length)) n]

/-- The numbers `ℓ(l̃, v)` of Lemma 3.2 in paper I, for `Λ = E ++ [e] ++ F`. -/
def lineVec (E F : List ℤ) : t.Vtx → ℤ
  | none => chainDet (F ++ t.bD :: t.H) * Forest.det t.restL₂
  | some ⟨i, j⟩ => t.lineArm E F i (j + 1)

theorem lineBranch_zero (E : List ℤ) :
    t.lineBranch E 0 = Forest.cons t.b₂ t.restL₂ .nil := by
  simp [lineBranch, Forest.chainTo]

/-- One more vertex of `E` in `lineBranch`. -/
theorem lineBranch_succ (E : List ℤ) (n : ℕ) (hn : n < E.length) :
    t.lineBranch E (n + 1) = Forest.cons E[n] (t.lineBranch E n) .nil := by
  rw [lineBranch, lineBranch, List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some,
    List.reverse_append, List.reverse_singleton, List.singleton_append, Forest.chainTo]

theorem det_lineBranch_succ (E : List ℤ) (n : ℕ) (hn : n < E.length) :
    Forest.det (t.lineBranch E (n + 1)) =
      E[n] * Forest.det (t.lineBranch E n) - Forest.del (t.lineBranch E n) ∧
    Forest.del (t.lineBranch E (n + 1)) = Forest.det (t.lineBranch E n) := by
  rw [t.lineBranch_succ E n hn, Forest.det_cons, Forest.del_cons]
  simp [Forest.treeDet]

theorem det_restL₂ : Forest.det t.restL₂ = Forest.det t.branchL₁ * chainDet t.C := by
  rw [restL₂, Forest.det_append, Forest.det_ofChain]

theorem del_restL₂ : Forest.del t.restL₂ =
    tailDet (t.B ++ t.b₁ :: t.A) * chainDet t.C + Forest.det t.branchL₁ * tailDet t.C := by
  rw [restL₂, Forest.del_append, Forest.det_ofChain, Forest.del_ofChain, branchL₁,
    Forest.chainTo_ofChain, Forest.del_ofChain]

/-- The determinant of the tree, expanded at `l̃`. -/
theorem det_eq_at_line (E F : List ℤ) (e : ℤ) (hL : t.L = E ++ e :: F) :
    t.det = Forest.treeDet e
      (Forest.append (t.lineBranch E E.length) (Forest.ofChain (F ++ t.bD :: t.H))) := by
  have hD : t.branchD = Forest.chainTo E e (Forest.ofChain (F ++ t.bD :: t.H)) := by
    rw [branchD, Forest.chainTo_ofChain, Forest.chainTo_ofChain, hL]
    simp
  rw [det_eq_branchD_first, hD, Forest.treeDet_append_chainTo, lineBranch, List.take_length,
    restL₂]

/-- The relations of Lemma 3.2 in paper I at the vertex `l̃`: `M ℓ(l̃, ·) = det · δ_l̃`. They hold
for every tree of this shape. -/
theorem mat_mulVec_lineVec (E F : List ℤ) (e : ℤ) (hL : t.L = E ++ e :: F) :
    t.mat *ᵥ t.lineVec E F = t.det • Pi.single (t.vL ⟨E.length, by simp [hL]⟩) 1 := by
  set T := F ++ t.bD :: t.H with hT
  set βD := chainDet T with hβD
  set βL := Forest.det (t.lineBranch E E.length) with hβL
  have h0 : t.arm 0 = t.B ++ t.b₁ :: t.A := rfl
  have h2 : t.arm 2 = E ++ e :: T := by simp [arm, hL, hT]
  have hTne : T ≠ [] := by simp [hT]
  have hlen2 : (t.arm 2).length = E.length + 1 + T.length := by
    rw [h2]; simp; omega
  have hTlen : 1 ≤ T.length := by
    rcases T with _ | ⟨_, _⟩
    · exact absurd rfl hTne
    · simp
  have g0 : t.lineArm E F 0 = armCoeff (t.arm 0) (βD * chainDet t.C) := rfl
  have g1 : t.lineArm E F 1 = armCoeff t.C (βD * Forest.det t.branchL₁) := rfl
  have v2le : ∀ n, n ≤ E.length → t.lineArm E F 2 n = βD * Forest.del (t.lineBranch E n) := by
    intro n hn
    simp [lineArm, hn, hβD, hT]
  have v2gt : ∀ n, E.length < n → t.lineArm E F 2 n = armCoeff (t.arm 2) βL n := by
    intro n hn
    simp [lineArm, Nat.not_le.2 hn, hβL]
  have hdrop : ∀ k, (t.arm 2).drop (E.length + 1 + k) = T.drop k := by
    intro k
    rw [h2, add_assoc, List.drop_append]
    simp [Nat.add_comm 1 k]
  have a2 : ∀ k, E.length + 1 + k ≤ (t.arm 2).length →
      armCoeff (t.arm 2) βL (E.length + 1 + k) = βL * chainDet (T.drop k) := by
    intro k hk
    rw [armCoeff, ite_eq_left hk, hdrop]
  have hc : ∀ i, t.lineArm E F i 0 = t.lineVec E F none := by
    intro i
    fin_cases i
    · change armCoeff (t.arm 0) (βD * chainDet t.C) 0 = βD * Forest.det t.restL₂
      rw [armCoeff, ite_eq_left (Nat.zero_le _), List.drop_zero, det_restL₂, h0, ← det_branchL₁]
      ring
    · change armCoeff t.C (βD * Forest.det t.branchL₁) 0 = βD * Forest.det t.restL₂
      rw [armCoeff, ite_eq_left (Nat.zero_le _), List.drop_zero, det_restL₂]
      ring
    · change t.lineArm E F 2 0 = βD * Forest.det t.restL₂
      rw [v2le 0 (Nat.zero_le _), lineBranch_zero, Forest.del_cons]
      simp
  have ha : ∀ i j, t.lineVec E F (some ⟨i, j⟩) = t.lineArm E F i (j + 1) := fun _ _ => rfl
  have r0 (j : Fin (t.arm 0).length) : (t.mat *ᵥ t.lineVec E F) (some ⟨0, j⟩) =
      (t.det • Pi.single (t.vL ⟨E.length, by simp [hL]⟩) 1 : t.Vtx → ℤ) (some ⟨0, j⟩) := by
    rw [mat, spiderMat_mulVec_some _ _ (t.lineArm E F) _ hc ha, g0,
      armCoeff_row _ _ [] (List.append_nil _).symm _ j j.isLt]
    simp [vL, Nat.ne_of_lt j.isLt]
  have r1 (j : Fin (t.arm 1).length) : (t.mat *ᵥ t.lineVec E F) (some ⟨1, j⟩) =
      (t.det • Pi.single (t.vL ⟨E.length, by simp [hL]⟩) 1 : t.Vtx → ℤ) (some ⟨1, j⟩) := by
    have h1 : t.arm 1 = t.C ++ [] := (List.append_nil _).symm
    rw [mat, spiderMat_mulVec_some _ _ (t.lineArm E F) _ hc ha, g1,
      armCoeff_row _ _ _ h1 _ j j.isLt]
    have := j.isLt
    simp [arm] at this
    simp [vL, Nat.ne_of_lt this]
  have r2 (j : Fin (t.arm 2).length) : (t.mat *ᵥ t.lineVec E F) (some ⟨2, j⟩) =
      (t.det • Pi.single (t.vL ⟨E.length, by simp [hL]⟩) 1 : t.Vtx → ℤ) (some ⟨2, j⟩) := by
    rw [mat, spiderMat_mulVec_some _ _ (t.lineArm E F) _ hc ha]
    have hj := j.isLt
    have hget : (t.arm 2)[(j : ℕ)] = (E ++ e :: T)[(j : ℕ)]'(by rw [← h2]; exact hj) :=
      List.getElem_of_eq h2 _
    simp only [Pi.smul_apply, Pi.single_apply, vL, Option.some.injEq, Sigma.mk.injEq,
      heq_eq_eq, true_and, Fin.ext_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases lt_trichotomy (j : ℕ) E.length with h | h | h
    · -- a vertex of `E`
      rw [hget, List.getElem_append_left h, ite_eq_right (Nat.ne_of_lt h),
        ite_eq_left (show (j : ℕ) + 1 < (t.arm 2).length by omega), v2le _ h.le,
        v2le _ (by omega), (t.det_lineBranch_succ E j h).2]
      have hnext : t.lineArm E F 2 (j + 2) = βD * Forest.det (t.lineBranch E (j + 1)) := by
        rcases Nat.lt_or_ge ((j : ℕ) + 1) E.length with h' | h'
        · rw [v2le _ (by omega), (t.det_lineBranch_succ E (j + 1) h').2]
        · have hj1 : (j : ℕ) + 1 = E.length := by omega
          rw [v2gt _ (by omega), show (j : ℕ) + 2 = E.length + 1 + 0 by omega,
            a2 0 (by omega), List.drop_zero, hβL, ← hj1]
          ring
      rw [hnext, (t.det_lineBranch_succ E j h).1]
      ring
    · -- `l̃`
      have hT1 : chainDet (T.drop 1) = tailDet T := by
        rw [List.drop_one, tailDet_of_ne_nil hTne]
      obtain ⟨j, hj'⟩ := j
      simp only at h hget hj ⊢
      subst h
      have he : (E ++ e :: T)[E.length]'(by simp) = e := by simp
      rw [hget, he, ite_eq_left rfl,
        ite_eq_left (show E.length + 1 < (t.arm 2).length by omega), v2le _ le_rfl,
        v2gt _ (by omega), v2gt _ (by omega), show E.length + 2 = E.length + 1 + 1 by omega,
        a2 1 (by omega), a2 0 (by omega), List.drop_zero, hT1, t.det_eq_at_line E F e hL,
        Forest.treeDet_append, Forest.treeDet, Forest.det_ofChain, Forest.del_ofChain]
      ring
    · -- a vertex of `F`, `D̃` or `H`
      rw [v2gt _ (by omega), v2gt _ (by omega), ite_eq_right (show ¬(j : ℕ) = E.length by omega)]
      have hrow := armCoeff_row (t.arm 2) (t.arm 2) [] (List.append_nil _).symm βL j hj
      rw [ite_eq_right (Nat.ne_of_lt hj)] at hrow
      rw [← hrow]
      congr 2
      rw [v2gt _ (by omega)]
  ext v
  rcases v with _ | ⟨i, j⟩
  · rw [mat, spiderMat_mulVec_none _ _ (t.lineArm E F) _ ha, Fin.sum_univ_three, g0, g1,
      armCoeff_one _ _ [] (List.append_nil _).symm,
      armCoeff_one _ _ _ (show t.arm 1 = t.C ++ [] from (List.append_nil _).symm),
      ite_eq_left (show 0 < (t.arm 2).length by omega)]
    have hv1 : t.lineArm E F 2 1 = βD * Forest.treeDet t.b₂ t.restL₂ := by
      rcases E with _ | ⟨c, E'⟩
      · rw [v2gt _ (by simp), show (1 : ℕ) = ([] : List ℤ).length + 1 + 0 by simp,
          a2 0 (by omega), List.drop_zero, hβL, List.length_nil, lineBranch_zero]
        simp [Forest.det_cons]
        ring
      · rw [v2le _ (by simp), show (1 : ℕ) = 0 + 1 from rfl,
          (t.det_lineBranch_succ _ 0 (by simp)).2, lineBranch_zero]
        simp [Forest.det_cons]
    rw [hv1]
    simp only [Pi.smul_apply, Pi.single_apply, vL, reduceCtorEq, ite_false, smul_eq_mul,
      mul_zero, lineVec]
    rw [Forest.treeDet, det_restL₂, del_restL₂, show t.C = t.arm 1 from rfl, h0]
    simp only [hβD, hT]
    ring
  · fin_cases i
    exacts [r0 j, r1 j, r2 j]

/-- The adjugate of the symmetric matrix is symmetric. -/
theorem dualVec_comm (u v : t.Vtx) : dualVec t.mat u v = dualVec t.mat v u := by
  have h := congrFun₂ (adjugate_transpose t.mat) v u
  rw [mat_transpose, transpose_apply] at h
  simp only [dualVec, mulVec_single_one, col_apply]
  exact h.symm

/-- If the determinant is not zero, `ℓ(l̃, ·)` is the column `l̃` of the adjugate. -/
theorem lineVec_eq_dualVec (E F : List ℤ) (e : ℤ) (hL : t.L = E ++ e :: F)
    (hdet : t.det ≠ 0) :
    t.lineVec E F = dualVec t.mat (t.vL ⟨E.length, by simp [hL]⟩) := by
  have h := congrArg (fun w => t.mat.adjugate *ᵥ w) (t.mat_mulVec_lineVec E F e hL)
  simp only [mulVec_mulVec, adjugate_mul, mulVec_smul, smul_mulVec, one_mulVec, det_mat] at h
  exact smul_right_injective _ hdet h

theorem lineVec_vD (E F : List ℤ) (e : ℤ) (hL : t.L = E ++ e :: F) :
    t.lineVec E F t.vD = chainDet t.H * Forest.det (Forest.chainTo E.reverse t.b₂
      (Forest.append t.branchL₁ (Forest.ofChain t.C))) := by
  have hlen : E.length < t.L.length + 1 := by simp [hL]
  have hdrop : (t.arm 2).drop (t.L.length + 1) = t.H := by simp [arm]
  simp only [vD, lineVec, lineArm, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Nat.not_le.2 hlen, ite_false, armCoeff]
  rw [ite_eq_left (by simp [arm]), hdrop, lineBranch, List.take_length, restL₂, mul_comm]

theorem lineVec_vA (E F : List ℤ) (i : Fin t.A.length) :
    t.lineVec E F (t.vA i) = chainDet (t.A.drop (i + 1)) * chainDet t.C *
      chainDet (F ++ t.bD :: t.H) := by
  have hdrop : (t.arm 0).drop (t.B.length + 1 + i + 1) = t.A.drop (i + 1) := by
    rw [show t.B.length + 1 + (i : ℕ) + 1 = t.B.length + ((i + 1) + 1) by omega]
    simp only [arm, Matrix.cons_val_zero]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left,
      List.drop_succ_cons, List.nil_append]
  simp only [vA, lineVec, lineArm, Matrix.cons_val_zero, armCoeff]
  rw [ite_eq_left (by simp [arm]; omega), hdrop]
  ring

theorem lineVec_vL₁ (E F : List ℤ) :
    t.lineVec E F t.vL₁ = chainDet t.A * chainDet t.C * chainDet (F ++ t.bD :: t.H) := by
  have hdrop : (t.arm 0).drop (t.B.length + 1) = t.A := by
    simp [arm, List.drop_append]
  simp only [vL₁, lineVec, lineArm, Matrix.cons_val_zero, armCoeff]
  rw [ite_eq_left (by simp [arm]), hdrop]
  ring

/-- The tree with every weight increased by `k`. -/
def shift (k : ℤ) : ReducedTree :=
  ⟨t.A.map (· + k), t.B.map (· + k), t.C.map (· + k), t.L.map (· + k), t.H.map (· + k),
    t.b₁ + k, t.b₂ + k, t.bD + k⟩

theorem arm_shift (k : ℤ) (i : Fin 3) : (t.shift k).arm i = (t.arm i).map (· + k) := by
  fin_cases i <;> simp [arm, shift]

theorem length_arm_shift (k : ℤ) (i : Fin 3) :
    ((t.shift k).arm i).length = (t.arm i).length := by
  rw [arm_shift, List.length_map]

/-- The components of the shifted tree are those of the tree. -/
def shiftEquiv (k : ℤ) : (t.shift k).Vtx ≃ t.Vtx :=
  Equiv.optionCongr (Equiv.sigmaCongrRight fun i => finCongr (t.length_arm_shift k i))

theorem shiftEquiv_some (k : ℤ) (i : Fin 3) (j : Fin ((t.shift k).arm i).length) :
    t.shiftEquiv k (some ⟨i, j⟩) = some ⟨i, ⟨j, (t.length_arm_shift k i) ▸ j.isLt⟩⟩ := rfl

theorem shiftEquiv_none (k : ℤ) : t.shiftEquiv k none = none := rfl

/-- The matrix of the shifted tree is `k • 1 + mat`. -/
theorem mat_shift (k : ℤ) :
    (t.shift k).mat =
      (k • (1 : Matrix t.Vtx t.Vtx ℤ) + t.mat).submatrix (t.shiftEquiv k) (t.shiftEquiv k) := by
  ext (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩)
  · simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, mat,
      spiderMat, of_apply, shiftEquiv_none]
    simp [shift, add_comm]
  · simp only [submatrix_apply, shiftEquiv_some, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, mat, spiderMat, of_apply, shiftEquiv_none]
    simp
  · simp only [submatrix_apply, shiftEquiv_some, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, mat, spiderMat, of_apply, shiftEquiv_none]
    simp
  · simp only [submatrix_apply, shiftEquiv_some, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, mat, spiderMat, of_apply]
    by_cases hi : i = i'
    · subst hi
      by_cases hj : (j : ℕ) = j'
      · obtain rfl : j = j' := Fin.ext hj
        have hget : ((t.shift k).arm i)[(j : ℕ)] = (t.arm i)[(j : ℕ)]'(by
            rw [← t.length_arm_shift k i]; exact j.isLt) + k := by
          rw [List.getElem_of_eq (t.arm_shift k i), List.getElem_map]
        simp [hget, add_comm]
      · simp [hj, Fin.ext_iff]
    · simp [hi]

theorem det_shift (k : ℤ) : (t.shift k).det = (k • (1 : Matrix t.Vtx t.Vtx ℤ) + t.mat).det := by
  rw [← det_mat, mat_shift, det_submatrix_equiv_self]

theorem dualVec_shift (k : ℤ) (u v : (t.shift k).Vtx) :
    dualVec (t.shift k).mat u v =
      dualVec (k • (1 : Matrix t.Vtx t.Vtx ℤ) + t.mat) (t.shiftEquiv k u) (t.shiftEquiv k v) := by
  rw [dualVec_apply, dualVec_apply, mat_shift, adjugate_submatrix_equiv_self, submatrix_apply]

theorem branchL₁_shift (k : ℤ) : (t.shift k).branchL₁ = t.branchL₁.shift k := by
  simp [branchL₁, shift, Forest.shift_chainTo, Forest.shift_ofChain]

theorem shiftEquiv_vL (k : ℤ) (j : Fin (t.shift k).L.length) :
    t.shiftEquiv k ((t.shift k).vL j) = t.vL ⟨j, by simpa [shift] using j.isLt⟩ := by
  simp [vL, shiftEquiv_some]

theorem shiftEquiv_vD (k : ℤ) : t.shiftEquiv k (t.shift k).vD = t.vD := by
  simp only [vD, shiftEquiv_some]
  simp [shift]

theorem shiftEquiv_vL₁ (k : ℤ) : t.shiftEquiv k (t.shift k).vL₁ = t.vL₁ := by
  simp only [vL₁, shiftEquiv_some]
  simp [shift]

theorem shiftEquiv_vA (k : ℤ) (i : Fin (t.shift k).A.length) :
    t.shiftEquiv k ((t.shift k).vA i) = t.vA ⟨i, by simpa [shift] using i.isLt⟩ := by
  simp only [vA, shiftEquiv_some]
  simp [shift]

/-- The polynomial argument: an entry of the column `l̃` of the adjugate that is given by the
formula of `lineVec` on every shifted tree of non-zero determinant is given by it on `t`. -/
theorem dual_line_of_shift (E F : List ℤ) (e : ℤ) (hL : t.L = E ++ e :: F) (u : t.Vtx)
    (u' : ∀ k, (t.shift k).Vtx) (hu : ∀ k, t.shiftEquiv k (u' k) = u)
    (Φ : ℤ → ℤ) (hΦ : ∃ q : Polynomial ℤ, ∀ k, Φ k = q.eval k)
    (h : ∀ k, (t.shift k).lineVec (E.map (· + k)) (F.map (· + k)) (u' k) = Φ k) :
    dualVec t.mat u (t.vL ⟨E.length, by simp [hL]⟩) = Φ 0 := by
  refine dualVec_eq_of_poly t.mat _ _ Φ hΦ fun k hk => ?_
  have hL' : (t.shift k).L = E.map (· + k) ++ (e + k) :: F.map (· + k) := by simp [shift, hL]
  have hdet : (t.shift k).det ≠ 0 := by rwa [det_shift]
  have h1 := congrFun ((t.shift k).lineVec_eq_dualVec _ _ _ hL' hdet) (u' k)
  rw [h, dualVec_comm, dualVec_shift, hu, shiftEquiv_vL] at h1
  rw [h1]
  congr 2
  simp


/-- `ℓ(D̃, l̃)`: if `Λ = E ++ [e] ++ F` and `l̃` is the vertex `e`, the entry of the adjugate at
`(l̃, D̃)` is `det H` times the determinant of the branch at `l̃` that contains `L̃₂`. -/
theorem dual_vD_line (E F : List ℤ) (e : ℤ) (hL : t.L = E ++ e :: F) :
    dualVec t.mat t.vD (t.vL ⟨E.length, by simp [hL]⟩) =
      chainDet t.H *
        Forest.det (Forest.chainTo E.reverse t.b₂
          (Forest.append t.branchL₁ (Forest.ofChain t.C))) := by
  have h := t.dual_line_of_shift E F e hL t.vD (fun k => (t.shift k).vD) t.shiftEquiv_vD
    (fun k => chainDet (t.H.map (· + k)) * Forest.det ((Forest.chainTo E.reverse t.b₂
      (Forest.append t.branchL₁ (Forest.ofChain t.C))).shift k)) ?_ ?_
  · simpa [Forest.shift_zero] using h
  · obtain ⟨p, hp⟩ := exists_poly_chainDet t.H
    obtain ⟨q, hq⟩ := (Forest.chainTo E.reverse t.b₂
      (Forest.append t.branchL₁ (Forest.ofChain t.C))).exists_poly_det_shift
    exact ⟨p * q, fun k => by simp only [hp, hq, Polynomial.eval_mul]⟩
  · intro k
    have hL' : (t.shift k).L = E.map (· + k) ++ (e + k) :: F.map (· + k) := by simp [shift, hL]
    rw [lineVec_vD _ _ _ _ hL', Forest.shift_chainTo, Forest.shift_append, Forest.shift_ofChain,
      branchL₁_shift, List.map_reverse]
    rfl

/-- `ℓ(L̃₁, l̃)`: the entry of the adjugate at `(l̃, L̃₁)` is `det A · det C` times the determinant
of the branch at `l̃` that contains `D̃`. -/
theorem dual_vL₁_line (E F : List ℤ) (e : ℤ) (hL : t.L = E ++ e :: F) :
    dualVec t.mat t.vL₁ (t.vL ⟨E.length, by simp [hL]⟩) =
      chainDet t.A * chainDet t.C * chainDet (F ++ t.bD :: t.H) := by
  have h := t.dual_line_of_shift E F e hL t.vL₁ (fun k => (t.shift k).vL₁) t.shiftEquiv_vL₁
    (fun k => chainDet (t.A.map (· + k)) * chainDet (t.C.map (· + k)) *
      chainDet ((F ++ t.bD :: t.H).map (· + k))) ?_ ?_
  · simpa using h
  · obtain ⟨p₁, h₁⟩ := exists_poly_chainDet t.A
    obtain ⟨p₂, h₂⟩ := exists_poly_chainDet t.C
    obtain ⟨p₃, h₃⟩ := exists_poly_chainDet (F ++ t.bD :: t.H)
    exact ⟨p₁ * p₂ * p₃, fun k => by simp only [h₁, h₂, h₃, Polynomial.eval_mul]⟩
  · intro k
    rw [lineVec_vL₁]
    simp [shift]

/-- `ℓ(w_{i+1}, l̃)`: the entry of the adjugate at `(l̃, w_{i+1})` is the determinant of the part
of `A` beyond `w_{i+1}`, times `det C`, times the determinant of the branch at `l̃` that contains
`D̃`. -/
theorem dual_vA_line (E F : List ℤ) (e : ℤ) (hL : t.L = E ++ e :: F) (i : Fin t.A.length) :
    dualVec t.mat (t.vA i) (t.vL ⟨E.length, by simp [hL]⟩) =
      chainDet (t.A.drop (i + 1)) * chainDet t.C * chainDet (F ++ t.bD :: t.H) := by
  have h := t.dual_line_of_shift E F e hL (t.vA i)
    (fun k => (t.shift k).vA ⟨i, by simp [shift]⟩) (fun k => by rw [shiftEquiv_vA])
    (fun k => chainDet ((t.A.drop (i + 1)).map (· + k)) * chainDet (t.C.map (· + k)) *
      chainDet ((F ++ t.bD :: t.H).map (· + k))) ?_ ?_
  · simpa using h
  · obtain ⟨p₁, h₁⟩ := exists_poly_chainDet (t.A.drop (i + 1))
    obtain ⟨p₂, h₂⟩ := exists_poly_chainDet t.C
    obtain ⟨p₃, h₃⟩ := exists_poly_chainDet (F ++ t.bD :: t.H)
    exact ⟨p₁ * p₂ * p₃, fun k => by simp only [h₁, h₂, h₃, Polynomial.eval_mul]⟩
  · intro k
    rw [lineVec_vA]
    simp [shift, List.map_drop]

end ReducedTree

/-- The facts about the surface `X̃₀^l` of Remark 3.9 in paper IV (in polynomial coordinates of
the domain in which `P` has two points at infinity) that the computation of the degrees uses. See
the module docstring. The chain `B` and the curve `L̃₁` are also the same on `X̃₀^l` as on `X̃₀`
(Remark 3.9); the computation does not use this. -/
structure LineSetting (S : PencilSetting) where
  /-- The boundary of `X̃₀^l`. -/
  tl : ReducedTree
  /-- The part of the chain between `L̃₂` and `D̃` before `l̃`: the part of `Λ⁰` on the side of
  `L̃₂`. -/
  E : List ℤ
  /-- Minus the self-intersection of `l̃`. -/
  e : ℤ
  /-- The part of the chain between `L̃₂` and `D̃` after `l̃`: the part of `Λ⁰` on the side of
  `D̃`. -/
  F : List ℤ
  L_eq : tl.L = E ++ e :: F
  A_eq : tl.A = S.t.A
  C_eq : tl.C = S.t.C
  H_eq : tl.H = S.t.H
  det_eq : tl.det = -1
  /-- The branch at `l̃` that contains `L̃₂` has determinant `1` (Proposition 3.5 (b) of
  paper I). -/
  det_branch_L₂ : Forest.det (Forest.chainTo E.reverse tl.b₂
    (Forest.append tl.branchL₁ (Forest.ofChain tl.C))) = 1
  /-- The branch at `l̃` that contains `D̃` has determinant `1` (Proposition 3.5 (b) of
  paper I). -/
  det_branch_D : chainDet (F ++ tl.bD :: tl.H) = 1
  /-- The coefficient at `l̃` of the pull-back to `X̃₀^l` of a divisor supported on `∂X̃₀`. -/
  pull : (S.t.Vtx → ℤ) →+ ℤ
  /-- Lemma 3.7 (a) of paper IV: the pull-back of `w_{i+1}^*` is the dual of the proper
  transform. -/
  pull_vA : ∀ i : Fin S.t.A.length,
    pull (dualVec S.t.mat (S.t.vA i)) =
      dualVec tl.mat (tl.vA (i.cast (by rw [A_eq]))) (tl.vL ⟨E.length, by simp [L_eq]⟩)
  /-- Lemma 3.7 (a) for `L̃₁`. -/
  pull_vL₁ : pull (dualVec S.t.mat S.t.vL₁) =
    dualVec tl.mat tl.vL₁ (tl.vL ⟨E.length, by simp [L_eq]⟩)
  /-- Lemma 3.7 (a) for `D̃`. -/
  pull_vD : pull (dualVec S.t.mat S.t.vD) =
    dualVec tl.mat tl.vD (tl.vL ⟨E.length, by simp [L_eq]⟩)

namespace LineSetting

variable {S : PencilSetting} (L : LineSetting S)

/-- Item (d) of Theorem 1.2 in paper IV: under the hypotheses of `PencilSetting.pencil`, for
`U = w_{i+1}` with `i + 1 = d̃₁'` (the component `U` of `PencilSetting.pencil`), the coefficient
at `l̃` of the pull-back of `G = U^* + d̃₂ D̃^*`, that is, the degree of `ρ`, is
`d̃₂ (2 d_H + n)`. -/
theorem degree_rho (hS : S.d.td₁' = 1 ∨ S.d.td₁' = 2) (hx : S.d.dH + S.d.n < S.d.tdD)
    (i : Fin S.t.A.length) (hi : (i : ℤ) + 1 = S.d.td₁') :
    L.pull (dualVec S.t.mat (S.t.vA i) + S.d.td₂ • dualVec S.t.mat S.t.vD) =
      S.d.td₂ * (2 * S.d.dH + S.d.n) := by
  have hq : chainDet (S.t.A.drop (i + 1)) = S.d.dH + S.d.n := by
    rw [← S.d.x_eq, ← S.x_eq]
    rcases hS with h1 | h2
    · have hi0 : (i : ℕ) = 0 := by omega
      have hN1 : S.t.x * chainDet S.t.B =
          chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - 1 := by
        rw [S.x_mul_det_B, h1]
      have hqA := (S.t.qA_eq_and_b₁_eq_one S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge S.one_le_x
        hN1 (S.x_lt_tdD hx)).1
      rw [hi0, zero_add, List.drop_one, ← hqA]
      rfl
    · obtain ⟨bU, A₃, hAeq, hA₃⟩ := S.A_eq_of_two h2 hx
      have hi1 : (i : ℕ) = 1 := by omega
      rw [hi1, hAeq, ← hA₃]
      rfl
  rw [map_add, map_zsmul, L.pull_vA, L.pull_vD,
    L.tl.dual_vA_line L.E L.F L.e L.L_eq, L.tl.dual_vD_line L.E L.F L.e L.L_eq, L.det_branch_D,
    L.det_branch_L₂, Fin.val_cast, L.A_eq, L.C_eq, L.H_eq, S.det_C, S.det_H, hq, smul_eq_mul]
  ring

/-- Remark 3.8 in paper IV, for `P`: the coefficient at `l̃` of the pull-back of `P_P` is
`k_R d̃_D d̃₂ + m d_H d_D d₂ = m d_D d₂ (n + 2 d_H)`. -/
theorem degree_P (hA : 0 < S.t.A.length) :
    L.pull S.PP = S.d.kR * S.d.tdD * S.d.td₂ + S.d.m * S.d.dH * S.d.dD * S.d.d₂ ∧
      L.pull S.PP = S.d.m * S.d.dD * S.d.d₂ * (S.d.n + 2 * S.d.dH) := by
  have hPP : S.PP = S.d.kR • dualVec S.t.mat S.t.vL₁ +
      (S.d.m * S.d.dD * S.d.d₂) • dualVec S.t.mat S.t.vD := by
    rw [eq_adjugate_mulVec (S.t.det_mat.trans S.det_eq) (S.places_P hA), mulVec_add, mulVec_smul,
      mulVec_smul]
    rfl
  have h1 : L.pull S.PP = S.d.kR * S.d.tdD * S.d.td₂ + S.d.m * S.d.dH * S.d.dD * S.d.d₂ := by
    rw [hPP, map_add, map_zsmul, map_zsmul, L.pull_vL₁, L.pull_vD,
      L.tl.dual_vL₁_line L.E L.F L.e L.L_eq, L.tl.dual_vD_line L.E L.F L.e L.L_eq,
      L.det_branch_D, L.det_branch_L₂, L.A_eq, L.C_eq, L.H_eq, S.det_A, S.det_C, S.det_H,
      smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, S.d.rel11_dD, S.d.rel11_d₂, ← S.d.x_mul, S.d.x_eq]
  ring

/-- Remark 3.8 in paper IV, for `Q`: the coefficient at `l̃` of the pull-back of `P_Q` is
`k_D d̃_D d̃₂ + d̃₂ + m d_H d_R d₂ = m d_R d₂ (n + 2 d_H)`. -/
theorem degree_Q (hA : 0 < S.t.A.length) :
    L.pull S.PQ = S.d.kD * S.d.tdD * S.d.td₂ + S.d.td₂ + S.d.m * S.d.dH * S.d.dR * S.d.d₂ ∧
      L.pull S.PQ = S.d.m * S.d.dR * S.d.d₂ * (S.d.n + 2 * S.d.dH) := by
  have hPQ : S.PQ = dualVec S.t.mat (S.t.vAend hA) + S.d.kD • dualVec S.t.mat S.t.vL₁ +
      (S.d.m * S.d.dR * S.d.d₂) • dualVec S.t.mat S.t.vD := by
    rw [eq_adjugate_mulVec (S.t.det_mat.trans S.det_eq) (S.places_Q hA), mulVec_add, mulVec_add,
      mulVec_smul, mulVec_smul]
    rfl
  have hend : (((⟨S.t.A.length - 1, by omega⟩ : Fin S.t.A.length).cast (by rw [L.A_eq]) :
      Fin L.tl.A.length) : ℕ) + 1 = L.tl.A.length := by
    rw [Fin.val_cast, Fin.val_mk, L.A_eq]
    omega
  have h1 : L.pull S.PQ =
      S.d.kD * S.d.tdD * S.d.td₂ + S.d.td₂ + S.d.m * S.d.dH * S.d.dR * S.d.d₂ := by
    rw [hPQ, map_add, map_add, map_zsmul, map_zsmul, ReducedTree.vAend, L.pull_vA, L.pull_vL₁,
      L.pull_vD, L.tl.dual_vA_line L.E L.F L.e L.L_eq, L.tl.dual_vL₁_line L.E L.F L.e L.L_eq,
      L.tl.dual_vD_line L.E L.F L.e L.L_eq, hend, List.drop_length, chainDet_nil,
      L.det_branch_D, L.det_branch_L₂, L.A_eq, L.C_eq, L.H_eq, S.det_A, S.det_C, S.det_H,
      smul_eq_mul, smul_eq_mul]
    ring
  -- `1 + k_D d̃_D = x m ι₂ d_R`, from `ι_D + k_D d_D = m₁ = k_R d_R` and `k_R = x m ι_D ι₂`
  have hkey : 1 + S.d.kD * S.d.tdD = S.d.x * S.d.m * S.d.ι₂ * S.d.dR := by
    have h := S.d.rel12_D
    rw [← S.d.rel12_R, S.d.rel11_dD, ← S.d.x_mul] at h
    have h0 : S.d.ιD * (1 + S.d.kD * S.d.tdD - S.d.x * S.d.m * S.d.ι₂ * S.d.dR) = 0 := by
      linear_combination h
    have := (mul_eq_zero.1 h0).resolve_left S.d.ιD_pos.ne'
    linarith
  refine ⟨h1, ?_⟩
  rw [h1, S.d.rel11_d₂]
  rw [S.d.x_eq] at hkey
  linear_combination S.d.td₂ * hkey

end LineSetting

/-! ### Instances -/

/-- The boundary of `X̃₀^l` for `N = 9`: `E = [5]`, `l̃² = -1`, `F = [2, 2, 2]`, `L̃₂² = -2`,
`D̃² = -1`. -/
def treeLine₉ : ReducedTree := ⟨[2, 2, 2], [5], [2, 2, 2], [5, 1, 2, 2, 2], [], 1, 2, 1⟩

/-- The boundary of `X̃₀^l` for `N = 12`: `E = [2, 5]`, `l̃² = -1`, `F = [2, 2, 2]`, `L̃₂² = -2`,
`D̃² = -1`. -/
def treeLine₁₂ : ReducedTree := ⟨[2, 2, 2, 2], [2, 6], [3, 2, 2], [2, 5, 1, 2, 2, 2], [], 1, 2, 1⟩

/-- The additive map `𝒟 ↦ ∑_v (𝒟 · v) c(v)`. On a tree of determinant `-1` it sends the dual `u^*`
to `c(u)` (`ReducedTree.pullOf_dualVec`), so it serves as the field `pull` of the instances. -/
def ReducedTree.pullOf (t : ReducedTree) (c : t.Vtx → ℤ) : (t.Vtx → ℤ) →+ ℤ where
  toFun g := ∑ v, (-(t.mat *ᵥ g)) v * c v
  map_zero' := by simp
  map_add' g h := by
    simp only [mulVec_add, neg_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ReducedTree.pullOf_dualVec (t : ReducedTree) (hdet : t.det = -1) (c : t.Vtx → ℤ)
    (u : t.Vtx) : t.pullOf c (dualVec t.mat u) = c u := by
  change ∑ v, (-(t.mat *ᵥ dualVec t.mat u)) v * c v = c u
  rw [mulVec_dualVec (t.det_mat.trans hdet)]
  simp [Pi.single_apply]

/-- An instance over `PencilSetting.example₉`. -/
def LineSetting.example₉ : LineSetting PencilSetting.example₉ where
  tl := treeLine₉
  E := [5]
  e := 1
  F := [2, 2, 2]
  L_eq := rfl
  A_eq := rfl
  C_eq := rfl
  H_eq := rfl
  det_eq := by decide
  det_branch_L₂ := by decide
  det_branch_D := by decide
  pull := PencilSetting.example₉.t.pullOf
    (PencilSetting.vecOf PencilSetting.example₉.t 0 [[0, 16, 12, 8, 4], [0, 0, 0], [1]])
  pull_vA := by
    intro i
    rw [ReducedTree.pullOf_dualVec _ PencilSetting.example₉.det_eq,
      treeLine₉.dual_vA_line [5] [2, 2, 2] 1 rfl]
    revert i
    decide
  pull_vL₁ := by
    rw [ReducedTree.pullOf_dualVec _ PencilSetting.example₉.det_eq,
      treeLine₉.dual_vL₁_line [5] [2, 2, 2] 1 rfl]
    decide
  pull_vD := by
    rw [ReducedTree.pullOf_dualVec _ PencilSetting.example₉.det_eq,
      treeLine₉.dual_vD_line [5] [2, 2, 2] 1 rfl]
    decide

/-- An instance over `PencilSetting.example₁₂`. -/
def LineSetting.example₁₂ : LineSetting PencilSetting.example₁₂ where
  tl := treeLine₁₂
  E := [2, 5]
  e := 1
  F := [2, 2, 2]
  L_eq := rfl
  A_eq := rfl
  C_eq := rfl
  H_eq := rfl
  det_eq := by decide
  det_branch_L₂ := by decide
  det_branch_D := by decide
  pull := PencilSetting.example₁₂.t.pullOf
    (PencilSetting.vecOf PencilSetting.example₁₂.t 0 [[0, 0, 35, 28, 21, 14, 7], [0, 0, 0], [1]])
  pull_vA := by
    intro i
    rw [ReducedTree.pullOf_dualVec _ PencilSetting.example₁₂.det_eq,
      treeLine₁₂.dual_vA_line [2, 5] [2, 2, 2] 1 rfl]
    revert i
    decide
  pull_vL₁ := by
    rw [ReducedTree.pullOf_dualVec _ PencilSetting.example₁₂.det_eq,
      treeLine₁₂.dual_vL₁_line [2, 5] [2, 2, 2] 1 rfl]
    decide
  pull_vD := by
    rw [ReducedTree.pullOf_dualVec _ PencilSetting.example₁₂.det_eq,
      treeLine₁₂.dual_vD_line [2, 5] [2, 2, 2] 1 rfl]
    decide

end PlaneJacobian.Orevkov
