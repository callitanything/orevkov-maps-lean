module

public import PlaneJacobian.Orevkov.Forest

/-!
# The contracted boundary of an Orevkov map

The boundary `∂X̃₀` of the contracted compactification of an Orevkov map (`def:reduced` in paper IV,
`paper/boundary-pencil/boundary.tex`) is a tree of the shape

  `A − L̃₁ − B − L̃₂ − Λ − D̃ − H`,  `L̃₂ − C`,

where `A`, `B`, `C`, `Λ`, `H` are linear chains of unnamed curves. This file states the facts about
such a tree that paper IV uses, for every tree of this shape; the geometry enters only through the
hypotheses (the determinant of the whole tree is `-1`, and the branch at `L̃₂` that contains `L̃₁`
has determinant `1`).

## Main results

* `Forest.det_append`, `Forest.treeDet_mul_chainDet`: the determinant of a concatenation of forests,
  and the edge formula across a chain (item (c) of the determinant lemma, `lem:det` in paper I).
* `Forest.isCoprime_of_treeDet_eq_neg_one`: in a tree of determinant `-1`, the determinant of a
  branch at a vertex is prime to the product of the determinants of the other branches.
* `ReducedTree.isCoprime`: the coprimality at the three twigs (`thm:coprime` in paper IV).
* `ReducedTree.weights`: the two relations of `lem:weights` in paper IV that come from the tree.
* `ReducedTree.qA_eq_and_b₁_eq_one`: item (a) of `thm:pencil-one` in paper IV.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

namespace Forest

/-- The trees of `f` followed by the trees of `g`. -/
def append : Forest → Forest → Forest
  | nil, g => g
  | cons b ch sib, g => cons b ch (append sib g)

/-- The forest with one tree: the chain `l`, listed from the end at which it is attached, followed
by a vertex of self-intersection `-b` whose further branches are the trees of `f`. -/
def chainTo : List ℤ → ℤ → Forest → Forest
  | [], b, f => cons b f nil
  | c :: l, b, f => cons c (chainTo l b f) nil

/-- `det_append` and `del_append` together, by induction on the first forest. -/
theorem detPair_append (f g : Forest) :
    det (append f g) = det f * det g ∧ del (append f g) = del f * det g + det f * del g := by
  induction f with
  | nil => simp [append]
  | cons b ch sib _ ih =>
    simp only [append, det_cons, del_cons, ih.1, ih.2]
    constructor <;> ring

theorem det_append (f g : Forest) : det (append f g) = det f * det g :=
  (detPair_append f g).1

theorem del_append (f g : Forest) : del (append f g) = del f * det g + det f * del g :=
  (detPair_append f g).2

/-- The vertex formula with the branches split into two forests. -/
theorem treeDet_append (a : ℤ) (f g : Forest) :
    treeDet a (append f g) = det f * treeDet a g - del f * det g := by
  simp only [treeDet, det_append, del_append]
  ring

/-- A chain followed by a vertex with a chain as its only branch is a chain. -/
theorem chainTo_ofChain (l : List ℤ) (b : ℤ) (m : List ℤ) :
    chainTo l b (ofChain m) = ofChain (l ++ b :: m) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [chainTo, ih, ofChain]

end Forest

/-- The entries of the transfer matrix after adding a vertex at the front of the chain. -/
theorem chainProd_cons_entries (b : ℤ) (l : List ℤ) :
    chainProd (b :: l) 0 0 = b * chainProd l 0 0 - chainProd l 1 0 ∧
      chainProd (b :: l) 0 1 = b * chainProd l 0 1 - chainProd l 1 1 ∧
      chainProd (b :: l) 1 0 = chainProd l 0 0 ∧ chainProd (b :: l) 1 1 = chainProd l 0 1 := by
  simp [chainProd_cons, Matrix.mul_apply, Fin.sum_univ_two, chainStep, sub_eq_add_neg]

/-- The entries of the transfer matrix after adding a vertex at the end of the chain. -/
theorem chainProd_concat_entries (b : ℤ) (l : List ℤ) :
    chainProd (l ++ [b]) 0 0 = b * chainProd l 0 0 + chainProd l 0 1 ∧
      chainProd (l ++ [b]) 0 1 = -chainProd l 0 0 ∧
      chainProd (l ++ [b]) 1 0 = b * chainProd l 1 0 + chainProd l 1 1 ∧
      chainProd (l ++ [b]) 1 1 = -chainProd l 1 0 := by
  simp [chainProd, Matrix.mul_apply, Fin.sum_univ_two, chainStep, mul_comm]

/-- The transfer matrix of the reversed chain: `J Pᵀ J` with `J = diag(1, -1)`. -/
theorem chainProd_reverse (l : List ℤ) :
    chainProd l.reverse 0 0 = chainProd l 0 0 ∧ chainProd l.reverse 0 1 = -chainProd l 1 0 ∧
      chainProd l.reverse 1 0 = -chainProd l 0 1 ∧ chainProd l.reverse 1 1 = chainProd l 1 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h00, h01, h10, h11⟩ := ih
    obtain ⟨c00, c01, c10, c11⟩ := chainProd_cons_entries b l
    obtain ⟨e00, e01, e10, e11⟩ := chainProd_concat_entries b l.reverse
    rw [List.reverse_cons, e00, e01, e10, e11, c00, c01, c10, c11, h00, h01, h10, h11]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The transfer matrices have determinant `1`. -/
theorem chainProd_det (l : List ℤ) :
    chainProd l 0 0 * chainProd l 1 1 - chainProd l 0 1 * chainProd l 1 0 = 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨c00, c01, c10, c11⟩ := chainProd_cons_entries b l
    rw [c00, c01, c10, c11]
    linear_combination ih

/-- `chainProd l 0 1` is minus the determinant of the chain without its last vertex, with the
convention of `tailDet` for the empty chain. -/
theorem chainProd_zero_one_eq (l : List ℤ) : chainProd l 0 1 = -tailDet l.reverse := by
  rw [← chainProd_one_zero, (chainProd_reverse l).2.2.1]
  ring

namespace Forest

/-- The pair `(det, del)` of `chainTo l b g` is the transfer matrix of the chain applied to the pair
of the tree at its far end. -/
theorem detPair_chainTo (l : List ℤ) (b : ℤ) (g : Forest) :
    det (chainTo l b g) = chainProd l 0 0 * treeDet b g + chainProd l 0 1 * det g ∧
      del (chainTo l b g) = chainProd l 1 0 * treeDet b g + chainProd l 1 1 * det g := by
  induction l with
  | nil => simp [chainTo, det_cons, del_cons]
  | cons c l ih =>
    obtain ⟨c00, c01, c10, c11⟩ := chainProd_cons_entries c l
    rw [chainTo, det_cons, del_cons, det_nil, del_nil, treeDet, ih.1, ih.2, c00, c01, c10, c11]
    constructor <;> ring

/-- Moving the root along a chain to the vertex at its other end does not change the determinant. -/
theorem treeDet_append_chainTo (a b : ℤ) (l : List ℤ) (f g : Forest) :
    treeDet a (append (chainTo l b g) f) = treeDet b (append (chainTo l.reverse a f) g) := by
  obtain ⟨h00, h01, h10, h11⟩ := chainProd_reverse l
  rw [treeDet_append, treeDet_append, (detPair_chainTo l b g).1, (detPair_chainTo l b g).2,
    (detPair_chainTo l.reverse a f).1, (detPair_chainTo l.reverse a f).2, h00, h01, h10, h11]
  ring

/-- If the root has determinant `-1` for some split of its branches, the two parts have coprime
determinants. -/
theorem isCoprime_of_treeDet_append_eq_neg_one {a : ℤ} {f g : Forest}
    (h : treeDet a (append f g) = -1) : IsCoprime (det f) (det g) := by
  rw [treeDet_append] at h
  exact ⟨-treeDet a g, del f, by linear_combination -h⟩

/-- The edge formula across a chain (item (c) of `lem:det` in paper I). The tree has the root `u`
of self-intersection `-a`, whose branches are the tree `chainTo l b g` (the chain `l` from `u` to a
vertex `v` of self-intersection `-b`, with the further branches `g` at `v`) and the trees of `f`.
Let `Γ_s ∋ u` and `Γ_t ∋ v` be the two parts of the tree obtained by removing the chain `Λ`. Then
`det Γ · det Λ = det(Γ_t ∪ Λ) det(Γ_s ∪ Λ) - det(Γ_s ∖ u) det(Γ_t ∖ v)`: the first two factors are
the determinants of the branches at `u` and at `v` that contain the chain, and the others are the
products of the determinants of the other branches at `u` and at `v`. -/
theorem treeDet_mul_chainDet (a b : ℤ) (l : List ℤ) (f g : Forest) :
    treeDet a (append (chainTo l b g) f) * chainDet l =
      det (chainTo l b g) * det (chainTo l.reverse a f) - det f * det g := by
  obtain ⟨h00, h01, h10, h11⟩ := chainProd_reverse l
  have hdet := chainProd_det l
  rw [treeDet_append, (detPair_chainTo l b g).1, (detPair_chainTo l b g).2,
    (detPair_chainTo l.reverse a f).1, h00, h01, ← chainProd_zero_zero]
  linear_combination (-(det f * det g)) * hdet

/-- In a tree of determinant `-1`, the determinant of a branch at the root is prime to the product
of the determinants of the other branches at the root. -/
theorem isCoprime_of_treeDet_eq_neg_one {a c : ℤ} {g s : Forest}
    (h : treeDet a (cons c g s) = -1) : IsCoprime (treeDet c g) (det s) := by
  rw [treeDet_edge] at h
  exact ⟨-treeDet a s, det g, by linear_combination -h⟩

end Forest

open Forest

/-- A tree of the shape `A − L̃₁ − B − L̃₂ − Λ − D̃ − H`, `L̃₂ − C`. The chains are lists of minus
self-intersection numbers: `A` from `L̃₁` outwards (its first vertex is `w₁`), `B` from `L̃₂` to
`L̃₁`, `C` from `L̃₂` outwards, `Λ` (the field `L`) from `L̃₂` to `D̃`, `H` from `D̃` outwards. The
named curves have the self-intersections `-b₁`, `-b₂`, `-bD`. On the contracted boundary `∂X̃₀`,
paper IV writes these chains as `A = γ̃⁰_D`, `B = γ̃⁰_Q`, `C = γ̃⁰₂`, `L = Λ⁰` and `H = H⁰`. -/
structure ReducedTree where
  A : List ℤ
  B : List ℤ
  C : List ℤ
  L : List ℤ
  H : List ℤ
  b₁ : ℤ
  b₂ : ℤ
  bD : ℤ

namespace ReducedTree

variable (t : ReducedTree)

/-- The branch at `L̃₂` that contains `L̃₁`: the chain `B`, then `L̃₁`, then `A`. -/
def branchL₁ : Forest := chainTo t.B t.b₁ (ofChain t.A)

/-- The branch at `L̃₂` that contains `D̃`: the chain `Λ`, then `D̃`, then `H`. -/
def branchD : Forest := chainTo t.L t.bD (ofChain t.H)

/-- The determinant of the whole tree, expanded at `L̃₂`. -/
def det : ℤ := treeDet t.b₂ (append t.branchL₁ (append (ofChain t.C) t.branchD))

/-- `d_A⁰`: the determinant of the branch at `L̃₂` that contains `D̃`. -/
def dA₀ : ℤ := Forest.det t.branchD

/-- `d̃₁⁰`: the determinant of the branch at `L̃₁` that contains `L̃₂`. -/
def td₁₀ : ℤ := Forest.det (chainTo t.B.reverse t.b₂ (append (ofChain t.C) t.branchD))

/-- `x`: minus the determinant of the branch at `D̃` that contains `L̃₂`. Paper IV writes it as
`-d_∞`. -/
def x : ℤ := -Forest.det (chainTo t.L.reverse t.b₂ (append t.branchL₁ (ofChain t.C)))

/-- `q_A`: the determinant of `A` without its vertex `w₁`. -/
def qA : ℤ := chainDet t.A.tail

/-- The determinant of the whole tree, expanded at `L̃₁`. -/
theorem det_eq_at_L₁ :
    t.det = treeDet t.b₁ (append (chainTo t.B.reverse t.b₂ (append (ofChain t.C) t.branchD))
      (ofChain t.A)) :=
  treeDet_append_chainTo _ _ _ _ _

/-- The determinant of the whole tree, expanded at `L̃₂` with the branch containing `D̃` first. -/
theorem det_eq_branchD_first :
    t.det = treeDet t.b₂ (append t.branchD (append t.branchL₁ (ofChain t.C))) := by
  simp only [ReducedTree.det, det_append, del_append, treeDet]
  ring

/-- The determinant of the whole tree, expanded at `L̃₂` with the twig `C` first. -/
theorem det_eq_C_first :
    t.det = treeDet t.b₂ (append (ofChain t.C) (append t.branchL₁ t.branchD)) := by
  simp only [ReducedTree.det, det_append, del_append, treeDet]
  ring

/-- The determinant of the whole tree, expanded at `D̃`. -/
theorem det_eq_at_D :
    t.det = treeDet t.bD (append (chainTo t.L.reverse t.b₂ (append t.branchL₁ (ofChain t.C)))
      (ofChain t.H)) :=
  (det_eq_branchD_first t).trans (treeDet_append_chainTo _ _ _ _ _)

/-- The branch `branchL₁` is the chain `B`, `L̃₁`, `A`. -/
theorem det_branchL₁ : Forest.det t.branchL₁ = chainDet (t.B ++ t.b₁ :: t.A) := by
  rw [branchL₁, chainTo_ofChain, det_ofChain]

/-- The coprimality at the twigs `A`, `C`, `H` (`thm:coprime` in paper IV, before the relations
are used): `gcd(d̃_D, d̃₁⁰) = gcd(d̃₂, d_A⁰) = gcd(d_H, x) = 1`. -/
theorem isCoprime (hdet : t.det = -1) :
    IsCoprime (chainDet t.A) t.td₁₀ ∧ IsCoprime (chainDet t.C) t.dA₀ ∧
      IsCoprime (chainDet t.H) t.x := by
  refine ⟨?_, ?_, ?_⟩
  · have h := isCoprime_of_treeDet_append_eq_neg_one ((det_eq_at_L₁ t).symm.trans hdet)
    rw [det_ofChain] at h
    exact h.symm
  · have h := isCoprime_of_treeDet_append_eq_neg_one ((det_eq_C_first t).symm.trans hdet)
    rw [det_ofChain, det_append] at h
    exact h.of_mul_right_right
  · have h := isCoprime_of_treeDet_append_eq_neg_one ((det_eq_at_D t).symm.trans hdet)
    rw [det_ofChain] at h
    rw [x]
    exact h.symm.neg_right

/-- The relations of `lem:weights` in paper IV that come from the tree:
`x d_A⁰ = d_Λ - d_H d̃₂` and `d̃₁⁰ = d̃_D d̃₂ d_A⁰ - d̃_Q`, with `d_Λ = det Λ`, `d_H = det H`,
`d̃_D = det A`, `d̃₂ = det C`, `d̃_Q = det B`. -/
theorem weights (hdet : t.det = -1) (hT : Forest.det t.branchL₁ = 1) :
    t.x * t.dA₀ = chainDet t.L - chainDet t.H * chainDet t.C ∧
      t.td₁₀ = chainDet t.A * chainDet t.C * t.dA₀ - chainDet t.B := by
  constructor
  · have h := treeDet_mul_chainDet t.b₂ t.bD t.L (append t.branchL₁ (ofChain t.C)) (ofChain t.H)
    rw [← branchD, ← det_eq_branchD_first, hdet, det_append, hT, det_ofChain, det_ofChain] at h
    rw [x, dA₀]
    linear_combination h
  · have h := treeDet_mul_chainDet t.b₂ t.b₁ t.B (append (ofChain t.C) t.branchD) (ofChain t.A)
    rw [← branchL₁, ← ReducedTree.det, hdet, hT, det_append, det_ofChain, det_ofChain] at h
    rw [td₁₀, dA₀]
    linear_combination -h

/-- Item (a) of `thm:pencil-one` in paper IV: under `(N1)` (in the form `x d̃_Q = d_Λ d̃_D d̃₂ - 1`
of the relation (Or10)) and `(N2)` (`x < d̃_D`), `q_A = x` and `L̃₁` is a `(-1)`-curve. The proof
needs only the branch `B`, `L̃₁`, `A` of determinant `1`, not the determinant of the whole tree. -/
theorem qA_eq_and_b₁_eq_one (hT : Forest.det t.branchL₁ = 1)
    (hA : ∀ b ∈ t.A, 2 ≤ b) (hB : ∀ b ∈ t.B, 2 ≤ b) (hC : ∀ b ∈ t.C, 2 ≤ b)
    (hL : ∀ b ∈ t.L, 2 ≤ b) (hx : 1 ≤ t.x)
    (hN1 : t.x * chainDet t.B = chainDet t.L * chainDet t.A * chainDet t.C - 1)
    (hN2 : t.x < chainDet t.A) :
    t.qA = t.x ∧ t.b₁ = 1 := by
  -- the chain `B`, `L̃₁`, `A` of determinant `1`, expanded at `L̃₁`
  have hchain : chainDet t.B * (t.b₁ * chainDet t.A - tailDet t.A) -
      tailDet t.B.reverse * chainDet t.A = 1 := by
    rw [det_branchL₁, chainDet_append_eq_mul, chainProd_zero_zero, chainProd_zero_one_eq,
      chainDet_cons, tailDet_cons] at hT
    linear_combination hT
  have hAne : t.A ≠ [] := by
    rintro hA0
    rw [hA0, chainDet_nil] at hN2
    omega
  have hqA : t.qA = tailDet t.A := (tailDet_of_ne_nil hAne).symm
  obtain ⟨hqA0, hqA1⟩ := tailDet_bounds hA
  have hBr : ∀ b ∈ t.B.reverse, 2 ≤ b := fun b hb => hB b (List.mem_reverse.1 hb)
  obtain ⟨hqB0, hqB1⟩ := tailDet_bounds hBr
  rw [chainDet_reverse] at hqB1
  have hL1 := one_le_chainDet hL
  have hC1 := one_le_chainDet hC
  -- `q_A ≡ x` modulo `d̃_D`
  have hcop : IsCoprime (chainDet t.A) (chainDet t.B) :=
    ⟨-tailDet t.B.reverse, t.b₁ * chainDet t.A - tailDet t.A, by linear_combination hchain⟩
  have hdvd : chainDet t.A ∣ (tailDet t.A - t.x) * chainDet t.B :=
    ⟨chainDet t.B * t.b₁ - tailDet t.B.reverse - chainDet t.L * chainDet t.C, by
      linear_combination -hchain - hN1⟩
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  have hqx : tailDet t.A = t.x := by
    rw [hk0, mul_zero] at hk
    linarith
  refine ⟨hqA.trans hqx, ?_⟩
  -- `b₁ d̃_Q = d_Λ d̃₂ + q_B` with `d_Λ d̃₂ ≤ d̃_Q`
  have hb : chainDet t.A * (chainDet t.B * t.b₁ - chainDet t.L * chainDet t.C -
      tailDet t.B.reverse) = 0 := by
    rw [hqx] at hchain
    linear_combination hchain + hN1
  have hb' : chainDet t.B * t.b₁ = chainDet t.L * chainDet t.C + tailDet t.B.reverse := by
    have hA0 : chainDet t.A ≠ 0 := by omega
    have := (mul_eq_zero.1 hb).resolve_left hA0
    linarith
  have hSC : 1 ≤ chainDet t.L * chainDet t.C := by nlinarith
  have hQ : chainDet t.L * chainDet t.C ≤ chainDet t.B := by
    have h1 : chainDet t.L * chainDet t.C * (t.x + 1) ≤
        chainDet t.L * chainDet t.C * chainDet t.A :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  have h1 : 1 ≤ t.b₁ := by nlinarith
  have h2 : t.b₁ ≤ 1 := by nlinarith
  omega

end ReducedTree

end PlaneJacobian.Orevkov
