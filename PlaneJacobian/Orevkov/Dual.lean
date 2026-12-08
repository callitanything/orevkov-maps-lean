module

public import PlaneJacobian.Orevkov.Forest

/-!
# Dual coefficients on a tree of curves

Let `Γ` be a tree of curves and `u`, `v` two of its components. Let `ℓ(u, v)` be the product of
the determinants of the connected components of what remains of `Γ` after removing the vertices
of the path from `u` to `v`. The proof of the lemma on dual coefficients (`lem:dual` in paper I,
`paper/orevkov-boundary/determinants.tex`) shows that for every component `w`

  `∑_v ℓ(u, v) (v · w) = -det Γ` if `w = u`, and `= 0` otherwise.

When `det Γ = -1`, the numbers `ℓ(u, v)` are therefore the coefficients of the divisor `u^*`
supported on `Γ` with `u^* · w = δ_{uw}`.

In this file the tree is rooted at `u`: the root has self-intersection `-b`, and its branches are
the trees of a forest `f` (`Forest.treeDet b f` is the determinant of the tree). A vertex other
than the root is given by its *address*, a non-empty list of natural numbers: `[i]` is the root
of the `i`-th tree of `f`, and `i :: p` is the vertex at the address `p` among the vertices below
that root. The empty list is the address of the root `u`.

Since `v · w = 1` for neighbours and `w · w = -c` if `w` has self-intersection `-c`, the relation
at `w` reads `c * ℓ(u, w) - ∑ ℓ(u, v) = det Γ * δ_{uw}`, the sum being over the neighbours `v` of
`w`.

## Main definitions

* `Forest.ell f p`: the number `ℓ(u, v)` for the vertex `v` at the address `p`.

## Main results

* `Forest.ell_relation_root`: the relation at `w = u`.
* `Forest.ell_relation`: the relation at a vertex `w ≠ u`.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

namespace Forest

/-- The number of trees of the forest. -/
def length : Forest → ℕ
  | nil => 0
  | cons _ _ sib => sib.length + 1

/-- The `i`-th tree of the forest, as the pair of the weight of its root and the forest of the
branches of the root; `none` if the forest has at most `i` trees. -/
def get? : Forest → ℕ → Option (ℤ × Forest)
  | nil, _ => none
  | cons b ch _, 0 => some (b, ch)
  | cons _ _ sib, i + 1 => sib.get? i

/-- The forest without its `i`-th tree (the forest itself if it has at most `i` trees). -/
def erase : Forest → ℕ → Forest
  | nil, _ => nil
  | cons _ _ sib, 0 => sib
  | cons b ch sib, i + 1 => cons b ch (sib.erase i)

/-- The vertex at a non-empty address, as the pair of its weight and the forest of its branches
away from the root; `none` for the empty address and if there is no vertex at the address. -/
def subtreeAt : Forest → List ℕ → Option (ℤ × Forest)
  | _, [] => none
  | f, [i] => f.get? i
  | f, i :: j :: p => (f.get? i).bind fun t => subtreeAt t.2 (j :: p)

/-- `ell f p` is `ℓ(u, v)` for the tree whose root `u` has the trees of `f` as its branches and
the vertex `v` at the address `p`: the product of the determinants of the connected components
that remain after removing the vertices of the path from `u` to `v`. It is `0` if there is no
vertex at the address `p`. The weight of the root does not enter. -/
def ell : Forest → List ℕ → ℤ
  | f, [] => f.det
  | f, i :: p =>
    match f.get? i with
    | none => 0
    | some (_, g) => (f.erase i).det * ell g p

/-- Removing a later tree multiplies `ell` by the determinant of the first tree. -/
theorem ell_cons_succ (b : ℤ) (ch sib : Forest) (j : ℕ) (p : List ℕ) :
    ell (cons b ch sib) ((j + 1) :: p) = treeDet b ch * ell sib (j :: p) := by
  simp only [ell, get?, erase]
  cases sib.get? j with
  | none => simp
  | some t => simp only [det_cons]; ring

/-- `ell` at an address through a tree that exists. -/
theorem ell_cons_of_get? {f : Forest} {i : ℕ} {c : ℤ} {g : Forest} (h : f.get? i = some (c, g))
    (p : List ℕ) : ell f (i :: p) = (f.erase i).det * ell g p := by
  simp only [ell, h]

/-- The determinant of a forest is the determinant of one of its trees times that of the rest. -/
theorem det_eq_of_get? {f : Forest} {i : ℕ} {c : ℤ} {g : Forest} (h : f.get? i = some (c, g)) :
    f.det = treeDet c g * (f.erase i).det := by
  induction f generalizing i with
  | nil => simp [get?] at h
  | cons b ch sib _ ihs =>
    cases i with
    | zero =>
      simp only [get?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [erase, det_cons]
    | succ i =>
      simp only [get?] at h
      simp only [erase, det_cons, ihs h]
      ring

/-- `subtreeAt` at an address of length at least two goes through the first tree. -/
theorem subtreeAt_cons_of_ne_nil (f : Forest) (i : ℕ) {p : List ℕ} (hp : p ≠ []) :
    subtreeAt f (i :: p) = (f.get? i).bind fun t => subtreeAt t.2 p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons j p => rfl

/-- The numbers `ℓ(u, v)` at the neighbours `v` of the root `u` add up to `del`. -/
theorem sum_ell_singleton (f : Forest) :
    ∑ j ∈ Finset.range f.length, ell f [j] = f.del := by
  induction f with
  | nil => simp [length]
  | cons b ch sib _ ihs =>
    simp only [length, Finset.sum_range_succ', ell_cons_succ, ← Finset.mul_sum, ihs, del_cons]
    simp only [ell, get?, erase]
    ring

/-- The relation at the root `u`, of self-intersection `-b`: `b * ℓ(u, u)` minus the sum of
`ℓ(u, v)` over the neighbours `v` of `u` is the determinant of the tree. -/
theorem ell_relation_root (b : ℤ) (f : Forest) :
    b * ell f [] - ∑ j ∈ Finset.range f.length, ell f [j] = treeDet b f := by
  rw [sum_ell_singleton]
  rfl

/-- The relation at a vertex `w` other than the root. The vertex `w` is at the address
`q ++ [i]`, has self-intersection `-c`, and `g` is the forest of its branches away from the root.
Its neighbours are the vertex at the address `q` (the root if `q = []`) and the roots of the trees
of `g`, at the addresses `q ++ [i, j]`. -/
theorem ell_relation (f : Forest) (q : List ℕ) (i : ℕ) (c : ℤ) (g : Forest)
    (h : subtreeAt f (q ++ [i]) = some (c, g)) :
    c * ell f (q ++ [i]) - ell f q - ∑ j ∈ Finset.range g.length, ell f (q ++ [i, j]) = 0 := by
  induction q generalizing f with
  | nil =>
    simp only [List.nil_append, subtreeAt] at h
    simp only [List.nil_append, ell_cons_of_get? h, ← Finset.mul_sum, sum_ell_singleton]
    simp only [ell]
    rw [det_eq_of_get? h, treeDet]
    ring
  | cons i₀ q ih =>
    simp only [List.cons_append] at h ⊢
    rw [subtreeAt_cons_of_ne_nil _ _ (by simp)] at h
    obtain ⟨⟨c₀, g₀⟩, h₀, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [ell_cons_of_get? h₀, ← Finset.mul_sum]
    have := ih g₀ h
    linear_combination (f.erase i₀).det * this

end Forest

end PlaneJacobian.Orevkov
