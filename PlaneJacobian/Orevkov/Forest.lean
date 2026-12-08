module

public import Mathlib.Tactic.Ring
public import PlaneJacobian.Orevkov.Chain

/-!
# Determinants of trees of curves

A tree of smooth rational curves meeting transversally has an intersection matrix; its
*determinant*, in the convention of [Orevkov, *Counterexamples to the "Jacobian conjecture at
infinity"*, §1], is the determinant of minus this matrix. This file treats rooted trees and
forests in the first-child/next-sibling encoding and defines the determinant by the vertex
formula (expansion at the root), which is item (a) of the determinant lemma (`lem:det` in paper I,
`paper/orevkov-boundary/determinants.tex`).

For a forest `f` (a list of rooted trees) two integers are defined together:

* `f.det`: the product of the determinants of the trees of `f`;
* `f.del`: the sum, over the trees `t` of `f`, of the determinant of `t` without its root times
  the determinants of the other trees.

If a vertex of self-intersection `-b` has the trees of `f` as its branches, the vertex formula
says that the determinant of the whole tree is `b * f.det - f.del` (`Forest.treeDet`).

## Main results

* `Forest.det_swap`, `Forest.del_swap`: the order of the branches does not matter.
* `Forest.treeDet_edge`: the edge formula (item (b) of the determinant lemma).
* `Forest.treeDet_reroot`: moving the root to a neighbouring vertex does not change the
  determinant.
* `Forest.treeDet_blowUp_vertex`, `Forest.treeDet_blowUp_edge` and the versions for `det`:
  invariance under blow-ups (item (d)).
* `Forest.det_ofChain`, `Forest.del_ofChain`: for a linear chain this is `chainDet`.
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

/-- A forest of rooted trees of curves, in the first-child/next-sibling encoding: `cons b ch sib`
is a tree whose root has self-intersection `-b` and whose branches away from the root are the
trees of `ch`, followed by the trees of `sib`. -/
inductive Forest where
  | nil : Forest
  | cons (b : ℤ) (ch sib : Forest) : Forest

namespace Forest

/-- The pair `(det f, del f)`; see the module docstring. -/
def detPair : Forest → ℤ × ℤ
  | nil => (1, 0)
  | cons b ch sib =>
    let p := detPair ch
    let q := detPair sib
    ((b * p.1 - p.2) * q.1, p.1 * q.1 + (b * p.1 - p.2) * q.2)

/-- The product of the determinants of the trees of the forest. -/
def det (f : Forest) : ℤ := (detPair f).1

/-- The sum, over the trees of the forest, of the determinant of the tree without its root times
the determinants of the other trees. -/
def del (f : Forest) : ℤ := (detPair f).2

/-- The determinant of the tree whose root has self-intersection `-b` and whose branches are the
trees of `f`: the vertex formula. -/
def treeDet (b : ℤ) (f : Forest) : ℤ := b * f.det - f.del

@[simp] theorem det_nil : det nil = 1 := rfl

@[simp] theorem del_nil : del nil = 0 := rfl

theorem det_cons (b : ℤ) (ch sib : Forest) :
    det (cons b ch sib) = treeDet b ch * det sib := rfl

theorem del_cons (b : ℤ) (ch sib : Forest) :
    del (cons b ch sib) = det ch * det sib + treeDet b ch * del sib := rfl

/-- The order of two neighbouring branches does not matter for `det`. -/
theorem det_swap (b c : ℤ) (ch ch' sib : Forest) :
    det (cons b ch (cons c ch' sib)) = det (cons c ch' (cons b ch sib)) := by
  simp only [det_cons, treeDet]
  ring

/-- The order of two neighbouring branches does not matter for `del`. -/
theorem del_swap (b c : ℤ) (ch ch' sib : Forest) :
    del (cons b ch (cons c ch' sib)) = del (cons c ch' (cons b ch sib)) := by
  simp only [det_cons, del_cons, treeDet]
  ring

/-- The edge formula: cut the tree at the edge between the root (weight `b`, other branches `s`)
and its first neighbour (weight `c`, branches `g` away from the root). -/
theorem treeDet_edge (b c : ℤ) (g s : Forest) :
    treeDet b (cons c g s) = treeDet c g * treeDet b s - det g * det s := by
  simp only [det_cons, del_cons, treeDet]
  ring

/-- Moving the root to a neighbouring vertex does not change the determinant. -/
theorem treeDet_reroot (b c : ℤ) (g s : Forest) :
    treeDet c (cons b s g) = treeDet b (cons c g s) := by
  simp only [det_cons, del_cons, treeDet]
  ring

/-- Blowing up a point of the root curve that lies on no other curve: the determinant of the
tree does not change. -/
theorem treeDet_blowUp_vertex (b : ℤ) (f : Forest) :
    treeDet (b + 1) (cons 1 nil f) = treeDet b f := by
  simp only [det_cons, del_cons, det_nil, del_nil, treeDet]
  ring

/-- The same blow-up does not change the determinant of the tree without its root. -/
theorem det_blowUp_vertex (f : Forest) : det (cons 1 nil f) = det f := by
  simp only [det_cons, det_nil, del_nil, treeDet]
  ring

/-- Blowing up the intersection point of the root curve and its first neighbour: the determinant
of the tree does not change. -/
theorem treeDet_blowUp_edge (b c : ℤ) (g s : Forest) :
    treeDet (b + 1) (cons 1 (cons (c + 1) g nil) s) = treeDet b (cons c g s) := by
  simp only [det_cons, del_cons, det_nil, del_nil, treeDet]
  ring

/-- The same blow-up does not change the determinant of the tree without its root. -/
theorem det_blowUp_edge (c : ℤ) (g s : Forest) :
    det (cons 1 (cons (c + 1) g nil) s) = det (cons c g s) := by
  simp only [det_cons, del_cons, det_nil, del_nil, treeDet]
  ring

/-- A linear chain, rooted at its first vertex, as a forest with one tree. -/
def ofChain : List ℤ → Forest
  | [] => nil
  | b :: l => cons b (ofChain l) nil

/-- `det_ofChain` and `del_ofChain` together, by induction on the chain. -/
theorem detPair_ofChain (l : List ℤ) :
    det (ofChain l) = chainDet l ∧ del (ofChain l) = tailDet l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih =>
    simp only [ofChain, det_cons, del_cons, det_nil, del_nil, treeDet, ih.1, ih.2, chainDet_cons,
      tailDet_cons]
    constructor <;> ring

theorem det_ofChain (l : List ℤ) : det (ofChain l) = chainDet l :=
  (detPair_ofChain l).1

theorem del_ofChain (l : List ℤ) : del (ofChain l) = tailDet l :=
  (detPair_ofChain l).2

end Forest

end PlaneJacobian.Orevkov
