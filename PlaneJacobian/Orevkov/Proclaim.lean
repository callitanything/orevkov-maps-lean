module

public import PlaneJacobian.Orevkov.Forest

/-!
# Trees obtained by blowing up a line

Let `σ : X̃ → ℙ²` be a composition of blow-ups at points of a line `l` and at points infinitely
near to it, `L̃ = σ⁻¹(l)`, and `l̃` the proper transform of `l`. Orevkov's Proclaim 1.3
[Orevkov, *Counterexamples to the "Jacobian conjecture at infinity"*, §1.2] (`prop:O-proclaim` in
paper I, `paper/orevkov-boundary/determinants.tex`) says:

* (a) `det L̃ = -1`;
* (b) every branch of `L̃` at `l̃` has determinant `1`;
* (c) for a component `E ≠ l̃`, at most one of the branches of `L̃` at `E` that do not contain `l̃`
  has determinant different from `1`.

Orevkov's proof is the phrase "by induction on the number of blow-ups". Here the statement is
proved for weighted trees: `L̃` is rooted at `l̃`, so that the branches of `L̃` at `l̃` are the
trees of a forest `f`, and the branches at a component `E ≠ l̃` that do not contain `l̃` are the
trees below `E`.

A blow-up at a point that lies on one component only lowers the self-intersection of that
component by one and attaches a new curve of self-intersection `-1` to it. A blow-up at the
intersection point of two components lowers both self-intersections by one and puts the new curve
between them. The new curve is inserted as the first branch; the statements do not depend on the
order of the branches.

## Main definitions

* `Forest.Blown b f`: the tree with root `l̃` of self-intersection `-b` and branches `f` is
  obtained from the line (self-intersection `1`, so `b = -1`) by such blow-ups.

## Main results

* `Forest.Blown.treeDet_eq`, `Forest.Blown.allOne`, `Forest.Blown.good`: items (a), (b), (c).
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

namespace Forest

/-- `EdgeIn f f'`: the trees of `f` are the branches at a curve `v`, and `f'` is what they become
when the intersection point of `v` with the root of one of them is blown up: that tree
`cons c g _` becomes `cons 1 (cons (c + 1) g nil) _`. The self-intersection of `v` drops by one;
this is recorded where `EdgeIn` is used. -/
inductive EdgeIn : Forest → Forest → Prop
  | here (c : ℤ) (g s : Forest) : EdgeIn (cons c g s) (cons 1 (cons (c + 1) g nil) s)
  | there (b : ℤ) (ch : Forest) {s s' : Forest} :
      EdgeIn s s' → EdgeIn (cons b ch s) (cons b ch s')

/-- `Step f f'`: `f'` is obtained from `f` by one blow-up, either at a point of a curve of `f`
that lies on no other curve, or at the intersection point of two curves of `f`. -/
inductive Step : Forest → Forest → Prop
  | vertex (b : ℤ) (ch sib : Forest) :
      Step (cons b ch sib) (cons (b + 1) (cons 1 nil ch) sib)
  | edge (b : ℤ) (sib : Forest) {ch ch' : Forest} :
      EdgeIn ch ch' → Step (cons b ch sib) (cons (b + 1) ch' sib)
  | child (b : ℤ) (sib : Forest) {ch ch' : Forest} :
      Step ch ch' → Step (cons b ch sib) (cons b ch' sib)
  | sib (b : ℤ) (ch : Forest) {s s' : Forest} :
      Step s s' → Step (cons b ch s) (cons b ch s')

/-- `Blown b f`: the tree whose root has self-intersection `-b` and the trees of `f` as its
branches is obtained from a single curve of self-intersection `1` by blow-ups at points of the
total transform; the root is the proper transform of that curve. -/
inductive Blown : ℤ → Forest → Prop
  | line : Blown (-1) nil
  | vertex {b : ℤ} {f : Forest} : Blown b f → Blown (b + 1) (cons 1 nil f)
  | edge {b : ℤ} {f f' : Forest} : Blown b f → EdgeIn f f' → Blown (b + 1) f'
  | inner {b : ℤ} {f f' : Forest} : Blown b f → Step f f' → Blown b f'

/-- Every tree of the forest has determinant `1`. -/
def AllOne : Forest → Prop
  | nil => True
  | cons b ch sib => treeDet b ch = 1 ∧ AllOne sib

/-- At most one tree of the forest has determinant different from `1`. -/
def AtMostOne : Forest → Prop
  | nil => True
  | cons b ch sib => (treeDet b ch = 1 ∧ AtMostOne sib) ∨ AllOne sib

/-- For every vertex of the forest, at most one of the trees below it has determinant different
from `1`. -/
def Good : Forest → Prop
  | nil => True
  | cons _ ch sib => AtMostOne ch ∧ Good ch ∧ Good sib

/-- The list of the determinants of the trees of the forest. -/
def dets : Forest → List ℤ
  | nil => []
  | cons b ch sib => treeDet b ch :: dets sib

/-- `AllOne` depends only on the determinants of the trees. -/
theorem allOne_congr {f f' : Forest} (h : dets f = dets f') : AllOne f ↔ AllOne f' := by
  induction f generalizing f' with
  | nil => cases f' <;> simp_all [dets, AllOne]
  | cons b ch sib _ ihs =>
    cases f' with
    | nil => simp [dets] at h
    | cons b' ch' sib' =>
      simp only [dets, List.cons.injEq] at h
      simp only [AllOne, h.1, ihs h.2]

/-- `AtMostOne` depends only on the determinants of the trees. -/
theorem atMostOne_congr {f f' : Forest} (h : dets f = dets f') : AtMostOne f ↔ AtMostOne f' := by
  induction f generalizing f' with
  | nil => cases f' <;> simp_all [dets, AtMostOne]
  | cons b ch sib _ ihs =>
    cases f' with
    | nil => simp [dets] at h
    | cons b' ch' sib' =>
      simp only [dets, List.cons.injEq] at h
      simp only [AtMostOne, h.1, ihs h.2, allOne_congr h.2]

/-- A single curve of self-intersection `-1` has determinant `1`. -/
theorem treeDet_one_nil : treeDet 1 nil = 1 := rfl

/-- Blowing up an edge at the root: `det` does not change and `del` grows by `det`. -/
theorem EdgeIn.det_del {f f' : Forest} (h : EdgeIn f f') :
    det f' = det f ∧ del f' = del f + det f := by
  induction h with
  | here c g s =>
    constructor <;> simp only [det_cons, del_cons, det_nil, del_nil, treeDet] <;> ring
  | there b ch _ ih =>
    refine ⟨by simp only [det_cons, ih.1], ?_⟩
    simp only [det_cons, del_cons, ih.1, ih.2]
    ring

/-- Blowing up an edge at the root and lowering the weight of the root by one does not change the
determinant of the tree. -/
theorem EdgeIn.treeDet_eq {f f' : Forest} (h : EdgeIn f f') (b : ℤ) :
    treeDet (b + 1) f' = treeDet b f := by
  simp only [treeDet, h.det_del.1, h.det_del.2]
  ring

/-- Blowing up an edge at the root does not change the determinants of the trees. -/
theorem EdgeIn.dets_eq {f f' : Forest} (h : EdgeIn f f') : dets f' = dets f := by
  induction h with
  | here c g s =>
    simp only [dets, List.cons.injEq, and_true]
    simp only [treeDet, det_cons, del_cons, det_nil, del_nil]
    ring
  | there b ch _ ih => simp only [dets, ih]

/-- Blowing up an edge at the root keeps `Good`. -/
theorem EdgeIn.good {f f' : Forest} (h : EdgeIn f f') (hf : Good f) : Good f' := by
  induction h with
  | here c g s => simp_all [Good, AtMostOne, AllOne]
  | there b ch _ ih => exact ⟨hf.1, hf.2.1, ih hf.2.2⟩

/-- A blow-up inside the forest changes neither `det` nor `del`. -/
theorem Step.det_del {f f' : Forest} (h : Step f f') : det f' = det f ∧ del f' = del f := by
  induction h with
  | vertex b ch sib =>
    constructor <;> simp only [det_cons, del_cons, det_nil, del_nil, treeDet] <;> ring
  | edge b sib he => simp only [det_cons, del_cons, he.treeDet_eq, he.det_del.1, and_self]
  | child b sib _ ih => simp only [det_cons, del_cons, treeDet, ih.1, ih.2, and_self]
  | sib b ch _ ih => simp only [det_cons, del_cons, ih.1, ih.2, and_self]

/-- A blow-up inside the forest does not change the determinants of the trees. -/
theorem Step.dets_eq {f f' : Forest} (h : Step f f') : dets f' = dets f := by
  induction h with
  | vertex b ch sib => simp only [dets, treeDet_blowUp_vertex]
  | edge b sib he => simp only [dets, he.treeDet_eq]
  | child b sib hs _ => simp only [dets, treeDet, hs.det_del.1, hs.det_del.2]
  | sib b ch _ ih => simp only [dets, ih]

/-- A blow-up inside the forest keeps `Good`. -/
theorem Step.good {f f' : Forest} (h : Step f f') (hf : Good f) : Good f' := by
  induction h with
  | vertex b ch sib =>
    exact ⟨Or.inl ⟨treeDet_one_nil, hf.1⟩, ⟨trivial, trivial, hf.2.1⟩, hf.2.2⟩
  | edge b sib he =>
    exact ⟨(atMostOne_congr he.dets_eq).mpr hf.1, he.good hf.2.1, hf.2.2⟩
  | child b sib hs ih =>
    exact ⟨(atMostOne_congr hs.dets_eq).mpr hf.1, ih hf.2.1, hf.2.2⟩
  | sib b ch _ ih => exact ⟨hf.1, hf.2.1, ih hf.2.2⟩

/-- Item (a) of Proclaim 1.3: the determinant of the total transform of the line is `-1`. -/
theorem Blown.treeDet_eq {b : ℤ} {f : Forest} (h : Blown b f) : treeDet b f = -1 := by
  induction h with
  | line => rfl
  | vertex _ ih => rw [treeDet_blowUp_vertex, ih]
  | edge _ he ih => rw [he.treeDet_eq, ih]
  | inner _ hs ih => rw [← ih, treeDet, treeDet, hs.det_del.1, hs.det_del.2]

/-- Item (b) of Proclaim 1.3: every branch at the proper transform of the line has determinant
`1`. -/
theorem Blown.allOne {b : ℤ} {f : Forest} (h : Blown b f) : AllOne f := by
  induction h with
  | line => trivial
  | vertex _ ih => exact ⟨treeDet_one_nil, ih⟩
  | edge _ he ih => exact (allOne_congr he.dets_eq).mpr ih
  | inner _ hs ih => exact (allOne_congr hs.dets_eq).mpr ih

/-- Item (c) of Proclaim 1.3: at a component other than the proper transform of the line, at most
one of the branches that do not contain the proper transform of the line has determinant
different from `1`. -/
theorem Blown.good {b : ℤ} {f : Forest} (h : Blown b f) : Good f := by
  induction h with
  | line => trivial
  | vertex _ ih => exact ⟨trivial, trivial, ih⟩
  | edge _ he ih => exact he.good ih
  | inner _ hs ih => exact hs.good ih

end Forest

end PlaneJacobian.Orevkov
