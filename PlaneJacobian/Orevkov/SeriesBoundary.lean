module

public import PlaneJacobian.Orevkov.Examples

/-!
# The boundary for the data `𝔖(e)` and its contraction, for every `e`

Section 3 of paper II contracts the boundary of the minimal compactification of an Orevkov map with
the data `𝔖(e)` (Definition 3.1 of paper II) to a surface that satisfies the conditions `(A_e)`
(Definition 3.6, Proposition 3.7). This file checks the arithmetic of this contraction for every
`e ≥ 1`. Statement, table and figure numbers refer to paper II.

* `SeriesII.range_fan`, `SeriesII.contraction_VD`: the vector identities of Lemma 3.2 (c) and of
  the rows over `V_D` of Table 5, which give the self-intersections by Lemma 2.5.
* `SeriesII.blowdown`: Step 2 of the proof of Proposition 3.7. The curves `L̃₁`, `C₀`,
  `C₁, …, C_{e-1}`, `L̃₂`, `T₃`, `T₂`, `T₁`, `D̃` of the surface `X̃'` (Figure 2) are
  numbered `0`, `1`, `2, …, e`, `e + 1`, `e + 2`, `e + 3`, `e + 4`, `e + 5`; `xForm e d` is their
  intersection form, with `D̃² = d` (not needed). The chains `Θ̌ᵢ'' − Θ̌ᵢ' − Σ̌ᵢ` at `L̃₁` are left
  out: they meet no contracted curve. Contracting a `(-1)`-curve `v` changes the intersection
  numbers of the other curves to `a · b + (a · v)(b · v)` (`contract`). In the order of
  Table 6, each curve is a `(-1)`-curve when it is contracted, it meets the image of `D̃`
  with the multiplicity of the table, and at the end `Θ̌₀² = -2` and `Θ̌₀ · Ř₀ = 3e + 1 = d₂`
  for the images `Θ̌₀` of `L̃₁` and `Ř₀` of `D̃` (conditions (A2) and (A4)).
-/

@[expose] public section

namespace PlaneJacobian.Orevkov

namespace SeriesII

/-- The exterior product of two vectors of `ℤ²`. -/
def wedge (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- Lemma 3.2 (c) of paper II: with `a = (1, 4e + 2)`, `b = (0, 1)`,
`w_k = (3k + 1) a + k b`, `u₃ = 3a + b`, `u₂ = 2a + b`, `u₁ = a + b`, the ray `w_e` is
`(d₂, d_Q)`, consecutive rays have exterior product `1`, and the sums of the neighbours of the
inner rays are the multiples that give the self-intersections. -/
theorem range_fan (e : ℤ) :
    let a : ℤ × ℤ := (1, 4 * e + 2)
    let b : ℤ × ℤ := (0, 1)
    let w : ℤ → ℤ × ℤ := fun k => (3 * k + 1) • a + k • b
    let u₃ := 3 • a + b
    let u₂ := 2 • a + b
    let u₁ := a + b
    w e = (3 * e + 1, (4 * e + 1) * (3 * e + 2)) ∧
      (∀ j : ℤ, wedge (1, j) (1, j + 1) = 1) ∧ wedge a b = 1 ∧ wedge (w e) u₃ = 1 ∧
      (∀ k : ℤ, wedge (w k) (w (k + 1)) = 1) ∧
      wedge u₃ u₂ = 1 ∧ wedge u₂ u₁ = 1 ∧ wedge u₁ b = 1 ∧
      (∀ j : ℤ, (1, j - 1) + (1, j + 1) = (2 : ℤ) • ((1, j) : ℤ × ℤ)) ∧
      (1, 4 * e + 1) + w 1 = (5 : ℤ) • a ∧
      (∀ k : ℤ, w (k - 1) + w (k + 1) = (2 : ℤ) • w k) ∧
      w (e - 1) + u₃ = w e ∧ w e + u₂ = (e + 1) • u₃ ∧
      u₃ + u₁ = (2 : ℤ) • u₂ ∧ u₂ + b = (2 : ℤ) • u₁ := by
  intro a b w u₃ u₂ u₁
  simp only [a, b, w, u₃, u₂, u₁, wedge, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine ⟨⟨?_, ?_⟩, fun j => ?_, ?_, ?_, fun k => ?_, ?_, ?_, ?_, fun j => ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> ring

/-- The rows over `V_D` of Table 5 of paper II, with `w = (4e, 4e - 3)`: for the index `e`,
`w + (2e, 2e - 1) = 2 (3e, 3e - 2)`, `(3e, 3e - 2) + (e, e) = 2 (2e, 2e - 1)` and
`(2e, 2e - 1) + (0, 1) = 2 (e, e)`; for the index `4e`, `w + (4e, 4e - 1) = 2 (4e, 4e - 2)`,
`(4e, 4e - 2) + (4e, 4e) = 2 (4e, 4e - 1)` and `(4e, 4e - 1) + (0, 1) = (4e, 4e)`. -/
theorem contraction_VD (e : ℤ) :
    ((4 * e, 4 * e - 3) + (2 * e, 2 * e - 1) = (2 : ℤ) • ((3 * e, 3 * e - 2) : ℤ × ℤ) ∧
      (3 * e, 3 * e - 2) + (e, e) = (2 : ℤ) • ((2 * e, 2 * e - 1) : ℤ × ℤ) ∧
      (2 * e, 2 * e - 1) + (0, 1) = (2 : ℤ) • ((e, e) : ℤ × ℤ)) ∧
    ((4 * e, 4 * e - 3) + (4 * e, 4 * e - 1) = (2 : ℤ) • ((4 * e, 4 * e - 2) : ℤ × ℤ) ∧
      (4 * e, 4 * e - 2) + (4 * e, 4 * e) = (2 : ℤ) • ((4 * e, 4 * e - 1) : ℤ × ℤ) ∧
      ((4 * e, 4 * e - 1) : ℤ × ℤ) + (0, 1) = (4 * e, 4 * e)) := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> ring

/-- The intersection form of the curves of `X̃'` that Step 2 involves, numbered as in the module
docstring: `L̃₁² = -3`, `C₀² = -5`, `C_k² = -2`, `L̃₂² = -1`, `T₃² = -(e + 1)`,
`T₂² = T₁² = -2`, `D̃² = d`; the chain `L̃₁ − C₀ − C₁ − ⋯ − C_{e-1} − L̃₂`, the chain
`L̃₂ − T₃ − T₂ − T₁` and the edge `L̃₂ − D̃`, all transversal in one point. -/
def xForm (e : ℕ) (d : ℤ) (a b : ℕ) : ℤ :=
  if a = b then
    (if a = 0 then -3 else if a = 1 then -5 else if a ≤ e then -2 else if a = e + 1 then -1
      else if a = e + 2 then -((e : ℤ) + 1) else if a ≤ e + 4 then -2 else if a = e + 5 then d
      else 0)
  else if (a ≤ e + 1 ∧ b ≤ e + 1 ∧ (a + 1 = b ∨ b + 1 = a)) ∨
      ((a = e + 1 ∨ a = e + 2 ∨ a = e + 3) ∧ b = a + 1 ∧ b ≤ e + 4) ∨
      ((b = e + 1 ∨ b = e + 2 ∨ b = e + 3) ∧ a = b + 1 ∧ a ≤ e + 4) ∨
      (a = e + 1 ∧ b = e + 5) ∨ (a = e + 5 ∧ b = e + 1) then 1
  else 0

/-- The intersection numbers after the contraction of a `(-1)`-curve `v`. -/
def contract (I : ℕ → ℕ → ℤ) (v : ℕ) : ℕ → ℕ → ℤ := fun a b => I a b + I a v * I b v

/-- The order of the contractions of Step 2: `L̃₂`, `C_{e-1}, …, C₁`, `T₃`, `T₂`, `T₁`, `C₀`. -/
def order (e : ℕ) : List ℕ :=
  (e + 1) :: ((List.range (e - 1)).map fun k => e - k) ++ [e + 2, e + 3, e + 4, 1]

/-- The intersection form after the first `k` contractions. -/
def stage (e : ℕ) (d : ℤ) (k : ℕ) : ℕ → ℕ → ℤ := ((order e).take k).foldl contract (xForm e d)

/-- The last column of Table 6 of paper II: the intersection number with the image of `D̃` of the
curve contracted at step `k`. -/
def meetD (e k : ℕ) : ℤ := if k < e then 1 else if k < e + 3 then (e : ℤ) else 3 * e + 1

/-! The proof of `blowdown` is by induction on `e`. Contracting `L̃₂` in the surface for `e + 1`
gives the surface for `e` with its curves renumbered (`shift`), except that `T₃` now meets `D̃`.
So the induction runs over the forms `yForm e d s`, in which `T₃ · D̃ = s`; `blowdown` is the case
`s = 0`. This avoids tracking the entries of every intermediate `stage` by hand. -/

/-- `xForm` with the intersection number `s` of `T₃` and `D̃` (instead of `0`). -/
private def yForm (e : ℕ) (d s : ℤ) (a b : ℕ) : ℤ :=
  xForm e d a b + if (a = e + 2 ∧ b = e + 5) ∨ (a = e + 5 ∧ b = e + 2) then s else 0

/-- The numbering of the curves for `e` inside the numbering for `e + 1`: the curve `L̃₂` for `e`
is `C_e` for `e + 1`, and the curves after it move by one. -/
private def shift (e a : ℕ) : ℕ := if a ≤ e + 1 then a else a + 1

/-- Contracting along a relabelled list is contracting the relabelled form. -/
private theorem foldl_contract_map (φ : ℕ → ℕ) (l : List ℕ) :
    ∀ (I : ℕ → ℕ → ℤ) (a b : ℕ),
      (l.map φ).foldl contract I (φ a) (φ b) = l.foldl contract (fun a b => I (φ a) (φ b)) a b := by
  induction l with
  | nil => intro I a b; rfl
  | cons v l ih => intro I a b; exact ih (contract I (φ v)) a b

/-- The curves of `X̃'` for `e + 1` that meet `L̃₂`, in the numbering for `e`. -/
private theorem xForm_shift_row (e : ℕ) (d : ℤ) (a : ℕ) :
    xForm (e + 1) d (shift e a) (e + 2) = if a = e + 1 ∨ a = e + 2 ∨ a = e + 5 then 1 else 0 := by
  unfold xForm shift
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `shift` is injective. -/
private theorem shift_inj (e a b : ℕ) (h : shift e a = shift e b) : a = b := by
  unfold shift at h
  split_ifs at h <;> omega

/-- `yForm_shift` on the diagonal. -/
private theorem xForm_shift_diag (e : ℕ) (he : 1 ≤ e) (d : ℤ) (a : ℕ) :
    xForm (e + 1) d (shift e a) (shift e a) +
        (if a = e + 1 ∨ a = e + 2 ∨ a = e + 5 then 1 else 0) *
          (if a = e + 1 ∨ a = e + 2 ∨ a = e + 5 then 1 else 0) =
      xForm e (d + 1) a a := by
  by_cases ha : a ≤ e + 1
  · rw [show shift e a = a from ite_eq_left ha]
    unfold xForm
    rw [ite_eq_left rfl, ite_eq_left rfl]
    split_ifs <;> first | (exfalso; omega) | omega
  · rw [show shift e a = a + 1 from ite_eq_right ha]
    unfold xForm
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp (disch := omega) only [ite_eq_right]
    rcases (show a = e + 2 ∨ a = e + 3 ∨ a = e + 4 ∨ a = e + 5 ∨ e + 5 < a by omega) with
      rfl | rfl | rfl | rfl | h <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right, true_or, or_true, ite_true] <;>
    push_cast <;> ring

/-- `yForm_shift` off the diagonal. -/
private theorem xForm_shift_off (e : ℕ) (d : ℤ) (a b : ℕ) (hab : a ≠ b) :
    xForm (e + 1) d (shift e a) (shift e b) +
        (if a = e + 1 ∨ a = e + 2 ∨ a = e + 5 then 1 else 0) *
          (if b = e + 1 ∨ b = e + 2 ∨ b = e + 5 then 1 else 0) =
      xForm e (d + 1) a b + if (a = e + 2 ∧ b = e + 5) ∨ (a = e + 5 ∧ b = e + 2) then 1 else 0 := by
  have hs : shift e a ≠ shift e b := fun h => hab (shift_inj e a b h)
  unfold xForm
  rw [ite_eq_right hs, ite_eq_right hab]
  have ha : a ≤ e ∨ a = e + 1 ∨ a = e + 2 ∨ a = e + 3 ∨ a = e + 4 ∨ a = e + 5 ∨ e + 5 < a := by
    omega
  have hb : b ≤ e ∨ b = e + 1 ∨ b = e + 2 ∨ b = e + 3 ∨ b = e + 4 ∨ b = e + 5 ∨ e + 5 < b := by
    omega
  rcases ha with ha | rfl | rfl | rfl | rfl | rfl | ha <;>
    rcases hb with hb | rfl | rfl | rfl | rfl | rfl | hb <;>
    simp (disch := omega) only [shift, ite_eq_left, ite_eq_right, true_or, or_true, ite_true,
      true_and, and_true] <;>
    (try split_ifs) <;> omega

/-- The order of the contractions for `e + 1`: `L̃₂`, then the order for `e`, renumbered. -/
private theorem order_succ (e : ℕ) (he : 1 ≤ e) :
    order (e + 1) = (e + 2) :: (order e).map (shift e) := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  simp only [order, Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.map_append, List.cons_append, List.cons.injEq, List.map_nil, true_and]
  refine ⟨by simp [shift], ?_⟩
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_range] at hk
    simp only [Function.comp_apply, shift]
    split_ifs <;> omega
  · simp (disch := omega) only [shift, ite_eq_left, ite_eq_right]

/-- Contracting `L̃₂` in the surface for `e + 1` gives the surface for `e`, with the curve
`D̃` of self-intersection one more and `T₃ · D̃` one more. -/
private theorem yForm_shift (e : ℕ) (he : 1 ≤ e) (d s : ℤ) :
    (fun a b => contract (yForm (e + 1) d s) (e + 2) (shift e a) (shift e b)) =
      yForm e (d + 1) (s + 1) := by
  funext a b
  simp only [contract, yForm]
  rw [xForm_shift_row e d a, xForm_shift_row e d b]
  have h1 : ∀ x, ¬(shift e x = e + 1 + 2 ∧ e + 2 = e + 1 + 5 ∨
      shift e x = e + 1 + 5 ∧ e + 2 = e + 1 + 2) := fun x => by omega
  have h2 : (shift e a = e + 1 + 2 ∧ shift e b = e + 1 + 5 ∨
      shift e a = e + 1 + 5 ∧ shift e b = e + 1 + 2) ↔
      (a = e + 2 ∧ b = e + 5 ∨ a = e + 5 ∧ b = e + 2) := by
    unfold shift
    split_ifs <;> omega
  rw [ite_eq_right (h1 a), ite_eq_right (h1 b), if_congr h2 rfl rfl]
  by_cases hab : a = b
  · subst hab
    have := xForm_shift_diag e he d a
    split_ifs at * <;> first | (exfalso; omega) | linarith
  · have := xForm_shift_off e d a b hab
    split_ifs at * <;> first | (exfalso; omega) | linarith

/-- The intersection form `yForm e d s` after the first `k` contractions. -/
private def ystage (e : ℕ) (d s : ℤ) (k : ℕ) : ℕ → ℕ → ℤ :=
  ((order e).take k).foldl contract (yForm e d s)

/-- `meetD` with the extra intersection number `s` of `T₃` and `D̃`. -/
private def meetY (e : ℕ) (s : ℤ) (k : ℕ) : ℤ :=
  if k < e then 1 else if k < e + 3 then e + s else 3 * (e + s) + 1

/-- The stages for `e + 1` after `L̃₂` are the stages for `e`, renumbered. -/
private theorem ystage_succ (e : ℕ) (he : 1 ≤ e) (d s : ℤ) (k a b : ℕ) :
    ystage (e + 1) d s (k + 1) (shift e a) (shift e b) = ystage e (d + 1) (s + 1) k a b := by
  unfold ystage
  rw [order_succ e he, List.take_succ_cons, List.foldl_cons, ← List.map_take, foldl_contract_map,
    yForm_shift e he]

/-- The statement of `blowdown` for `yForm e d s`, by induction on `e`. -/
private theorem yblowdown (e : ℕ) (he : 1 ≤ e) :
    ∀ d s : ℤ,
      (∀ k < e + 4, ystage e d s k ((order e).getD k 0) ((order e).getD k 0) = -1 ∧
        ystage e d s k ((order e).getD k 0) (e + 5) = meetY e s k) ∧
      ystage e d s (e + 4) 0 0 = -2 ∧ ystage e d s (e + 4) 0 (e + 5) = 3 * (e + s) + 1 := by
  induction e, he using Nat.le_induction with
  | base =>
    intro d s
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · interval_cases k <;>
        simp [ystage, order, contract, yForm, xForm, meetY] <;> ring
    · simp [ystage, order, contract, yForm, xForm]
    · simp [ystage, order, contract, yForm, xForm]
      ring
  | succ e he ih =>
    intro d s
    have h0 : shift e 0 = 0 := rfl
    have hmap : ∀ (l : List ℕ) k, (l.map (shift e)).getD k 0 = shift e (l.getD k 0) := by
      intro l
      induction l with
      | nil => intro k; simp only [List.map_nil, List.getD_nil, h0]
      | cons x l ih =>
        intro k
        cases k <;> simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ih]
    have hget : ∀ k, (order (e + 1)).getD (k + 1) 0 = shift e ((order e).getD k 0) := by
      intro k
      rw [order_succ e he, List.getD_cons_succ, hmap]
    have h5 : shift e (e + 5) = e + 1 + 5 := by simp [shift]
    obtain ⟨ih1, ih2, ih3⟩ := ih (d + 1) (s + 1)
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · rcases k with _ | k
      · simp (disch := omega) only [ystage, order_succ e he, List.take_zero, List.foldl_nil,
          List.getD_cons_zero, yForm, xForm, meetY, ite_eq_left, ite_eq_right, ite_true,
          true_or]
        norm_num
      · rw [hget, ← h5, ystage_succ e he, ystage_succ e he]
        refine ⟨(ih1 k (by omega)).1, (ih1 k (by omega)).2.trans ?_⟩
        simp only [meetY]
        split_ifs <;> omega
    · rw [show e + 1 + 4 = e + 4 + 1 by ring, ← h0, ystage_succ e he]
      exact ih2
    · rw [show e + 1 + 4 = e + 4 + 1 by ring, ← h0, ← h5, ystage_succ e he, ih3]
      push_cast
      ring

/-- Step 2 of the proof of Proposition 3.7 of paper II (Table 6): each curve is a
`(-1)`-curve when it is contracted and meets the image of `D̃` with the multiplicity `meetD`; at
the end, the image `Θ̌₀` of `L̃₁` has `Θ̌₀² = -2` and meets the image `Ř₀` of `D̃` with the
multiplicity `d₂ = 3e + 1`. -/
theorem blowdown (e : ℕ) (he : 1 ≤ e) (d : ℤ) :
    (order e).length = e + 4 ∧
      (∀ k (hk : k < (order e).length),
        stage e d k ((order e)[k]) ((order e)[k]) = -1 ∧
          stage e d k ((order e)[k]) (e + 5) = meetD e k) ∧
      stage e d (e + 4) 0 0 = -2 ∧ stage e d (e + 4) 0 (e + 5) = 3 * e + 1 := by
  have hlen : (order e).length = e + 4 := by
    simp only [order, List.length_cons, List.length_append, List.length_map, List.length_range]
    simp
    omega
  have hy : yForm e d 0 = xForm e d := by
    funext a b
    simp [yForm]
  have hst : ∀ k, stage e d k = ystage e d 0 k := fun k => by rw [stage, ystage, hy]
  obtain ⟨h1, h2, h3⟩ := yblowdown e he d 0
  refine ⟨hlen, fun k hk => ?_, by rw [hst]; exact h2, by rw [hst, h3]; ring⟩
  have hg : (order e).getD k 0 = (order e)[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [hst, ← hg]
  refine ⟨(h1 k (by omega)).1, (h1 k (by omega)).2.trans ?_⟩
  simp [meetY, meetD]

end SeriesII

end PlaneJacobian.Orevkov
