module

public import PlaneJacobian.Orevkov.PencilSetting

/-!
# The pencil `|G|`, with the Picard groups as hypotheses

The rest of the proof of Theorem 1.2 in paper IV (proofs of Theorem 4.9 (e) and Theorem 4.11 (d)):
the normal bundle `𝒪_G(G)` is trivial, so `|G|` is a base-point-free pencil with `U` as a section.
The proof uses four lemmas of Section 4.1 of paper IV (Lemmas 4.4–4.7), whose proofs need sheaf
cohomology, contractions of `(-1)`-curves and the Stein factorization. Mathlib has none of these
for surfaces, so the structure `PencilGeometry` takes the following as hypotheses, in the form in
which the proof uses them.

* `Pic`, `cls`, `zP`, `zQ`, `linEq_P`, `linEq_Q`: the Picard group of `X̃₀`, the class of a divisor
  supported on the boundary, the classes of the closures `Z_P`, `Z_Q` of general level curves, and
  the linear equivalences `P_P ∼ Z_P`, `P_Q ∼ Z_Q` (`div(P - c) = Z_P - P_P`).
* `PicG g`, `res g`, `PicRed g`, `toRed g`, `degRed g`, `deg_*`: for an effective divisor `g`
  supported on the boundary (the values of `PicG g` for other `g` are not used), the Picard groups of the scheme `g` and of its reduction, the restrictions, and
  the degrees on the components of `g`, which are the intersection numbers.
* `degRed_inj`, `torsionFree`: the two steps of the proof of Lemma 4.4. The Picard group
  of a tree of smooth rational curves is determined by the degrees; the kernel of
  `Pic(g) → Pic(g_red)` is `H¹(g, 𝒩)` (through the exponential of the nilpotent sheaf `𝒩`), a
  vector space over `ℂ`, so it has no torsion.
* `res_disjoint`: a divisor that does not meet the support of `g` restricts to `𝒪_g`.
* `restrict_one`, `restrict_two`: Lemma 4.5 and Lemma 4.6, for divisors
  `a Z_P + b Z_Q + T` with `T` supported on the boundary. `PencilSetting.Admissible` states the
  position of these divisors through intersection numbers; that they meet the support of `g` in
  points that lie on no other component of `g` is Lemma 3.6 (c) for `Z_P`, `Z_Q`, and the fact
  that no three boundary components pass through one point for `T`.
* `HasPencil`, `pencil_construction`: Lemma 4.7. `HasPencil g U` stands for its
  conclusion (a morphism `ρ : X̃₀ → ℙ¹` with `ρ^*(∞) = g` and connected fibers, `|g|` the pencil of
  its fibers, `U` a section, the general fiber smooth of genus `γ` with `2γ - 2 = g · K`). It is
  not interpreted here.
* `A_pos`, `PP_nonneg`, `PQ_nonneg`: the chain `A` is not empty (under `(1b)`, `x < d̃_D`, as in
  `PencilSetting.A_length_pos`; Lemma 3.6 and the classes `zQ` need it), and the polar divisors
  are effective.

The theorem `PencilGeometry.pencil` checks that the hypotheses of these lemmas hold for the divisor
`G` of `PencilSetting.pencil` and chains them: `G` is of fiber type, `𝒪_G(λG) ≅ 𝒪_G` with `λ ≠ 0`
(the paper writes the integer `λ` out) by Lemma 4.5 (`d̃₁' = 1`, `λ = n₁ d_R`) or
Lemma 4.6 (`d̃₁' = 2`, `λ = -m ι_D ι₂`), hence `𝒪_G(G) ≅ 𝒪_G`, and
Lemma 4.7 applies with `U = w_{d̃₁'}`.

`PencilGeometry.numerical` is an instance over every `PencilSetting` with `A` not empty and the
polar divisors effective: the Picard groups are replaced by the vectors of intersection numbers. So the
hypotheses are not contradictory. In this instance `HasPencil` is `True`, so the instance says
nothing about the pencil itself.
-/

@[expose] public section

open Matrix

namespace PlaneJacobian.Orevkov

namespace ReducedTree

variable (t : ReducedTree)

/-- Two distinct boundary components that meet. -/
def Adj (u v : t.Vtx) : Prop := u ≠ v ∧ t.mat u v ≠ 0

/-- A divisor of fiber type (Definition 4.1 in paper IV) whose support contains `L̃₂`: it is
effective, its support consists of `L̃₂` and an initial segment of each arm (so it is a subtree of
`∂X̃₀`), and `g · E = 0` for every component `E` of its support. -/
def FiberType (g : t.Vtx → ℤ) : Prop :=
  (∀ v, 0 ≤ g v) ∧ g none ≠ 0 ∧
    (∀ (i : Fin 3) (j j' : Fin (t.arm i).length), j ≤ j' → g (some ⟨i, j'⟩) ≠ 0 →
      g (some ⟨i, j⟩) ≠ 0) ∧
    ∀ E, g E ≠ 0 → t.inter g (Pi.single E 1) = 0

end ReducedTree

namespace PencilSetting

variable (S : PencilSetting)

/-- The intersection numbers `Z_P · E` of Lemma 3.6 (b). -/
def zetaP : S.t.Vtx → ℤ :=
  S.d.kR • Pi.single S.t.vL₁ 1 + (S.d.m * S.d.dD * S.d.d₂) • Pi.single S.t.vD 1

/-- The intersection numbers `Z_Q · E` of Lemma 3.6 (a). -/
def zetaQ (h : 0 < S.t.A.length) : S.t.Vtx → ℤ :=
  Pi.single (S.t.vAend h) 1 + S.d.kD • Pi.single S.t.vL₁ 1 +
    (S.d.m * S.d.dR * S.d.d₂) • Pi.single S.t.vD 1

/-- The divisor `a Z_P + b Z_Q + T`, with `Z_P`, `Z_Q` general and `T` supported on the boundary,
satisfies the hypotheses of Lemma 4.5 and Lemma 4.6 on `d_D`, `d₂`: it is
effective, has no component in common with `g`, and meets the support of `g` only in points of
`J` that lie on no other component of `g`. (`Z_P` and `Z_Q` meet the boundary only in points
that lie on one boundary component, Lemma 3.6.) -/
def Admissible (h : 0 < S.t.A.length) (g : S.t.Vtx → ℤ) (J : S.t.Vtx) (a b : ℕ)
    (T : S.t.Vtx → ℤ) : Prop :=
  (a ≠ 0 → ∀ v, g v ≠ 0 → S.zetaP v ≠ 0 → v = J) ∧
    (b ≠ 0 → ∀ v, g v ≠ 0 → S.zetaQ h v ≠ 0 → v = J) ∧
    (∀ v, 0 ≤ T v) ∧
    ∀ v, T v ≠ 0 → g v = 0 ∧ ∀ E, g E ≠ 0 → S.t.Adj v E → E = J

/-- The divisor `G = w_{i+1}^* + d̃₂ D̃^*` of `PencilSetting.pencil`. -/
def divG (i : Fin S.t.A.length) : S.t.Vtx → ℤ :=
  dualVec S.t.mat (S.t.vA i) + S.d.td₂ • dualVec S.t.mat S.t.vD

end PencilSetting

/-! ### Adjacency and fiber type in the contracted boundary -/

namespace ReducedTree

variable (t : ReducedTree)

/-- The matrix of the contracted boundary is symmetric, entrywise. -/
theorem mat_comm (u v : t.Vtx) : t.mat u v = t.mat v u := spiderMat_comm _ _ u v

/-- `g · E` is the entry at `E` of `-(mat *ᵥ g)`. -/
theorem inter_single (g : t.Vtx → ℤ) (E : t.Vtx) :
    t.inter g (Pi.single E 1) = (-(t.mat *ᵥ g)) E := by
  rw [inter, dotProduct_mulVec_comm t.mat_transpose, single_dotProduct, one_mul, Pi.neg_apply]

/-- `T · E = 0` if `T` vanishes at `E` and at every neighbour of `E`. -/
theorem mulVec_apply_eq_zero (T : t.Vtx → ℤ) (E : t.Vtx)
    (h : ∀ v, T v ≠ 0 → v ≠ E ∧ ¬ t.Adj v E) : (t.mat *ᵥ T) E = 0 := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hT : T v = 0
  · rw [hT, mul_zero]
  · obtain ⟨hne, hadj⟩ := h v hT
    have hm : t.mat E v = 0 := by
      by_contra hm
      exact hadj ⟨hne, by rw [t.mat_comm v E]; exact hm⟩
    rw [hm, zero_mul]

/-- `L̃₁ ≠ D̃`. -/
theorem vL₁_ne_vD : t.vL₁ ≠ t.vD := by simp [vL₁, vD]

/-- `w_{i+1} ≠ D̃`. -/
theorem vA_ne_vD (i : Fin t.A.length) : t.vA i ≠ t.vD := by simp [vA, vD]

/-- `w_{i+1} ≠ L̃₁`. -/
theorem vA_ne_vL₁ (i : Fin t.A.length) : t.vA i ≠ t.vL₁ := by
  simp [vA, vL₁, Fin.ext_iff]
  omega

/-- `L̃₁ ≠ w_s`. -/
theorem vL₁_ne_vAend (h : 0 < t.A.length) : t.vL₁ ≠ t.vAend h := (t.vA_ne_vL₁ _).symm

/-- `L̃₁` has self-intersection `-b₁`. -/
theorem mat_vL₁_vL₁ : t.mat t.vL₁ t.vL₁ = t.b₁ := by
  rw [mat, spiderMat, of_apply]
  simp [vL₁, arm]

/-- A divisor that is positive on `supp n`, vanishes outside, and whose intersection numbers are
those of `U^* + c D̃^*` with `U` outside `supp n`, is of fiber type. -/
theorem fiberType_of_supp (n : ℕ) (G : t.Vtx → ℤ) (U : t.Vtx) (c : ℤ)
    (hMG : -(t.mat *ᵥ G) = Pi.single U 1 + c • Pi.single t.vD 1)
    (hpos : ∀ v, t.supp n v → 0 < G v) (hzero : ∀ v, ¬ t.supp n v → G v = 0)
    (hU : ¬ t.supp n U) : t.FiberType G := by
  have hs : ∀ v, G v ≠ 0 → t.supp n v := fun v hv => by
    by_contra h
    exact hv (hzero v h)
  refine ⟨fun v => ?_, (hpos none trivial).ne', fun i j j' hjj' h => ?_, fun E hE => ?_⟩
  · by_cases h : t.supp n v
    · exact (hpos v h).le
    · exact (hzero v h).ge
  · refine (hpos _ ?_).ne'
    have h' := hs _ h
    have hjj : (j : ℕ) ≤ j' := hjj'
    revert h'
    simp only [supp]
    split_ifs <;> first | exact fun _ => trivial | omega
  · have h := hs E hE
    have hEU : E ≠ U := fun e => hU (e ▸ h)
    have hED : E ≠ t.vD := fun e => t.not_supp_vD n (e ▸ h)
    rw [inter_single, hMG]
    simp [hEU, hED]

/-- A vertex outside `supp n`, other than the vertex `n` of the arm `B, L̃₁, A` and `D̃`, meets no
vertex of `supp n`. -/
theorem not_adj_of_supp (n : ℕ) (hn : 1 ≤ n) (hn' : n < (t.arm 0).length) (v E : t.Vtx)
    (hv : ¬ t.supp n v) (hvn : v ≠ some ⟨0, ⟨n, hn'⟩⟩) (hvD : v ≠ t.vD) (hE : t.supp n E) :
    ¬ t.Adj v E := fun h => by
  rcases t.neighbour n hn hn' E v hE hv (by rw [t.mat_comm]; exact h.2) with h' | h'
  exacts [hvn h', hvD h']

/-- The only vertex of `𝖲 = supp (|B| + 1)` that meets `w₁` is `L̃₁`. -/
theorem eq_vL₁_of_adj (h : t.B.length + 1 < (t.arm 0).length) (E : t.Vtx)
    (hE : t.supp (t.B.length + 1) E) (hadj : t.Adj (some ⟨0, ⟨t.B.length + 1, h⟩⟩) E) :
    E = t.vL₁ := by
  have hm := hadj.2
  rw [t.mat_comm, t.mat_vL₁_next h E hE] at hm
  by_contra hne
  simp [hne] at hm

/-- `L̃₁` meets `w₁`. -/
theorem adj_vL₁_vA (hA : 0 < t.A.length) : t.Adj t.vL₁ (t.vA ⟨0, hA⟩) := by
  refine ⟨(t.vA_ne_vL₁ _).symm, ?_⟩
  rw [mat, spiderMat, of_apply]
  simp [vL₁, vA]

/-- If `B` is not empty, `L̃₁` meets the last vertex of `B`. -/
theorem adj_vL₁_vB (hB : 0 < t.B.length) : t.Adj t.vL₁ (t.vB ⟨t.B.length - 1, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · simp [vL₁, vB]
    omega
  · rw [mat, spiderMat, of_apply]
    simp [vL₁, vB]
    omega

/-- If `B` is not empty, the neighbours of `L̃₁` are `w₁` and the last vertex of `B`. -/
theorem eq_of_adj_vL₁ (hB : 0 < t.B.length) (hA : 0 < t.A.length) (E : t.Vtx)
    (h : t.Adj t.vL₁ E) : E = t.vA ⟨0, hA⟩ ∨ E = t.vB ⟨t.B.length - 1, by omega⟩ := by
  obtain ⟨hne, hm⟩ := h
  rw [mat, spiderMat, of_apply] at hm
  rcases E with _ | ⟨i, ⟨j, hj⟩⟩
  · simp [vL₁] at hm
    simp [hm] at hB
  · fin_cases i
    · have hj' : t.B.length ≠ j := fun e => hne (by simp [vL₁, e])
      simp [vL₁, hj'] at hm
      by_cases h : t.B.length + 1 = j
      · left
        simp [vA]
        omega
      · right
        simp [vB]
        omega
    · simp [vL₁] at hm
    · simp [vL₁] at hm

end ReducedTree

namespace PencilSetting

variable (S : PencilSetting)

/-- `Z_P` meets only `L̃₁` and `D̃`. -/
theorem zetaP_eq_zero {v : S.t.Vtx} (h1 : v ≠ S.t.vL₁) (h2 : v ≠ S.t.vD) : S.zetaP v = 0 := by
  simp [zetaP, h1, h2]

/-- `Z_Q` meets only `w_s`, `L̃₁` and `D̃`. -/
theorem zetaQ_eq_zero (h : 0 < S.t.A.length) {v : S.t.Vtx} (h0 : v ≠ S.t.vAend h)
    (h1 : v ≠ S.t.vL₁) (h2 : v ≠ S.t.vD) : S.zetaQ h v = 0 := by
  simp [zetaQ, h0, h1, h2]

/-- `Z_P · L̃₁ = k_R`. -/
theorem zetaP_vL₁ : S.zetaP S.t.vL₁ = S.d.kR := by
  simp [zetaP, S.t.vL₁_ne_vD]

/-- `Z_Q · L̃₁ = k_D`. -/
theorem zetaQ_vL₁ (h : 0 < S.t.A.length) : S.zetaQ h S.t.vL₁ = S.d.kD := by
  simp [zetaQ, S.t.vL₁_ne_vD, S.t.vL₁_ne_vAend h]

/-- The part of `Admissible` about `Z_P`, if `g` vanishes at `D̃`. -/
theorem admissible_zetaP {g : S.t.Vtx → ℤ} (hD : g S.t.vD = 0) :
    ∀ v, g v ≠ 0 → S.zetaP v ≠ 0 → v = S.t.vL₁ := fun v hv hz => by
  by_contra h1
  exact hz (S.zetaP_eq_zero h1 fun e => hv (e ▸ hD))

/-- The part of `Admissible` about `Z_Q`, if `g` vanishes at `D̃` and at `w_s`. -/
theorem admissible_zetaQ (h : 0 < S.t.A.length) {g : S.t.Vtx → ℤ} (hD : g S.t.vD = 0)
    (hend : g (S.t.vAend h) = 0) :
    ∀ v, g v ≠ 0 → S.zetaQ h v ≠ 0 → v = S.t.vL₁ := fun v hv hz => by
  by_contra h1
  exact hz (S.zetaQ_eq_zero h (fun e => hv (e ▸ hend)) h1 fun e => hv (e ▸ hD))

/-- An admissible divisor contributes nothing at a component `E ≠ J` of `g`. -/
theorem admissible_apply {h : 0 < S.t.A.length} {g : S.t.Vtx → ℤ} {J : S.t.Vtx} {a b : ℕ}
    {T : S.t.Vtx → ℤ} (hT : S.Admissible h g J a b T) {E : S.t.Vtx} (hE : g E ≠ 0)
    (hEJ : E ≠ J) :
    (a : ℤ) * S.zetaP E = 0 ∧ (b : ℤ) * S.zetaQ h E = 0 ∧ (S.t.mat *ᵥ T) E = 0 := by
  obtain ⟨hP, hQ, -, hsupp⟩ := hT
  refine ⟨?_, ?_, S.t.mulVec_apply_eq_zero T E fun v hv => ?_⟩
  · by_cases ha : a = 0
    · simp [ha]
    · by_cases hz : S.zetaP E = 0
      · simp [hz]
      · exact absurd (hP ha E hE hz) hEJ
  · by_cases hb : b = 0
    · simp [hb]
    · by_cases hz : S.zetaQ h E = 0
      · simp [hz]
      · exact absurd (hQ hb E hE hz) hEJ
  · obtain ⟨hgv, hadj⟩ := hsupp v hv
    exact ⟨fun e => hE (e ▸ hgv), fun hvE => hEJ (hadj E hE hvE)⟩

end PencilSetting

/-- The facts about line bundles on `X̃₀` and on divisors of fiber type that the proof that `|G|`
is a pencil uses. See the module docstring. -/
structure PencilGeometry (S : PencilSetting) where
  A_pos : 0 < S.t.A.length
  PP_nonneg : ∀ v, 0 ≤ S.PP v
  PQ_nonneg : ∀ v, 0 ≤ S.PQ v
  /-- The Picard group of `X̃₀`. -/
  Pic : Type
  [instPic : AddCommGroup Pic]
  /-- The class of a divisor supported on the boundary. -/
  cls : (S.t.Vtx → ℤ) →+ Pic
  /-- The class of `Z_P`. -/
  zP : Pic
  /-- The class of `Z_Q`. -/
  zQ : Pic
  linEq_P : cls S.PP = zP
  linEq_Q : cls S.PQ = zQ
  /-- The Picard group of the scheme `g`. -/
  PicG : (S.t.Vtx → ℤ) → Type
  [instPicG : ∀ g, AddCommGroup (PicG g)]
  /-- The restriction to `g`. -/
  res : ∀ g, Pic →+ PicG g
  /-- The Picard group of the reduced curve `g_red`. -/
  PicRed : (S.t.Vtx → ℤ) → Type
  [instPicRed : ∀ g, AddCommGroup (PicRed g)]
  /-- The restriction from `g` to `g_red`. -/
  toRed : ∀ g, PicG g →+ PicRed g
  /-- The degrees on the components (the value at a vertex outside the support of `g` is not
  used). -/
  degRed : ∀ g, PicRed g →+ (S.t.Vtx → ℤ)
  deg_cls : ∀ g D E, (∀ v, 0 ≤ g v) → g E ≠ 0 →
    degRed g (toRed g (res g (cls D))) E = S.t.inter D (Pi.single E 1)
  deg_zP : ∀ g E, (∀ v, 0 ≤ g v) → g E ≠ 0 → degRed g (toRed g (res g zP)) E = S.zetaP E
  deg_zQ : ∀ g E, (∀ v, 0 ≤ g v) → g E ≠ 0 → degRed g (toRed g (res g zQ)) E = S.zetaQ A_pos E
  /-- Lemma 4.4, second step: on a tree of smooth rational curves, a line bundle is
  determined by its degrees. -/
  degRed_inj : ∀ g, S.t.FiberType g → ∀ L, (∀ E, g E ≠ 0 → degRed g L E = 0) → L = 0
  /-- Lemma 4.4, first step: the kernel of `Pic(g) → Pic(g_red)` has no torsion. -/
  torsionFree : ∀ g, S.t.FiberType g → ∀ L, toRed g L = 0 → ∀ n : ℕ, 0 < n → n • L = 0 → L = 0
  /-- A divisor that does not meet the support of `g` restricts to `𝒪_g`. -/
  res_disjoint : ∀ g T, (∀ v, 0 ≤ g v) → (∀ v, T v ≠ 0 → g v = 0 ∧ ∀ E, g E ≠ 0 → ¬ S.t.Adj v E) →
    res g (cls T) = 0
  /-- Lemma 4.5. -/
  restrict_one : ∀ g J (a b c e : ℕ) (T₁ T₂ : S.t.Vtx → ℤ), S.t.FiberType g →
    S.t.mat J J = 1 → g J = 1 →
    S.Admissible A_pos g J a b T₁ → S.Admissible A_pos g J c e T₂ →
    (a : ℤ) * S.zetaP J + b * S.zetaQ A_pos J + S.t.inter T₁ (Pi.single J 1) =
      c * S.zetaP J + e * S.zetaQ A_pos J + S.t.inter T₂ (Pi.single J 1) →
    res g ((a • zP + b • zQ + cls T₁) - (c • zP + e • zQ + cls T₂)) = 0
  /-- Lemma 4.6. -/
  restrict_two : ∀ g J J' J'' (a b c e : ℕ) (T₁ T₂ : S.t.Vtx → ℤ), S.t.FiberType g →
    S.t.mat J J = 1 → g J = 2 → J' ≠ J'' → S.t.Adj J J' → S.t.Adj J J'' → g J' = 1 →
    g J'' = 1 → (∀ E, g E ≠ 0 → S.t.Adj J E → E = J' ∨ E = J'') →
    S.Admissible A_pos g J a b T₁ → S.Admissible A_pos g J c e T₂ →
    (a : ℤ) * S.zetaP J + b * S.zetaQ A_pos J + S.t.inter T₁ (Pi.single J 1) =
      c * S.zetaP J + e * S.zetaQ A_pos J + S.t.inter T₂ (Pi.single J 1) →
    res g ((a • zP + b • zQ + cls T₁) - (c • zP + e • zQ + cls T₂)) = 0
  /-- The conclusion of Lemma 4.7 for `g` and the section `U`. -/
  HasPencil : (S.t.Vtx → ℤ) → S.t.Vtx → Prop
  /-- Lemma 4.7 (`X̃₀` is rational, so `H¹(𝒪_{X̃₀}) = 0`, and the boundary
  components are smooth rational curves). -/
  pencil_construction : ∀ g U, S.t.FiberType g → res g (cls g) = 0 → g U = 0 →
    S.t.inter g (Pi.single U 1) = 1 → HasPencil g U

attribute [instance] PencilGeometry.instPic PencilGeometry.instPicG PencilGeometry.instPicRed

namespace PencilGeometry

variable {S : PencilSetting} (X : PencilGeometry S)

/-- Theorem 4.9 (e) and Theorem 4.11 (d) in paper IV: under the hypotheses of
`PencilSetting.pencil`, the divisor `G = U^* + d̃₂ D̃^*` with `U = w_{i+1}`, `i + 1 = d̃₁'`, is of
fiber type, its normal bundle `𝒪_G(G)` is trivial, and the conclusion of
Lemma 4.7 holds for `G` and `U`. -/
theorem pencil (hS : S.d.td₁' = 1 ∨ S.d.td₁' = 2) (hx : S.d.dH + S.d.n < S.d.tdD) :
    ∃ i : Fin S.t.A.length, (i : ℤ) + 1 = S.d.td₁' ∧
      S.t.FiberType (S.divG i) ∧ X.res (S.divG i) (X.cls (S.divG i)) = 0 ∧
      X.HasPencil (S.divG i) (S.t.vA i) := by
  obtain ⟨i, hi, hrest⟩ := S.pencil hS hx
  obtain ⟨-, hMG, hGU, hGD, -, hPPU, hPQU⟩ := hrest
  change -(S.t.mat *ᵥ S.divG i) = _ at hMG
  change S.divG i (S.t.vA i) = 0 at hGU
  change S.divG i S.t.vD = 0 at hGD
  have hUU : S.t.inter (S.divG i) (Pi.single (S.t.vA i) 1) = 1 := by
    rw [S.t.inter_single, hMG]
    simp [S.t.vA_ne_vD]
  -- Lemma 4.4: from `n 𝒪_G(G) ≅ 𝒪_G` with `n > 0` to `𝒪_G(G) ≅ 𝒪_G`
  suffices h : S.t.FiberType (S.divG i) ∧
      ∃ n : ℕ, 0 < n ∧ n • X.res (S.divG i) (X.cls (S.divG i)) = 0 by
    obtain ⟨hF, n, hn, hnL⟩ := h
    have hres : X.res (S.divG i) (X.cls (S.divG i)) = 0 := by
      refine X.torsionFree _ hF _ ?_ n hn hnL
      refine X.degRed_inj _ hF _ fun E hE => ?_
      rw [X.deg_cls _ _ _ hF.1 hE]
      exact hF.2.2.2 E hE
    exact ⟨i, hi, hF, hres, X.pencil_construction _ _ hF hres hGU hUU⟩
  have hdC : chainDet S.t.C = S.d.td₂ := S.det_C
  have hA0 : 0 < S.t.A.length := X.A_pos
  rcases hS with h1 | h2
  · -- `d̃₁' = 1`: Lemma 4.5 with `λ = n₁ d_R`
    obtain rfl : i = ⟨0, hA0⟩ := Fin.ext (show (i : ℕ) = 0 by rw [h1] at hi; omega)
    have hN1 : S.t.x * chainDet S.t.B = chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - 1 := by
      rw [S.x_mul_det_B, h1]
    have hN2 := S.x_lt_tdD hx
    obtain ⟨hpos, hzero⟩ := S.t.supp_one_G S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge
      S.one_le_x hN1 hN2 hA0
    rw [hdC] at hpos hzero
    set G := S.divG ⟨0, hA0⟩ with hG
    have hpos' : ∀ v, S.t.supp (S.t.B.length + 1) v → 0 < G v := hpos
    have hzero' : ∀ v, ¬ S.t.supp (S.t.B.length + 1) v → G v = 0 := hzero
    have hL₁ : G S.t.vL₁ = 1 := by
      have h := (S.t.pencilOne_G_support S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge
        S.one_le_x hN1 hN2 hA0).2.2.2.1
      rw [hdC] at h
      exact h
    have hb₁ := (S.t.qA_eq_and_b₁_eq_one S.det_branchL₁ S.A_ge S.B_ge S.C_ge S.L_ge S.one_le_x
      hN1 hN2).2
    have hlen : S.t.B.length + 1 < (S.t.arm 0).length := by simp [ReducedTree.arm]; omega
    have hF : S.t.FiberType G := S.t.fiberType_of_supp _ _ _ _ hMG hpos' hzero'
      (by rw [ReducedTree.supp_vA]; omega)
    refine ⟨hF, ?_⟩
    have hpol : ∀ v, S.t.supp (S.t.B.length + 1) v → S.PQ v = S.d.n₁ * S.d.dR * G v :=
      fun v hv => (S.polar_one h1 hx hA0 v hv).1
    obtain ⟨-, hPQD, -, -, -, -⟩ := S.orders hA0
    set lam := (S.d.n₁ * S.d.dR).toNat with hlam
    have hpR : 0 < S.d.n₁ * S.d.dR := mul_pos S.d.n₁_pos S.d.dR_pos
    have hlamZ : (lam : ℤ) = S.d.n₁ * S.d.dR := Int.toNat_of_nonneg hpR.le
    have hlam0 : 0 < lam := by omega
    -- `𝒯_Q = P_Q - n₁ d_R G`
    set T : S.t.Vtx → ℤ := S.PQ - lam • G with hTdef
    have hTv : ∀ v, T v = S.PQ v - S.d.n₁ * S.d.dR * G v := fun v => by
      simp [hTdef, hlamZ]
    have hT0 : ∀ v, S.t.supp (S.t.B.length + 1) v → T v = 0 := fun v hv => by
      rw [hTv, hpol v hv, sub_self]
    have hTD : T S.t.vD = 0 := by rw [hTv, hPQD, hGD, mul_zero, sub_zero]
    have hend : G (S.t.vAend hA0) = 0 :=
      hzero' _ (by simp [ReducedTree.vAend, ReducedTree.supp_vA]; omega)
    have adm1 : S.Admissible X.A_pos G S.t.vL₁ 0 1 0 :=
      ⟨fun h => absurd rfl h, fun _ => S.admissible_zetaQ _ hGD hend, fun _ => le_rfl,
        fun _ h => absurd rfl h⟩
    have adm2 : S.Admissible X.A_pos G S.t.vL₁ 0 0 T := by
      refine ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun v => ?_, fun v hv => ?_⟩
      · by_cases hs : S.t.supp (S.t.B.length + 1) v
        · rw [hT0 v hs]
        · rw [hTv, hzero' v hs, mul_zero, sub_zero]
          exact X.PQ_nonneg v
      · have hs : ¬ S.t.supp (S.t.B.length + 1) v := fun h => hv (hT0 v h)
        refine ⟨hzero' v hs, fun E hE hadj => ?_⟩
        have hEs : S.t.supp (S.t.B.length + 1) E := by
          by_contra h
          exact hE (hzero' E h)
        by_cases hvD : v = S.t.vD
        · exact absurd (by rw [hvD]; exact hTD) hv
        by_cases hvw : v = some ⟨0, ⟨S.t.B.length + 1, hlen⟩⟩
        · subst hvw
          exact S.t.eq_vL₁_of_adj hlen E hEs hadj
        · exact absurd hadj (S.t.not_adj_of_supp _ (by omega) hlen v E hs hvw hvD hEs)
    have hGL : (S.t.mat *ᵥ G) S.t.vL₁ = 0 := by
      have h := congrFun hMG S.t.vL₁
      simpa [(S.t.vA_ne_vL₁ _).symm, S.t.vL₁_ne_vD] using h
    have hQ : (-(S.t.mat *ᵥ S.PQ)) S.t.vL₁ = S.zetaQ X.A_pos S.t.vL₁ :=
      congrFun (S.places_Q X.A_pos) _
    have heq : ((0 : ℕ) : ℤ) * S.zetaP S.t.vL₁ + ((1 : ℕ) : ℤ) * S.zetaQ X.A_pos S.t.vL₁ +
        S.t.inter 0 (Pi.single S.t.vL₁ 1) = ((0 : ℕ) : ℤ) * S.zetaP S.t.vL₁ +
        ((0 : ℕ) : ℤ) * S.zetaQ X.A_pos S.t.vL₁ + S.t.inter T (Pi.single S.t.vL₁ 1) := by
      rw [S.t.inter_single, S.t.inter_single, hTdef, mulVec_sub, mulVec_smul]
      simp only [mulVec_zero, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, hGL,
        smul_zero, sub_zero, ← hQ]
      simp
    have hr := X.restrict_one G S.t.vL₁ 0 1 0 0 0 T hF (by rw [S.t.mat_vL₁_vL₁, hb₁]) hL₁ adm1
      adm2 heq
    simp only [zero_nsmul, one_nsmul, map_zero, add_zero, zero_add] at hr
    have e : X.res G (X.zQ - X.cls T) = lam • X.res G (X.cls G) := by
      rw [← X.linEq_Q, hTdef]
      simp only [map_sub, map_nsmul]
      abel
    exact ⟨lam, hlam0, e ▸ hr⟩
  · -- `d̃₁' = 2`: Lemma 4.6 with `λ = m ι_D ι₂`
    obtain ⟨bU, A₃, hAeq, hA₃⟩ := S.A_eq_of_two h2 hx
    have hlenA : S.t.A.length = A₃.length + 2 := by simp [hAeq]
    have h1A : 1 < S.t.A.length := by omega
    obtain rfl : i = ⟨1, h1A⟩ := Fin.ext (show (i : ℕ) = 1 by rw [h2] at hi; omega)
    have hN1 : S.t.x * chainDet S.t.B = chainDet S.t.L * chainDet S.t.A * chainDet S.t.C - 2 := by
      rw [S.x_mul_det_B, h2]
    have hD2 : 2 ≤ chainDet S.t.C := hdC ▸ S.d.two_le_td₂
    obtain ⟨hpos, hzero, hL₁⟩ := S.t.supp_two_G bU A₃ hAeq S.det_eq S.det_branchL₁ S.A_ge S.B_ge
      S.C_ge S.L_ge hN1 hA₃
    rw [hdC] at hpos hzero hL₁
    have hsup := S.t.pencilTwo_G_support bU A₃ hAeq S.det_eq S.det_branchL₁ S.A_ge S.B_ge S.C_ge
      S.L_ge S.one_le_x hN1 hA₃ hD2
    dsimp only at hsup
    rw [hdC] at hsup
    obtain ⟨-, -, -, hw₁, -, -, -, -, -, hBne, hb₁⟩ := hsup
    have hGc := S.t.pencilTwo_G bU A₃ hAeq S.det_eq S.det_branchL₁ S.A_ge hN1 hA₃
    rw [hdC] at hGc
    set G := S.divG ⟨1, h1A⟩ with hG
    have hpos' : ∀ v, S.t.supp (S.t.B.length + 2) v → 0 < G v := hpos
    have hzero' : ∀ v, ¬ S.t.supp (S.t.B.length + 2) v → G v = 0 := hzero
    have hL₁' : G S.t.vL₁ = 2 := hL₁
    have hw₁' : G (S.t.vA ⟨0, hA0⟩) = 1 := hw₁
    have hGc' : G = S.t.gCoeff (S.t.B ++ [S.t.b₁, 2]) := hGc
    have hBpos : 0 < S.t.B.length := List.length_pos_of_ne_nil hBne
    have hJ'' : G (S.t.vB ⟨S.t.B.length - 1, by omega⟩) = 1 := by
      rw [hGc', ReducedTree.vB, ReducedTree.gCoeff_arm0]
      simp [Nat.sub_add_cancel hBpos, hb₁, chainDet_cons_cons]
      omega
    have hlen : S.t.B.length + 2 < (S.t.arm 0).length := by simp [ReducedTree.arm]; omega
    have hF : S.t.FiberType G := S.t.fiberType_of_supp _ _ _ _ hMG hpos' hzero'
      (by rw [ReducedTree.supp_vA]; omega)
    refine ⟨hF, ?_⟩
    have hpol : ∀ v, S.t.supp (S.t.B.length + 2) v →
        S.d.kD * S.PP v - S.d.kR * S.PQ v = -(S.d.m * S.d.ιD * S.d.ι₂) * G v :=
      S.polar_two h2 hx h1A
    obtain ⟨hPPD, hPQD, -, -, -, -⟩ := S.orders hA0
    set a' := S.d.kD.toNat with ha'
    set e' := S.d.kR.toNat with he'
    set lam := (S.d.m * S.d.ιD * S.d.ι₂).toNat with hlam
    have ha'Z : (a' : ℤ) = S.d.kD := Int.toNat_of_nonneg S.d.kD_nonneg
    have he'Z : (e' : ℤ) = S.d.kR := Int.toNat_of_nonneg S.d.kR_pos.le
    have hpR : 0 < S.d.m * S.d.ιD * S.d.ι₂ := mul_pos (mul_pos S.d.m_pos S.d.ιD_pos) S.d.ι₂_pos
    have hlamZ : (lam : ℤ) = S.d.m * S.d.ιD * S.d.ι₂ := Int.toNat_of_nonneg hpR.le
    have hlam0 : 0 < lam := by omega
    -- `T = k_D P_P - k_R P_Q + m ι_D ι₂ G` is supported on `w₃, …, w_s`
    set T : S.t.Vtx → ℤ := a' • S.PP - e' • S.PQ + lam • G with hTdef
    have hTv : ∀ v, T v = S.d.kD * S.PP v - S.d.kR * S.PQ v + S.d.m * S.d.ιD * S.d.ι₂ * G v :=
      fun v => by simp [hTdef, ha'Z, he'Z, hlamZ]
    have hT : ∀ v, T v ≠ 0 → G v = 0 ∧ ∀ E, G E ≠ 0 → ¬ S.t.Adj v E := by
      intro v hv
      have hs : ¬ S.t.supp (S.t.B.length + 2) v := fun h => hv (by rw [hTv, hpol v h]; ring)
      have hvU : v ≠ S.t.vA ⟨1, h1A⟩ := fun e => hv (by rw [e, hTv, hPPU, hPQU, hGU, h2]; ring)
      have hvD : v ≠ S.t.vD := fun e => hv (by rw [e, hTv, hPPD, hPQD, hGD]; ring)
      refine ⟨hzero' v hs, fun E hE => S.t.not_adj_of_supp _ (by omega) hlen v E hs hvU hvD ?_⟩
      by_contra h
      exact hE (hzero' E h)
    have hres0 : X.res G (X.cls T) = 0 := X.res_disjoint G T hF.1 hT
    have hend : G (S.t.vAend hA0) = 0 :=
      hzero' _ (by simp [ReducedTree.vAend, ReducedTree.supp_vA]; omega)
    have adm1 : S.Admissible X.A_pos G S.t.vL₁ a' 0 0 :=
      ⟨fun _ => S.admissible_zetaP hGD, fun h => absurd rfl h, fun _ => le_rfl,
        fun _ h => absurd rfl h⟩
    have adm2 : S.Admissible X.A_pos G S.t.vL₁ 0 e' 0 :=
      ⟨fun h => absurd rfl h, fun _ => S.admissible_zetaQ _ hGD hend, fun _ => le_rfl,
        fun _ h => absurd rfl h⟩
    have heq : (a' : ℤ) * S.zetaP S.t.vL₁ + ((0 : ℕ) : ℤ) * S.zetaQ X.A_pos S.t.vL₁ +
        S.t.inter 0 (Pi.single S.t.vL₁ 1) = ((0 : ℕ) : ℤ) * S.zetaP S.t.vL₁ +
        (e' : ℤ) * S.zetaQ X.A_pos S.t.vL₁ + S.t.inter 0 (Pi.single S.t.vL₁ 1) := by
      rw [S.zetaP_vL₁, S.zetaQ_vL₁, ha'Z, he'Z]
      ring
    have hne : S.t.vA ⟨0, hA0⟩ ≠ S.t.vB ⟨S.t.B.length - 1, by omega⟩ := by
      simp [ReducedTree.vA, ReducedTree.vB]
      omega
    have hr := X.restrict_two G S.t.vL₁ (S.t.vA ⟨0, hA0⟩) (S.t.vB ⟨S.t.B.length - 1, by omega⟩)
      a' 0 0 e' 0 0 hF (by rw [S.t.mat_vL₁_vL₁, hb₁]) hL₁' hne (S.t.adj_vL₁_vA hA0)
      (S.t.adj_vL₁_vB hBpos) hw₁' hJ'' (fun E _ h => S.t.eq_of_adj_vL₁ hBpos hA0 E h) adm1 adm2
      heq
    simp only [zero_nsmul, map_zero, add_zero, zero_add] at hr
    have e : X.res G (a' • X.zP - e' • X.zQ) = X.res G (X.cls T) - lam • X.res G (X.cls G) := by
      rw [← X.linEq_P, ← X.linEq_Q, hTdef]
      simp only [map_sub, map_add, map_nsmul]
      abel
    rw [e, hres0, zero_sub, neg_eq_zero] at hr
    exact ⟨lam, hlam0, hr⟩

end PencilGeometry

/-- The class of a divisor in `PencilGeometry.numerical`: its intersection numbers with the
boundary components. -/
def PencilGeometry.numCls (S : PencilSetting) : (S.t.Vtx → ℤ) →+ (S.t.Vtx → ℤ) where
  toFun D := -(S.t.mat *ᵥ D)
  map_zero' := by simp
  map_add' D D' := by rw [mulVec_add, neg_add]

/-- The restriction to `g` in `PencilGeometry.numerical`: the intersection numbers with the
components of `g`. -/
def PencilGeometry.numRes (S : PencilSetting) (g : S.t.Vtx → ℤ) :
    (S.t.Vtx → ℤ) →+ ({E // g E ≠ 0} → ℤ) where
  toFun L E := L E.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The degrees in `PencilGeometry.numerical` (`0` outside the support of `g`). -/
def PencilGeometry.numDeg (S : PencilSetting) (g : S.t.Vtx → ℤ) :
    ({E // g E ≠ 0} → ℤ) →+ (S.t.Vtx → ℤ) where
  toFun L E := if h : g E ≠ 0 then L ⟨E, h⟩ else 0
  map_zero' := by
    funext E
    simp
  map_add' L L' := by
    funext E
    simp only [Pi.add_apply]
    split_ifs <;> simp

/-- Lemma 4.5 and Lemma 4.6 in `PencilGeometry.numerical`: at a component
`E ≠ J` of `g`, every term vanishes by admissibility, and at `J` the hypothesis is the claim. -/
theorem PencilGeometry.numRes_restrict (S : PencilSetting) (hA : 0 < S.t.A.length)
    {g : S.t.Vtx → ℤ} {J : S.t.Vtx} {a b c e : ℕ} {T₁ T₂ : S.t.Vtx → ℤ}
    (h₁ : S.Admissible hA g J a b T₁) (h₂ : S.Admissible hA g J c e T₂)
    (heq : (a : ℤ) * S.zetaP J + b * S.zetaQ hA J + S.t.inter T₁ (Pi.single J 1) =
      c * S.zetaP J + e * S.zetaQ hA J + S.t.inter T₂ (Pi.single J 1)) :
    numRes S g ((a • S.zetaP + b • S.zetaQ hA + numCls S T₁) -
      (c • S.zetaP + e • S.zetaQ hA + numCls S T₂)) = 0 := by
  funext ⟨E, hE⟩
  simp only [numRes, numCls, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, sub_eq_zero]
  simp only [nsmul_eq_mul]
  by_cases hEJ : E = J
  · subst hEJ
    rw [ReducedTree.inter_single, ReducedTree.inter_single, Pi.neg_apply, Pi.neg_apply] at heq
    exact heq
  · obtain ⟨a1, a2, a3⟩ := S.admissible_apply h₁ hE hEJ
    obtain ⟨c1, c2, c3⟩ := S.admissible_apply h₂ hE hEJ
    rw [a1, a2, a3, c1, c2, c3]

/-- The instance in which every Picard group is replaced by the vectors of intersection numbers
with the boundary components (on `X̃₀`) or with the components of `g` (on `g`), and `HasPencil` is
`True`. It shows that the hypotheses of `PencilGeometry` are not contradictory, for every
`PencilSetting` whose polar divisors are effective. -/
def PencilGeometry.numerical (S : PencilSetting) (hA : 0 < S.t.A.length)
    (hPP : ∀ v, 0 ≤ S.PP v) (hPQ : ∀ v, 0 ≤ S.PQ v) : PencilGeometry S where
  A_pos := hA
  PP_nonneg := hPP
  PQ_nonneg := hPQ
  Pic := S.t.Vtx → ℤ
  cls := PencilGeometry.numCls S
  zP := S.zetaP
  zQ := S.zetaQ hA
  linEq_P := S.places_P hA
  linEq_Q := S.places_Q hA
  PicG g := {E // g E ≠ 0} → ℤ
  instPicG _ := inferInstance
  res g := PencilGeometry.numRes S g
  PicRed g := {E // g E ≠ 0} → ℤ
  instPicRed _ := inferInstance
  toRed _ := AddMonoidHom.id _
  degRed g := PencilGeometry.numDeg S g
  deg_cls g D E _ hE := by
    simp [PencilGeometry.numDeg, PencilGeometry.numRes, PencilGeometry.numCls, hE,
      ReducedTree.inter_single]
  deg_zP g E _ hE := by simp [PencilGeometry.numDeg, PencilGeometry.numRes, hE]
  deg_zQ g E _ hE := by simp [PencilGeometry.numDeg, PencilGeometry.numRes, hE]
  degRed_inj g _ L hL := by
    funext ⟨E, hE⟩
    have h := hL E hE
    simp only [PencilGeometry.numDeg, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ne_eq, hE,
      not_false_eq_true, dite_true] at h
    exact h
  torsionFree _ _ L hL _ _ _ := hL
  res_disjoint g T _ hT := by
    funext ⟨E, hE⟩
    simp only [PencilGeometry.numRes, PencilGeometry.numCls, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Pi.neg_apply, Pi.zero_apply, neg_eq_zero]
    exact S.t.mulVec_apply_eq_zero T E fun v hv =>
      ⟨fun e => hE (e ▸ (hT v hv).1), (hT v hv).2 E hE⟩
  restrict_one g J a b c e T₁ T₂ _ _ _ h₁ h₂ heq := PencilGeometry.numRes_restrict S hA h₁ h₂ heq
  restrict_two g J _ _ a b c e T₁ T₂ _ _ _ _ _ _ _ _ _ h₁ h₂ heq :=
    PencilGeometry.numRes_restrict S hA h₁ h₂ heq
  HasPencil _ _ := True
  pencil_construction _ _ _ _ _ _ := trivial

/-- The examples of `PencilSetting` have effective polar divisors, so `PencilGeometry.numerical`
applies to them. -/
theorem PencilGeometry.examples_nonneg :
    (0 < PencilSetting.example₉.t.A.length ∧ (∀ v, 0 ≤ PencilSetting.example₉.PP v) ∧
      ∀ v, 0 ≤ PencilSetting.example₉.PQ v) ∧
    (0 < PencilSetting.example₁₂.t.A.length ∧ (∀ v, 0 ≤ PencilSetting.example₁₂.PP v) ∧
      ∀ v, 0 ≤ PencilSetting.example₁₂.PQ v) := by
  decide

end PlaneJacobian.Orevkov
