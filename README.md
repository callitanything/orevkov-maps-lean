# Lean formalization for "Orevkov maps"

This repository contains the Lean 4 files and the Python scripts that accompany the papers

- R. Adachi, *Orevkov maps: the boundary of a possible counterexample to the plane Jacobian
  conjecture* (paper I below), Hexagon preprint
  [hexagon:2612.00809](https://hexagonmath.org/2612.00809);
- R. Adachi, *An elliptic obstruction for Orevkov maps with the data 𝔖(e), e ≡ 1 (mod 3)*
  (paper II below), Hexagon preprint [hexagon:2612.01005](https://hexagonmath.org/2612.01005);
- R. Adachi, *Local models of Orevkov maps over the singular points of the branch curve*
  (paper III below), Hexagon preprint [hexagon:2612.01330](https://hexagonmath.org/2612.01330);
- R. Adachi, *A pencil at infinity for Orevkov maps* (paper IV below), Hexagon preprint
  [hexagon:2612.01169](https://hexagonmath.org/2612.01169).

The appendix of each paper lists which statements of the paper are proved here, with the names
of the Lean theorems; papers II–IV also say what their scripts compute. The geometry is not
formalized: the geometric facts that the proofs use are stated as hypotheses, most of them as the
fields of structures (`BoundaryData`, `LeafData`, `ShapeData` and `OrevkovData` for paper I;
`NormalForm` for paper II; `Config` and `GConfig` for paper III; `OrevkovData`, `Weights`,
`PencilSetting`, `LineSetting` and `PencilGeometry` for paper IV). The appendix says where the
hypotheses come from.

## The statement checked by Comparator (paper I)

`Challenge.lean` states one theorem, `PlaneJacobian.Orevkov.BoundaryData.eq_S1_of_degree_le_nine`,
and `Solution.lean` proves it from `BoundaryData.eq_seriesIII_one` in
`PlaneJacobian/Orevkov/Examples.lean` (`comparator.json`; run `scripts/verify-comparator.sh`).

*What it says.* An Orevkov map is a non-injective polynomial map `ℂ² → ℂ²` with constant non-zero
Jacobian determinant (a counterexample to the plane Jacobian conjecture) of the kind that S. Yu.
Orevkov considered in 2001: its branch curve has one place at infinity and two characteristic
pairs there, it has one dicritical component, and exactly one boundary curve of the compactified
domain lies over a distinguished curve `L₁` of the boundary of the compactified range. Orevkov
attached integers to the boundary curves of such a map (ramification indices, degrees, numbers
of points, determinants of chains of curves) and stated relations (8)–(15) between them. The
structure `BoundaryData` consists of 28 integers (26 of Orevkov's and two determinants `d_T`,
`d_A` from paper I) and, as hypotheses, sign conditions, Orevkov's relations (11)–(14),
relations (10) and (15) in a more general form, and two further relations from paper I. The theorem assumes in
addition Orevkov's relation (9), `d₂' = d_R d_D d₂ - d_Q`, and says: if `n₁ m₁ ≤ 9`, all the
28 integers take the values (9.1) of one solution, called `𝔖(1)` in paper I (with `n₁ m₁ = 9`
and `d₂' = 23`), together with `d_T = 1` and `d_A = -1`. For an Orevkov map, `n₁ m₁` is its topological
degree `N` (the number of preimages of a general point). This is the finite enumeration in the
proof of Corollary 1.3 of paper I (every Orevkov map has topological degree at least 10).

*Limitations.*

- The geometry is not formalized. That the integers of an Orevkov map satisfy the hypotheses of
  `BoundaryData` is proved in paper I, not in Lean. The theorem is a statement about integers.
- Orevkov's relation (8) (coprimality) is not a hypothesis; the theorem does not need it.
  Relation (9) is a hypothesis of the theorem and not a field of `BoundaryData`; without it the
  integer `d₂'` could be any positive integer, as no field other than `d₂'_pos` involves it. Relations (10) and
  (15) are taken in a more general form (with the determinant `d_T`, which the theorem shows to
  be `1`).
- The rest of Corollary 1.3 is not formalized: for `N = 9`, paper I computes the degrees
  `(64, 48)` of the map and cites earlier work that excludes them.

*Sources.* The relations and the names follow Orevkov, *Counterexamples to the "Jacobian
conjecture at infinity"*, Proc. Steklov Inst. Math. 235 (2001), 173–201, §2.4. Orevkov reports
that a computer search finds no solution of his relations with `N < 9` and exactly one with `N = 9`;
the search itself is not published. Paper I proves the relations for Orevkov maps and uses this
enumeration in the proof of Corollary 1.3. We have not searched systematically for earlier
formalizations and know of none.

## Building

The files are written for Lean `v4.37.0-rc1` and Mathlib at the tag of the same name
(`lean-toolchain`, `lakefile.toml`).

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs Linux and bubblewrap
```

The scripts need Python 3.12 or later; `boundary_graph_general_e.py` and `check_pencil_family.py`
also need SymPy 1.14 or later. Run them from the root of the repository, for instance
`python scripts/plane_model.py`; each prints its checks and exits with a non-zero status if one
fails.

The files contain no `sorry` other than the statement in `Challenge.lean`, and declare no axioms.
The theorems listed in the papers depend only on the axioms `propext`, `Classical.choice` and
`Quot.sound` (check with `#print axioms`).

## Files

Paper I, in `PlaneJacobian/Orevkov/`: `Chain`, `Forest`, `ForestMatrix`, `Dual` (determinants of
weighted trees), `Reduced`, `Proclaim`, `Shape`, `Relations`, `LinePosition` and `Examples` (the
numerical data of Orevkov maps and their relations).

Paper II, in `PlaneJacobian/Orevkov/`: `EllipticPeriod`, `EllipticResidues`, `EllipticForms` and
`EllipticNormalForm` (the residues and the normal form of Section 6), `SeriesBoundary` (the
contraction of the boundary in Section 3), and `Examples` (the data 𝔖(e)); in `scripts/`:
`boundary_graph_general_e.py`, `plane_model.py` and `critical_curve_normal_form.py`, with the
modules of `scripts/` that they import.

Paper III, in `PlaneJacobian/Orevkov/`: `LocalModels` (the numerical local models over the cusps
and the count of their local degrees) and `LocalBranches` (the local branches with at least two
characteristic pairs), with `Examples` (the three solutions of topological degrees 16, 21 and 22);
in `scripts/`: `local_models_over_cusps.py`.

Paper IV, in `PlaneJacobian/Orevkov/`: `Relations` (consequences of Orevkov's relations),
`Reduced`, `ForestRelabel`, `Pencil`, `PencilSetting`, `Multiplicities`, `Semidefinite`,
`Canonical`, `PencilDegree`, `PencilGeometry` and `SeriesPencil` (the weighted trees of the
boundary and the pencil of Theorem 1.2); in `scripts/`: `orevkov_splice_solutions.py` (the
solutions of Orevkov's relations), `domain_boundary_from_splice.py` (the boundary tree of each
solution and the counts of Table 4), `boundary_scan.py` and `limit_curve_check.py` (the counts and
the examples of Sections 6 and 7), and `check_pencil_family.py` (the family of Corollary 1.5).

Comments in these files refer to statements of the papers by their printed numbers.
`Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml` (paper I only) follow
the format of the Palomar registry, in which the formalization is not registered;
`scripts/verify-comparator.sh` is copied from the Palomar template.

## Authorship and AI disclosure

The Lean files were written with Claude Fable 5.2 and Claude Opus 5.5 (Anthropic), as stated in
the papers. The author directed the work: the statements and the hypotheses of the structures were
designed in an AI session under the author's direction and checked numerically before the proofs were
written by AI agents; `lake build` and Comparator check the proofs. Each paper was read by
independent AI readers, who compared the Lean statements and hypotheses with the paper. No human
expert has reviewed the formalization.

## License

Apache License 2.0 (`LICENSE`), as Mathlib.
