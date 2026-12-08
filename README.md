# Lean formalization for "Orevkov maps"

This repository contains the Lean 4 files that accompany the paper

- R. Adachi, *Orevkov maps: the boundary of a possible counterexample to the plane Jacobian
  conjecture*.

The appendix of the paper ("Formalization") lists which statements of the paper are proved here,
with the names of the Lean theorems. The geometric facts that the proofs use are stated as the
hypotheses of structures (`BoundaryData`, `LeafData`, `ShapeData`, `OrevkovData`); the appendix
says which statement of the paper gives each hypothesis.

## Building

The files are written for Lean `v4.37.0-rc1` and Mathlib at the tag of the same name
(`lean-toolchain`, `lakefile.toml`).

```
lake exe cache get
lake build
```

The files contain no `sorry` and declare no axioms. The theorems listed in the paper depend only on
the axioms `propext`, `Classical.choice` and `Quot.sound` (check with `#print axioms`).

## Files

`PlaneJacobian/Orevkov/`: `Chain`, `Forest`, `ForestMatrix`, `Dual` (determinants of weighted
trees), `Reduced`, `Proclaim`, `Shape`, `Relations`, `LinePosition` and `Examples` (the numerical
data of Orevkov maps and their relations). Comments in the files refer to statements of the paper
by their LaTeX labels.

## AI disclosure

The Lean files were written with Claude Fable 5.2 and Claude Opus 5.5 (Anthropic), as stated in
the paper.

## License

Apache License 2.0 (`LICENSE`), as Mathlib.
