# Contributing

This repository accompanies four papers, listed in the [README](README.md). Corrections, questions about a statement and simpler proofs are welcome.

## Report a problem

Open an [issue](https://github.com/callitanything/orevkov-maps-lean/issues). Name the Lean declaration or the script, the commit, and the paper with its version and statement number. If a Lean statement or hypothesis differs from the paper, quote both.

## Propose a change

Open an issue before you change a definition, a theorem statement or a hypothesis. The appendix of each paper refers to the Lean theorems by name, so a renamed declaration breaks that reference. Shorter proofs and documentation fixes can go straight to a pull request.

- Comments refer to statements of the papers by their printed numbers.
- Only `Challenge.lean` contains `sorry`, for the statement that `Solution.lean` proves. Do not add axioms or `native_decide`.
- The geometric facts are hypotheses, stated mostly as fields of structures. If a theorem needs an additional one, say so in its docstring.

## Check a change

See [Building](README.md#building) for the requirements. For a change to Lean files, run

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs Linux and bubblewrap
```

For a change to the scripts, run the affected ones and those that import them from the root of the repository, for instance `python scripts/plane_model.py`. A script exits with a non-zero status if a check fails.

In the pull request, list the checks you ran. Contributions are licensed under the [Apache License 2.0](LICENSE).
