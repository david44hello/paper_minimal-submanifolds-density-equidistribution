<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six main results are proved given chosen width classes and explicit hypotheses from cited theorems and preprints, including local stable compactness under smoothly varying metrics. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean's own kernel. | passed |
| nanoda | An independent kernel checked the exported proofs of all 30 mapped declarations. | passed |
| Comparator | The 15 compared theorems match the standalone Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_minimal-submanifolds-density-equidistribution/
<!-- LIVE-LINKS-END -->

# Density and equidistribution of minimal submanifolds in every codimension for almost every metric

Dave Goel
Copyright (C) Dave Goel 2026–now. Apache License 2.0.

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution).

## What the formalization proves

All six main results are deductions from **explicitly stated geometric and topological hypotheses**, including cited theorems and preprints. Each result is conditional. There are zero custom axioms.

Let M be a closed connected smooth manifold of dimension n at least two. Almost every metric means that the exceptional metrics lie in a shy Borel set in the space of smooth symmetric tensors. The same convention applies to conformal factors in the space of smooth real functions. For each dimension m between 1 and n − 1, fix a cocycle that is not a coboundary, with positive first width and finite positive-index widths at every metric. The generator conditions, the Weyl law and the sweepout domain restriction all refer to this same choice.

| Paper | Lean declaration in `MinimalEquidistribution` | Conclusion |
|---|---|---|
| 1.1 | `theorem_1_1_equidistribution` | For almost every metric in all admissible dimensions there is a sequence of realizers. Cumulative plane-trace integrals divided by cumulative mass converge to m/n times the volume average of the full trace, and cumulative weights divided by the same mass converge weakly to normalized volume. |
| 1.2 | `theorem_1_2_optimal_regularity` together with the existence assertions in 1.1, 1.4, 1.5 and 1.6 | When m = n − 1 and n ≥ 3, the constructed realizers have optimal regularity. The singular set is empty up to dimension seven and has Hausdorff dimension at most n − 8 otherwise. |
| 1.3 | `corollary_1_3_density` | For almost every metric, simultaneously in all admissible dimensions, the union of supports is dense and infinitely many supports are distinct. |
| 1.4 | `theorem_1_4_local` | Along a smooth path on a real interval fixed off an open set, almost every parameter with nonzero volume derivative has realizers of arbitrarily large index charging that set, simultaneously in every dimension. |
| 1.5 | `theorem_1_5_conformal` | For any fixed smooth metric, almost every smooth conformal factor admits a sequence in each dimension with cumulative weights divided by cumulative mass converging weakly to normalized volume, and infinitely many distinct supports with dense union. |
| 1.6 | `theorem_1_6_local` and `theorem_1_6_realization` | At a differentiability point of a positive-index width along a locally smooth metric path, two realizers bound its derivative by their mass derivatives. A constant path yields existence for every positive index. |

A minimal submanifold here means the support of a nonzero stationary integral varifold. Multiplicities count in the averages. Indices may repeat while tending to infinity. For each sequence the positive indices tend to infinity. The normalization is applied after summing.

## What is assumed

The proofs use the chosen width generators, the Weyl law and domain restriction, discrete interpolation with mass control on a small cell, Almgren extension, the flat homotopy threshold, Pitts tightening and varifold convergence, fixed-metric Allard compactness, rectifiability, stationary ball estimates, Federer compactness and filling, the homotopy formula and coarea slicing, regularity of locally mass-minimizing mod-two hypersurface cycles, stable hypersurface compactness and the stable hypersurface regularity criteria. The [guide](WHAT_TO_READ.md) identifies the source and role of each input.

The named hypothesis `SimonPerimeterRegularity` gives regularity directly from local mass minimization. The identification with a perimeter-minimizing boundary in Proposition 4.8 is external. Fixed-metric Allard compactness and local stable compactness quantify over auxiliary manifolds as well. Theorem 1.6 and its constant-path consequence use the inputs above except for the Weyl law. Theorems 1.1, 1.4, 1.5 and Corollary 1.3 also assume the Weyl law for the chosen family. Theorem 1.2 is included in the existence results. Its standalone lemma reads regularity from membership in the admissible set of realizers. Equal mass alone does not imply that membership.

## What is not in Lean

The cited results are not proved here. The [guide](WHAT_TO_READ.md) explains the external identification of the cycle definitions with classical integral currents modulo two, including lifting representatives and comparing flat distances. Constructing the degree-one ball-collapse map on cycles and identifying the given width classes with the resulting pullbacks also remain external. The interpolation proof uses a containing cell, omitting the alternative argument on an auxiliary sphere. Lemma 4.4 discretizes a supplied family of cycles with transport and filling identities. Identifying that family with the geometric pushforward remains external.

Stable compactness for integral hypersurface varifolds allows integer multiplicities. Lemma 2.1(C) uses [Li, Definition 2.3, Proposition 2.1 and Remark 2.2](https://arxiv.org/pdf/1901.08440#page=4). For replacements and rescalings we take the **local form on open sets under smooth convergence of metrics** as an explicit input, using the local estimates and compactness argument of Schoen–Simon and [Wickramasekera, §§17–18](https://arxiv.org/pdf/0911.4883#page=120). The auxiliary comparison with multiplicity-one regular parts in the paper is not formalized.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash, Python 3 and GNU coreutils. From this folder run the following command. Elan uses the Lean version in `lean-toolchain` and Lake uses the dependencies pinned in `lake-manifest.json`.

```sh
bash scripts/check.sh
```

A successful run ends with `PASS Build, source scan and mapped declaration audit.` To see the 30 types and their logical dependencies, run `lake env lean PrintAxioms.lean`. The expected logical axioms are propositional extensionality, classical choice and quotient soundness.

Run the independent statement comparison from the same folder.

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake --no-cache comparator --config=comparator.json
```

The expected final line is `Your solution is okay!` The 15 open goals in `RegistryChallenge.lean` are intentional. They consist of six statements of results, including two for Theorem 1.6, and nine supporting lemmas needed by the definitions. The solution library contains the proofs. See the [claim map](CLAIM_MAP.tsv) for the full correspondence.

[Statements.lean](MinimalEquidistribution/Paper/Statements.lean) contains the main theorems. [Thm16Lock.lean](MinimalEquidistribution/Paper/Thm16Lock.lean) gives the global-path formulation and supporting statements. [InputDerivations.lean](MinimalEquidistribution/Proofs/InputDerivations.lean) derives the discrete pointwise mass estimate, absence of atoms and the high-dimensional point-removal step.
