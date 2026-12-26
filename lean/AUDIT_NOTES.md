# What the assumptions cover

Dave Goel · Version 1 · Copyright (C) Dave Goel 2026–now

The [claim map](CLAIM_MAP.tsv) uses the numbering in [version 1 of the paper](https://doi.org/10.5281/zenodo.25530726). “PROVED GIVEN” means that the mathematical results listed below occur in theorem types. There are no custom axioms or separate computer calculations taken on trust.

## Inputs to the main theorems

The common setting is a closed connected smooth manifold M of dimension n ≥ 2. The varifold dimension m ranges from 1 through n − 1. The class is fixed for each such m before the exceptional set of metrics is chosen.

| Mathematical role | Parameters for the envelope theorem and its constant-path consequence |
| --- | --- |
| Widths of mod-two cycles | `IsWidthGenerator`, `SweepoutDomainRestriction` for the chosen cocycle |
| Interpolation and extension | `CellInterpolation`, `AlmgrenExtension`, `FlatHomotopyThreshold` |
| Varifold convergence and mass decrease | `PittsVarifoldConvergence`, `PittsTightening` |
| Compactness, integrality and local estimates | `AllardCompactnessFixed`, `AllardRectifiability`, `StationaryBallEstimates` |
| Currents | `FedererCycleCompactness`, `FedererHomotopyFormula`, `FedererCoareaSlicing` |
| Hypersurfaces | `SimonPerimeterRegularity`, `SchoenSimonCompactness`, `StableHypersurfaceRegularity` |

Theorems 1.1, 1.4, 1.5 and Corollary 1.3 take the corresponding inputs across dimensions and add `WeylLawGeneral` for the same width classes. Theorem 1.2 uses the witnesses of these existence results and Theorem 1.6. Its separate projection takes only membership in the admissible set and n ≥ 3. Membership is stronger than the mass equality used to define realization in the paper. The projection makes no regularity claim for an arbitrary varifold of the same mass.

The [proof guide](WHAT_TO_READ.md) describes the sources and the local varying-metric compactness hypothesis for integral varifolds with multiplicities. The formalization leaves the current-space identification, construction of the degree-one collapse on cycles and identification of the generators with its pullbacks external. It omits the auxiliary multiplicity-one comparison and the alternative interpolation argument on a sphere.

## Reading the checks

The comparison covers six statements of results and nine lemmas needed by definitions. The six include both the local derivative statement and its constant-path consequence. The regularity conclusions occur in the statements themselves. The [axiom probe](PrintAxioms.lean) covers those fifteen declarations, ten additional results of the paper or versions thereof, three facts on shy sets and two boundary lemmas.

Only `RegistryChallenge.lean` contains open goals. The solution imports the proved library independently. The comparison checks the real proofs against the standalone Lean statements. A separate question is whether a mathematical input applies in a given setting. Neither comparison nor an axiom report establishes such an input.

[ConsistencyWitness.lean](MinimalEquidistribution/Proofs/ConsistencyWitness.lean) constructs the two-sphere as a closed connected manifold, a metric, a scaling path and a cube, and checks a distance inequality for cycles on the sphere. It provides examples for the definitions. It does not prove the collection of external theorems on the sphere.

The `DistinctAreas` modules supply the manifold and measure definitions, topology on tensors, differentiability estimates and averaging theory. Numbered references within those modules use the numbering of [For almost every metric, different minimal submanifolds have different areas](https://doi.org/10.5281/zenodo.25533821). The main theorem names in this package belong to `MinimalEquidistribution`.
