# Guide to the proofs

Dave Goel
Copyright (C) Dave Goel 2026–now. Apache License 2.0.

Start with [the public theorem statements](MinimalEquidistribution/Paper/Statements.lean). Their arguments specify the external mathematics used, including published results and preprints. [PrintAxioms.lean](PrintAxioms.lean) prints those types and the logical axioms. An axiom report alone does not list the mathematical hypotheses of a conditional theorem.

## Reading the conclusions

The introductory comments in the comparison file describe the common hypotheses. The theorem signatures list the exact inputs. Library comments, including those at the head of a file, are short descriptions and do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

The ambient dimension is n and the dimension of the stationary integral varifolds is m. The scalar p indexes widths. For each m we work with a fixed cocycle on the component of zero in the space of mod-two integral cycles. Section 2 of the paper chooses the pullback of the sphere generator along the map induced by collapsing the complement of a ball. Constructing this map on cycles and identifying the cocycle with that pullback are external to Lean. The Weyl law and sweepout domain restriction are required for the same choice. Nontriviality alone does not single out that class.

In [WidthsAndClasses](MinimalEquidistribution/Defs/WidthsAndClasses.lean), `IV` collects the nonzero stationary integral varifolds. The set `widthRealizerSet` also requires the specified mass and membership in the admissible class. In codimension one and ambient dimension at least three, admissibility includes optimal regularity and an annular stability condition. Theorem 1.2 reads off regularity from this membership. The existence theorems actually construct witnesses with the required membership. Where the ambient dimension is at most seven the singular set is empty.

In Theorem 1.4, an interval is any convex subset of the real line. The smoothness assumption is local at each interior point. A smooth representative on a neighborhood suffices, as values outside the neighborhood play no role in differentiation. The proof passes from open intervals to the given interval by a countable cover and the nullity of its frontier. Theorem 1.6 uses only a local representative at the parameter in question, with derivative k there. The global-path and constant-path versions remain available.

## How the proof is assembled

| Step | Where to read | Main deduction |
|---|---|---|
| Cycles and widths | `Defs`, `Proofs/RectifiableOverlap`, `Proofs/Widths` | Establish the relationships among flat distance, mass, and the induced varifolds of mod-two cycles. |
| Compactness | `Proofs/AllardVarying`, `Proofs/ClassGeometry`, `Proofs/ClassLimit` | Put a subsequence into totally geodesic slices of a single smooth metric on M × S¹, locally a product near the selected slices. Pass stability through the annulus selection and combine local regularity on a countable subcover. |
| Replacements and integrality | `Proofs/AlmostMinCore`, `Proofs/TorusBlowup`, `Proofs/AlmostMinIntegrality` | Build replacements, control density and prove integrality of stationary almost-minimizing varifolds. |
| Hypersurface regularity | `Proofs/ClassCompactness` and its imports | Compare rescaled mass on inner and outer annuli. Two first variations yield radial tangency and scaling. A classical junction would contradict regularity on the annulus. |
| Theorem 1.6 | `Proofs/LocalizedDeformation`, `Proofs/Envelope` | Deform away from non-admissible critical varifolds and bound the derivative of the width between two mass derivatives. |
| Theorem 1.4 | `Proofs/Section3` | Use the derivative bounds and the Weyl asymptotic to obtain arbitrarily high indices charging the moving region. |
| Theorems 1.1 and 1.5 | `Proofs/CubeMazur`, `Proofs/Section5Borel`, `Proofs/Section5Shy` | Use compactly supported probability measures, gradient estimates and convex combinations to produce equidistributed sequences. Combine the finitely many dimensions by convolution of witnesses for shyness. |
| Corollary 1.3 | `Proofs/Section5Borel`, `Proofs/SupportDensity` | Test the weight averages on an open set. The lower mass bound and differentiation of measures in charts show that every support is nowhere dense, so density requires infinitely many different supports. |

## External inputs

See [the input predicates](MinimalEquidistribution/Inputs/Published.lean) and [the deductions from the basic inputs](MinimalEquidistribution/Proofs/InputDerivations.lean) for the precise hypotheses, normalizations and localizations.

| Input | Source and use |
|---|---|
| `IsWidthGenerator` | The chosen cocycle is not a coboundary and has positive first width and finite positive-index widths at every metric. The convention and input are those of §2 of the paper, following Almgren, Gromov, Guth and Wu. |
| `WeylLawGeneral` | Wu, Theorem 1.1, with the earlier hypersurface and curve cases cited in the paper. Supplies the asymptotic of the normalized widths. |
| `SweepoutDomainRestriction` | Wu, Lemma 2.3. Gives near-minimizing mass-continuous sweepouts on dimension-controlled cubical domains. |
| `CellInterpolation` | Liokumovich–Marques–Neves, Theorem 2.10, Marques–Neves, Theorem 13.1(i), and Zhang–Zhu, Appendix A. A containing cell, possibly coarser than the vertex mesh, controls the mass. Lean derives the pointwise estimate by paying for oscillation on that cell. |
| `AlmgrenExtension`, `FlatHomotopyThreshold` | Liokumovich–Marques–Neves, Theorem 2.11 and Proposition 2.12, Wu, Lemma 2.4, Marques–Neves, Proposition 3.5, and Guth–Liokumovich, Theorem 2.3. Extend discrete maps with sufficiently small mass jumps and give a flat homotopy between sufficiently close flat-continuous maps. |
| `PittsTightening`, `PittsVarifoldConvergence` | Pitts, §4.3 and 2.1(20), and Marques–Neves. Decrease mass away from stationarity and translate flat convergence with mass limsup at most the mass of the limit cycle to varifold convergence. The tightening input requires continuity and flat homotopy after composition with mass-bounded F-continuous cubical families. |
| `AllardCompactnessFixed`, `AllardRectifiability` | Allard, Theorem 6.4 and the rectifiability theorem, and Simon, §42. Fixed-metric compactness is assumed on arbitrary auxiliary closed connected manifolds in the permitted dimensions. For locally stationary varifolds with positive lower m-density almost everywhere, the rectifiability input includes almost-everywhere convergence of rescaled spatial weights to a multiple of plane measure and the criterion for integer densities. |
| `StationaryBallEstimates` | Simon, §17. Supplies local monotonicity for stationary varifolds. The lower mass estimate applies to sufficiently small balls centred on the support and contained in the region of stationarity and integrality. Lean derives absence of atoms. The rescaled measures at the torus origin use their proved power growth directly. |
| `FedererCycleCompactness`, `FedererHomotopyFormula`, `FedererCoareaSlicing` | Federer, *Geometric Measure Theory*, including 4.1.9, 4.2.1, 4.2.26 and 4.3.2. For uniformly mass-bounded sequences of cycles, compactness gives a subsequence with small fillings and lower semicontinuity of mass on open sets. Transport uses smooth families of diffeomorphisms starting at the identity and fixing the complement of a compact set. Slicing is used in the replacement argument. |
| `SimonPerimeterRegularity` | De Giorgi–Federer regularity as in Simon, §37. This hypothesis gives optimal regularity for locally mass-minimizing mod-two hypersurface cycles. The local description as a perimeter-minimizing boundary in Proposition 4.8 is external. |
| `SchoenSimonCompactness` | On closed connected manifolds of dimension at least three with smoothly converging metrics, varifold convergence with uniformly bounded mass preserves local stability and optimal regularity of integral hypersurface varifolds. Integer multiplicities are allowed. |
| `StableHypersurfaceRegularity` | Wickramasekera, §1, Theorem (b), (c), (e). In dimensions three through seven the removal of an isolated singularity requires stationarity and integrality across the point, with stability and optimal regularity off it. For a stationary integral hypersurface varifold, the second criterion gives optimal regularity under stability and the exclusion of classical triple-junction tangent cones. `ClassCompactness` proves the exclusion in the case used here. Lean handles the addition of one singular point in dimensions eight and higher. |

For Lemma 2.1(C), [Li, Definition 2.3, Proposition 2.1 and Remark 2.2](https://arxiv.org/pdf/1901.08440#page=4) treat integral multiplicities and varying metrics for globally defined, optimally regular hypersurfaces with stability on an open set. For replacements and rescalings we explicitly take the **local compactness statement on open sets under smooth convergence of metrics** as an input. This form uses the local estimates and compactness argument of Schoen–Simon, Theorem 2, and [Wickramasekera, §§17–18](https://arxiv.org/pdf/0911.4883#page=120). It combines the local and varying-metric settings. The auxiliary comparison in the paper with the multiplicity-one regular parts is not formalized. The limit stability conclusion in the input also follows separately from convergence of variations.

The cell bound and the discrete pointwise estimate have the same mathematical strength. Lean proves the forward implication by splitting the error between cell oscillation and the mass bound. Conversely, the singleton cell at a vertex has zero oscillation and gives the cell formulation from the pointwise estimate. The continuous interpolation result is derived from the discrete estimate and the extension, homotopy and convergence inputs. The alternative proof of the discrete estimate using an auxiliary sphere is not needed. The choices of cohomology class and the stated inputs delimit the scope of the formalization.

## Interpreting the input theorems

The inputs are stated for the objects defined in this library. Applying classical results to these objects involves the following mathematical identifications. The identifications are external to Lean.

### From flows to finite chains

In [AlmostMinCore.lean](MinimalEquidistribution/Proofs/AlmostMinCore.lean), Lemma 4.4 takes a smooth family of immersions starting at the identity, together with transported cycles and fillings. The support, boundary and Jacobian identities hold globally. On `[0,t₀]` the filling mass is at most `C |t − s|` and the transported cycle mass is at most `M(R) + δ/2`, where `t₀ ≥ 0`, `C ≥ 0` and `δ > 0`. Each intermediate change stays in the same compact set as the changes of the original family and its fillings. For a flow one uses the support of the vector field. Lemma 4.5 obtains the requisite data from `FedererHomotopyFormula` on short intervals. The endpoint is the final member of this supplied family. Its interpretation as the geometric pushforward is external. The identities do not uniquely characterize that pushforward.

The key point is locality of the boundary. The constant zero sequence and the Pitts convergence criterion show that the boundary of a zero filling vanishes. Near a point outside the support of a filling, its restriction to a sufficiently small ball is zero. Slicing at a suitable radius shows that the restricted boundary agrees with a chain supported on the sphere. Its support therefore misses the center. Applying this to each restricted filling in the discretization gives the asserted support bound.

### Current representatives and flat distance

1. A mod-two rectifiable chain is described by disjoint measurable pieces with multiplicity one. The area formula gives its mass. Countable rectifiability gives such pieces up to a null set by restricting regular parametrizations to relatively compact coordinate patches, separating overlaps and discarding null sets. The approximate tangent planes agree almost everywhere on overlaps. An integer rectifiable current has signed integer multiplicities in oriented patches. At almost every point only finitely many pieces of nonzero multiplicity overlap, by the finite total mass bound. Reversing the orientation of a patch does not change parity. These are the conventions in `RectRep`, `IntRectCurrent` and `RepresentsMod2`.
2. [Young, Corollaries 1.4–1.6](https://arxiv.org/pdf/1312.0966#page=5) supplies integral representatives of integral currents modulo two in Euclidean space. For an integral current modulo two supported in the embedded compact manifold, restrict a representative to a sufficiently small tubular neighborhood at a good slicing radius. Almost every radius gives an integral restriction, and the reduced chain is unchanged because it was already supported on the manifold. Project back by the tubular retraction, Lipschitz on the smaller closed tube. Restriction commutes with reduction at these radii, and pushforward commutes with reduction and boundary. The cut can add an integer boundary, but that extra slice vanishes modulo two at almost every such radius. This gives an integral representative on the manifold. No mass equality with the integer lift is required.
3. For a mod-two cycle, the integer boundary of the lift has even multiplicity almost everywhere. Dividing that boundary by two gives the rectifiable current in `IsMod2Cycle`. For a filling take its integer boundary itself to represent the prescribed reduced boundary, and take the correction current in `IsMod2Boundary` to be zero. Conversely, the test-form identities give equalities of currents. Reducing those currents modulo two gives the cycle and boundary relations.
4. In a flat decomposition of the difference of two cycles, the filling has rectifiable mod-two boundary, since the error chain and the two cycles are rectifiable. The preceding argument therefore applies to that filling. The two costs in the infimum use the error and filling masses **after reduction**. This identifies the competitors and costs in `Mod2Cycle.flatDist` with the intrinsic flat distance. Likewise the coarea input concerns the reduced filling and its mod-two slices. It does not estimate reduced slice mass by treating an arbitrary integer lift as mass preserving.

### Choice of class and interpolation

The three generator conditions are inputs. For their classical interpretation, [Wu, §2.2](https://arxiv.org/pdf/2612.08553#page=3) specifies the class and the admissible families. The finite Weyl asymptotic in Wu's Theorem 1.1 gives finite-width sweepouts at arbitrarily high indices. Detection of a high cup power implies detection of each smaller positive power, giving finiteness at every positive index and nontriviality of the original class. For positivity, restrict to one coordinate ball by [Wu, proof of Proposition 3.1, (3.2)](https://arxiv.org/pdf/2612.08553#page=7), using Lemma 2.3 to work with mass-continuous families. The restriction preserves detection and controls mass up to arbitrarily small errors. Comparing that ball to the Euclidean unit ball by a bi-Lipschitz chart, the positive lower bound in [Guth, Theorem 1 with p = 1](https://arxiv.org/pdf/math/0702066#page=2) gives a positive lower bound on M. This explains the common choice. Lean takes the generator properties separately even for statements that do not require the Weyl asymptotic.

The preprint by [Wu, §2.2 and Lemmas 2.3–2.4](https://arxiv.org/pdf/2612.08553#page=3) uses the ball-collapse class for both the domain restriction and the Weyl law. The latter is Theorem 1.1 there. The hypothesis in Lean asks for a positive constant independent of the metric with the manifold and class fixed. The predicate `IsWidthGenerator` alone does not assert either the asymptotic or the domain restriction. In particular the width classes are fixed before quantifying over metrics.

For the flat homotopy threshold see [Liokumovich–Marques–Neves, Proposition 2.12](https://arxiv.org/pdf/1607.08721#page=11). The threshold is uniform in the subdivision and subcomplex at fixed ambient parameter dimension. Pointwise strict inequalities give a uniform strict inequality by continuity on a compact domain. The interpolation arguments use the closed-manifold case. In their preprint, [Zhang and Zhu, Theorem 3.1 and Appendix A, (A.1)](https://arxiv.org/pdf/2611.36864#page=37) explain the role of the homology assumption and record mass control on each coarse cell for cycle dimensions at least two. The cellwise construction in [Liokumovich–Marques–Neves, Appendix A](https://arxiv.org/pdf/1607.08721#page=23) underlies the interpolation input. The precise all-dimensions cell bound used here is stated in `CellInterpolation`. Fineness is nonnegative, including on complexes without edges. The change from edge estimates to estimates within a cell costs at most the parameter dimension by an edge path, and the tolerance can be chosen correspondingly smaller.

### Limits in the regularity argument

`IsTangentConeSupportAt` uses limits of rescaled weights tested on compactly supported continuous functions in the ambient Euclidean space. It requires a nonzero measure finite on bounded balls. Homogeneity is not assumed for arbitrary weights. The junction test in `StableHypersurfaceRegularity` concerns support points of stationary integral varifolds. [TangentJunction.lean](MinimalEquidistribution/Proofs/TangentJunction.lean) also derives the ball bound directly in that setting and transfers a junction to orthonormal coordinates.

## Conventions and examples

The two restriction lemmas `pieceVarifold_restrict_pt` and `RectRep.varifold_restrict` are identities of measures. For any smooth symmetric tensor the density in these definitions is the real square root of the Gram determinant, with value zero when the determinant is negative. No geometric area is asserted for an indefinite tensor. Whenever the main theorems use areas, the tensor belongs to the cone of Riemannian metrics.

In the limit formulas the term with zero summands has no effect. Every nonempty initial segment of a sequence of realizers has positive finite total mass. The width derivative in Theorem 1.6 is taken where the path consists of metrics throughout a neighborhood. Extending the width by zero at other tensors leaves that derivative unchanged.

The simultaneous statements take fixed-metric Allard compactness in every varifold dimension. The stable compactness hypothesis ranges over auxiliary manifolds even when the main manifold has dimension two.

The [sphere example](MinimalEquidistribution/Proofs/ConsistencyWitness.lean) tests the manifold, metric, path and cycle definitions. The outside theorems remain hypotheses. The [claim map](CLAIM_MAP.tsv) lists the mathematical statements and the supporting results separately.

## Checking the comparison

Lean checks the proofs in `MinimalEquidistribution` and its imports, including the `DistinctAreas` modules for tensors, measures and analysis. The library uses [Mathlib](https://github.com/leanprover-community/mathlib4) for manifolds, topology, differentiation, integration, measure theory and functional analysis. Within `DistinctAreas`, local numbering refers to the [companion paper](https://doi.org/10.5281/zenodo.25533821).

`RegistryChallenge.lean` imports Mathlib and states the comparison goals independently. `RegistrySolution.lean` imports the proved results. Comparator checks that the solution supplies the requested declarations with the same mathematical definitions. The independent kernel nanoda checks exported proof terms. Versions 0.4.19 and 0.4.32 accepted an export of all 30 mapped declarations and their proof dependencies. These are two runs of the same checker.

To reproduce that separate export in Bash from the Lean folder, use the following commands.

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
mapfile -t names < <(awk '/^#print axioms / {print $3}' PrintAxioms.lean)
lake env leanexport MinimalEquidistribution -- "${names[@]}" > solution.ndjson
```

The [axiom audit](AUDIT.md) lists the logical dependencies for each declaration. The mathematical inputs appear in the types printed by `lake env lean PrintAxioms.lean`.
