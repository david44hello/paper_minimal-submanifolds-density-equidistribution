# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DistinctAreas.nonempty_ambient` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.IsC1Piece.inter_preimage` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.IsMod2Boundary.eq_zero_of_zero` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.IsMod2Boundary.support_subset` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.RectRep.symmDiff_equiv` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.RectRep.symmDiff_properties` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.RectRep.varifold_restrict` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.continuous_simplexBack` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.continuous_simplexFront` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.corollary_1_3_density` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.isMod2Cycle_zero` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.isShy_biUnion_finset` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.isShy_empty` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.isShy_union` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.lemma_2_1_C_proved` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.lemma_2_1_E_proved` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.lemma_4_4_flowsteps` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.lemma_4_5_amstable` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.pieceVarifold_restrict_pt` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.proposition_4_2_proved` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.proposition_4_6_replace` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.proposition_4_8_proved` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.theorem_1_1_equidistribution` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.theorem_1_2_optimal_regularity` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.theorem_1_4_local` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.theorem_1_5_conformal` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.theorem_1_6_envelope` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.theorem_1_6_local` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.theorem_1_6_realization` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MinimalEquidistribution.theorem_4_3_proved` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
