-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
-- Author: Dave Goel
-- Version 0.30 — Also check boundary locality, support control for discretized flows, stability and replacement.

public import MinimalEquidistribution

#check @MinimalEquidistribution.lemma_2_1_C_proved
#print axioms MinimalEquidistribution.lemma_2_1_C_proved
#check @MinimalEquidistribution.lemma_2_1_E_proved
#print axioms MinimalEquidistribution.lemma_2_1_E_proved
#check @MinimalEquidistribution.proposition_4_2_proved
#print axioms MinimalEquidistribution.proposition_4_2_proved
#check @MinimalEquidistribution.theorem_4_3_proved
#print axioms MinimalEquidistribution.theorem_4_3_proved
#check @MinimalEquidistribution.proposition_4_8_proved
#print axioms MinimalEquidistribution.proposition_4_8_proved
#check @MinimalEquidistribution.theorem_1_6_envelope
#print axioms MinimalEquidistribution.theorem_1_6_envelope
#check @MinimalEquidistribution.theorem_1_6_realization
#print axioms MinimalEquidistribution.theorem_1_6_realization
#check @MinimalEquidistribution.theorem_1_2_optimal_regularity
#print axioms MinimalEquidistribution.theorem_1_2_optimal_regularity
#check @MinimalEquidistribution.theorem_1_6_local
#print axioms MinimalEquidistribution.theorem_1_6_local
#check @MinimalEquidistribution.theorem_1_4_local
#print axioms MinimalEquidistribution.theorem_1_4_local
#check @MinimalEquidistribution.theorem_1_1_equidistribution
#print axioms MinimalEquidistribution.theorem_1_1_equidistribution
#check @MinimalEquidistribution.corollary_1_3_density
#print axioms MinimalEquidistribution.corollary_1_3_density
#check @MinimalEquidistribution.theorem_1_5_conformal
#print axioms MinimalEquidistribution.theorem_1_5_conformal

-- Lemmas used in the standalone definitions and in the union of exceptional sets.
#check @DistinctAreas.nonempty_ambient
#print axioms DistinctAreas.nonempty_ambient
#check @MinimalEquidistribution.IsC1Piece.inter_preimage
#print axioms MinimalEquidistribution.IsC1Piece.inter_preimage
#check @MinimalEquidistribution.pieceVarifold_restrict_pt
#print axioms MinimalEquidistribution.pieceVarifold_restrict_pt
#check @MinimalEquidistribution.RectRep.varifold_restrict
#print axioms MinimalEquidistribution.RectRep.varifold_restrict
#check @MinimalEquidistribution.RectRep.symmDiff_properties
#print axioms MinimalEquidistribution.RectRep.symmDiff_properties
#check @MinimalEquidistribution.isMod2Cycle_zero
#print axioms MinimalEquidistribution.isMod2Cycle_zero
#check @MinimalEquidistribution.continuous_simplexFront
#print axioms MinimalEquidistribution.continuous_simplexFront
#check @MinimalEquidistribution.continuous_simplexBack
#print axioms MinimalEquidistribution.continuous_simplexBack
#check @MinimalEquidistribution.RectRep.symmDiff_equiv
#print axioms MinimalEquidistribution.RectRep.symmDiff_equiv
#check @MinimalEquidistribution.isShy_union
#print axioms MinimalEquidistribution.isShy_union
#check @MinimalEquidistribution.isShy_empty
#print axioms MinimalEquidistribution.isShy_empty
#check @MinimalEquidistribution.isShy_biUnion_finset
#print axioms MinimalEquidistribution.isShy_biUnion_finset

-- Boundary support and the flow argument.
#check @MinimalEquidistribution.IsMod2Boundary.eq_zero_of_zero
#print axioms MinimalEquidistribution.IsMod2Boundary.eq_zero_of_zero
#check @MinimalEquidistribution.IsMod2Boundary.support_subset
#print axioms MinimalEquidistribution.IsMod2Boundary.support_subset
#check @MinimalEquidistribution.lemma_4_4_flowsteps
#print axioms MinimalEquidistribution.lemma_4_4_flowsteps
#check @MinimalEquidistribution.lemma_4_5_amstable
#print axioms MinimalEquidistribution.lemma_4_5_amstable
#check @MinimalEquidistribution.proposition_4_6_replace
#print axioms MinimalEquidistribution.proposition_4_6_replace
