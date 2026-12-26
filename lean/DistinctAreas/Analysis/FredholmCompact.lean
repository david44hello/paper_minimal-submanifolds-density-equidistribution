/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Fredholm operators and compact operators

An operator between Banach spaces with a left and a right inverse modulo compact operators is a
Fredholm operator. So the sum of a Fredholm operator and a compact operator is a Fredholm operator.
-/

@[expose] public section

open scoped Topology
open Filter ContinuousLinearMap

namespace DistinctAreas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- A compact operator maps a bounded sequence to a sequence with a convergent subsequence. -/
theorem exists_subseq_of_isCompactOperator {K : E →L[ℝ] F} (hK : IsCompactOperator K)
    {x : ℕ → E} {R : ℝ} (hx : ∀ n, ‖x n‖ ≤ R) :
    ∃ (y : F) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => K (x (φ n))) atTop (𝓝 y) := by
  obtain ⟨S, hS, hs⟩ := IsCompactOperator.image_closedBall_subset_compact (f := K.toLinearMap) hK R
  obtain ⟨y, _, φ, hφ, hy⟩ := hS.tendsto_subseq (x := fun n => K (x n))
    (fun n => hs ⟨_, by simpa using hx n, rfl⟩)
  exact ⟨y, φ, hφ, hy⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- A left inverse modulo compact operators makes the kernel finite-dimensional. -/
theorem finiteDimensional_ker_of_left {L : E →L[ℝ] F} {S : F →L[ℝ] E}
    (hS : IsCompactOperator (S ∘L L - ContinuousLinearMap.id ℝ E)) : FiniteDimensional ℝ L.ker := by
  apply FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one (c := (0 : L.ker))
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have hx1 : ∀ n, ‖((x n : L.ker) : E)‖ ≤ 1 := fun n => by simpa using hx n
  obtain ⟨y, φ, hφ, hy⟩ := exists_subseq_of_isCompactOperator hS hx1
  have hval : ∀ n, (S ∘L L - ContinuousLinearMap.id ℝ E) (x (φ n)) = -((x (φ n) : L.ker) : E) := by
    intro n
    have : L (x (φ n)) = 0 := (x (φ n)).2
    simp [this]
  have hlim : Tendsto (fun n => ((x (φ n) : L.ker) : E)) atTop (𝓝 (-y)) := by
    have := hy.neg
    simpa [hval] using this
  have hmem : -y ∈ L.ker :=
    L.isClosed_ker.mem_of_tendsto hlim (Eventually.of_forall fun n => (x (φ n)).2)
  have hlim' : Tendsto (x ∘ φ) atTop (𝓝 ⟨-y, hmem⟩) := tendsto_subtype_rng.2 hlim
  exact ⟨_, Metric.isClosed_closedBall.mem_of_tendsto hlim'
    (Eventually.of_forall fun n => hx (φ n)), φ, hφ, hlim'⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- A left inverse modulo compact operators gives a lower bound on every closed complement of the
kernel. -/
theorem exists_lower_bound_of_left {L : E →L[ℝ] F} {S : F →L[ℝ] E}
    (hS : IsCompactOperator (S ∘L L - ContinuousLinearMap.id ℝ E)) {C : Submodule ℝ E}
    (hC : IsClosed (C : Set E))
    (hd : Disjoint L.ker C) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, ‖x‖ ≤ c * ‖L x‖ := by
  by_contra! hcon
  have h1 : ∀ n : ℕ, ∃ z ∈ C, ‖z‖ = 1 ∧ ‖L z‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, hxC, hx⟩ := hcon ((n : ℝ) + 1) (by positivity)
    have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
    refine ⟨‖x‖⁻¹ • x, C.smul_mem _ hxC, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
    · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hx0, mul_one_div,
        le_div_iff₀ (by positivity)]
      linarith
  choose z hzC hz1 hzL using h1
  obtain ⟨y, φ, hφ, hy⟩ := exists_subseq_of_isCompactOperator hS (fun n => (hz1 n).le)
  have hLz : Tendsto (fun n => L (z (φ n))) atTop (𝓝 0) := by
    have : Tendsto (fun n => L (z n)) atTop (𝓝 0) :=
      squeeze_zero_norm hzL tendsto_one_div_add_atTop_nhds_zero_nat
    exact this.comp hφ.tendsto_atTop
  have hlim : Tendsto (fun n => z (φ n)) atTop (𝓝 (-y)) := by
    have h2 := ((S.continuous.tendsto _).comp hLz).sub hy
    simpa using h2
  have hyC : -y ∈ C := hC.mem_of_tendsto hlim (Eventually.of_forall fun n => hzC (φ n))
  have hyK : L (-y) = 0 := tendsto_nhds_unique ((L.continuous.tendsto _).comp hlim) hLz
  have hy1 : ‖-y‖ = 1 := tendsto_nhds_unique hlim.norm (by simp [hz1])
  have := Submodule.disjoint_def.1 hd (-y) hyK hyC
  simp [this] at hy1

/-- **An operator with inverses modulo compact operators is a Fredholm operator:** `L` is a bounded
operator between Banach spaces, and `L R - 1` and `S L - 1` are compact. -/
theorem isFredholm_of_parametrix {L : E →L[ℝ] F} {R S : F →L[ℝ] E}
    (hR : IsCompactOperator (L ∘L R - ContinuousLinearMap.id ℝ F))
    (hS : IsCompactOperator (S ∘L L - ContinuousLinearMap.id ℝ E)) :
    L.IsFredholm := by
  have hfin := finiteDimensional_ker_of_left hS
  obtain ⟨C, hCcl, hC⟩ := (Submodule.ClosedComplemented.of_finiteDimensional
    L.ker).exists_isClosed_isCompl
  obtain ⟨c, hc, hbound⟩ := exists_lower_bound_of_left hS hCcl hC.disjoint
  have : CompleteSpace C := hCcl.completeSpace_coe
  have hrange : (L ∘L C.subtypeL).range = L.range := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk, d, hd, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top (x := x))
      have hk' : L k = 0 := hk
      exact ⟨⟨d, hd⟩, by simp [hk']⟩
  have hanti : AntilipschitzWith c.toNNReal (L ∘L C.subtypeL) := by
    refine AddMonoidHomClass.antilipschitz_of_bound _ fun x => ?_
    rw [Real.coe_toNNReal _ hc.le]
    exact hbound x x.2
  have hcl : IsClosed (L.range : Set F) := by
    have h1 := hanti.isClosed_range (L ∘L C.subtypeL).uniformContinuous
    rw [← hrange]; exact h1
  have hcok : FiniteDimensional ℝ (F ⧸ L.range) := by
    have hk : IsCompactOperator (L.range.mkQL) := by
      have hu : (-(L.range.mkQL ∘ (L ∘L R - ContinuousLinearMap.id ℝ F : F →L[ℝ] F))) =
          L.range.mkQL := by
        funext y
        have h0 : L.range.mkQL (L (R y)) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
        change -(L.range.mkQL (L (R y) - y)) = L.range.mkQL y
        rw [map_sub, h0, zero_sub, neg_neg]
      exact hu ▸ (hR.clm_comp L.range.mkQL).neg
    obtain ⟨V, hV, S, hS, hs⟩ :=
      (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).1 hk
    have nh := L.range.isOpenQuotientMap_mkQ.isOpenMap.image_mem_nhds hV
    rw [map_zero] at nh
    have : LocallyCompactSpace (F ⧸ L.range) :=
      isCompactOperator_id_iff_locallyCompactSpace.1
        ((isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
          ⟨_, nh, S, hS, by simpa using hs⟩)
    exact FiniteDimensional.of_locallyCompactSpace ℝ
  have hcof1 : L.range.CoFG := by
    rw [Submodule.CoFG]; infer_instance
  have hcof2 : C.CoFG := by
    have e : (E ⧸ C) ≃ₗ[ℝ] L.ker := Submodule.quotientEquivOfIsCompl C L.ker hC.symm
    have : FiniteDimensional ℝ (E ⧸ C) := e.symm.finiteDimensional
    rw [Submodule.CoFG]; infer_instance
  have hm : Set.MapsTo L C L.range := fun x _ => ⟨x, rfl⟩
  refine IsFredholm.of_isInvertible_restrict hCcl hcl hm ?_
  have : CompleteSpace L.range := hcl.completeSpace_coe
  have hinj : (L.restrict hm).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : L x = 0 := congrArg Subtype.val hx
    exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint x hx' x.2)
  have hsurj : (L.restrict hm).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, hy⟩
    rw [← hrange] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨ContinuousLinearEquiv.ofBijective _ hinj hsurj, by ext; rfl⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- An operator with finite-dimensional range is compact. -/
theorem isCompactOperator_of_finiteRange {T : E →L[ℝ] F} (hT : FiniteDimensional ℝ T.range) :
    IsCompactOperator T := by
  have h1 : IsCompactOperator (T.rangeRestrict : E →L[ℝ] T.range) := by
    have : ProperSpace T.range := FiniteDimensional.proper ℝ T.range
    exact isCompactOperator_of_locallyCompactSpace_dom T.rangeRestrict
  exact h1.clm_comp T.range.subtypeL

/-- **A compact perturbation of a Fredholm operator is a Fredholm operator.** -/
theorem isFredholm_add_compact {L K : E →L[ℝ] F} (hL : L.IsFredholm) (hK : IsCompactOperator K) :
    (L + K).IsFredholm := by
  obtain ⟨R, hR⟩ := hL.exists_isQuasiInverse
  have h1 : IsCompactOperator (R ∘L L - ContinuousLinearMap.id ℝ E) := by
    refine isCompactOperator_of_finiteRange ?_
    exact Module.Finite.iff_fg.2
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hR.1).fg_range
  have h2 : IsCompactOperator (L ∘L R - ContinuousLinearMap.id ℝ F) := by
    refine isCompactOperator_of_finiteRange ?_
    exact Module.Finite.iff_fg.2
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hR.2).fg_range
  refine isFredholm_of_parametrix (R := R) (S := R) ?_ ?_
  · have h3 := h2.add (hK.comp_clm R)
    convert h3 using 1
    ext x; simp; abel
  · have h3 := h1.add (hK.clm_comp R)
    convert h3 using 1
    ext x; simp; abel

end DistinctAreas
