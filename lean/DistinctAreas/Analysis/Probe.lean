/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All

/-!
# Closed sets that are null on lines

Let the bad set be covered by countably many relatively closed sets `R i`, each of measure zero on
every line in the direction `κ (d i)`. Then the good set is residual, and the bad set is contained
in a shy Borel set. The probe measure is the law of a random series `∑ c_j ω_j κ_j` with independent
coefficients `ω_j`, uniformly distributed in the unit interval. This is the end of the proof of
Theorem 1.1 in Section 3 of the paper.
-/

@[expose] public section

open scoped Topology
open MeasureTheory Set Filter

namespace DistinctAreas

/-- The space of all sequences in the unit interval. -/
abbrev Cube := ℕ → unitInterval

/-- The product measure on the sequences in the unit interval. -/
noncomputable def cubeMeasure : Measure Cube :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

instance : IsProbabilityMeasure cubeMeasure := by unfold cubeMeasure; infer_instance

/-- Replacing one coordinate by an independent uniform one does not change the product measure. -/
theorem map_update_cubeMeasure (j : ℕ) :
    (cubeMeasure.prod (volume : Measure unitInterval)).map
      (fun p : Cube × unitInterval => Function.update p.1 j p.2) = cubeMeasure := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hmeas : Measurable fun p : Cube × unitInterval => Function.update p.1 j p.2 := by
    rw [measurable_pi_iff]
    intro i
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hj : j ∈ s
  · have h1 : (fun p : Cube × unitInterval => Function.update p.1 j p.2) ⁻¹' (Set.pi s t) =
        (Set.pi (s.erase j : Finset ℕ) t) ×ˢ (t j) := by
      ext ⟨a, b⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · simpa [Function.update_of_ne hi.1] using h i hi.2
        · simpa using h j hj
      · rintro ⟨h, hb⟩ i hi
        by_cases hij : i = j
        · subst hij; simpa using hb
        · simpa [Function.update_of_ne hij] using h i ⟨hij, hi⟩
    rw [h1, Measure.prod_prod, cubeMeasure, Measure.infinitePi_pi _ (fun i _ => ht i),
      Finset.prod_erase_mul _ _ hj]
  · have h1 : (fun p : Cube × unitInterval => Function.update p.1 j p.2) ⁻¹' (Set.pi s t) =
        (Set.pi s t) ×ˢ univ := by
      ext ⟨a, b⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [Function.update_of_ne this]
    rw [h1, Measure.prod_prod, cubeMeasure, Measure.infinitePi_pi _ (fun i _ => ht i)]
    simp

/-- A set is null for the product measure if almost all its slices in one coordinate are null. -/
theorem cubeMeasure_eq_zero {A : Set Cube} (hA : MeasurableSet A) (j : ℕ)
    (h : ∀ w : Cube, (volume : Measure unitInterval) {s | Function.update w j s ∈ A} = 0) :
    cubeMeasure A = 0 := by
  have hmeas : Measurable fun p : Cube × unitInterval => Function.update p.1 j p.2 := by
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i = j
    · subst hi; simpa using measurable_snd
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst
  rw [← map_update_cubeMeasure j, Measure.map_apply hmeas hA,
    Measure.measure_prod_null (hmeas hA)]
  exact Eventually.of_forall h

/-- A null set of real numbers has null preimage under `s ↦ c s` on the unit interval. -/
theorem volume_unitInterval_eq_zero {N : Set ℝ} (hN : volume N = 0) {c : ℝ} (hc : c ≠ 0) :
    (volume : Measure unitInterval) {s | c * (s : ℝ) ∈ N} = 0 := by
  have h1 : volume ((fun x : ℝ => c * x) ⁻¹' N) = 0 := by
    rw [Real.volume_preimage_mul_left hc, hN, mul_zero]
  have h2 := (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume
    {s : unitInterval | c * (s : ℝ) ∈ N}
  change (Measure.comap ((↑) : unitInterval → ℝ) volume) _ = 0
  rw [h2]
  refine measure_mono_null ?_ h1
  rintro _ ⟨s, hs, rfl⟩
  exact hs

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The directions `κ j` have a **random series**: a continuous map `T` from the sequences in the
unit interval to `E` that depends on the `j`-th coordinate through the summand `c_j ω_j κ_j`. -/
def HasRandomSeries (κ : ℕ → E) : Prop :=
  ∃ (c : ℕ → ℝ) (T : Cube → E), Continuous T ∧ (∀ j, c j ≠ 0) ∧
    ∀ j w (s : unitInterval), T (Function.update w j s) =
      T (Function.update w j 0) + (c j * (s : ℝ)) • κ j

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Residual and shy.** Let the sequence of directions `κ` have a random series. Let the bad
points of an open set `Mt` be covered by countably many sets `R i`, relatively closed in `Mt` and
null on all lines in the direction `κ (d i)`. Then the good set is residual in `Mt`, and the bad set
is contained in a shy Borel set. -/
theorem residual_and_shy {Mt : Set E} (hMt : IsOpen Mt) {Good : Set E} {ι : Type} [Countable ι]
    (R : ι → Set E) (κ : ℕ → E) (d : ι → ℕ) (hκ : HasRandomSeries κ)
    (hcover : ∀ g ∈ Mt, g ∉ Good → ∃ i, g ∈ R i)
    (hclosed : ∀ i, ∃ C, IsClosed C ∧ R i = C ∩ Mt)
    (hnull : ∀ i g, volume {t : ℝ | g + t • κ (d i) ∈ R i} = 0) :
    {g : Mt | (g : E) ∈ Good} ∈ residual Mt ∧ InShyBorel {g | g ∈ Mt ∧ g ∉ Good} := by
  constructor
  · have hopen : ∀ i, IsOpen {g : Mt | (g : E) ∉ R i} := by
      intro i
      obtain ⟨C, hC, hRC⟩ := hclosed i
      have : {g : Mt | (g : E) ∉ R i} = ((↑) : Mt → E) ⁻¹' Cᶜ := by
        ext g; simp [hRC]
      rw [this]
      exact hC.isOpen_compl.preimage continuous_subtype_val
    have hdense : ∀ i, Dense {g : Mt | (g : E) ∉ R i} := by
      intro i g
      rw [mem_closure_iff_nhds]
      intro O hO
      have hc : Continuous fun t : ℝ => (g : E) + t • κ (d i) := by fun_prop
      have hO' : ∃ O' ∈ 𝓝 (g : E), ((↑) : Mt → E) ⁻¹' O' ⊆ O := by
        rwa [mem_nhds_subtype] at hO
      obtain ⟨O', hO', hsub⟩ := hO'
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (g : E) + t • κ (d i) ∈ O' ∩ Mt := by
        have h0 : (g : E) + (0 : ℝ) • κ (d i) = g := by simp
        have := hc.tendsto 0
        rw [h0] at this
        exact this (inter_mem hO' (hMt.mem_nhds g.2))
      have h2 : ∃ t : ℝ, (g : E) + t • κ (d i) ∈ O' ∩ Mt ∧ (g : E) + t • κ (d i) ∉ R i := by
        by_contra! hcon
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
        have h3 : Metric.ball (0 : ℝ) ε ⊆ {t : ℝ | (g : E) + t • κ (d i) ∈ R i} :=
          fun t ht => hcon t (hball t ht)
        have h4 := measure_mono_null h3 (hnull i g)
        rw [Real.volume_ball] at h4
        simp only [ENNReal.ofReal_eq_zero] at h4
        linarith
      obtain ⟨t, ht1, ht2⟩ := h2
      exact ⟨⟨_, ht1.2⟩, hsub ht1.1, ht2⟩
    have hres : (⋂ i, {g : Mt | (g : E) ∉ R i}) ∈ residual Mt :=
      countable_iInter_mem.2 fun i => residual_of_dense_open (hopen i) (hdense i)
    refine mem_of_superset hres fun g hg => ?_
    by_contra hbad
    obtain ⟨i, hi⟩ := hcover g g.2 hbad
    exact mem_iInter.1 hg i hi
  · obtain ⟨c, T, hT, hc, hTj⟩ := hκ
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have hRm : ∀ i, MeasurableSet (R i) := by
      intro i
      obtain ⟨C, hC, hRC⟩ := hclosed i
      rw [hRC]
      exact hC.measurableSet.inter hMt.measurableSet
    have hTm : Measurable T := hT.measurable
    refine ⟨⋃ i, R i, fun g hg => mem_iUnion.2 (hcover g hg.1 hg.2), .iUnion hRm,
      cubeMeasure.map T, ?_, ⟨closure (range T), (isCompact_range hT).closure, ?_⟩, fun g => ?_⟩
    · rw [Measure.map_apply hTm MeasurableSet.univ]; simp
    · rw [Measure.map_apply hTm isClosed_closure.measurableSet.compl]
      have hsub : (T ⁻¹' (closure (range T))ᶜ) = ∅ := by
        ext w
        simp [subset_closure (mem_range_self (f := T) w)]
      rw [hsub, measure_empty]
    · have hset : {x : E | x + g ∈ ⋃ i, R i} = ⋃ i, {x | x + g ∈ R i} := by ext; simp
      rw [hset, measure_iUnion_null_iff]
      intro i
      have hm : MeasurableSet {x : E | x + g ∈ R i} :=
        (hRm i).preimage (by fun_prop : Continuous fun x : E => x + g).measurable
      rw [Measure.map_apply hTm hm]
      refine cubeMeasure_eq_zero (hTm hm) (d i) fun w => ?_
      have h1 := volume_unitInterval_eq_zero
        (hnull i (T (Function.update w (d i) 0) + g)) (hc (d i))
      refine measure_mono_null (fun s hs => ?_) h1
      have h2 : T (Function.update w (d i) s) + g ∈ R i := hs
      rw [hTj] at h2
      change T (Function.update w (d i) 0) + g + (c (d i) * (s : ℝ)) • κ (d i) ∈ R i
      convert h2 using 1
      abel

end DistinctAreas
