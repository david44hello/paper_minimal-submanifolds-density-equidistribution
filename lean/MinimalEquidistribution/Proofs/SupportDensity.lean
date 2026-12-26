/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.AlmostMinIntegrality

/-!
# Infinitely many supports

If a support had interior, a coordinate image of the weight would have positive lower
m-dimensional density on an open subset of n-space. Differentiation of finite measures
gives finite n-dimensional density almost everywhere, a contradiction when m < n.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal Classical
open MeasureTheory Set Filter
namespace MinimalEquidistribution
open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-- In any chart and at any source point, a sufficiently small geodesic ball maps
into a Euclidean ball with radius at most a constant times its radius. -/
private theorem chart_ball_bound [ConnectedSpace M] {g : SymTensor n M} (hg : g ∈ Met n M)
    (z x : M) (hx : x ∈ (chartAt (Eu n) z).source) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ geodesicBall g x r,
      y ∈ (chartAt (Eu n) z).source ∧
      chartAt (Eu n) z y ∈ Metric.closedBall (chartAt (Eu n) z x) (K * r) := by
  let e := chartAt (Eu n) z
  obtain ⟨ψ, δ, hδ, hsm, hemb, _, h0, _, hdist⟩ := exists_orthonormal_global_chart g hg x
  have hsrc : ψ 0 ∈ e.source := h0.symm ▸ hx
  have hdiff : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (e ∘ ψ) 0 :=
    (contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hsrc)).comp 0 hsm.contMDiffAt
  obtain ⟨C, hC, hCbound⟩ :=
    ((contMDiffAt_iff_contDiffAt.mp hdiff).differentiableAt (by simp)).isBigO_sub.exists_pos
  obtain ⟨d, hd, hsmall⟩ := Metric.mem_nhds_iff.mp hCbound.bound
  let B := Metric.ball (0 : Eu n) (min δ d)
  have hopen : IsOpen (e.source ∩ ψ '' B) := e.open_source.inter (hemb.isOpenMap _ Metric.isOpen_ball)
  have hmem : x ∈ e.source ∩ ψ '' B := ⟨hx, 0, Metric.mem_ball_self (lt_min hδ hd), h0⟩
  obtain ⟨s, hs, hsub⟩ := exists_geodesicBall_subset_of_isOpen g hg hopen hmem
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr y hy
  obtain ⟨hys, w, hw, rfl⟩ := hsub (show y ∈ geodesicBall g x s from
    lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hr.2.le))
  refine ⟨hys, ?_⟩
  have hw' : ‖w‖ < min δ d := by simpa [B, Metric.mem_ball] using hw
  have hle := hsmall (show w ∈ Metric.ball (0 : Eu n) d by
    simpa [Metric.mem_ball] using (lt_min_iff.mp hw').2)
  have hle' : ‖e (ψ w) - e x‖ ≤ C * ‖w‖ := by simpa [Function.comp, h0] using hle
  have hreal : (riemDist g x (ψ w)).toReal ≤ r := by
    simpa [ENNReal.toReal_ofReal hr.1.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show riemDist g x (ψ w) < ENNReal.ofReal r from hy).le
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    _ ≤ C * ‖w‖ := hle'
    _ ≤ C * (2 * r) := mul_le_mul_of_nonneg_left (by
      linarith [(hdist w (lt_min_iff.mp hw').1).1, hr.1]) hC.le
    _ = _ := by ring

/-- At almost every Euclidean center the mass of small balls is bounded by a constant
times the n-th power of the radius. -/
private theorem ae_ball_upper (μ : Measure (Eu n)) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂(volume : Measure (Eu n)), ∃ D : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ.real (Metric.closedBall x r) ≤ D * r ^ n := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume, Measure.rnDeriv_lt_top μ volume]
    with x hx hfin
  have hlim := (ENNReal.tendsto_toReal hfin.ne).comp hx
  let L := (μ.rnDeriv volume x).toReal + 1
  refine ⟨L * volume.real (Metric.ball (0 : Eu n) 1), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds
    (show (μ.rnDeriv volume x).toReal < L by dsimp [L]; linarith))] with r hr hb
  have hr' : 0 < r := hr
  have hpos : 0 < volume.real (Metric.closedBall x r) :=
    ENNReal.toReal_pos ((Metric.measure_ball_pos volume x hr').trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  change (μ (Metric.closedBall x r) / volume (Metric.closedBall x r)).toReal < L at hb
  rw [ENNReal.toReal_div] at hb
  have hbound : μ.real (Metric.closedBall x r) ≤ L * volume.real (Metric.closedBall x r) :=
    ((div_lt_iff₀ hpos).mp hb).le
  rw [Measure.addHaar_real_closedBall volume x hr'.le, finrank_euclideanSpace_fin] at hbound
  exact hbound.trans_eq (by ring)

/-- The support is closed by its open-neighborhood definition. -/
theorem isClosed_varifoldSupport (V : Measure (Plane n M)) : IsClosed (varifoldSupport V) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [mem_compl_iff, varifoldSupport, mem_ofPred_eq, not_forall] at hx
  obtain ⟨U, hU, hxU, hzero⟩ := hx
  exact ⟨U, fun y hy hys => hzero (hys U hU hy), hU, hxU⟩

/-- A stationary integral varifold of positive dimension and positive codimension
has nowhere dense support, given the standard lower mass bound of monotonicity. -/
theorem nowhereDense_varifoldSupport [ConnectedSpace M]
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n - 1)
    (hMono : StationaryMonotonicity n m M) {g : SymTensor n M} (hg : g ∈ Met n M)
    {V : Measure (Plane n M)} (hV : V ∈ IV m g) : IsNowhereDense (varifoldSupport V) := by
  have hVm := isMVarifold_of_isIntegralVarifold hV.2.1
  have : IsFiniteMeasure V := ⟨hVm.1.lt_top⟩
  have : IsFiniteMeasure (varifoldWeight V) := by unfold varifoldWeight; infer_instance
  obtain ⟨_, ρ, c, _, hρ, hc, hmon⟩ := hMono hn hm hmn inferInstance g hg
  have hlower := (hmon univ isOpen_univ V hVm
    ((isStationary_iff_isStationaryIn_univ g V).mp hV.2.2).2).2.2
      (by simpa using hV.2.1)
  rw [(isClosed_varifoldSupport V).isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
  rintro ⟨z, hz⟩
  let e := chartAt (Eu n) z
  let U := interior (varifoldSupport V) ∩ e.source
  let f := e.source.piecewise (⇑e) (fun _ => (0 : Eu n))
  have hf : Measurable f := e.continuousOn.measurable_piecewise
    continuousOn_const e.open_source.measurableSet
  let μ := (varifoldWeight V).map f
  have ho : IsOpen (e '' U) := e.isOpen_image_of_subset_source
    (isOpen_interior.inter e.open_source) inter_subset_right
  have hp : 0 < volume (e '' U) := ho.measure_pos volume
    ⟨e z, z, ⟨hz, mem_chart_source (Eu n) z⟩, rfl⟩
  have hex : ∃ x ∈ U, ∃ D : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ.real (Metric.closedBall (e x) r) ≤ D * r ^ n := by
    by_contra h
    apply hp.ne'
    refine measure_mono_null ?_ (ae_iff.mp (ae_ball_upper μ))
    rintro _ ⟨x, hx, rfl⟩ hD
    exact h ⟨x, hx, hD⟩
  obtain ⟨x, hx, D, hD⟩ := hex
  obtain ⟨K, hK, hKball⟩ := chart_ball_bound hg z x hx.2
  have hlim : Tendsto (fun r : ℝ => D * K ^ n * r ^ (n - m)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (show n - m ≠ 0 by omega)] using
      (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ))
        (show Tendsto (fun r : ℝ => D * K ^ n * r ^ (n - m)) (𝓝 0)
          (𝓝 (D * K ^ n * 0 ^ (n - m))) from (continuousAt_const.mul
            (continuousAt_id.pow (n - m))).tendsto))
  have hscale : Tendsto (fun r : ℝ => K * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun r : ℝ => K * r) (𝓝[>] 0) (𝓝 (K * 0)) :=
        (continuous_const.mul continuous_id : Continuous (fun r : ℝ => K * r)).continuousWithinAt
      rwa [mul_zero] at ht
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hK hr
  have hrr : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  obtain ⟨r, hr, hsub, hub, hsmall⟩ := (hrr.and
    (hKball.and ((hscale.eventually hD).and (hlim.eventually (gt_mem_nhds hc))))).exists
  have hpre : geodesicBall g x r ⊆ f ⁻¹' Metric.closedBall (e x) (K * r) := by
    intro y hy
    rw [Set.mem_preimage, show f y = e y from
      Set.piecewise_eq_of_mem e.source (⇑e) (fun _ => (0 : Eu n)) (hsub y hy).1]
    exact (hsub y hy).2
  have hineq : c * r ^ m ≤ D * (K * r) ^ n := by
    refine (hlower x ⟨interior_subset hx.1, mem_univ _⟩ r hr.1 hr.2 (subset_univ _)).trans ?_
    refine (measureReal_mono hpre).trans ?_
    rw [Measure.real_def, ← Measure.map_apply hf Metric.isClosed_closedBall.measurableSet]
    exact hub
  apply (not_lt_of_ge hineq)
  calc
    D * (K * r) ^ n = D * K ^ n * r ^ (n - m) * r ^ m := by
      rw [mul_pow, mul_assoc (D * K ^ n), ← pow_add, Nat.sub_add_cancel (by omega)]
      ring
    _ < c * r ^ m := mul_lt_mul_of_pos_right hsmall (pow_pos hr.1 _)

/-- A dense union of stationary integral supports in positive codimension cannot
be a finite collection, even allowing arbitrary repetitions in the sequence. -/
theorem infinite_range_varifoldSupport [ConnectedSpace M]
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n - 1)
    (hMono : StationaryMonotonicity n m M) {g : SymTensor n M} (hg : g ∈ Met n M)
    {V : ℕ → Measure (Plane n M)} (hV : ∀ i, V i ∈ IV m g)
    (hd : Dense (⋃ i, varifoldSupport (V i))) :
    (Set.range fun i => varifoldSupport (V i)).Infinite := by
  intro hfin
  let S := Set.range fun i => varifoldSupport (V i)
  have : Finite S := hfin
  have hnd : IsNowhereDense (⋃ t : S, (t : Set M)) := by
    apply IsNowhereDense.iUnion
    rintro ⟨_, i, rfl⟩
    exact nowhereDense_varifoldSupport hn hm hmn hMono hg (hV i)
  have hd' : Dense (⋃ t : S, (t : Set M)) := by
    apply hd.mono
    exact iUnion_mono' fun i => ⟨⟨_, i, rfl⟩, subset_rfl⟩
  rw [IsNowhereDense, hd'.closure_eq, interior_univ] at hnd
  exact Set.univ_nonempty.ne_empty hnd

end MinimalEquidistribution
