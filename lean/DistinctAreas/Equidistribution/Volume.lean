/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Paper.WidthStatements
public import DistinctAreas.Geometry.PlaneTrace
public import DistinctAreas.Main.Families
public import DistinctAreas.Surface.Family
public import DistinctAreas.Surface.MinimalZero
public import DistinctAreas.Surface.VolChart

/-!
# The total volume along a path of metrics

The derivative of the total volume, and the continuity of the integral of the trace of a tensor.
A closed manifold `M` is the image of the immersion `id : M → M`, and its volume is the area of this
immersion. So both facts are cases of the theorems on the area functional near an immersion.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The total volume of a metric is positive. -/
theorem totalVolume_pos {g : SymTensor n M} (hg : g ∈ Met n M) : 0 < totalVolume g :=
  ENNReal.toReal_pos (areaMeasure_pos_of_isOpen hg isOpen_univ univ_nonempty)
    (areaMeasure_univ_ne_top g M contMDiff_id)

private theorem injective_mfderiv_id (x : M) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (id : M → M) x) := by
  rw [mfderiv_id]
  exact Function.injective_id

/-- The tangent plane of the identity map is the whole tangent space. -/
private theorem planeMap_id (x : M) : planeMap (id : M → M) x = (⟨x, ⊤⟩ : Plane n M) := by
  have h : (mfderiv (𝓡 n) (𝓡 n) (id : M → M) x).range = ⊤ := by
    rw [mfderiv_id]
    exact LinearMap.range_id
  exact congrArg (fun W => (⟨x, W⟩ : Plane n M)) h

/-- The identity map of `M` as a base immersion, with a metric `g₀` on `M`. -/
private noncomputable def idBase (A : Ambient M) {g₀ : SymTensor n M} (hg₀ : g₀ ∈ Met n M) :
    Base M M where
  A := A
  B := A
  g₀ := g₀
  metric_mem := hg₀
  f₀ := id
  smooth := contMDiff_id
  immersion := injective_mfderiv_id

/-- **The volume is a value of the area functional.** Near a metric `g₀` the total volume and half
of the integral of the trace of a tensor are the values, at the function `0`, of the area functional
of the identity map and of its derivative in the direction of the tensor. -/
private theorem exists_volume_functional {g₀ : SymTensor n M} (hg₀ : g₀ ∈ Met n M) :
    ∃ 𝓑 : Base M M, ∃ U ∈ 𝓝 g₀, ∀ g ∈ U ∩ Met n M, totalVolume g = 𝓑.areaEnergy g 0 ∧
      ∀ k : SymTensor n M, (∫ x, planeTrace g k ⟨x, ⊤⟩ ∂(areaMeasure g M id)) / 2 =
        𝓑.areaDeriv g k 0 := by
  obtain ⟨A⟩ := nonempty_ambient M
  let 𝓑 : Base M M := idBase A hg₀
  obtain ⟨U, hU, r, hr, hreg⟩ := 𝓑.exists_region
  have hw : ∀ x, 𝓑.P x ((0 : Smth M (Eu 𝓑.A.N)) x) = (0 : Smth M (Eu 𝓑.A.N)) x :=
    fun x => map_zero _
  have hgr : 𝓑.graph 0 = 𝓑.A.e.1 ∘ (id : M → M) := by
    funext x
    change 𝓑.F₀ x + 𝓑.P x 0 = _
    rw [map_zero, add_zero]
    rfl
  have h0 : 𝓑.B.toJet (Eu 𝓑.A.N) 0 = 0 := map_zero _
  refine ⟨𝓑, U, hU, fun g hg => ?_⟩
  have hq : ∀ x, 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 (0 : Smth M (Eu 𝓑.A.N)) x) := fun x => by
    refine (hreg g hg.1 x _ ?_).2
    refine (𝓑.B.norm_jet1_le _ x).trans_lt ?_
    rw [h0, norm_zero]
    exact hr
  refine ⟨?_, fun k => ?_⟩
  · have h1 : (0 : Smth M (Eu 𝓑.A.N)) + (0 : ℝ) • (0 : Smth M (Eu 𝓑.A.N)) = 0 := by simp
    have h2 := 𝓑.lagEnergy_eq (g := g) hw 0 0 (by rw [h1]; exact hq)
    rw [h1] at h2
    change (areaMeasure g M id).real univ = 𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) 0
    rw [← h0, h2, area_eq_integral g 𝓑.pull_mem_Met contMDiff_id (𝓑.continuous_sqrt_quot g 0)
      (fun x => Real.sqrt_nonneg _) (𝓑.relativeDensity_embed g contMDiff_id hgr)]
    simp
  · have h1 := 𝓑.massDerivative_eq hg.2 k contMDiff_id injective_mfderiv_id hgr hq
    rw [h0] at h1
    have hc : Continuous ((fun P : Plane n M => planeTrace g k P / 2) ∘ planeMap (id : M → M)) :=
      ((continuous_planeTrace hg.2 (isUnit_planeGram_det hg.2) k).div_const 2).comp
        (continuous_planeMap contMDiff_id injective_mfderiv_id)
    have h2 : massDerivative g k (immersedVarifold g M id) =
        ∫ x, planeTrace g k (planeMap (id : M → M) x) / 2 ∂(areaMeasure g M id) :=
      (integral_map_of_continuous_comp (areaMeasure g M id)
        (continuous_planeMap contMDiff_id injective_mfderiv_id) hc).2
    rw [← integral_div]
    simp_rw [planeMap_id] at h2
    exact h2.symm.trans h1

/-- **The derivative of the total volume** along a smooth path of metrics is half of the integral of
the trace of the velocity. -/
theorem hasDerivAt_totalVolume {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') {t : ℝ}
    (ht : γ t ∈ Met n M) : HasDerivAt (fun t => totalVolume (γ t))
      ((∫ x, planeTrace (γ t) (γ' t) ⟨x, ⊤⟩ ∂(areaMeasure (γ t) M id)) / 2) t := by
  obtain ⟨𝓑, U, hU, h⟩ := exists_volume_functional ht
  have hc : Continuous γ := isRep_symTensor.continuous_path rfl ((isSmoothPath_iff γ).1 hγ.smooth)
  have h1 : ∀ᶠ s in 𝓝 t, γ s ∈ U ∩ Met n M :=
    hc.continuousAt (inter_mem hU (isOpen_Met.mem_nhds ht))
  rw [(h (γ t) ⟨mem_of_mem_nhds hU, ht⟩).2]
  exact (𝓑.hasDerivAt_areaEnergy hγ t 0).congr_of_eventuallyEq (h1.mono fun s hs => (h _ hs).1)

/-- The total volume and the integral of the trace are continuous in the metric and the tensor. -/
theorem tendsto_integral_trace {s k : ℕ → SymTensor n M} {g k₀ : SymTensor n M}
    (_ : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g))
    (hk : Tendsto k atTop (𝓝 k₀)) :
    Tendsto (fun j => totalVolume (s j)) atTop (𝓝 (totalVolume g)) ∧
      Tendsto (fun j => ∫ x, planeTrace (s j) (k j) ⟨x, ⊤⟩ ∂(areaMeasure (s j) M id)) atTop
        (𝓝 (∫ x, planeTrace g k₀ ⟨x, ⊤⟩ ∂(areaMeasure g M id))) := by
  obtain ⟨𝓑, U, hU, h⟩ := exists_volume_functional hg
  -- every subsequence has a subsequence that lies on two smooth paths
  have key : ∀ ν : ℕ → ℕ, Tendsto ν atTop atTop → ∃ φ : ℕ → ℕ,
      Tendsto (fun j => totalVolume (s (ν (φ j)))) atTop (𝓝 (totalVolume g)) ∧
      Tendsto (fun j => ∫ x, planeTrace (s (ν (φ j))) (k (ν (φ j))) ⟨x, ⊤⟩
        ∂(areaMeasure (s (ν (φ j))) M id)) atTop
        (𝓝 (∫ x, planeTrace g k₀ ⟨x, ⊤⟩ ∂(areaMeasure g M id))) := by
    intro ν hν
    obtain ⟨a, ha⟩ := exists_smoothPath (hs.comp hν)
    obtain ⟨b, hb⟩ := exists_smoothPath (hk.comp hν)
    let φ : ℕ → ℕ := fun j => max (max (a j) (b j)) j
    have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_id
    obtain ⟨γ, hγ, hγ1, hγ0⟩ := ha φ fun j => (le_max_left _ _).trans (le_max_left _ _)
    obtain ⟨κ, hκ, hκ1, hκ0⟩ := hb φ fun j => (le_max_right _ _).trans (le_max_left _ _)
    have h2 : Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 : ∀ᶠ j in atTop, s (ν (φ j)) ∈ U ∩ Met n M :=
      ((hs.comp hν).comp hφ).eventually (inter_mem hU (isOpen_Met.mem_nhds hg))
    refine ⟨φ, ?_, ?_⟩
    · have h4 : Tendsto (fun j : ℕ => 𝓑.areaEnergy (γ ((1 / 2) ^ j)) 0) atTop
          (𝓝 (𝓑.areaEnergy (γ 0) 0)) :=
        (((𝓑.contDiff_areaEnergy hγ).continuous.comp
          (continuous_id.prodMk continuous_const)).tendsto 0).comp h2
      rw [hγ0, ← (h g ⟨mem_of_mem_nhds hU, hg⟩).1] at h4
      refine h4.congr' (h3.mono fun j hj => ?_)
      rw [hγ1]
      exact ((h _ hj).1).symm
    · have h4 : Tendsto (fun j : ℕ => 𝓑.areaDeriv (γ ((1 / 2) ^ j)) (κ ((1 / 2) ^ j)) 0) atTop
          (𝓝 (𝓑.areaDeriv (γ 0) (κ 0) 0)) :=
        (((𝓑.continuous_areaDeriv hγ hκ).comp
          (continuous_id.prodMk continuous_const)).tendsto 0).comp h2
      rw [hγ0, hκ0, ← (h g ⟨mem_of_mem_nhds hU, hg⟩).2] at h4
      have h5 := h4.mul_const 2
      rw [div_mul_cancel₀ _ (two_ne_zero' ℝ)] at h5
      refine h5.congr' (h3.mono fun j hj => ?_)
      rw [hγ1, hκ1]
      change 𝓑.areaDeriv (s (ν (φ j))) (k (ν (φ j))) 0 * 2 = _
      rw [← (h _ hj).2, div_mul_cancel₀ _ (two_ne_zero' ℝ)]
  exact ⟨tendsto_of_subseq_tendsto fun ν hν => (key ν hν).imp fun _ h => h.1,
    tendsto_of_subseq_tendsto fun ν hν => (key ν hν).imp fun _ h => h.2⟩

end DistinctAreas
