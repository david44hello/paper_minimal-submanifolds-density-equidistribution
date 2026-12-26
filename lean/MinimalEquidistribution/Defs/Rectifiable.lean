/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Defs.PittsMetric
public import DistinctAreas.Geometry.AreaMeasure

/-!
# Countably `m`-rectifiable sets and mod-2 rectifiable `m`-chains

We define injectively parametrized `C¹` pieces, disjoint countable `m`-rectifiable representations of finite
mass on a closed smooth manifold `M`, their associated integral `m`-varifolds, restriction to Borel
sets, and the quotient `RectChain m M` of mod-2 rectifiable `m`-chains.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal symmDiff
open MeasureTheory Set

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-- An injectively parametrized `C¹` piece of dimension `m` `(F, K)` in a closed manifold `M`: `K ⊆ ℝ^m` is
measurable with compact closure inside an open set `O` on which `F` is `C¹`, `F` is injective on
`K`, and `dF` is injective on `closure K`. -/
def IsC1Piece (m : ℕ) (M : ClosedManifold n) (F : Eu m → M) (K : Set (Eu m)) : Prop :=
  MeasurableSet K ∧ MeasurableSet[borel M] (F '' K) ∧ InjOn F K ∧
    ∃ O : Set (Eu m), IsOpen O ∧ closure K ⊆ O ∧ IsCompact (closure K) ∧
      ContMDiffOn (𝓡 m) (𝓡 n) 1 F O ∧
      ∀ y ∈ closure K, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F y)

/-- The tangent-plane lift `y ↦ (F y, dF_y(ℝ^m))` associated to a map `F : ℝ^m → M`. -/
noncomputable def tangentPlaneMap (F : Eu m → M) (y : Eu m) : Plane n M :=
  ⟨F y, (mfderiv (𝓡 m) (𝓡 n) F y).range⟩

private theorem gram_isUnit_of_injective {a b : ℕ}
    (B : Eu a →L[ℝ] Eu b) (hB : Function.Injective B) :
    IsUnit (B.adjoint.comp B) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    LinearMap.isUnit_iff_ker_eq_bot]
  change (B.adjoint.comp B).ker = ⊥
  rw [ContinuousLinearMap.ker_adjoint_comp_self]
  exact LinearMap.ker_eq_bot.mpr hB

private theorem starProjection_eq_of_right_inv {a b : ℕ}
    (B : Eu a →L[ℝ] Eu b) (C : Eu a →L[ℝ] Eu a)
    (hC : B.adjoint.comp (B.comp C) = ContinuousLinearMap.id ℝ (Eu a)) :
    B.range.starProjection = (B.comp C).comp B.adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  have hmem : B (C (B.adjoint v)) ∈ B.range := ⟨C (B.adjoint v), rfl⟩
  have horth : v - B (C (B.adjoint v)) ∈ B.rangeᗮ := by
    rw [ContinuousLinearMap.orthogonal_range]
    change B.adjoint (v - B (C (B.adjoint v))) = 0
    have hv : B.adjoint (B (C (B.adjoint v))) = B.adjoint v :=
      congrArg (fun L : Eu a →L[ℝ] Eu a => L (B.adjoint v)) hC
    rw [map_sub, hv, sub_self]
  change B.range.starProjection v = B (C (B.adjoint v))
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

set_option synthInstance.maxHeartbeats 400000 in
private theorem continuousAt_starProjection_of_injective
    {a b : ℕ} (B : Eu m → Eu a →L[ℝ] Eu b) {y₀ : Eu m}
    (hB : ContinuousAt B y₀) (hi : Function.Injective (B y₀)) :
    ContinuousAt (fun y => (B y).range.starProjection) y₀ := by
  have hadjoint : ContinuousAt (fun y => (B y).adjoint) y₀ :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp hB
  have hGram : ContinuousAt (fun y => (B y).adjoint.comp (B y)) y₀ := hadjoint.clm_comp hB
  obtain ⟨u, hu⟩ := gram_isUnit_of_injective (B y₀) hi
  have hinverse : ContinuousAt (Ring.inverse : (Eu a →L[ℝ] Eu a) → (Eu a →L[ℝ] Eu a))
      ((B y₀).adjoint.comp (B y₀)) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hC : ContinuousAt (fun y => Ring.inverse ((B y).adjoint.comp (B y))) y₀ :=
    hinverse.comp (f := fun y => (B y).adjoint.comp (B y)) hGram
  have hopen : ∀ᶠ y in 𝓝 y₀, IsUnit ((B y).adjoint.comp (B y)) := by
    have h1 : IsOpen {T : Eu a →L[ℝ] Eu a | IsUnit T} := Units.isOpen
    exact hGram (h1.mem_nhds ⟨u, hu⟩)
  have hcont : ContinuousAt
      (fun y => ((B y).comp (Ring.inverse ((B y).adjoint.comp (B y)))).comp (B y).adjoint) y₀ :=
    (hB.clm_comp hC).clm_comp hadjoint
  refine hcont.congr ?_
  filter_upwards [hopen] with y hy
  obtain ⟨v, hv⟩ := hy
  have hright : (B y).adjoint.comp ((B y).comp (Ring.inverse ((B y).adjoint.comp (B y)))) =
      ContinuousLinearMap.id ℝ (Eu a) := by
    change ((B y).adjoint.comp (B y)) * Ring.inverse ((B y).adjoint.comp (B y)) = 1
    rw [← hv, Ring.inverse_unit]
    exact congrArg (fun w : (Eu a →L[ℝ] Eu a)ˣ => (w : Eu a →L[ℝ] Eu a)) (mul_inv_cancel v)
  exact (starProjection_eq_of_right_inv (B y) _ hright).symm

/-- For an injectively parametrized `C¹` piece `(F, K)`, the tangent-plane lift is continuous on `K`. -/
theorem IsC1Piece.continuousOn_tangentPlaneMap {F : Eu m → M} {K : Set (Eu m)}
    (h : IsC1Piece m M F K) : ContinuousOn (tangentPlaneMap F) K := by
  rcases h with ⟨_, _, _, O, hO, hclO, _, hC1, hdF⟩
  have hsubO : K ⊆ O := subset_closure.trans hclO
  rw [continuousOn_iff_continuous_domRestrict]
  change @Continuous K (Plane n M) _
    (⨅ (N : ℕ) (e : EuclideanEmbedding n M N),
      TopologicalSpace.induced
        (fun P : Plane n M => (e.1 P.pt, (e.image P).starProjection)) inferInstance)
    (fun y : K => tangentPlaneMap F y.1)
  refine continuous_iInf_rng.2 fun N => continuous_iInf_rng.2 fun e =>
    continuous_induced_rng.2 ?_
  change Continuous (fun y : K =>
    (e.1 (F y.1), (e.image (tangentPlaneMap F y.1)).starProjection))
  rw [continuous_iff_continuousAt]
  intro ⟨y, hy⟩
  have hyO : y ∈ O := hsubO hy
  have heF : ContMDiffOn (𝓡 m) (𝓡 N) 1 (e.1 ∘ F) O :=
    (e.2.1.of_le (by simp)).comp_contMDiffOn hC1
  have heF_cd : ContDiffOn ℝ 1 (e.1 ∘ F) O :=
    (contMDiffOn_iff_contDiffOn (f := e.1 ∘ F)).1 heF
  have hpt : ContinuousAt (e.1 ∘ F) y := heF_cd.continuousOn.continuousAt (hO.mem_nhds hyO)
  have hderiv_cont : ContinuousAt (fderiv ℝ (e.1 ∘ F)) y := by
    have h1 := heF_cd.continuousOn_fderivWithin hO.uniqueDiffOn (by simp)
    have h2 : ContinuousAt (fderivWithin ℝ (e.1 ∘ F) O) y := h1.continuousAt (hO.mem_nhds hyO)
    refine h2.congr ?_
    filter_upwards [hO.mem_nhds hyO] with z hz
    exact fderivWithin_of_isOpen hO hz
  have hrange_eq : ∀ z ∈ O,
      e.image (tangentPlaneMap F z) = (fderiv ℝ (e.1 ∘ F) z).range := by
    intro z hz
    have hdz : MDifferentiableAt (𝓡 m) (𝓡 n) F z :=
      (hC1.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt (𝓡 n) (𝓡 N) e.1 (F z) :=
      e.2.1.mdifferentiableAt (by simp)
    have hcomp : mfderiv (𝓡 m) (𝓡 N) (e.1 ∘ F) z =
        (mfderiv (𝓡 n) (𝓡 N) e.1 (F z)).comp (mfderiv (𝓡 m) (𝓡 n) F z) :=
      mfderiv_comp z hde hdz
    have hdiff : DifferentiableAt ℝ (e.1 ∘ F) z :=
      (heF_cd.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hmfe : mfderiv (𝓡 m) (𝓡 N) (e.1 ∘ F) z = fderiv ℝ (e.1 ∘ F) z :=
      mfderiv_eu hdiff
    rw [← hmfe, hcomp]
    ext v
    change (v ∈ (mfderiv (𝓡 m) (𝓡 n) F z).range.map (mfderiv (𝓡 n) (𝓡 N) e.1 (F z)).toLinearMap) ↔
      v ∈ ((mfderiv (𝓡 n) (𝓡 N) e.1 (F z)).comp (mfderiv (𝓡 m) (𝓡 n) F z)).range
    constructor
    · rintro ⟨w, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨mfderiv (𝓡 m) (𝓡 n) F z u, ⟨u, rfl⟩, rfl⟩
  have hinj : Function.Injective (fderiv ℝ (e.1 ∘ F) y) := by
    have hdy : MDifferentiableAt (𝓡 m) (𝓡 n) F y :=
      (hC1.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt (𝓡 n) (𝓡 N) e.1 (F y) :=
      e.2.1.mdifferentiableAt (by simp)
    have hdiff : DifferentiableAt ℝ (e.1 ∘ F) y :=
      (heF_cd.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)
    rw [← mfderiv_eu hdiff, mfderiv_comp y hde hdy]
    exact (e.2.2.2 (F y)).comp (hdF y (subset_closure hy))
  have hproj_cont : ContinuousAt (fun z => (fderiv ℝ (e.1 ∘ F) z).range.starProjection) y :=
    continuousAt_starProjection_of_injective _ hderiv_cont hinj
  have hproj : ContinuousAt (fun z => (e.image (tangentPlaneMap F z)).starProjection) y := by
    refine hproj_cont.congr ?_
    filter_upwards [hO.mem_nhds hyO] with z hz
    rw [hrange_eq z hz]
  exact (hpt.prodMk hproj).comp (continuous_subtype_val.continuousAt (x := ⟨y, hy⟩))

theorem IsC1Piece.aemeasurable_tangentPlaneMap {F : Eu m → M} {K : Set (Eu m)}
    (h : IsC1Piece m M F K) (g : SymTensor n M) :
    AEMeasurable (tangentPlaneMap F)
      ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y)) := by
  have h1 : AEMeasurable (tangentPlaneMap F) (volume.restrict K) :=
    h.continuousOn_tangentPlaneMap.aemeasurable h.1
  exact h1.mono_ac (withDensity_absolutelyContinuous _ _)

theorem IsC1Piece.empty (F : Eu m → M) : IsC1Piece m M F ∅ := by
  refine ⟨MeasurableSet.empty, by simp, Set.injOn_empty F, ∅, isOpen_empty, by simp,
    by simp, contMDiffOn_empty, fun y hy => by simp at hy⟩

theorem IsC1Piece.inter_preimage {F : Eu m → M} {K : Set (Eu m)} (h : IsC1Piece m M F K)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    IsC1Piece m M F (K ∩ F ⁻¹' B) := by
  rcases h with ⟨hKm, hFim, hKinj, O, hO, hclO, hcomp, hC1, hdF⟩
  have hsub : closure (K ∩ F ⁻¹' B) ⊆ closure K := closure_mono inter_subset_left
  have hmeas_pre : MeasurableSet (K ∩ F ⁻¹' B) := by
    have hcont : ContinuousOn F O := hC1.continuousOn
    have hsubO : K ⊆ O := subset_closure.trans hclO
    have hopen_pre : ∀ U : Set M, IsOpen U → MeasurableSet (O ∩ F ⁻¹' U) := by
      intro U hU
      exact (hcont.isOpen_inter_preimage hO hU).measurableSet
    have hmeas_O : MeasurableSet (O ∩ F ⁻¹' B) := by
      let C : Set (Set M) := {S | MeasurableSet (O ∩ F ⁻¹' S)}
      have hgen : ∀ S, MeasurableSet[borel M] S → S ∈ C := by
        intro S hS
        induction hS with
        | basic U hU => exact hopen_pre U hU
        | empty => simp [C]
        | compl U _ ih =>
          change MeasurableSet (O ∩ F ⁻¹' Uᶜ)
          have heq : O ∩ F ⁻¹' Uᶜ = O \ (O ∩ F ⁻¹' U) := by ext y; simp
          rw [heq]
          exact hO.measurableSet.diff ih
        | iUnion f _ ih =>
          change MeasurableSet (O ∩ F ⁻¹' (⋃ i, f i))
          have heq : O ∩ F ⁻¹' (⋃ i, f i) = ⋃ i, (O ∩ F ⁻¹' f i) := by ext y; simp
          rw [heq]
          exact MeasurableSet.iUnion ih
      exact hgen B hB
    have heq : K ∩ F ⁻¹' B = K ∩ (O ∩ F ⁻¹' B) := by
      ext y; constructor
      · rintro ⟨hyK, hyB⟩; exact ⟨hyK, hsubO hyK, hyB⟩
      · rintro ⟨hyK, _, hyB⟩; exact ⟨hyK, hyB⟩
    rw [heq]
    exact hKm.inter hmeas_O
  have hFim' : MeasurableSet[borel M] (F '' (K ∩ F ⁻¹' B)) := by
    rw [image_inter_preimage]
    exact hFim.inter hB
  exact ⟨hmeas_pre, hFim', hKinj.mono inter_subset_left, O, hO, hsub.trans hclO,
    hcomp.of_isClosed_subset isClosed_closure hsub, hC1, fun y hy => hdF y (hsub hy)⟩

/-- Restriction of a `C¹` piece varifold to the preimage of a Borel set `B ⊆ M`. -/
theorem pieceVarifold_restrict_pt (g : SymTensor n M) {F : Eu m → M} {K : Set (Eu m)}
    (h : IsC1Piece m M F K) {B : Set M} (hB : MeasurableSet[borel M] B) :
    (pieceVarifold g F K).restrict (Plane.pt ⁻¹' B) = pieceVarifold g F (K ∩ F ⁻¹' B) := by
  have hpt_cont : Continuous (Plane.pt : Plane n M → M) := by
    let A := canonicalAmbient M
    have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
      continuous_fst.comp (continuous_planeEmbed A)
    have h2 : ContinuousOn A.ρ A.O := A.smooth.continuousOn
    have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
      h2.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
    simpa [A.retract] using h3
  have hBm : MeasurableSet (Plane.pt ⁻¹' B) := hpt_cont.measurable hB
  have hF_m : MeasurableSet (K ∩ F ⁻¹' B) := (h.inter_preimage hB).1
  unfold pieceVarifold
  change (((volume.restrict K).withDensity _).map (tangentPlaneMap F)).restrict (Plane.pt ⁻¹' B) =
    ((volume.restrict (K ∩ F ⁻¹' B)).withDensity _).map (tangentPlaneMap F)
  ext s hs
  rw [Measure.restrict_apply hs,
    Measure.map_apply_of_aemeasurable (h.aemeasurable_tangentPlaneMap g) (hs.inter hBm),
    Measure.map_apply_of_aemeasurable ((h.inter_preimage hB).aemeasurable_tangentPlaneMap g) hs]
  have hpre : tangentPlaneMap F ⁻¹' (s ∩ Plane.pt ⁻¹' B) =
      (tangentPlaneMap F ⁻¹' s) ∩ (F ⁻¹' B) := by
    ext y; rfl
  rw [hpre]
  have hsplit : (volume.restrict (K ∩ F ⁻¹' B)).withDensity
      (fun y => ENNReal.ofReal (areaDensity g F y)) =
      ((volume.restrict K).withDensity (fun y => ENNReal.ofReal (areaDensity g F y))).restrict
        (K ∩ F ⁻¹' B) := by
    rw [restrict_withDensity hF_m, Measure.restrict_restrict hF_m,
      inter_eq_self_of_subset_left inter_subset_left]
  rw [hsplit, Measure.restrict_apply' hF_m]
  have hKc : ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y)) Kᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply h.1.compl]
      simp)
  refine le_antisymm ?_ (measure_mono fun y ⟨hy1, hy2⟩ => ⟨hy1, hy2.2⟩)
  calc ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y))
        (tangentPlaneMap F ⁻¹' s ∩ F ⁻¹' B)
      ≤ ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y))
          ((tangentPlaneMap F ⁻¹' s ∩ (K ∩ F ⁻¹' B)) ∪ Kᶜ) :=
        measure_mono fun y ⟨hy1, hy2⟩ => by
          by_cases hyK : y ∈ K
          · exact Or.inl ⟨hy1, hyK, hy2⟩
          · exact Or.inr hyK
    _ ≤ ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y))
          (tangentPlaneMap F ⁻¹' s ∩ (K ∩ F ⁻¹' B)) +
        ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y)) Kᶜ :=
        measure_union_le _ _
    _ = ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y))
          (tangentPlaneMap F ⁻¹' s ∩ (K ∩ F ⁻¹' B)) := by rw [hKc, add_zero]

/-- A disjoint countable `m`-rectifiable representation of finite mass on `M`. -/
structure RectRep (m : ℕ) (M : ClosedManifold n) where
  /-- The `C¹` piece maps. -/
  F : ℕ → Eu m → M
  /-- The measurable domains of the pieces. -/
  K : ℕ → Set (Eu m)
  /-- Each `(F j, K j)` is an injectively parametrized `C¹` piece of dimension `m`. -/
  piece : ∀ j, IsC1Piece m M (F j) (K j)
  /-- The pieces have pairwise disjoint images in `M`. -/
  disjoint : Pairwise fun i j => Disjoint (F i '' K i) (F j '' K j)
  /-- The total `m`-mass is finite for every Riemannian metric. -/
  finite : ∀ g ∈ Met n M, (Measure.sum fun j => pieceVarifold g (F j) (K j)) univ ≠ ⊤

namespace RectRep

/-- The underlying countably `m`-rectifiable subset of `M`. -/
def carrier (R : RectRep m M) : Set M :=
  ⋃ j, R.F j '' R.K j

theorem measurableSet_carrier (R : RectRep m M) : MeasurableSet[borel M] R.carrier :=
  MeasurableSet.iUnion fun j => (R.piece j).2.1

/-- The associated integral `m`-varifold `|R|_g` on `Plane n M`. -/
noncomputable def varifold (g : SymTensor n M) (R : RectRep m M) : Measure (Plane n M) :=
  Measure.sum fun j => pieceVarifold g (R.F j) (R.K j)

/-- The `m`-mass `\mathbf M_g(R)`. -/
noncomputable def mass (g : SymTensor n M) (R : RectRep m M) : ℝ≥0∞ :=
  (R.varifold g) univ

/-- The empty representation `0`. -/
noncomputable def zero (m : ℕ) (M : ClosedManifold n) : RectRep m M where
  F := fun _ _ => Classical.arbitrary M
  K := fun _ => ∅
  piece := fun _ => IsC1Piece.empty _
  disjoint := fun _ _ _ => by simp
  finite := fun g _ => by simp [pieceVarifold]

/-- The restriction `R ⌞ B` of a rectifiable representation to a Borel set `B ⊆ M`. -/
def restrict (R : RectRep m M) (B : Set M) (hB : MeasurableSet[borel M] B) : RectRep m M where
  F := R.F
  K := fun j => R.K j ∩ R.F j ⁻¹' B
  piece := fun j => (R.piece j).inter_preimage hB
  disjoint := fun i j hij =>
    (R.disjoint hij).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  finite := fun g hg => by
    refine ne_top_of_le_ne_top (R.finite g hg) ?_
    rw [Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← pieceVarifold_restrict_pt g (R.piece j) hB]
    exact Measure.restrict_le_self univ

theorem varifold_restrict (g : SymTensor n M) (R : RectRep m M)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    (R.restrict B hB).varifold g = (R.varifold g).restrict (Plane.pt ⁻¹' B) := by
  ext s hs
  rw [varifold, varifold, Measure.restrict_apply hs,
    Measure.sum_apply _ hs, Measure.sum_apply _ (hs.inter _)]
  · refine tsum_congr fun j => ?_
    change pieceVarifold g (R.F j) (R.K j ∩ R.F j ⁻¹' B) s = _
    rw [← pieceVarifold_restrict_pt g (R.piece j) hB, Measure.restrict_apply hs]
  · let A := canonicalAmbient M
    have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
      continuous_fst.comp (continuous_planeEmbed A)
    have h2 : ContinuousOn A.ρ A.O := A.smooth.continuousOn
    have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
      h2.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
    have hpt : Continuous (Plane.pt : Plane n M → M) := by simpa [A.retract] using h3
    exact hpt.measurable hB

/-- Splitting a rectifiable representation along a Borel set `B` and its complement `Bᶜ`. -/
theorem varifold_split (g : SymTensor n M) (R : RectRep m M)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    R.varifold g = (R.restrict B hB).varifold g + (R.restrict Bᶜ hB.compl).varifold g := by
  rw [varifold_restrict, varifold_restrict]
  have hpt : Continuous (Plane.pt : Plane n M → M) := by
    let A := canonicalAmbient M
    have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
      continuous_fst.comp (continuous_planeEmbed A)
    have h2 : ContinuousOn A.ρ A.O := A.smooth.continuousOn
    have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
      h2.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
    simpa [A.retract] using h3
  have hBm : MeasurableSet (Plane.pt ⁻¹' B) := hpt.measurable hB
  exact (Measure.restrict_add_restrict_compl hBm).symm

/-- Two rectifiable representations are equivalent if they define the same varifold for every
Riemannian metric. -/
def Equiv (R₁ R₂ : RectRep m M) : Prop :=
  ∀ g ∈ Met n M, R₁.varifold g = R₂.varifold g

instance setoid (m : ℕ) (M : ClosedManifold n) : Setoid (RectRep m M) where
  r := Equiv
  iseqv := ⟨fun _ _ _ => rfl, fun h g hg => (h g hg).symm, fun h₁ h₂ g hg => (h₁ g hg).trans (h₂ g hg)⟩

end RectRep

/-- The space of mod-2 rectifiable `m`-chains on a closed manifold `M`. -/
def RectChain (m : ℕ) (M : ClosedManifold n) : Type :=
  Quotient (RectRep.setoid m M)

namespace RectChain

/-- The associated integral `m`-varifold `|S|_g` of a mod-2 rectifiable `m`-chain (for `g ∈ Met`). -/
noncomputable def varifold (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M) :
    Measure (Plane n M) :=
  Quotient.lift (fun R => R.varifold g) (fun _ _ (h : RectRep.Equiv _ _) => h g hg) S

/-- The mass `\mathbf M_g(S)` of a mod-2 rectifiable `m`-chain (for `g ∈ Met`). -/
noncomputable def mass (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M) : ℝ≥0∞ :=
  (S.varifold g hg) univ

/-- Restriction of a mod-2 rectifiable `m`-chain to a Borel set `B ⊆ M`. -/
def restrict (S : RectChain m M) (B : Set M) (hB : MeasurableSet[borel M] B) : RectChain m M :=
  Quotient.lift (fun R => Quotient.mk _ (R.restrict B hB))
    (fun R₁ R₂ (h : RectRep.Equiv R₁ R₂) => Quotient.sound fun g hg => by
      rw [RectRep.varifold_restrict, RectRep.varifold_restrict, h g hg]) S

end RectChain

end MinimalEquidistribution
