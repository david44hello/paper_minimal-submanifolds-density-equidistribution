/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Inputs.Published
public import MinimalEquidistribution.Proofs.VarifoldHelpers
public import MinimalEquidistribution.Proofs.ConsistencyWitness
public import DistinctAreas.Tensor.Series

/-!
# Allard Compactness for Converging Metrics via `M' × S¹`

We prove `allard_compactness_varying` on any closed connected smooth `k`-manifold `M'` (`k ≥ 2`,
`1 ≤ m ≤ k - 1`): if `s_j → g` in `Met(M')` and `V_j` are finite `m`-varifolds of uniformly bounded
mass that are integral and stationary for `s_j` in an open set `U ⊆ M'`, then a subsequence
converges weakly to a finite `m`-varifold `W` that is integral and stationary for `g` in `U`.

The proof embeds the slices `M' × {p_j}` into the closed connected `(k + 1)`-manifold
`M' × S¹` equipped with a smooth metric `G = γ(sin q) + g_{S¹}` constructed from a smooth path
`γ : ℝ → Met(M')` that is identically constant equal to `s(φ j)` on a neighbourhood of
`t_j = 2^{-(j+1)}` (with `γ(0) = g`). Because `G` is an exact Riemannian product near each slice
`M' × {p_j}`, each selected slice is totally geodesic, so `(ι_{p_j})_# V_{φ(j)}` is exact-stationary
and integral in `(M' × S¹, G)` over `U × S¹`. Applying `AllardCompactnessFixed m` on `M' × S¹`
and pulling back the limit `Wp` (which concentrates on `M' × {p_∞}`) yields `W`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

/-! ### Part 1: The unit circle `S¹` as a `ClosedManifold 1` -/

/-- The unit circle `S¹ ⊂ ℝ²` as a closed smooth `1`-manifold. -/
noncomputable def circle1 : ClosedManifold 1 where
  carrier := Metric.sphere (0 : Eu 2) 1
  top := inferInstance
  charts := inferInstance
  smooth := by
    have : IsManifold (𝓡 1) ω (Metric.sphere (0 : Eu 2) 1) := inferInstance
    exact IsManifold.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  compact := inferInstance
  hausdorff := inferInstance
  nonempty := ⟨⟨EuclideanSpace.single (0 : Fin 2) 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]; simp⟩⟩

theorem connectedSpace_circle1 : ConnectedSpace circle1 := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (Eu 2) := by
    have hfin : Module.finrank ℝ (Eu 2) = 2 := by simp
    have hr := Module.finrank_eq_rank ℝ (Eu 2)
    rw [hfin] at hr
    rw [← hr]
    norm_num
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank (0 : Eu 2) zero_le_one)

/-- Base point `(1, 0) ∈ S¹`. -/
noncomputable def circle1Base : circle1 :=
  ⟨EuclideanSpace.single (0 : Fin 2) 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]; simp⟩

/-- Sequence `p_j = (√(1 - 2^{-2(j+1)}), 2^{-(j+1)}) ∈ S¹` converging to `(1, 0)`. -/
noncomputable def circle1Seq (j : ℕ) : circle1 :=
  ⟨WithLp.toLp 2 (fun i : Fin 2 =>
      if i = 0 then Real.sqrt (1 - ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) else (1 / 2 : ℝ) ^ (j + 1)), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have ht_le : ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 ≤ 1 := by
      have h1 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
      nlinarith
    have hsum : ∑ i : Fin 2,
        ‖(if i = 0 then Real.sqrt (1 - ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) else (1 / 2 : ℝ) ^ (j + 1))‖ ^ 2 =
        1 := by
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (by linarith)]
      ring
    rw [hsum, Real.sqrt_one]⟩

/-- The smooth height coordinate `(x, y) ↦ y` on `S¹`. -/
def circle1Sin (q : circle1) : ℝ := q.1.ofLp 1

theorem contMDiff_circle1Sin : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ circle1Sin := by
  have : Fact (Module.finrank ℝ (Eu 2) = 1 + 1) := ⟨by simp⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, Eu 2) ∞ (Subtype.val : circle1 → Eu 2) :=
    (contMDiff_coe_sphere (E := Eu 2) (n := 1)).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  change ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ((EuclideanSpace.proj (1 : Fin 2)) ∘ (Subtype.val : circle1 → Eu 2))
  exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.contMDiff.comp hcoe

@[simp]
theorem circle1Sin_base : circle1Sin circle1Base = 0 := by
  simp [circle1Sin, circle1Base, EuclideanSpace.single]

@[simp]
theorem circle1Sin_seq (j : ℕ) : circle1Sin (circle1Seq j) = (1 / 2 : ℝ) ^ (j + 1) := by
  simp [circle1Sin, circle1Seq]

theorem tendsto_circle1Seq : Tendsto circle1Seq atTop (𝓝 circle1Base) := by
  have hval : Tendsto (fun j : ℕ => (circle1Seq j).1) atTop (𝓝 circle1Base.1) := by
    have hpi : Tendsto (fun j : ℕ => (circle1Seq j).1.ofLp) atTop (𝓝 circle1Base.1.ofLp) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · change Tendsto (fun j : ℕ => Real.sqrt (1 - ((1 / 2 : ℝ) ^ (j + 1)) ^ 2)) atTop (𝓝 1)
        have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        have hsq : Tendsto (fun j : ℕ => 1 - ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (hpow.pow 2)
        have h1 := (Real.continuous_sqrt.tendsto 1).comp hsq
        rw [Real.sqrt_one] at h1
        exact h1
      · change Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0)
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp hpi
  exact tendsto_subtype_rng.mpr hval

/-! ### Part 2: Product manifold `M' × S¹` as a `ClosedManifold (k + 1)` -/

set_option synthInstance.maxHeartbeats 200000 in
/-- Canonical continuous linear equivalence `(Eu k × Eu 1) ≃L[ℝ] Eu (k + 1)`. -/
noncomputable def prodEuEquiv (k : ℕ) : (Eu k × Eu 1) ≃L[ℝ] Eu (k + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (fun i : Fin (k + 1) =>
        if h : i.1 < k then p.1.ofLp ⟨i.1, h⟩ else p.2.ofLp 0)
      invFun := fun z =>
        (WithLp.toLp 2 (fun i : Fin k => z.ofLp i.castSucc),
         WithLp.toLp 2 (fun _ : Fin 1 => z.ofLp (Fin.last k)))
      map_add' := fun p q => by
        ext i; by_cases h : i.1 < k <;> simp [h]
      map_smul' := fun c p => by
        ext i; by_cases h : i.1 < k <;> simp [h]
      left_inv := fun ⟨x, y⟩ => by
        refine Prod.ext ?_ ?_
        · ext i; simp [i.2]
        · ext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; simp
      right_inv := fun z => by
        ext i
        by_cases h : i.1 < k
        · simp [h]
        · have hi : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          subst hi; simp }

/-- Homeomorphism between `ModelProd (Eu k) (Eu 1)` and `Eu (k + 1)`. -/
noncomputable def modelProdEuHomeo (k : ℕ) : ModelProd (Eu k) (Eu 1) ≃ₜ Eu (k + 1) :=
  (prodEuEquiv k).toHomeomorph

/-- Thin wrapper around `M' × circle1` to carry a clean `ChartedSpace (Eu (k + 1))` instance. -/
structure ProdCircle {k : ℕ} (M' : ClosedManifold k) where
  fst : M'
  snd : circle1

namespace ProdCircle

variable {k : ℕ} {M' : ClosedManifold k}

noncomputable def toProd (p : ProdCircle M') : M' × circle1 := (p.fst, p.snd)
noncomputable def ofProd (p : M' × circle1) : ProdCircle M' := ⟨p.1, p.2⟩

noncomputable instance : TopologicalSpace (ProdCircle M') :=
  TopologicalSpace.induced toProd inferInstance

noncomputable def toProdHomeo : ProdCircle M' ≃ₜ M' × circle1 where
  toFun := toProd
  invFun := ofProd
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace (ProdCircle M') :=
  toProdHomeo.symm.compactSpace

instance : T2Space (ProdCircle M') :=
  toProdHomeo.isEmbedding.t2Space

instance : Nonempty (ProdCircle M') :=
  ⟨⟨Classical.arbitrary M', circle1Base⟩⟩

instance [ConnectedSpace M'] : ConnectedSpace (ProdCircle M') := by
  have : ConnectedSpace circle1 := connectedSpace_circle1
  exact toProdHomeo.symm.surjective.connectedSpace toProdHomeo.symm.continuous

/-- Transport a product chart on `M' × circle1` to a chart on `ProdCircle M'` with target `Eu (k + 1)`. -/
noncomputable def liftChart (c : OpenPartialHomeomorph (M' × circle1) (ModelProd (Eu k) (Eu 1))) :
    OpenPartialHomeomorph (ProdCircle M') (Eu (k + 1)) :=
  (toProdHomeo.toOpenPartialHomeomorph.trans c).transHomeomorph (modelProdEuHomeo k)

noncomputable instance : ChartedSpace (Eu (k + 1)) (ProdCircle M') where
  atlas := liftChart '' atlas (ModelProd (Eu k) (Eu 1)) (M' × circle1)
  chartAt p := liftChart (chartAt (ModelProd (Eu k) (Eu 1)) (toProd p))
  mem_chart_source p := by
    simp only [liftChart, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, mem_inter_iff, mem_univ, true_and, mem_preimage]
    exact mem_chart_source (ModelProd (Eu k) (Eu 1)) (toProd p)
  chart_mem_atlas p := ⟨_, chart_mem_atlas _ _, rfl⟩

private theorem liftChart_symm_trans_liftChart_mem
    {c₁ c₂ : OpenPartialHomeomorph (M' × circle1) (ModelProd (Eu k) (Eu 1))}
    (hc₁ : c₁ ∈ atlas (ModelProd (Eu k) (Eu 1)) (M' × circle1))
    (hc₂ : c₂ ∈ atlas (ModelProd (Eu k) (Eu 1)) (M' × circle1)) :
    (liftChart c₁).symm ≫ₕ liftChart c₂ ∈ contDiffGroupoid ∞ (𝓡 (k + 1)) := by
  have hcomp : c₁.symm ≫ₕ c₂ ∈ contDiffGroupoid ∞ ((𝓡 k).prod (𝓡 1)) :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ ((𝓡 k).prod (𝓡 1))) hc₁ hc₂
  have hr : range ((𝓡 k).prod (𝓡 1)) = (univ : Set (Eu k × Eu 1)) := by
    ext ⟨x, y⟩; exact ⟨fun _ => mem_univ _, fun _ => ⟨(x, y), rfl⟩⟩
  have hcd_fwd : ContDiffOn ℝ ∞
      (((𝓡 k).prod (𝓡 1)) ∘ (c₁.symm ≫ₕ c₂) ∘ ((𝓡 k).prod (𝓡 1)).symm)
      (((𝓡 k).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source) := by
    have h1 := hcomp.1
    change ContDiffOn ℝ ∞ (((𝓡 k).prod (𝓡 1)) ∘ (c₁.symm ≫ₕ c₂) ∘ ((𝓡 k).prod (𝓡 1)).symm)
      (((𝓡 k).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source ∩ range ((𝓡 k).prod (𝓡 1))) at h1
    rwa [hr, inter_univ] at h1
  have hcd_symm : ContDiffOn ℝ ∞
      (((𝓡 k).prod (𝓡 1)) ∘ (c₁.symm ≫ₕ c₂).symm ∘ ((𝓡 k).prod (𝓡 1)).symm)
      (((𝓡 k).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).target) := by
    have h2 := hcomp.2
    change ContDiffOn ℝ ∞ (((𝓡 k).prod (𝓡 1)) ∘ (c₁.symm ≫ₕ c₂).symm ∘ ((𝓡 k).prod (𝓡 1)).symm)
      (((𝓡 k).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).target ∩ range ((𝓡 k).prod (𝓡 1))) at h2
    rwa [hr, inter_univ] at h2
  have hsrc : ((liftChart c₁).symm ≫ₕ liftChart c₂).source =
      (prodEuEquiv k).symm ⁻¹' (((𝓡 k).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source) := by
    ext z
    simp [liftChart, modelProdEuHomeo, OpenPartialHomeomorph.transHomeomorph, toProdHomeo, toProd, ofProd]
  have htgt : ((liftChart c₁).symm ≫ₕ liftChart c₂).target =
      (prodEuEquiv k).symm ⁻¹' (((𝓡 k).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).target) := by
    ext z
    simp [liftChart, modelProdEuHomeo, OpenPartialHomeomorph.transHomeomorph, toProdHomeo, toProd, ofProd]
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid, mfld_simps]
  refine ⟨?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞
        (fun w : Eu (k + 1) =>
          prodEuEquiv k ((((𝓡 k).prod (𝓡 1)) ∘ (c₁.symm ≫ₕ c₂) ∘ ((𝓡 k).prod (𝓡 1)).symm)
            ((prodEuEquiv k).symm w)))
        ((liftChart c₁).symm ≫ₕ liftChart c₂).source :=
      (prodEuEquiv k).contDiff.comp_contDiffOn
        (hcd_fwd.comp (prodEuEquiv k).symm.contDiff.contDiffOn fun w hw => by rwa [hsrc] at hw)
    have heq : EqOn ((liftChart c₁).symm ≫ₕ liftChart c₂)
        (fun w => prodEuEquiv k ((((𝓡 k).prod (𝓡 1)) ∘ (c₁.symm ≫ₕ c₂) ∘ ((𝓡 k).prod (𝓡 1)).symm)
          ((prodEuEquiv k).symm w)))
        ((liftChart c₁).symm ≫ₕ liftChart c₂).source := fun w _ => rfl
    exact h1.congr heq
  · have h1 : ContDiffOn ℝ ∞
        (fun w : Eu (k + 1) =>
          prodEuEquiv k ((((𝓡 k).prod (𝓡 1)) ∘ (c₁.symm ≫ₕ c₂).symm ∘ ((𝓡 k).prod (𝓡 1)).symm)
            ((prodEuEquiv k).symm w)))
        ((liftChart c₁).symm ≫ₕ liftChart c₂).target :=
      (prodEuEquiv k).contDiff.comp_contDiffOn
        (hcd_symm.comp (prodEuEquiv k).symm.contDiff.contDiffOn fun w hw => by rwa [htgt] at hw)
    have heq : EqOn ((liftChart c₁).symm ≫ₕ liftChart c₂).symm
        (fun w => prodEuEquiv k ((((𝓡 k).prod (𝓡 1)) ∘ (c₁.symm ≫ₕ c₂).symm ∘ ((𝓡 k).prod (𝓡 1)).symm)
          ((prodEuEquiv k).symm w)))
        ((liftChart c₁).symm ≫ₕ liftChart c₂).target := fun w _ => rfl
    exact h1.congr heq

instance : HasGroupoid (ProdCircle M') (contDiffGroupoid ∞ (𝓡 (k + 1))) where
  compatible := by
    intro e₁ e₂ he₁ he₂
    rcases he₁ with ⟨c₁, hc₁, rfl⟩
    rcases he₂ with ⟨c₂, hc₂, rfl⟩
    exact liftChart_symm_trans_liftChart_mem hc₁ hc₂

instance : IsManifold (𝓡 (k + 1)) ∞ (ProdCircle M') := {}

/-- `M' × S¹` packaged as a `ClosedManifold (k + 1)` (abbrev so `.carrier` unfolds definitionally). -/
noncomputable abbrev toClosedManifold (M' : ClosedManifold k) : ClosedManifold (k + 1) where
  carrier := ProdCircle M'
  top := inferInstance
  charts := inferInstance
  smooth := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  nonempty := inferInstance

noncomputable instance : MeasurableSpace (ProdCircle M') := borel _
instance : BorelSpace (ProdCircle M') := ⟨rfl⟩
instance : T2Space (Plane (k + 1) (ProdCircle M')) :=
  t2Space_plane (M := toClosedManifold M')
instance : CompactSpace (Plane (k + 1) (ProdCircle M')) :=
  compactSpace_plane (M := toClosedManifold M')

/-- Unpack target membership of a `ProdCircle` chart into product target membership. -/
theorem mem_liftChart_target {p : ProdCircle M'} {z : Eu (k + 1)}
    (hz : z ∈ (chartAt (Eu (k + 1)) p).target) :
    (prodEuEquiv k).symm z ∈ (chartAt (ModelProd (Eu k) (Eu 1)) (toProd p)).target :=
  hz.1

theorem contMDiff_toProd :
    ContMDiff (𝓡 (k + 1)) ((𝓡 k).prod (𝓡 1)) ∞ (toProd : ProdCircle M' → M' × circle1) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨toProdHomeo.continuous.continuousAt, ?_⟩
  have heq : writtenInExtChartAt (𝓡 (k + 1)) ((𝓡 k).prod (𝓡 1)) p
        (toProd : ProdCircle M' → M' × circle1) =ᶠ[𝓝 (extChartAt (𝓡 (k + 1)) p p)]
      (fun z : Eu (k + 1) => (prodEuEquiv k).symm z) := by
    have hopen : IsOpen (extChartAt (𝓡 (k + 1)) p).target := isOpen_extChartAt_target p
    filter_upwards [hopen.mem_nhds (mem_extChartAt_target p)] with z hz
    have hmem : (prodEuEquiv k).symm z ∈ (chartAt (ModelProd (Eu k) (Eu 1)) (toProd p)).target :=
      mem_liftChart_target (by simpa [extChartAt, mfld_simps] using hz)
    change (chartAt (ModelProd (Eu k) (Eu 1)) (toProd p))
        ((chartAt (ModelProd (Eu k) (Eu 1)) (toProd p)).symm ((prodEuEquiv k).symm z)) =
      (prodEuEquiv k).symm z
    exact (chartAt (ModelProd (Eu k) (Eu 1)) (toProd p)).right_inv hmem
  exact ((prodEuEquiv k).symm.contDiff.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds

theorem contMDiff_ofProd :
    ContMDiff ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) ∞ (ofProd : M' × circle1 → ProdCircle M') := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨toProdHomeo.symm.continuous.continuousAt, ?_⟩
  have heq : writtenInExtChartAt ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) p
        (ofProd : M' × circle1 → ProdCircle M') =ᶠ[𝓝 (extChartAt ((𝓡 k).prod (𝓡 1)) p p)]
      (fun z : Eu k × Eu 1 => prodEuEquiv k z) := by
    have hopen : IsOpen (extChartAt ((𝓡 k).prod (𝓡 1)) p).target := isOpen_extChartAt_target p
    filter_upwards [hopen.mem_nhds (mem_extChartAt_target p)] with z hz
    have hmem : (z : ModelProd (Eu k) (Eu 1)) ∈ (chartAt (ModelProd (Eu k) (Eu 1)) p).target :=
      hz.2
    change prodEuEquiv k
        ((chartAt (ModelProd (Eu k) (Eu 1)) p) ((chartAt (ModelProd (Eu k) (Eu 1)) p).symm z)) =
      prodEuEquiv k z
    rw [(chartAt (ModelProd (Eu k) (Eu 1)) p).right_inv hmem]
  exact ((prodEuEquiv k).contDiff.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds

theorem contMDiff_fst : ContMDiff (𝓡 (k + 1)) (𝓡 k) ∞ (ProdCircle.fst (M' := M')) :=
  (contMDiff_toProd (M' := M')).fst

theorem contMDiff_snd : ContMDiff (𝓡 (k + 1)) (𝓡 1) ∞ (ProdCircle.snd (M' := M')) :=
  (contMDiff_toProd (M' := M')).snd

/-- Slice embedding `x ↦ (x, q)` of `M'` into `ProdCircle M'`. -/
def slice (q : circle1) (x : M') : ProdCircle M' := ⟨x, q⟩

theorem contMDiff_slice (q : circle1) : ContMDiff (𝓡 k) (𝓡 (k + 1)) ∞ (slice (M' := M') q) :=
  (contMDiff_ofProd (M' := M')).comp (contMDiff_id.prodMk contMDiff_const)

theorem mfderiv_fst_eq (p : ProdCircle M') :
    mfderiv (𝓡 (k + 1)) (𝓡 k) (ProdCircle.fst (M' := M')) p =
      (ContinuousLinearMap.fst ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap := by
  have hd : MDifferentiableAt (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p :=
    contMDiff_fst.mdifferentiable (by simp) p
  rw [mfderiv, ite_eq_left hd, writtenInExtChartAt]
  have hopen : IsOpen (extChartAt (𝓡 (k + 1)) p).target := isOpen_extChartAt_target p
  have heq : (extChartAt (𝓡 k) p.fst ∘ ProdCircle.fst ∘ (extChartAt (𝓡 (k + 1)) p).symm) =ᶠ[𝓝 (extChartAt (𝓡 (k + 1)) p p)]
      ((ContinuousLinearMap.fst ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap) := by
    filter_upwards [hopen.mem_nhds (mem_extChartAt_target p)] with z hz
    have hmem : (prodEuEquiv k).symm z ∈ (chartAt (ModelProd (Eu k) (Eu 1)) (toProd p)).target :=
      mem_liftChart_target (by simpa [extChartAt, mfld_simps] using hz)
    have hmem1 : ((prodEuEquiv k).symm z).1 ∈ (chartAt (Eu k) p.fst).target := hmem.1
    change chartAt (Eu k) p.fst ((chartAt (Eu k) p.fst).symm ((prodEuEquiv k).symm z).1) =
      ((prodEuEquiv k).symm z).1
    exact (chartAt (Eu k) p.fst).right_inv hmem1
  have hr : range (𝓡 (k + 1)) = univ := by simp only [modelWithCornersSelf_coe, range_id]
  rw [hr, fderivWithin_univ, heq.fderiv_eq]
  exact ContinuousLinearMap.fderiv _

theorem mfderiv_snd_eq (p : ProdCircle M') :
    mfderiv (𝓡 (k + 1)) (𝓡 1) (ProdCircle.snd (M' := M')) p =
      (ContinuousLinearMap.snd ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap := by
  have hd : MDifferentiableAt (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p :=
    contMDiff_snd.mdifferentiable (by simp) p
  rw [mfderiv, ite_eq_left hd, writtenInExtChartAt]
  have hopen : IsOpen (extChartAt (𝓡 (k + 1)) p).target := isOpen_extChartAt_target p
  have heq : (extChartAt (𝓡 1) p.snd ∘ ProdCircle.snd ∘ (extChartAt (𝓡 (k + 1)) p).symm) =ᶠ[𝓝 (extChartAt (𝓡 (k + 1)) p p)]
      ((ContinuousLinearMap.snd ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap) := by
    filter_upwards [hopen.mem_nhds (mem_extChartAt_target p)] with z hz
    have hmem : (prodEuEquiv k).symm z ∈ (chartAt (ModelProd (Eu k) (Eu 1)) (toProd p)).target :=
      mem_liftChart_target (by simpa [extChartAt, mfld_simps] using hz)
    have hmem2 : ((prodEuEquiv k).symm z).2 ∈ (chartAt (Eu 1) p.snd).target := hmem.2
    change chartAt (Eu 1) p.snd ((chartAt (Eu 1) p.snd).symm ((prodEuEquiv k).symm z).2) =
      ((prodEuEquiv k).symm z).2
    exact (chartAt (Eu 1) p.snd).right_inv hmem2
  have hr : range (𝓡 (k + 1)) = univ := by simp only [modelWithCornersSelf_coe, range_id]
  rw [hr, fderivWithin_univ, heq.fderiv_eq]
  exact ContinuousLinearMap.fderiv _

theorem mfderiv_slice_eq (q : circle1) (x : M') :
    mfderiv (𝓡 k) (𝓡 (k + 1)) (slice (M' := M') q) x =
      (prodEuEquiv k).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Eu k) (Eu 1)) := by
  have hd : MDifferentiableAt (𝓡 k) (𝓡 (k + 1)) (slice q) x :=
    (contMDiff_slice q).mdifferentiable (by simp) x
  rw [mfderiv, ite_eq_left hd, writtenInExtChartAt]
  have hopen : IsOpen (extChartAt (𝓡 k) x).target := isOpen_extChartAt_target x
  have heq : (extChartAt (𝓡 (k + 1)) (slice q x) ∘ slice q ∘ (extChartAt (𝓡 k) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 k) x x)]
      (fun u : Eu k => prodEuEquiv k (u, chartAt (Eu 1) q q)) := by
    filter_upwards [hopen.mem_nhds (mem_extChartAt_target x)] with u hu
    have hmem : u ∈ (chartAt (Eu k) x).target := by simpa [mfld_simps] using hu
    change prodEuEquiv k (chartAt (Eu k) x ((chartAt (Eu k) x).symm u), chartAt (Eu 1) q q) =
      prodEuEquiv k (u, chartAt (Eu 1) q q)
    rw [(chartAt (Eu k) x).right_inv hmem]
  have hr : range (𝓡 k) = univ := by simp only [modelWithCornersSelf_coe, range_id]
  rw [hr, fderivWithin_univ, heq.fderiv_eq]
  let L0 : Eu k →L[ℝ] Eu (k + 1) :=
    (prodEuEquiv k).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Eu k) (Eu 1))
  have hlin : (fun u : Eu k => prodEuEquiv k (u, chartAt (Eu 1) q q)) =
      fun u => L0 u + prodEuEquiv k ((0 : Eu k), chartAt (Eu 1) q q) := by
    funext u
    change prodEuEquiv k (u, chartAt (Eu 1) q q) =
      prodEuEquiv k (u, (0 : Eu 1)) + prodEuEquiv k ((0 : Eu k), chartAt (Eu 1) q q)
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [hlin, fderiv_add_const]
  exact L0.fderiv

theorem mfderiv_slice_injective (q : circle1) (x : M') :
    Function.Injective (mfderiv (𝓡 k) (𝓡 (k + 1)) (slice (M' := M') q) x) := by
  rw [mfderiv_slice_eq]
  intro u v huv
  have h1 : (u, (0 : Eu 1)) = (v, (0 : Eu 1)) := (prodEuEquiv k).injective huv
  exact congrArg Prod.fst h1

@[simp]
theorem mfderiv_fst_comp_slice (q : circle1) (x : M') (v : TangentSpace (𝓡 k) x) :
    mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst (slice (M' := M') q x)
      (mfderiv (𝓡 k) (𝓡 (k + 1)) (slice q) x v) = v := by
  rw [mfderiv_fst_eq, mfderiv_slice_eq]
  change ((prodEuEquiv k).symm (prodEuEquiv k (v, (0 : Eu 1)))).1 = v
  rw [(prodEuEquiv k).symm_apply_apply]

@[simp]
theorem mfderiv_snd_comp_slice (q : circle1) (x : M') (v : TangentSpace (𝓡 k) x) :
    mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd (slice (M' := M') q x)
      (mfderiv (𝓡 k) (𝓡 (k + 1)) (slice q) x v) = 0 := by
  rw [mfderiv_snd_eq, mfderiv_slice_eq]
  change ((prodEuEquiv k).symm (prodEuEquiv k (v, (0 : Eu 1)))).2 = 0
  rw [(prodEuEquiv k).symm_apply_apply]

theorem mfderiv_fst_snd_injective (p : ProdCircle M') {v : Eu (k + 1)}
    (h1 : mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p v = 0)
    (h2 : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v = 0) : v = 0 := by
  rw [mfderiv_fst_eq] at h1
  rw [mfderiv_snd_eq] at h2
  have hpair : (prodEuEquiv k).symm v = 0 := Prod.ext h1 h2
  exact (prodEuEquiv k).symm.injective (hpair.trans (map_zero _).symm)

theorem chartD_prodCircle_fst (p₀ : ProdCircle M') {z : Eu (k + 1)}
    (hz : z ∈ (chartAt (Eu (k + 1)) p₀).target) :
    mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ((chartAt (Eu (k + 1)) p₀).symm z) ∘L
      chartD (M := toClosedManifold M') p₀ z =
      chartD p₀.fst ((prodEuEquiv k).symm z).1 ∘L
        ((ContinuousLinearMap.fst ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap) := by
  have hd_fst : MDifferentiableAt (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ((chartAt (Eu (k + 1)) p₀).symm z) :=
    contMDiff_fst.mdifferentiable (by simp) _
  have hd_symm : MDifferentiableAt (𝓡 (k + 1)) (𝓡 (k + 1)) (chartAt (Eu (k + 1)) p₀).symm z :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      ((chartAt (Eu (k + 1)) p₀).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hcomp_deriv : mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ((chartAt (Eu (k + 1)) p₀).symm z) ∘L
      chartD (M := toClosedManifold M') p₀ z =
      mfderiv (𝓡 (k + 1)) (𝓡 k) (ProdCircle.fst ∘ (chartAt (Eu (k + 1)) p₀).symm) z :=
    (mfderiv_comp z hd_fst hd_symm).symm
  rw [hcomp_deriv]
  have hcomp_eq : (ProdCircle.fst ∘ (chartAt (Eu (k + 1)) p₀).symm) =
      (chartAt (Eu k) p₀.fst).symm ∘
        ((ContinuousLinearMap.fst ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap) := rfl
  rw [hcomp_eq]
  have hz1 : ((prodEuEquiv k).symm z).1 ∈ (chartAt (Eu k) p₀.fst).target :=
    (mem_liftChart_target hz).1
  have hd1 : MDifferentiableAt (𝓡 k) (𝓡 k) (chartAt (Eu k) p₀.fst).symm ((prodEuEquiv k).symm z).1 :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      ((chartAt (Eu k) p₀.fst).open_target.mem_nhds hz1)).mdifferentiableAt (by simp)
  let L1 : Eu (k + 1) →L[ℝ] Eu k :=
    (ContinuousLinearMap.fst ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap
  have hdL : MDifferentiableAt (𝓡 (k + 1)) (𝓡 k) L1 z :=
    (L1.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) z
  rw [mfderiv_comp z hd1 hdL]
  have hmfL : mfderiv (𝓡 (k + 1)) (𝓡 k) L1 z = L1 := by
    rw [mfderiv_eq_fderiv]; exact L1.fderiv
  rw [hmfL]; rfl

theorem chartD_prodCircle_snd (p₀ : ProdCircle M') {z : Eu (k + 1)}
    (hz : z ∈ (chartAt (Eu (k + 1)) p₀).target) :
    mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ((chartAt (Eu (k + 1)) p₀).symm z) ∘L
      chartD (M := toClosedManifold M') p₀ z =
      chartD (M := circle1) p₀.snd ((prodEuEquiv k).symm z).2 ∘L
        ((ContinuousLinearMap.snd ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap) := by
  have hd_snd : MDifferentiableAt (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ((chartAt (Eu (k + 1)) p₀).symm z) :=
    contMDiff_snd.mdifferentiable (by simp) _
  have hd_symm : MDifferentiableAt (𝓡 (k + 1)) (𝓡 (k + 1)) (chartAt (Eu (k + 1)) p₀).symm z :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      ((chartAt (Eu (k + 1)) p₀).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hcomp_deriv : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ((chartAt (Eu (k + 1)) p₀).symm z) ∘L
      chartD (M := toClosedManifold M') p₀ z =
      mfderiv (𝓡 (k + 1)) (𝓡 1) (ProdCircle.snd ∘ (chartAt (Eu (k + 1)) p₀).symm) z :=
    (mfderiv_comp z hd_snd hd_symm).symm
  rw [hcomp_deriv]
  have hcomp_eq : (ProdCircle.snd ∘ (chartAt (Eu (k + 1)) p₀).symm) =
      (chartAt (Eu 1) p₀.snd).symm ∘
        ((ContinuousLinearMap.snd ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap) := rfl
  rw [hcomp_eq]
  have hz2 : ((prodEuEquiv k).symm z).2 ∈ (chartAt (Eu 1) p₀.snd).target :=
    (mem_liftChart_target hz).2
  have hd2 : MDifferentiableAt (𝓡 1) (𝓡 1) (chartAt (Eu 1) p₀.snd).symm ((prodEuEquiv k).symm z).2 :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      ((chartAt (Eu 1) p₀.snd).open_target.mem_nhds hz2)).mdifferentiableAt (by simp)
  let L2 : Eu (k + 1) →L[ℝ] Eu 1 :=
    (ContinuousLinearMap.snd ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap
  have hdL : MDifferentiableAt (𝓡 (k + 1)) (𝓡 1) L2 z :=
    (L2.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) z
  rw [mfderiv_comp z hd2 hdL]
  have hmfL : mfderiv (𝓡 (k + 1)) (𝓡 1) L2 z = L2 := by
    rw [mfderiv_eq_fderiv]; exact L2.fderiv
  rw [hmfL]; rfl

end ProdCircle

/-! ### Part 3: Locally-constant smooth path of metrics through a subsequence -/

set_option synthInstance.maxHeartbeats 400000 in
/-- **Locally-constant smooth metric curve lemma:** given `s_j → g` in `Met k M'`, there exist a
strictly increasing subsequence `φ : ℕ → ℕ` and a smooth path `γ : ℝ → SymTensor k M'` such that:
1. `γ 0 = g`;
2. `γ t ∈ Met k M'` for ALL `t ∈ ℝ`;
3. `γ t = s (φ j)` for ALL `j : ℕ` and ALL `t ∈ Metric.ball ((1/2)^(j+1)) ((1/2)^(j+1) / 8)`. -/
theorem exists_locallyConstant_smoothPath {k : ℕ} {M' : ClosedManifold k}
    {s : ℕ → SymTensor k M'} {g : SymTensor k M'}
    (hs_mem : ∀ j, s j ∈ Met k M') (hg : g ∈ Met k M') (hs : Tendsto s atTop (𝓝 g)) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → SymTensor k M'),
      StrictMono φ ∧ IsSmoothPath γ ∧ γ 0 = g ∧ (∀ t : ℝ, γ t ∈ Met k M') ∧
      ∀ (j : ℕ) (t : ℝ), |t - (1 / 2 : ℝ) ^ (j + 1)| < (1 / 2 : ℝ) ^ (j + 1) / 8 →
        γ t = s (φ j) := by
  have h := isRep_symTensor (n := k) (M := M')
  obtain ⟨Q, hmono, hQ, hw, -⟩ := h.exists_seminorms
  have hp : ∀ j : ℕ, 0 < (1 / 2 : ℝ) ^ (j + 1) := fun j => by positivity
  let η : ∀ j : ℕ, ContDiffBump ((1 / 2 : ℝ) ^ (j + 1)) := fun j =>
    ⟨(1 / 2) ^ (j + 1) / 8, (1 / 2) ^ (j + 1) / 4, by linarith [hp j], by linarith [hp j]⟩
  have hη_ball_disj : ∀ i j : ℕ, i ≠ j → ∀ t : ℝ,
      |t - (1 / 2 : ℝ) ^ (i + 1)| < (1 / 2 : ℝ) ^ (i + 1) / 4 →
      (1 / 2 : ℝ) ^ (j + 1) / 4 ≤ |t - (1 / 2 : ℝ) ^ (j + 1)| := by
    intro i j hij t hti
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpow' : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) / 2 := by
        simpa [pow_succ, div_eq_mul_inv] using hpow
      have htri : (1 / 2 : ℝ) ^ (i + 1) - (1 / 2 : ℝ) ^ (j + 1) ≤
          |t - (1 / 2 : ℝ) ^ (i + 1)| + |t - (1 / 2 : ℝ) ^ (j + 1)| := by
        have := abs_sub_le ((1 / 2 : ℝ) ^ (i + 1)) t ((1 / 2 : ℝ) ^ (j + 1))
        rw [abs_sub_comm ((1 / 2 : ℝ) ^ (i + 1)) t] at this
        exact (le_abs_self _).trans this
      linarith [hp i, hp j]
    · have hpow : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ (j + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpow' : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ (j + 1) / 2 := by
        simpa [pow_succ, div_eq_mul_inv] using hpow
      have htri : (1 / 2 : ℝ) ^ (j + 1) - (1 / 2 : ℝ) ^ (i + 1) ≤
          |t - (1 / 2 : ℝ) ^ (i + 1)| + |t - (1 / 2 : ℝ) ^ (j + 1)| := by
        have := abs_sub_le ((1 / 2 : ℝ) ^ (j + 1)) t ((1 / 2 : ℝ) ^ (i + 1))
        rw [abs_sub_comm ((1 / 2 : ℝ) ^ (j + 1)) t] at this
        linarith [(le_abs_self _).trans this]
      linarith [hp i, hp j]
  have hη_zero_of_ne : ∀ i j : ℕ, i ≠ j → ∀ t : ℝ,
      |t - (1 / 2 : ℝ) ^ (i + 1)| < (1 / 2 : ℝ) ^ (i + 1) / 4 → η j t = 0 := by
    intro i j hij t hti
    refine (η j).zero_of_le_dist ?_
    change (1 / 2 : ℝ) ^ (j + 1) / 4 ≤ |t - (1 / 2 : ℝ) ^ (j + 1)|
    exact hη_ball_disj i j hij t hti
  have hη0 : ∀ j, η j 0 = 0 := fun j => by
    refine (η j).zero_of_le_dist ?_
    change (1 / 2 : ℝ) ^ (j + 1) / 4 ≤ |0 - (1 / 2 : ℝ) ^ (j + 1)|
    rw [zero_sub, abs_neg, abs_of_pos (hp j)]
    linarith [hp j]
  have hηs : ∀ j, ContDiff ℝ ∞ (η j) := fun j => (η j).contDiff
  have hbd : ∀ i j : ℕ, ∃ A, ∀ t, ‖iteratedFDeriv ℝ i (η j) t‖ ≤ A := fun i j =>
    ((hηs j).continuous_iteratedFDeriv (natCast_le_infty _)).bounded_above_of_compact_support
      ((η j).hasCompactSupport.iteratedFDeriv i)
  choose A₀ hA₀ using hbd
  have hA₀n : ∀ i j, 0 ≤ A₀ i j := fun i j => (norm_nonneg _).trans (hA₀ i j 0)
  let A : ℕ → ℕ → ℝ := fun r j => ∑ i ∈ Finset.range (r + 1), A₀ i j
  have hAn : ∀ r j, 0 ≤ A r j := fun r j => Finset.sum_nonneg fun i _ => hA₀n i j
  have hA : ∀ r j, ∀ i ≤ r, ∀ t, ‖iteratedFDeriv ℝ i (η j) t‖ ≤ A r j := fun r j i hi t =>
    (hA₀ i j t).trans (Finset.single_le_sum (f := fun i => A₀ i j) (fun i _ => hA₀n i j)
      (Finset.mem_range.2 (by omega)))
  have hAm : ∀ r j, r ≤ j → A r j ≤ A j j := fun r j hrj =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => hA₀n i j
  have hq : ∀ r x, 0 ≤ Q r x := fun r x => apply_nonneg _ _
  have hν : ∀ j : ℕ, ∃ N, ∀ i, N ≤ i → Q j (s i - g) < (1 / 2) ^ (j + 1) / (1 + A j j) := fun j =>
    (hw.tendsto_nhds_atTop s g).1 hs j _ (div_pos (hp j) (by linarith [hAn j j]))
  choose ν hν using hν
  -- Build a strictly increasing subsequence `φ` with `ν j ≤ φ j`
  let φ : ℕ → ℕ := Nat.rec (ν 0) (fun j prev => max (prev + 1) (ν (j + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    change φ j < max (φ j + 1) (ν (j + 1)); omega
  have hφ_ge : ∀ j, ν j ≤ φ j := fun j => by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  obtain ⟨σ, hσ, hσs⟩ := h.exists_sum_path hQ (a := fun j => η j) hηs (fun j => s (φ j) - g) hA
    fun r => by
      rw [← summable_nat_add_iff r]
      have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + r + 1)) := by
        have h1 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) := summable_geometric_two
        exact (summable_nat_add_iff (r + 1)).mpr h1 |>.congr fun j => by ring_nf
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hAn r (j + r)) (hq _ _)) (fun j => ?_) hgeom
      have hj : r ≤ j + r := Nat.le_add_left r j
      have h1 := hν (j + r) (φ (j + r)) (hφ_ge (j + r))
      rw [lt_div_iff₀ (by linarith [hAn (j + r) (j + r)])] at h1
      calc A r (j + r) * Q r (s (φ (j + r)) - g)
            ≤ (1 + A (j + r) (j + r)) * Q (j + r) (s (φ (j + r)) - g) :=
              mul_le_mul (by linarith [hAm r (j + r) hj]) (hmono hj _) (hq _ _)
                (by linarith [hAn (j + r) (j + r)])
        _ ≤ (1 / 2) ^ (j + r + 1) := by linarith
  let γ : ℝ → SymTensor k M' := fun t => g + σ t
  have hγ_sm : IsSmoothPath γ := by
    rw [isSmoothPath_iff]
    intro p
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu k => SymTensor.coord g p z.2)
        (univ ×ˢ (chartAt (Eu k) p).target) :=
      (h.smooth g p).comp contDiffOn_snd fun z hz => hz.2
    exact (h1.add (hσ p)).congr fun z _ => h.add _ _ _ _
  have hγ0 : γ 0 = g := by
    refine h.ext _ _ fun p y hy => ?_
    have h1 := hσs 0 p y hy
    simp only [hη0, zero_smul] at h1
    rw [h.add, h1.unique hasSum_zero, add_zero]
  have hγ_eval_one : ∀ (t : ℝ) (j : ℕ),
      (∀ i ≠ j, η i t = 0) → γ t = (1 - η j t) • g + (η j t) • s (φ j) := by
    intro t j hother
    refine h.ext _ _ fun p y hy => ?_
    have h1 := hσs t p y hy
    have h2 := hasSum_single (f := fun i => η i t • SymTensor.coord (s (φ i) - g) p y) j
      fun i hi => by simp only [hother i hi, zero_smul]
    rw [h.add, h1.unique h2, h.add, h.smul, h.smul, h.sub, sub_smul, one_smul, smul_sub]
    abel
  have hγ_met : ∀ t : ℝ, γ t ∈ Met k M' := by
    intro t
    by_cases hex : ∃ j : ℕ, |t - (1 / 2 : ℝ) ^ (j + 1)| < (1 / 2 : ℝ) ^ (j + 1) / 4
    · rcases hex with ⟨j, hj⟩
      have hother : ∀ i ≠ j, η i t = 0 := fun i hi => hη_zero_of_ne j i (Ne.symm hi) t hj
      rw [hγ_eval_one t j hother]
      have h0 : 0 ≤ η j t := (η j).nonneg
      have h1 : η j t ≤ 1 := (η j).le_one
      intro x v hv
      have hgv : 0 < g.1 x v v := hg x v hv
      have hsv : 0 < (s (φ j)).1 x v v := hs_mem (φ j) x v hv
      change 0 < (1 - η j t) * g.1 x v v + η j t * (s (φ j)).1 x v v
      rcases h0.eq_or_lt with h0e | h0p
      · rw [← h0e]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hgv.le) (mul_pos h0p hsv)
    · push_neg at hex
      have hall : ∀ j : ℕ, η j t = 0 := fun j => (η j).zero_of_le_dist (by
        change (1 / 2 : ℝ) ^ (j + 1) / 4 ≤ |t - (1 / 2 : ℝ) ^ (j + 1)|; exact hex j)
      have hγt : γ t = g := by
        refine h.ext _ _ fun p y hy => ?_
        have h1 := hσs t p y hy
        simp only [hall, zero_smul] at h1
        rw [h.add, h1.unique hasSum_zero, add_zero]
      rw [hγt]; exact hg
  have hγ_const : ∀ (j : ℕ) (t : ℝ),
      |t - (1 / 2 : ℝ) ^ (j + 1)| < (1 / 2 : ℝ) ^ (j + 1) / 8 → γ t = s (φ j) := by
    intro j t ht
    have h4 : |t - (1 / 2 : ℝ) ^ (j + 1)| < (1 / 2 : ℝ) ^ (j + 1) / 4 := by linarith [hp j]
    have hother : ∀ i ≠ j, η i t = 0 := fun i hi => hη_zero_of_ne j i (Ne.symm hi) t h4
    have hone : η j t = 1 := (η j).one_of_mem_closedBall (by
      change |t - (1 / 2 : ℝ) ^ (j + 1)| ≤ (1 / 2 : ℝ) ^ (j + 1) / 8; exact ht.le)
    rw [hγ_eval_one t j hother, hone, sub_self, zero_smul, zero_add, one_smul]
  exact ⟨φ, γ, hφ_mono, hγ_sm, hγ0, hγ_met, hγ_const⟩

/-! ### Part 4: Smooth metric `G` on `ProdCircle M'` -/

set_option synthInstance.maxHeartbeats 400000 in
/-- Given a smooth path `γ : ℝ → Met(M')` and a metric `gS1 ∈ Met(S¹)`, construct the smooth
metric `G(x, q) = γ(sin q)(x) + gS1(q)` on `ProdCircle M'`. -/
noncomputable def prodCircleMetric {k : ℕ} (M' : ClosedManifold k)
    (γ : ℝ → SymTensor k M') (hγ : IsSmoothPath γ)
    (gS1 : SymTensor 1 circle1) :
    SymTensor (k + 1) (ProdCircle.toClosedManifold M') := by
  let L1 : Eu (k + 1) →L[ℝ] Eu k :=
    (ContinuousLinearMap.fst ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap
  let L2 : Eu (k + 1) →L[ℝ] Eu 1 :=
    (ContinuousLinearMap.snd ℝ (Eu k) (Eu 1)).comp (prodEuEquiv k).symm.toContinuousLinearMap
  let Γ₀ : (p : ProdCircle.toClosedManifold M') →
      TangentSpace (𝓡 (k + 1)) p →L[ℝ] TangentSpace (𝓡 (k + 1)) p →L[ℝ] ℝ :=
    fun p =>
      let b1 : Bil k := (γ (circle1Sin p.snd)).1 p.fst
      let b2 : Bil 1 := gS1.1 p.snd
      let d1 : Eu (k + 1) →L[ℝ] Eu k := mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p
      let d2 : Eu (k + 1) →L[ℝ] Eu 1 := mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p
      b1.bilinearComp d1 d1 + b2.bilinearComp d2 d2
  have hsmooth_prod : ContMDiff (𝓘(ℝ).prod (𝓡 (k + 1))) ((𝓡 (k + 1)).prod 𝓘(ℝ, Bil (k + 1))) ∞
      (fun z : ℝ × ProdCircle.toClosedManifold M' => TotalSpace.mk' (Bil (k + 1))
        (E := fun p : ProdCircle.toClosedManifold M' =>
          TangentSpace (𝓡 (k + 1)) p →L[ℝ] TangentSpace (𝓡 (k + 1)) p →L[ℝ] ℝ)
        z.2 (Γ₀ z.2)) := by
    refine (contMDiff_section_iff (M := ProdCircle.toClosedManifold M') (fun _ => Γ₀)).2 ?_
    intro p₀
    -- In chart at `p₀`, `pull (chartD p₀ z) (Γ₀ ((chartAt p₀).symm z))` splits cleanly into
    -- `((γ (circle1Sin (c₂.symm z₂))).coord p₀.fst z₁).bilinearComp L1 L1 + (gS1.coord p₀.snd z₂).bilinearComp L2 L2`!
    have hγ_coord : ContDiffOn ℝ ∞
        (fun w : ℝ × Eu k => SymTensor.coord (γ w.1) p₀.fst w.2)
        (univ ×ˢ (chartAt (Eu k) p₀.fst).target) :=
      (isSmoothPath_iff γ).1 hγ p₀.fst
    have hsin_cd : ContDiffOn ℝ ∞
        (fun y : Eu 1 => circle1Sin ((chartAt (Eu 1) p₀.snd).symm y))
        (chartAt (Eu 1) p₀.snd).target := by
      have h1 : ContMDiffOn (𝓡 1) 𝓘(ℝ) ∞ (circle1Sin ∘ (chartAt (Eu 1) p₀.snd).symm)
          (chartAt (Eu 1) p₀.snd).target :=
        contMDiff_circle1Sin.comp_contMDiffOn contMDiffOn_chart_symm
      exact (contMDiffOn_iff_contDiffOn (f := circle1Sin ∘ (chartAt (Eu 1) p₀.snd).symm)).1 h1
    have hgS1_coord : ContDiffOn ℝ ∞
        (fun y : Eu 1 => SymTensor.coord gS1 p₀.snd y)
        (chartAt (Eu 1) p₀.snd).target :=
      (isRep_symTensor (n := 1) (M := circle1)).smooth gS1 p₀.snd
    let pullL1 : Bil k →L[ℝ] Bil (k + 1) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun b => b.bilinearComp L1 L1
          map_add' := fun a b => by ext; simp
          map_smul' := fun c b => by ext; simp }
    let pullL2 : Bil 1 →L[ℝ] Bil (k + 1) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun b => b.bilinearComp L2 L2
          map_add' := fun a b => by ext; simp
          map_smul' := fun c b => by ext; simp }
    have hterm1 : ContDiffOn ℝ ∞
        (fun z : ℝ × Eu (k + 1) =>
          pullL1 (SymTensor.coord (γ (circle1Sin ((chartAt (Eu 1) p₀.snd).symm (L2 z.2)))) p₀.fst (L1 z.2)))
        (univ ×ˢ (chartAt (Eu (k + 1)) p₀).target) := by
      have hL1 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu (k + 1) => L1 z.2)
          (univ ×ˢ (chartAt (Eu (k + 1)) p₀).target) :=
        (L1.contDiff.comp contDiff_snd).contDiffOn
      have hL2 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu (k + 1) => L2 z.2)
          (univ ×ˢ (chartAt (Eu (k + 1)) p₀).target) :=
        (L2.contDiff.comp contDiff_snd).contDiffOn
      have hsin2 : ContDiffOn ℝ ∞
          (fun z : ℝ × Eu (k + 1) => circle1Sin ((chartAt (Eu 1) p₀.snd).symm (L2 z.2)))
          (univ ×ˢ (chartAt (Eu (k + 1)) p₀).target) :=
        hsin_cd.comp hL2 fun z hz => (ProdCircle.mem_liftChart_target hz.2).2
      have hcomp := hγ_coord.comp (hsin2.prodMk hL1) fun z hz =>
        ⟨mem_univ _, (ProdCircle.mem_liftChart_target hz.2).1⟩
      exact pullL1.contDiff.comp_contDiffOn hcomp
    have hterm2 : ContDiffOn ℝ ∞
        (fun z : ℝ × Eu (k + 1) => pullL2 (SymTensor.coord gS1 p₀.snd (L2 z.2)))
        (univ ×ˢ (chartAt (Eu (k + 1)) p₀).target) := by
      have hL2 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu (k + 1) => L2 z.2)
          (univ ×ˢ (chartAt (Eu (k + 1)) p₀).target) :=
        (L2.contDiff.comp contDiff_snd).contDiffOn
      exact pullL2.contDiff.comp_contDiffOn
        (hgS1_coord.comp hL2 fun z hz => (ProdCircle.mem_liftChart_target hz.2).2)
    refine (hterm1.add hterm2).congr fun z hz => ?_
    ext v w
    have h1 := ProdCircle.chartD_prodCircle_fst p₀ hz.2
    have h2 := ProdCircle.chartD_prodCircle_snd p₀ hz.2
    have hv1 : mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ((chartAt (Eu (k + 1)) p₀).symm z.2)
        (chartD (M := ProdCircle.toClosedManifold M') p₀ z.2 v) =
        chartD p₀.fst (L1 z.2) (L1 v) :=
      congrArg (fun T : Eu (k + 1) →L[ℝ] Eu k => T v) h1
    have hw1 : mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ((chartAt (Eu (k + 1)) p₀).symm z.2)
        (chartD (M := ProdCircle.toClosedManifold M') p₀ z.2 w) =
        chartD p₀.fst (L1 z.2) (L1 w) :=
      congrArg (fun T : Eu (k + 1) →L[ℝ] Eu k => T w) h1
    have hv2 : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ((chartAt (Eu (k + 1)) p₀).symm z.2)
        (chartD (M := ProdCircle.toClosedManifold M') p₀ z.2 v) =
        chartD (M := circle1) p₀.snd (L2 z.2) (L2 v) :=
      congrArg (fun T : Eu (k + 1) →L[ℝ] Eu 1 => T v) h2
    have hw2 : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ((chartAt (Eu (k + 1)) p₀).symm z.2)
        (chartD (M := ProdCircle.toClosedManifold M') p₀ z.2 w) =
        chartD (M := circle1) p₀.snd (L2 z.2) (L2 w) :=
      congrArg (fun T : Eu (k + 1) →L[ℝ] Eu 1 => T w) h2
    symm
    change (γ (circle1Sin ((chartAt (Eu 1) p₀.snd).symm (L2 z.2)))).1 ((chartAt (Eu k) p₀.fst).symm (L1 z.2))
        (chartD p₀.fst (L1 z.2) (L1 v)) (chartD p₀.fst (L1 z.2) (L1 w)) +
      gS1.1 ((chartAt (Eu 1) p₀.snd).symm (L2 z.2))
        (chartD (M := circle1) p₀.snd (L2 z.2) (L2 v)) (chartD (M := circle1) p₀.snd (L2 z.2) (L2 w)) =
      (γ (circle1Sin ((chartAt (Eu (k + 1)) p₀).symm z.2).snd)).1 ((chartAt (Eu (k + 1)) p₀).symm z.2).fst
        (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ((chartAt (Eu (k + 1)) p₀).symm z.2)
          (chartD (M := ProdCircle.toClosedManifold M') p₀ z.2 v))
        (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ((chartAt (Eu (k + 1)) p₀).symm z.2)
          (chartD (M := ProdCircle.toClosedManifold M') p₀ z.2 w)) +
      gS1.1 ((chartAt (Eu (k + 1)) p₀).symm z.2).snd
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ((chartAt (Eu (k + 1)) p₀).symm z.2)
          (chartD (M := ProdCircle.toClosedManifold M') p₀ z.2 v))
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ((chartAt (Eu (k + 1)) p₀).symm z.2)
          (chartD (M := ProdCircle.toClosedManifold M') p₀ z.2 w))
    rw [hv1, hw1, hv2, hw2]
    rfl
  refine ⟨⟨Γ₀, ?_⟩, ?_⟩
  · exact hsmooth_prod.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  · intro p v w
    change (γ (circle1Sin p.snd)).1 p.fst
        (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p v)
        (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p w) +
      gS1.1 p.snd
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v)
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p w) =
      (γ (circle1Sin p.snd)).1 p.fst
        (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p w)
        (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p v) +
      gS1.1 p.snd
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p w)
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v)
    rw [(γ (circle1Sin p.snd)).2, gS1.2]

theorem prodCircleMetric_apply {k : ℕ} (M' : ClosedManifold k)
    (γ : ℝ → SymTensor k M') (hγ : IsSmoothPath γ) (gS1 : SymTensor 1 circle1)
    (p : ProdCircle.toClosedManifold M') (v w : TangentSpace (𝓡 (k + 1)) p) :
    (prodCircleMetric M' γ hγ gS1).1 p v w =
      (γ (circle1Sin p.snd)).1 p.fst
        (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p v)
        (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p w) +
      gS1.1 p.snd
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v)
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p w) := rfl

theorem prodCircleMetric_mem_Met {k : ℕ} (M' : ClosedManifold k)
    (γ : ℝ → SymTensor k M') (hγ : IsSmoothPath γ) (hγ_met : ∀ t, γ t ∈ Met k M')
    (gS1 : SymTensor 1 circle1) (hgS1 : gS1 ∈ Met 1 circle1) :
    prodCircleMetric M' γ hγ gS1 ∈ Met (k + 1) (ProdCircle.toClosedManifold M') := by
  intro p v hv
  rw [prodCircleMetric_apply]
  have h1_nn : 0 ≤ (γ (circle1Sin p.snd)).1 p.fst
      (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p v)
      (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p v) := by
    by_cases h0 : mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p v = 0
    · simp [h0]
    · exact (hγ_met _ _ _ h0).le
  have h2_nn : 0 ≤ gS1.1 p.snd
      (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v)
      (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v) := by
    by_cases h0 : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v = 0
    · simp [h0]
    · exact (hgS1 _ _ h0).le
  by_cases h1 : mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst p v = 0
  · have h2 : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v ≠ 0 :=
      fun h2 => hv (ProdCircle.mfderiv_fst_snd_injective p h1 h2)
    exact add_pos_of_nonneg_of_pos h1_nn (hgS1 _ _ h2)
  · exact add_pos_of_pos_of_nonneg (hγ_met _ _ _ h1) h2_nn

/-! ### Part 5: Slice plane map `slicePlane`, continuity, and closed embedding -/

/-- Lift of the slice embedding `x ↦ (x, q)` to the tangent plane bundle. -/
noncomputable def slicePlane {k : ℕ} {M' : ClosedManifold k} (q : circle1) (P : Plane k M') :
    Plane (k + 1) (ProdCircle.toClosedManifold M') :=
  ⟨ProdCircle.slice q P.pt,
    P.dir.map (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt).toLinearMap⟩

@[simp]
theorem slicePlane_pt {k : ℕ} {M' : ClosedManifold k} (q : circle1) (P : Plane k M') :
    (slicePlane q P).pt = ProdCircle.slice q P.pt := rfl

private theorem finrank_map_of_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (S : Submodule ℝ V) :
    Module.finrank ℝ (S.map f) = Module.finrank ℝ S := by
  let e : S ≃ₗ[ℝ] S.map f :=
    (LinearEquiv.ofInjective (f.domRestrict S)
      (fun a b hab => Subtype.ext (hf (by simpa using hab)))).trans
    (LinearEquiv.ofEq _ _ (by
      ext w
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩))
  exact e.finrank_eq.symm

private theorem continuous_linMat {N : ℕ} :
    Continuous (linMat : (Eu N →L[ℝ] Eu N) → Matrix (Fin N) (Fin N) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (EuclideanSpace.proj i).continuous.comp
    (ContinuousLinearMap.apply ℝ (Eu N) (EuclideanSpace.single j (1 : ℝ))).continuous

private theorem continuous_matrix_det_av {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  have h : (Matrix.det : Matrix ι ι ℝ → ℝ) =
      fun M => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i := by
    funext M; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  exact (continuous_apply i).comp (continuous_apply (σ i))

theorem slicePlane_finrank {k : ℕ} {M' : ClosedManifold k} (q : circle1) (P : Plane k M') :
    Module.finrank ℝ (slicePlane q P).dir = Module.finrank ℝ P.dir := by
  change Module.finrank ℝ
      (P.dir.map (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt).toLinearMap) =
    Module.finrank ℝ P.dir
  exact finrank_map_of_injective _ (ProdCircle.mfderiv_slice_injective q P.pt) P.dir

theorem slicePlane_joint_injective {k : ℕ} {M' : ClosedManifold k} :
    Function.Injective (fun qp : circle1 × Plane k M' => slicePlane qp.1 qp.2) := by
  rintro ⟨q₁, P₁⟩ ⟨q₂, P₂⟩ h
  have hpt : ProdCircle.slice q₁ P₁.pt = ProdCircle.slice q₂ P₂.pt := congrArg Plane.pt h
  have hq : q₁ = q₂ := congrArg ProdCircle.snd hpt
  have hx : P₁.pt = P₂.pt := congrArg ProdCircle.fst hpt
  subst hq
  rcases P₁ with ⟨x₁, S₁⟩
  rcases P₂ with ⟨x₂, S₂⟩
  dsimp only at hx
  subst hx
  have hdir : S₁.map (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q₁) x₁).toLinearMap =
      S₂.map (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q₁) x₁).toLinearMap :=
    ((Plane.mk.injEq _ _ _ _).mp h).2
  have hS : S₁ = S₂ :=
    Submodule.map_injective_of_injective (ProdCircle.mfderiv_slice_injective q₁ x₁) hdir
  subst hS
  rfl

/-- The matrix trace of the orthogonal projection matrix `linMat W.starProjection` equals
`finrank ℝ W`. -/
private theorem trace_linMat_starProjection_eq_finrank {N : ℕ} (W : Submodule ℝ (Eu N)) :
    (linMat W.starProjection).trace = (Module.finrank ℝ W : ℝ) := by
  have h1 : (linMat W.starProjection).trace = LinearMap.trace ℝ (Eu N) W.starProjection.toLinearMap := by
    let eb := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℝ eb]
    congr 1
  rw [h1]
  let bW := stdOrthonormalBasis ℝ W
  let bO := stdOrthonormalBasis ℝ Wᗮ
  let eS := W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal
  let bb := (bW.toBasis.prod bO.toBasis).map eS
  rw [LinearMap.trace_eq_matrix_trace ℝ bb, Matrix.trace]
  simp only [Fintype.sum_sum_type, Matrix.diag_apply]
  have hW : ∀ i, LinearMap.toMatrix bb bb W.starProjection.toLinearMap (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbb : bb (Sum.inl i) = (bW i : Eu N) := by
      simp only [bb, eS, Module.Basis.map_apply, Module.Basis.prod_apply, OrthonormalBasis.coe_toBasis]
      change (W.subtype.coprod Wᗮ.subtype) (bW i, 0) = ↑(bW i); simp
    rw [hbb]
    change bb.repr (W.starProjection (bW i : Eu N)) (Sum.inl i) = 1
    rw [Submodule.starProjection_eq_self_iff.mpr (bW i).2, ← hbb, bb.repr_self,
      Finsupp.single_eq_same]
  have hO : ∀ j, LinearMap.toMatrix bb bb W.starProjection.toLinearMap (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbb : bb (Sum.inr j) = (bO j : Eu N) := by
      simp only [bb, eS, Module.Basis.map_apply, Module.Basis.prod_apply, OrthonormalBasis.coe_toBasis]
      change (W.subtype.coprod Wᗮ.subtype) (0, bO j) = ↑(bO j); simp
    rw [hbb]
    change bb.repr (W.starProjection (bO j : Eu N)) (Sum.inr j) = 0
    have hzero : W.starProjection (bO j : Eu N) = 0 := by
      have hmem : (bO j : Eu N) - 0 ∈ Wᗮ := by simpa using (bO j).2
      exact Submodule.eq_starProjection_of_mem_orthogonal W.zero_mem hmem
    rw [hzero, map_zero, Finsupp.zero_apply]
  simp [hW, hO]

/-- The set of planes of dimension `≠ m` is Borel measurable (in fact clopen). -/
private theorem measurableSet_finrank_ne {k : ℕ} (M' : ClosedManifold k) (m : ℕ) :
    MeasurableSet {P : Plane k M' | Module.finrank ℝ P.dir ≠ m} := by
  let AM := canonicalAmbient M'
  have htr_cont : Continuous (fun P : Plane k M' => (linMat (AM.e.image P).starProjection).trace) := by
    have hmat : Continuous (fun P : Plane k M' => linMat (AM.e.image P).starProjection) :=
      continuous_linMat.comp (continuous_snd.comp (continuous_planeEmbed AM))
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hmat)
  have htr_eq : ∀ P : Plane k M',
      (linMat (AM.e.image P).starProjection).trace = (Module.finrank ℝ P.dir : ℝ) := by
    intro P
    rw [trace_linMat_starProjection_eq_finrank]
    exact_mod_cast finrank_map_of_injective _ (AM.e.2.2.2 P.pt) P.dir
  have heq_set : {P : Plane k M' | Module.finrank ℝ P.dir ≠ m} =
      (fun P => (linMat (AM.e.image P).starProjection).trace) ⁻¹' {(m : ℝ)}ᶜ := by
    ext P; simp [htr_eq P]
  rw [heq_set]
  exact isClosed_singleton.isOpen_compl.preimage htr_cont |>.measurableSet

private theorem continuousAt_clm_comp_const {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → (F →L[ℝ] G)} {x₀ : X}
    (hf : ContinuousAt f x₀) (L : E →L[ℝ] F) :
    ContinuousAt (fun x => (f x).comp L) x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  have hpos : 0 < ‖L‖ + 1 := by positivity
  filter_upwards [hf (ε / (‖L‖ + 1)) (div_pos hε hpos)] with x hx
  rw [dist_eq_norm] at hx ⊢
  have hsub : (f x).comp L - (f x₀).comp L = (f x - f x₀).comp L := by ext v; simp
  rw [hsub]
  calc ‖(f x - f x₀).comp L‖ ≤ ‖f x - f x₀‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖f x - f x₀‖ * (‖L‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (‖L‖ + 1)) * (‖L‖ + 1) := mul_lt_mul_of_pos_right hx hpos
    _ = ε := div_mul_cancel₀ ε hpos.ne'

private theorem plane_ext_eq {k : ℕ} {M' : ClosedManifold k}
    {p₁ p₂ : M'} {S₁ S₂ : Submodule ℝ (Eu k)}
    (hp : p₁ = p₂) (hS : S₁ = S₂) :
    (⟨p₁, S₁⟩ : Plane k M') = ⟨p₂, S₂⟩ := by
  subst hp; subst hS; rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 600000 in
/-- Joint continuity of `(q, P) ↦ slicePlane q P` on `circle1 × Plane k M'`. -/
theorem continuous_slicePlane_joint {k : ℕ} {M' : ClosedManifold k} :
    Continuous (fun qp : circle1 × Plane k M' => slicePlane qp.1 qp.2) := by
  -- Use the ambient embedding characterization of the topology on `Plane (k + 1) (ProdCircle M')`.
  let A_M := canonicalAmbient M'
  change @Continuous (circle1 × Plane k M') (Plane (k + 1) (ProdCircle.toClosedManifold M')) _
    (⨅ (N : ℕ) (e : EuclideanEmbedding (k + 1) (ProdCircle.toClosedManifold M') N),
      TopologicalSpace.induced
        (fun Q : Plane (k + 1) (ProdCircle.toClosedManifold M') =>
          (e.1 Q.pt, (e.image Q).starProjection)) inferInstance)
    (fun qp => slicePlane qp.1 qp.2)
  refine continuous_iInf_rng.2 fun N => continuous_iInf_rng.2 fun e =>
    continuous_induced_rng.2 ?_
  -- First component: `(q, P) ↦ e.1 (slice q P.pt)` is continuous!
  have hpt : Continuous (fun qp : circle1 × Plane k M' => e.1 (ProdCircle.slice qp.1 qp.2.pt)) := by
    have hPpt : Continuous (Plane.pt (n := k) (M := M')) := continuous_planePt
    have hpair : Continuous (fun qp : circle1 × Plane k M' => ProdCircle.ofProd (qp.2.pt, qp.1)) :=
      ProdCircle.toProdHomeo.symm.continuous.comp
        ((hPpt.comp continuous_snd).prodMk continuous_fst)
    exact e.2.1.continuous.comp hpair
  -- Second component: express `(e.image (slicePlane q P)).starProjection` via the ambient retraction
  -- `A_M.ρ`! For `P ∈ Plane k M'`, let `B(q, x) : Eu A_M.N →L[ℝ] Eu N` be
  -- `fderiv ℝ (fun z => e.1 (slice q (A_M.ρ z))) (A_M.e.1 x)`.
  -- Then `B(q, P.pt)` maps `A_M.e.image P` isomorphically onto `e.image (slicePlane q P)`!
  have hproj : Continuous (fun qp : circle1 × Plane k M' =>
      (e.image (slicePlane qp.1 qp.2)).starProjection) := by
    let F : circle1 × Eu A_M.N → Eu N := fun qz =>
      e.1 (ProdCircle.ofProd (A_M.ρ qz.2, qz.1))
    -- Show `F` is smooth on `circle1 × A_M.U`, so `B(q, x) = fderiv (F (q, ·)) (A_M.e.1 x)` is continuous!
    have hA_mem : ∀ x : M', A_M.e.1 x ∈ A_M.O := fun x =>
      A_M.cutoff_support (subset_tsupport _ (by
        rw [Function.mem_support]
        have h1 : A_M.χ (A_M.e.1 x) = 1 := A_M.cutoff_one _ (A_M.range_subset ⟨x, rfl⟩)
        rw [h1]; exact one_ne_zero))
    have hF_sm : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, Eu A_M.N)) 𝓘(ℝ, Eu N) ∞ F (univ ×ˢ A_M.O) := by
      have hρ_sm : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, Eu A_M.N)) (𝓡 k) ∞
          (fun qz : circle1 × Eu A_M.N => A_M.ρ qz.2) (univ ×ˢ A_M.O) :=
        A_M.smooth.comp contMDiffOn_snd (fun qz hqz => hqz.2)
      have hof : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, Eu A_M.N)) (𝓡 (k + 1)) ∞
          (fun qz : circle1 × Eu A_M.N => ProdCircle.ofProd (A_M.ρ qz.2, qz.1)) (univ ×ˢ A_M.O) :=
        ProdCircle.contMDiff_ofProd.comp_contMDiffOn (hρ_sm.prodMk contMDiffOn_fst)
      exact e.2.1.comp_contMDiffOn hof
    let B : circle1 × M' → (Eu A_M.N →L[ℝ] Eu N) := fun qx =>
      fderiv ℝ (fun z : Eu A_M.N => F (qx.1, z)) (A_M.e.1 qx.2)
    have hB_cont : Continuous B := by
      rw [continuous_iff_continuousAt]
      intro ⟨q₀, x₀⟩
      let c := chartAt (Eu 1) q₀
      let G : Eu 1 × Eu A_M.N → Eu N := fun yz => F (c.symm yz.1, yz.2)
      have hG_sm : ContDiffOn ℝ ∞ G (c.target ×ˢ A_M.O) := by
        have hcs : ContMDiffOn (𝓡 1) (𝓡 1) ∞ c.symm c.target := contMDiffOn_chart_symm
        have hcomp : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, Eu A_M.N)) 𝓘(ℝ, Eu N) ∞ G
            (c.target ×ˢ A_M.O) :=
          hF_sm.comp (hcs.prodMap contMDiffOn_id) fun yz hyz => ⟨mem_univ _, hyz.2⟩
        have hmd' : ContMDiffOn 𝓘(ℝ, Eu 1 × Eu A_M.N) 𝓘(ℝ, Eu N) ∞ G (c.target ×ˢ A_M.O) := by
          rw [contMDiffOn_iff] at hcomp ⊢
          simpa using hcomp
        exact (contMDiffOn_iff_contDiffOn (f := G)).1 hmd'
      have hopen : IsOpen (c.target ×ˢ A_M.O) := c.open_target.prod A_M.isOpen
      have hmem : (c q₀, A_M.e.1 x₀) ∈ c.target ×ˢ A_M.O :=
        ⟨mem_chart_target _ _, hA_mem x₀⟩
      have hG_fderiv : ContinuousAt (fun yz : Eu 1 × Eu A_M.N => fderiv ℝ G yz) (c q₀, A_M.e.1 x₀) :=
        (hG_sm.contDiffAt (hopen.mem_nhds hmem)).continuousAt_fderiv (by simp)
      have hB_eq : ∀ᶠ qx : circle1 × M' in 𝓝 (q₀, x₀),
          B qx = (fderiv ℝ G (c qx.1, A_M.e.1 qx.2)).comp
            (ContinuousLinearMap.inr ℝ (Eu 1) (Eu A_M.N)) := by
        have hq_nhds : ∀ᶠ qx : circle1 × M' in 𝓝 (q₀, x₀), qx.1 ∈ c.source :=
          continuousAt_fst.eventually (c.open_source.mem_nhds (mem_chart_source _ _))
        filter_upwards [hq_nhds] with ⟨q, x⟩ hq
        have hmem_qx : (c q, A_M.e.1 x) ∈ c.target ×ˢ A_M.O :=
          ⟨c.map_source hq, hA_mem x⟩
        have hdG : DifferentiableAt ℝ G (c q, A_M.e.1 x) :=
          (hG_sm.contDiffAt (hopen.mem_nhds hmem_qx)).differentiableAt (by simp)
        have hslice_eq : (fun z : Eu A_M.N => F (q, z)) =
            fun z => G (c q, z) := by
          ext z; simp [G, c.left_inv hq]
        have hcomp_deriv : fderiv ℝ (fun z : Eu A_M.N => G (c q, z)) (A_M.e.1 x) =
            (fderiv ℝ G (c q, A_M.e.1 x)).comp (ContinuousLinearMap.inr ℝ (Eu 1) (Eu A_M.N)) := by
          have hinr : HasFDerivAt (fun z : Eu A_M.N => (c q, z))
              (ContinuousLinearMap.inr ℝ (Eu 1) (Eu A_M.N)) (A_M.e.1 x) := by
            have h := (hasFDerivAt_const (𝕜 := ℝ) (c q) (A_M.e.1 x)).prodMk
              (hasFDerivAt_id (𝕜 := ℝ) (A_M.e.1 x))
            simpa [ContinuousLinearMap.inr] using h
          exact (hdG.hasFDerivAt.comp (A_M.e.1 x) hinr).fderiv
        change fderiv ℝ (fun z => F (q, z)) (A_M.e.1 x) = _
        rw [hslice_eq, hcomp_deriv]
      have hpair_cont : ContinuousAt (fun qx : circle1 × M' => (c qx.1, A_M.e.1 qx.2)) (q₀, x₀) :=
        ((c.continuousOn.continuousAt (c.open_source.mem_nhds (mem_chart_source _ _))).comp
          continuousAt_fst).prodMk (A_M.e.2.1.continuous.continuousAt.comp continuousAt_snd)
      have hG_at : ContinuousAt (fun qx : circle1 × M' => fderiv ℝ G (c qx.1, A_M.e.1 qx.2)) (q₀, x₀) :=
        ContinuousAt.comp (g := fderiv ℝ G) (f := fun qx : circle1 × M' => (c qx.1, A_M.e.1 qx.2))
          hG_fderiv hpair_cont
      have hcomp_cont : ContinuousAt
          (fun qx : circle1 × M' =>
            (fderiv ℝ G (c qx.1, A_M.e.1 qx.2)).comp (ContinuousLinearMap.inr ℝ (Eu 1) (Eu A_M.N)))
          (q₀, x₀) :=
        continuousAt_clm_comp_const hG_at (ContinuousLinearMap.inr ℝ (Eu 1) (Eu A_M.N))
      exact hcomp_cont.congr_of_eventuallyEq hB_eq
    -- Now check that for every `(q, P)`, `B(q, P.pt)` maps `A_M.e.image P` injectively onto
    -- `e.image (slicePlane q P)`, so `(e.image (slicePlane q P)).starProjection` is a continuous
    -- function of `(B(q, P.pt), (A_M.e.image P).starProjection)`!
    have hB_img : ∀ (q : circle1) (P : Plane k M'),
        ((B (q, P.pt)).comp (A_M.e.image P).starProjection).range = e.image (slicePlane q P) := by
      intro q P
      -- Show `B(q, P.pt) (mfderiv A_M.e.1 P.pt v) = mfderiv (e.1 ∘ slice q) P.pt v` for all `v`!
      have hB_chain : ∀ v : TangentSpace (𝓡 k) P.pt,
          B (q, P.pt) (mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P.pt v) =
            mfderiv (𝓡 (k + 1)) (𝓡 N) e.1 (ProdCircle.slice q P.pt)
              (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt v) := by
        intro v
        have hF_slice : ContMDiffAt 𝓘(ℝ, Eu A_M.N) 𝓘(ℝ, Eu N) ∞ (fun z => F (q, z)) (A_M.e.1 P.pt) :=
          (hF_sm.contMDiffAt ((isOpen_univ.prod A_M.isOpen).mem_nhds ⟨mem_univ _, hA_mem P.pt⟩)).comp
            (A_M.e.1 P.pt) (contMDiffAt_const.prodMk contMDiffAt_id)
        have hdF : MDifferentiableAt (𝓡 A_M.N) (𝓡 N) (fun z => F (q, z)) (A_M.e.1 P.pt) :=
          hF_slice.mdifferentiableAt (by simp)
        have hdeM : MDifferentiableAt (𝓡 k) (𝓡 A_M.N) A_M.e.1 P.pt :=
          A_M.e.2.1.mdifferentiable (by simp) P.pt
        have hcomp1 := mfderiv_comp P.pt hdF hdeM
        have heq_fn : (fun z => F (q, z)) ∘ A_M.e.1 = e.1 ∘ ProdCircle.slice q := by
          ext x; simp [F, A_M.retract x, ProdCircle.slice, ProdCircle.ofProd]
        rw [heq_fn] at hcomp1
        have hde : MDifferentiableAt (𝓡 (k + 1)) (𝓡 N) e.1 (ProdCircle.slice q P.pt) :=
          e.2.1.mdifferentiable (by simp) _
        have hds : MDifferentiableAt (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt :=
          (ProdCircle.contMDiff_slice q).mdifferentiable (by simp) P.pt
        rw [mfderiv_comp P.pt hde hds] at hcomp1
        have hmfB : mfderiv (𝓡 A_M.N) (𝓡 N) (fun z => F (q, z)) (A_M.e.1 P.pt) = B (q, P.pt) :=
          mfderiv_eq_fderiv
        rw [hmfB] at hcomp1
        exact (congrArg (fun L : TangentSpace (𝓡 k) P.pt →L[ℝ] Eu N => L v) hcomp1).symm
      ext w
      constructor
      · rintro ⟨u, rfl⟩
        have hmem : (A_M.e.image P).starProjection u ∈ A_M.e.image P :=
          Submodule.starProjection_apply_mem _ u
        rcases hmem with ⟨v, hv, hveq⟩
        change B (q, P.pt) ((A_M.e.image P).starProjection u) ∈ e.image (slicePlane q P)
        rw [← hveq]
        have h1 : B (q, P.pt) (mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P.pt v) =
            mfderiv (𝓡 (k + 1)) (𝓡 N) e.1 (ProdCircle.slice q P.pt)
              (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt v) := hB_chain v
        change B (q, P.pt) (mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P.pt v) ∈ e.image (slicePlane q P)
        rw [h1]
        dsimp only [EuclideanEmbedding.image, slicePlane]
        exact ⟨mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt v,
          Submodule.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩
      · dsimp only [EuclideanEmbedding.image, slicePlane]
        rintro ⟨w', hw', rfl⟩
        rcases Submodule.mem_map.mp hw' with ⟨v, hv, rfl⟩
        refine ⟨mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P.pt v, ?_⟩
        have hfix : (A_M.e.image P).starProjection (mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P.pt v) =
            mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P.pt v :=
          Submodule.starProjection_eq_self_iff.mpr ⟨v, hv, rfl⟩
        change B (q, P.pt) ((A_M.e.image P).starProjection (mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P.pt v)) =
          mfderiv (𝓡 (k + 1)) (𝓡 N) e.1 (ProdCircle.slice q P.pt)
            (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt v)
        rw [hfix, hB_chain v]
    -- Show `Q ↦ ((B (q, P.pt)).comp (A_M.e.image P).starProjection).range.starProjection` is continuous
    -- at every `(q₀, P₀)` by picking an orthonormal basis of `A_M.e.image P₀` and applying our
    -- `gram` inverse trick!
    rw [continuous_iff_continuousAt]
    intro ⟨q₀, P₀⟩
    let d := Module.finrank ℝ (A_M.e.image P₀)
    let b : OrthonormalBasis (Fin d) ℝ (A_M.e.image P₀) := stdOrthonormalBasis ℝ (A_M.e.image P₀)
    -- Map `Eu d →L[ℝ] Eu N` defined continuously near `(q₀, P₀)` by
    -- `T(q, P)(u) = B(q, P.pt) ((A_M.e.image P).starProjection (∑ i, u i • b i))`!
    let Vmap : Eu d →L[ℝ] Eu A_M.N :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u => ∑ i : Fin d, u.ofLp i • (b i : Eu A_M.N)
          map_add' := fun u v => by
            simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    let T : circle1 × Plane k M' → (Eu d →L[ℝ] Eu N) := fun qp =>
      (B (qp.1, qp.2.pt)).comp ((A_M.e.image qp.2).starProjection.comp Vmap)
    have hT_cont : Continuous T := by
      have hB' : Continuous (fun qp : circle1 × Plane k M' => B (qp.1, qp.2.pt)) :=
        hB_cont.comp (continuous_fst.prodMk (continuous_planePt.comp continuous_snd))
      have hP' : Continuous (fun qp : circle1 × Plane k M' => (A_M.e.image qp.2).starProjection) :=
        continuous_snd.comp ((continuous_planeEmbed A_M).comp continuous_snd)
      exact hB'.clm_comp (hP'.clm_comp continuous_const)
    -- At `(q₀, P₀)`, `T (q₀, P₀)` is injective!
    have hT0_inj : Function.Injective (T (q₀, P₀)) := by
      intro u₁ u₂ hu
      have hsub : T (q₀, P₀) (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
      have hV_mem : Vmap (u₁ - u₂) ∈ A_M.e.image P₀ := by
        change (∑ i : Fin d, (u₁ - u₂).ofLp i • (b i : Eu A_M.N)) ∈ A_M.e.image P₀
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
      have hfix : (A_M.e.image P₀).starProjection (Vmap (u₁ - u₂)) = Vmap (u₁ - u₂) :=
        Submodule.starProjection_eq_self_iff.mpr hV_mem
      rcases hV_mem with ⟨v, hv, hveq⟩
      have hB0 : B (q₀, P₀.pt) (mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P₀.pt v) = 0 := by
        have h1 : B (q₀, P₀.pt) ((A_M.e.image P₀).starProjection (Vmap (u₁ - u₂))) = 0 := hsub
        rwa [hfix, ← hveq] at h1
      -- Use injectivity of `e` and `slice`!
      have hB_chain : B (q₀, P₀.pt) (mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 P₀.pt v) =
          mfderiv (𝓡 (k + 1)) (𝓡 N) e.1 (ProdCircle.slice q₀ P₀.pt)
            (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q₀) P₀.pt v) := by
        have hF_slice : ContMDiffAt 𝓘(ℝ, Eu A_M.N) 𝓘(ℝ, Eu N) ∞ (fun z => F (q₀, z)) (A_M.e.1 P₀.pt) :=
          (hF_sm.contMDiffAt ((isOpen_univ.prod A_M.isOpen).mem_nhds ⟨mem_univ _, hA_mem P₀.pt⟩)).comp
            (A_M.e.1 P₀.pt) (contMDiffAt_const.prodMk contMDiffAt_id)
        have hcomp1 := mfderiv_comp P₀.pt (hF_slice.mdifferentiableAt (by simp))
          (A_M.e.2.1.mdifferentiable (by simp) P₀.pt)
        have heq_fn : (fun z => F (q₀, z)) ∘ A_M.e.1 = e.1 ∘ ProdCircle.slice q₀ := by
          ext x; simp [F, A_M.retract x, ProdCircle.slice, ProdCircle.ofProd]
        rw [heq_fn, mfderiv_comp P₀.pt (e.2.1.mdifferentiable (by simp) _)
          ((ProdCircle.contMDiff_slice q₀).mdifferentiable (by simp) P₀.pt)] at hcomp1
        have hmfB : mfderiv (𝓡 A_M.N) (𝓡 N) (fun z => F (q₀, z)) (A_M.e.1 P₀.pt) = B (q₀, P₀.pt) :=
          mfderiv_eq_fderiv
        rw [hmfB] at hcomp1
        exact (congrArg (fun L : Eu k →L[ℝ] Eu N => L v) hcomp1).symm
      rw [hB_chain] at hB0
      have hv0 : v = 0 := by
        have h1 : mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q₀) P₀.pt v = 0 :=
          e.2.2.2 (ProdCircle.slice q₀ P₀.pt) (hB0.trans (map_zero _).symm)
        exact ProdCircle.mfderiv_slice_injective q₀ P₀.pt (h1.trans (map_zero _).symm)
      have hV0 : Vmap (u₁ - u₂) = 0 := by
        rw [← hveq, hv0]; exact map_zero _
      have hlin := b.toBasis.linearIndependent
      have hcoef : ∀ i : Fin d, (u₁ - u₂).ofLp i = 0 := by
        have hsum0 : ∑ i : Fin d, (u₁ - u₂).ofLp i • b i = 0 := Subtype.ext (by
          simpa [Vmap] using hV0)
        exact fun i => Fintype.linearIndependent_iff.mp hlin _ hsum0 i
      exact sub_eq_zero.mp (by ext i; exact hcoef i)
    -- Near `(q₀, P₀)`, `finrank (A_M.e.image P) = d` and `T (q, P)` is injective!
    have hGram0 : IsUnit ((T (q₀, P₀)).adjoint.comp (T (q₀, P₀))) := by
      rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
      change ((T (q₀, P₀)).adjoint.comp (T (q₀, P₀))).ker = ⊥
      rw [ContinuousLinearMap.ker_adjoint_comp_self]
      exact LinearMap.ker_eq_bot.mpr hT0_inj
    have hGram_cont : Continuous (fun qp => (T qp).adjoint.comp (T qp)) :=
      (ContinuousLinearMap.adjoint.continuous.comp hT_cont).clm_comp hT_cont
    have hT_inj_nhds : ∀ᶠ qp in 𝓝 (q₀, P₀), IsUnit ((T qp).adjoint.comp (T qp)) :=
      hGram_cont.continuousAt (Units.isOpen.mem_nhds hGram0)
    have hfin_nhds : ∀ᶠ qp : circle1 × Plane k M' in 𝓝 (q₀, P₀),
        Module.finrank ℝ (A_M.e.image qp.2) = d := by
      have hmat_cont : Continuous (fun qp : circle1 × Plane k M' =>
          linMat (A_M.e.image qp.2).starProjection) :=
        continuous_linMat.comp (continuous_snd.comp ((continuous_planeEmbed A_M).comp continuous_snd))
      have htr_cont : Continuous (fun qp : circle1 × Plane k M' =>
          (linMat (A_M.e.image qp.2).starProjection).trace) :=
        continuous_finset_sum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hmat_cont)
      have hball : ∀ᶠ qp in 𝓝 (q₀, P₀),
          |(linMat (A_M.e.image qp.2).starProjection).trace -
            (linMat (A_M.e.image P₀).starProjection).trace| < 1 / 2 :=
        htr_cont.continuousAt (Metric.ball_mem_nhds _ (by norm_num))
      filter_upwards [hball] with qp hqp
      rw [trace_linMat_starProjection_eq_finrank, trace_linMat_starProjection_eq_finrank] at hqp
      have hnat : |(Module.finrank ℝ (A_M.e.image qp.2) : ℝ) - (d : ℝ)| < 1 / 2 := hqp
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (Module.finrank ℝ (A_M.e.image qp.2) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)] at hnat; linarith
      · have : (d : ℝ) + 1 ≤ (Module.finrank ℝ (A_M.e.image qp.2) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)] at hnat; linarith
    -- Construct the continuous projection formula `T qp ∘ (T qp^* ∘ T qp)⁻¹ ∘ T qp^*`
    obtain ⟨u₀, hu₀⟩ := hGram0
    have hinv_cont : ContinuousAt (fun qp => Ring.inverse ((T qp).adjoint.comp (T qp))) (q₀, P₀) := by
      have h1 : ContinuousAt (Ring.inverse : (Eu d →L[ℝ] Eu d) → (Eu d →L[ℝ] Eu d))
          ((T (q₀, P₀)).adjoint.comp (T (q₀, P₀))) := by
        rw [← hu₀]; exact NormedRing.inverse_continuousAt u₀
      exact h1.comp (f := fun qp => (T qp).adjoint.comp (T qp)) hGram_cont.continuousAt
    have hformula_cont : ContinuousAt
        (fun qp => ((T qp).comp (Ring.inverse ((T qp).adjoint.comp (T qp)))).comp (T qp).adjoint)
        (q₀, P₀) :=
      (hT_cont.continuousAt.clm_comp hinv_cont).clm_comp
        (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hT_cont.continuousAt)
    refine hformula_cont.congr ?_
    filter_upwards [hT_inj_nhds, hfin_nhds] with qp hunit hfin
    obtain ⟨u, hu⟩ := hunit
    have hright : (T qp).adjoint.comp ((T qp).comp (Ring.inverse ((T qp).adjoint.comp (T qp)))) =
        ContinuousLinearMap.id ℝ (Eu d) := by
      change ((T qp).adjoint.comp (T qp)) * Ring.inverse ((T qp).adjoint.comp (T qp)) = 1
      rw [← hu, Ring.inverse_unit]
      exact congrArg (fun w : (Eu d →L[ℝ] Eu d)ˣ => (w : Eu d →L[ℝ] Eu d)) (mul_inv_cancel u)
    have hproj_T : (T qp).range.starProjection =
        ((T qp).comp (Ring.inverse ((T qp).adjoint.comp (T qp)))).comp (T qp).adjoint := by
      apply ContinuousLinearMap.ext
      intro v
      have hmem : T qp (Ring.inverse ((T qp).adjoint.comp (T qp)) ((T qp).adjoint v)) ∈ (T qp).range :=
        ⟨_, rfl⟩
      have horth : v - T qp (Ring.inverse ((T qp).adjoint.comp (T qp)) ((T qp).adjoint v)) ∈ (T qp).rangeᗮ := by
        rw [ContinuousLinearMap.orthogonal_range]
        change (T qp).adjoint (v - T qp (Ring.inverse ((T qp).adjoint.comp (T qp)) ((T qp).adjoint v))) = 0
        have hv : (T qp).adjoint (T qp (Ring.inverse ((T qp).adjoint.comp (T qp)) ((T qp).adjoint v))) =
            (T qp).adjoint v :=
          congrArg (fun L : Eu d →L[ℝ] Eu d => L ((T qp).adjoint v)) hright
        rw [map_sub, hv, sub_self]
      exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
    -- Show `(T qp).range = e.image (slicePlane qp.1 qp.2)` by inclusion + equal `finrank`!
    have hT_le : (T qp).range ≤ e.image (slicePlane qp.1 qp.2) := by
      rw [← hB_img qp.1 qp.2]
      rintro w ⟨x, rfl⟩
      exact ⟨Vmap x, rfl⟩
    have hT_inj : Function.Injective (T qp) := by
      have hker : ((T qp).adjoint.comp (T qp)).ker = ⊥ := by
        rw [← LinearMap.isUnit_iff_ker_eq_bot, ← ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]
        exact ⟨u, hu⟩
      rw [ContinuousLinearMap.ker_adjoint_comp_self] at hker
      exact LinearMap.ker_eq_bot.mp hker
    have hfin_T : Module.finrank ℝ (T qp).range = d := by
      rw [LinearMap.finrank_range_of_inj hT_inj, finrank_euclideanSpace_fin]
    have hfin_img : Module.finrank ℝ (e.image (slicePlane qp.1 qp.2)) = d := by
      have h1 : Module.finrank ℝ (e.image (slicePlane qp.1 qp.2)) =
          Module.finrank ℝ (slicePlane qp.1 qp.2).dir :=
        finrank_map_of_injective _ (e.2.2.2 _) _
      have h2 : Module.finrank ℝ (A_M.e.image qp.2) = Module.finrank ℝ qp.2.dir :=
        finrank_map_of_injective _ (A_M.e.2.2.2 _) _
      rw [h1, slicePlane_finrank, ← h2, hfin]
    have hrange_eq : (T qp).range = e.image (slicePlane qp.1 qp.2) :=
      Submodule.eq_of_le_of_finrank_eq hT_le (by rw [hfin_T, hfin_img])
    rw [← hrange_eq, hproj_T]
  exact hpt.prodMk hproj

theorem isClosedEmbedding_slicePlane_joint {k : ℕ} {M' : ClosedManifold k} :
    Topology.IsClosedEmbedding (fun qp : circle1 × Plane k M' => slicePlane qp.1 qp.2) :=
  continuous_slicePlane_joint.isClosedEmbedding slicePlane_joint_injective

theorem isClosedEmbedding_slicePlane {k : ℕ} {M' : ClosedManifold k} (q : circle1) :
    Topology.IsClosedEmbedding (slicePlane (M' := M') q) :=
  isClosedEmbedding_slicePlane_joint.comp
    (Continuous.isClosedEmbedding (continuous_const.prodMk continuous_id) fun _ _ h =>
      congrArg Prod.snd h)

/-! ### Part 6: `areaDensity`, `pieceVarifold`, and `planeJacobian` along slices -/

/-- Pullback of the metric `G` along `slice q` equals `γ (circle1Sin q)` on `M'`. -/
theorem areaDensity_prodCircle_slice {k m : ℕ} {M' : ClosedManifold k}
    (γ : ℝ → SymTensor k M') (hγ : IsSmoothPath γ) (gS1 : SymTensor 1 circle1)
    (q : circle1) (F : Eu m → M') {y : Eu m}
    (hF : MDifferentiableAt (𝓡 m) (𝓡 k) F y) :
    areaDensity (prodCircleMetric M' γ hγ gS1) (ProdCircle.slice q ∘ F) y =
      areaDensity (γ (circle1Sin q)) F y := by
  unfold areaDensity gram
  congr 2
  ext i j
  have hds : MDifferentiableAt (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) (F y) :=
    (ProdCircle.contMDiff_slice q).mdifferentiable (by simp) (F y)
  have hcomp : mfderiv (𝓡 m) (𝓡 (k + 1)) (ProdCircle.slice q ∘ F) y =
      (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) (F y)).comp
        (mfderiv (𝓡 m) (𝓡 k) F y) :=
    mfderiv_comp y hds hF
  let ei : Fin m → TangentSpace (𝓡 m) y := fun r => EuclideanSpace.single r 1
  change (prodCircleMetric M' γ hγ gS1).1 (ProdCircle.slice q (F y))
      (mfderiv (𝓡 m) (𝓡 (k + 1)) (ProdCircle.slice q ∘ F) y (ei i))
      (mfderiv (𝓡 m) (𝓡 (k + 1)) (ProdCircle.slice q ∘ F) y (ei j)) =
    (γ (circle1Sin q)).1 (F y)
      (mfderiv (𝓡 m) (𝓡 k) F y (ei i))
      (mfderiv (𝓡 m) (𝓡 k) F y (ei j))
  rw [hcomp, prodCircleMetric_apply]
  simp only [ContinuousLinearMap.comp_apply, ProdCircle.mfderiv_fst_comp_slice,
    ProdCircle.mfderiv_snd_comp_slice, map_zero, zero_apply, add_zero]
  rfl

/-- Pushing forward a `pieceVarifold` on `M'` along `slice q` gives the corresponding
`pieceVarifold` on `ProdCircle M'`. -/
theorem map_slicePlane_pieceVarifold {k m : ℕ} {M' : ClosedManifold k}
    (γ : ℝ → SymTensor k M') (hγ : IsSmoothPath γ) (gS1 : SymTensor 1 circle1)
    (q : circle1) {F : Eu m → M'} {K : Set (Eu m)}
    (hK : IsCompact K) (hInjOn : InjOn F K)
    (hO : ∃ O, IsOpen O ∧ K ⊆ O ∧ ContMDiffOn (𝓡 m) (𝓡 k) 1 F O ∧
      ∀ y ∈ K, Function.Injective (mfderiv (𝓡 m) (𝓡 k) F y)) :
    (pieceVarifold (γ (circle1Sin q)) F K).map (slicePlane q) =
      pieceVarifold (prodCircleMetric M' γ hγ gS1) (ProdCircle.slice q ∘ F) K := by
  rcases hO with ⟨O, hO_open, hKO, hC1, hInj⟩
  have hF_diff : ∀ y ∈ K, MDifferentiableAt (𝓡 m) (𝓡 k) F y := fun y hy =>
    (hC1.contMDiffAt (hO_open.mem_nhds (hKO hy))).mdifferentiableAt (by simp)
  have hF_cont : ContinuousOn F K := (hC1.continuousOn).mono hKO
  have hpiece : IsC1Piece m M' F K :=
    ⟨hK.measurableSet, (hK.image_of_continuousOn hF_cont).isClosed.measurableSet, hInjOn,
      O, hO_open, by rwa [hK.isClosed.closure_eq], by rwa [hK.isClosed.closure_eq], hC1,
      by rwa [hK.isClosed.closure_eq]⟩
  have htp_cont : ContinuousOn (tangentPlaneMap F) K := hpiece.continuousOn_tangentPlaneMap
  have hmeas_s : Measurable (slicePlane (M' := M') q) :=
    (isClosedEmbedding_slicePlane q).continuous.measurable
  let μ : Measure (Eu m) :=
    (volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity (γ (circle1Sin q)) F y)
  have hμ_compl : μ Kᶜ = 0 := by
    rw [withDensity_apply _ hK.measurableSet.compl,
      Measure.restrict_restrict hK.measurableSet.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have hμ_ae : ∀ᵐ y ∂μ, y ∈ K := by
    rw [ae_iff]; exact hμ_compl
  have hμ_restr : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem hμ_ae
  have htp_aem : AEMeasurable (tangentPlaneMap F) μ := by
    rw [← hμ_restr]
    exact htp_cont.aemeasurable hK.measurableSet
  have hG_eq : ∀ y ∈ K, areaDensity (prodCircleMetric M' γ hγ gS1) (ProdCircle.slice q ∘ F) y =
      areaDensity (γ (circle1Sin q)) F y := fun y hy =>
    areaDensity_prodCircle_slice γ hγ gS1 q F (hF_diff y hy)
  have hμ_eq :
      (volume.restrict K).withDensity (fun y => ENNReal.ofReal
        (areaDensity (prodCircleMetric M' γ hγ gS1) (ProdCircle.slice q ∘ F) y)) = μ := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [hG_eq y hy]
  have hcomp_ae : (fun y => slicePlane q (tangentPlaneMap F y)) =ᵐ[μ]
      tangentPlaneMap (ProdCircle.slice q ∘ F) := by
    filter_upwards [hμ_ae] with y hy
    have hds : MDifferentiableAt (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) (F y) :=
      (ProdCircle.contMDiff_slice q).mdifferentiable (by simp) (F y)
    have hcomp := mfderiv_comp y hds (hF_diff y hy)
    show (⟨ProdCircle.slice q (F y),
      (mfderiv (𝓡 m) (𝓡 k) F y).range.map
        (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) (F y)).toLinearMap⟩ :
        Plane (k + 1) (ProdCircle.toClosedManifold M')) =
      ⟨ProdCircle.slice q (F y), (mfderiv (𝓡 m) (𝓡 (k + 1)) (ProdCircle.slice q ∘ F) y).range⟩
    congr 1
    rw [hcomp]
    ext w
    simp [LinearMap.mem_range, Submodule.mem_map]
  unfold pieceVarifold
  rw [hμ_eq]
  change (μ.map (tangentPlaneMap F)).map (slicePlane q) = μ.map (tangentPlaneMap (ProdCircle.slice q ∘ F))
  rw [AEMeasurable.map_map_of_aemeasurable hmeas_s.aemeasurable htp_aem]
  exact Measure.map_congr hcomp_ae

/-! ### Part 7: Stationarity on locally-constant slices and slice projection -/

set_option maxHeartbeats 600000 in
/-- Exact stationarity of `(slicePlane q)_# V` in `(ProdCircle M', G)` whenever `γ` is constant
equal to `s₀` on a neighbourhood of `circle1Sin q` and `V` is stationary in `(M', s₀)` over `U`. -/
theorem isStationaryIn_prodCircle_slice {k m : ℕ} {M' : ClosedManifold k}
    (γ : ℝ → SymTensor k M') (hγ : IsSmoothPath γ) (hγ_met : ∀ t, γ t ∈ Met k M')
    (gS1 : SymTensor 1 circle1) (hgS1 : gS1 ∈ Met 1 circle1)
    (q : circle1) (s₀ : SymTensor k M') (hs₀ : s₀ ∈ Met k M')
    (δ : ℝ) (hδ : 0 < δ) (hγ_loc : ∀ t : ℝ, |t - circle1Sin q| < δ → γ t = s₀)
    (U : Set M') (V : Measure (Plane k M')) (hVm : IsMVarifold m V)
    (hstat : IsStationaryIn s₀ U V) :
    IsStationaryIn (prodCircleMetric M' γ hγ gS1) (ProdCircle.fst ⁻¹' U)
      (V.map (slicePlane q)) := by
  let G := prodCircleMetric M' γ hγ gS1
  have hG_met : G ∈ Met (k + 1) (ProdCircle.toClosedManifold M') :=
    prodCircleMetric_mem_Met M' γ hγ hγ_met gS1 hgS1
  have hγq : γ (circle1Sin q) = s₀ := hγ_loc (circle1Sin q) (by simpa using hδ)
  intro Ψ K hΨ hΨ0 hK hKU hΨout
  -- Restrict `Ψ` to a smooth variation `Φ : ℝ × M' → M'` supported in `ProdCircle.fst '' K ⊆ U`.
  let Φ : ℝ × M' → M' := fun ux => (Ψ (ux.1, ProdCircle.slice q ux.2)).fst
  have hΦ_sm : ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞ Φ :=
    ProdCircle.contMDiff_fst.comp
      (hΨ.comp (contMDiff_fst.prodMk ((ProdCircle.contMDiff_slice q).comp contMDiff_snd)))
  have hΦ0 : ∀ x, Φ (0, x) = x := fun x => by
    change (Ψ (0, ProdCircle.slice q x)).fst = x
    rw [hΨ0 (ProdCircle.slice q x)]
    rfl
  have hK_fst : IsCompact (ProdCircle.fst '' K) :=
    hK.image ProdCircle.contMDiff_fst.continuous
  have hK_fst_sub : ProdCircle.fst '' K ⊆ U := by
    rintro x ⟨p, hp, rfl⟩; exact hKU hp
  have hΦ_out : ∀ u x, x ∉ ProdCircle.fst '' K → Φ (u, x) = x := by
    intro u x hx
    have hnot : ProdCircle.slice q x ∉ K := fun hmem => hx ⟨ProdCircle.slice q x, hmem, rfl⟩
    have h1 := hΨout u (ProdCircle.slice q x) hnot
    change (Ψ (u, ProdCircle.slice q x)).fst = x
    rw [h1]
    rfl
  -- Apply `planeJacobian_C2_expansion` to `(G, Ψ)` and `(s₀, Φ)`.
  obtain ⟨_, _, J₁G, _, _, _, hJ₁G_cont, _, hExpG⟩ :=
    planeJacobian_C2_expansion G hG_met Ψ hΨ hΨ0
  obtain ⟨_, _, J₁s, _, _, _, hJ₁s_cont, _, hExps⟩ :=
    planeJacobian_C2_expansion s₀ hs₀ Φ hΦ_sm hΦ0
  have hVp_fin : (V.map (slicePlane q)) univ ≠ ⊤ := by
    rw [Measure.map_apply (isClosedEmbedding_slicePlane q).continuous.measurable MeasurableSet.univ]
    simpa using hVm.1
  have hderivG := (hExpG (V.map (slicePlane q)) hVp_fin).1
  have hderivs := (hExps V hVm.1).1
  have hstat_s := hstat Φ (ProdCircle.fst '' K) hΦ_sm hΦ0 hK_fst hK_fst_sub hΦ_out
  have hint_s0 : ∫ P, J₁s P ∂V = 0 := hderivs.unique hstat_s
  -- Show `J₁G (slicePlane q P) = J₁s P` for EVERY `P : Plane k M'`!
  have hJ₁_eq : ∀ P : Plane k M', J₁G (slicePlane q P) = J₁s P := by
    intro P
    have hdiracG : HasDerivAt (fun u => planeJacobian G (fun p => Ψ (u, p)) (slicePlane q P))
        (J₁G (slicePlane q P)) 0 := by
      have h1 := (hExpG (Measure.dirac (slicePlane q P)) (by simp)).1
      simpa only [integral_dirac] using h1
    have hdiracs : HasDerivAt (fun u => planeJacobian s₀ (fun x => Φ (u, x)) P) (J₁s P) 0 := by
      have h1 := (hExps (Measure.dirac P) (by simp)).1
      simpa only [integral_dirac] using h1
    -- Prove `HasDerivAt (fun u => planeJacobian G (Ψ u) (slicePlane q P)) (J₁s P) 0` directly!
    -- Let `d = finrank P.dir`, `b` be a basis of `P.dir`, and `v_i = b i`.
    let b := Module.finBasis ℝ P.dir
    let d := Module.finrank ℝ P.dir
    let v : Fin d → TangentSpace (𝓡 k) P.pt := fun i => (b i).1
    let L_sl := mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt
    let vp : Fin d → TangentSpace (𝓡 (k + 1)) (ProdCircle.slice q P.pt) := fun i => L_sl (v i)
    -- `vp` is a basis of `(slicePlane q P).dir`!
    let e_dir : P.dir ≃ₗ[ℝ] (slicePlane q P).dir :=
      LinearEquiv.ofInjective (L_sl.toLinearMap.domRestrict P.dir)
        (fun a b hab => Subtype.ext (ProdCircle.mfderiv_slice_injective q P.pt (by simpa using hab)))
      |>.trans (LinearEquiv.ofEq _ _ (by
        ext w
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, slicePlane, Submodule.mem_map]
        constructor
        · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩))
    let bp : Module.Basis (Fin d) ℝ (slicePlane q P).dir := b.map e_dir
    have hbp_apply : ∀ i : Fin d, (bp i).1 = vp i := fun i => rfl
    -- Rewrite `planeJacobian G (Ψ u) (slicePlane q P)` using the basis `bp`!
    let ψ₂ : ℝ × M' → circle1 := fun ux => (Ψ (ux.1, ProdCircle.slice q ux.2)).snd
    have hψ₂_sm : ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 1) ∞ ψ₂ :=
      ProdCircle.contMDiff_snd.comp
        (hΨ.comp (contMDiff_fst.prodMk ((ProdCircle.contMDiff_slice q).comp contMDiff_snd)))
    -- Near `u = 0`, `|circle1Sin (ψ₂ (u, P.pt)) - circle1Sin q| < δ`, so `γ (...) = s₀`!
    have hloc_u : ∀ᶠ u : ℝ in 𝓝 0, γ (circle1Sin (ψ₂ (u, P.pt))) = s₀ := by
      have hcont : Continuous (fun u : ℝ => circle1Sin (ψ₂ (u, P.pt))) :=
        contMDiff_circle1Sin.continuous.comp
          (hψ₂_sm.continuous.comp (continuous_id.prodMk continuous_const))
      have h0 : circle1Sin (ψ₂ (0, P.pt)) = circle1Sin q := by
        change circle1Sin (Ψ (0, ProdCircle.slice q P.pt)).snd = circle1Sin q
        rw [hΨ0 (ProdCircle.slice q P.pt)]
        rfl
      have hnhds : ∀ᶠ u : ℝ in 𝓝 0, |circle1Sin (ψ₂ (u, P.pt)) - circle1Sin q| < δ := by
        have h1 : ∀ᶠ u : ℝ in 𝓝 0, circle1Sin (ψ₂ (u, P.pt)) ∈ Metric.ball (circle1Sin q) δ := by
          have := hcont.continuousAt (x := 0) (Metric.ball_mem_nhds (circle1Sin (ψ₂ (0, P.pt))) hδ)
          rwa [h0] at this
        filter_upwards [h1] with u hu
        simpa [Metric.mem_ball, Real.dist_eq] using hu
      filter_upwards [hnhds] with u hu using hγ_loc _ hu
    -- Define the two Gram matrices `A(u)` (for `G, Ψ`) and `B(u)` (for `s₀, Φ`), and the
    -- vertical correction `C(u)` (for `gS1, ψ₂`), so `A(u) = B(u) + C(u)` near `u = 0`!
    let Bmat : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u =>
      gram s₀ (Φ (u, P.pt)) fun i => mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt (v i)
    let Cmat : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u =>
      gram gS1 (ψ₂ (u, P.pt)) fun i => mfderiv (𝓡 k) (𝓡 1) (fun x => ψ₂ (u, x)) P.pt (v i)
    let Amat : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u =>
      gram G (Ψ (u, ProdCircle.slice q P.pt)) fun i =>
        mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice q P.pt) (vp i)
    have hA_eq_BC : ∀ᶠ u : ℝ in 𝓝 0, Amat u = Bmat u + Cmat u := by
      filter_upwards [hloc_u] with u hu
      ext i j
      simp only [Amat, Bmat, Cmat, gram, Matrix.add_apply, Matrix.of_apply]
      change (prodCircleMetric M' γ hγ gS1).1 (Ψ (u, ProdCircle.slice q P.pt))
          (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice q P.pt) (vp i))
          (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice q P.pt) (vp j)) =
        s₀.1 (Φ (u, P.pt)) _ _ + gS1.1 (ψ₂ (u, P.pt)) _ _
      rw [prodCircleMetric_apply]
      have hu' : γ (circle1Sin (Ψ (u, ProdCircle.slice q P.pt)).snd) = s₀ := hu
      rw [hu']
      -- Use chain rule `mfderiv fst ∘ mfderiv (Ψ u) ∘ mfderiv (slice q) = mfderiv (Φ u)`
      -- and `mfderiv snd ∘ mfderiv (Ψ u) ∘ mfderiv (slice q) = mfderiv (ψ₂ u)`!
      have hdΨ : MDifferentiableAt (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice q P.pt) :=
        (hΨ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
      have hdsl : MDifferentiableAt (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt :=
        (ProdCircle.contMDiff_slice q).mdifferentiable (by simp) P.pt
      have hd1 : MDifferentiableAt (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst (Ψ (u, ProdCircle.slice q P.pt)) :=
        ProdCircle.contMDiff_fst.mdifferentiable (by simp) _
      have hd2 : MDifferentiableAt (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd (Ψ (u, ProdCircle.slice q P.pt)) :=
        ProdCircle.contMDiff_snd.mdifferentiable (by simp) _
      have hchain1 : ∀ r : Fin d,
          mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst (Ψ (u, ProdCircle.slice q P.pt))
            (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice q P.pt) (vp r)) =
          mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt (v r) := by
        intro r
        have hc1 := mfderiv_comp (ProdCircle.slice q P.pt) hd1 hdΨ
        have hc2 := mfderiv_comp P.pt (hd1.comp (ProdCircle.slice q P.pt) hdΨ) hdsl
        have heq : (fun x => Φ (u, x)) = (ProdCircle.fst ∘ fun p => Ψ (u, p)) ∘ ProdCircle.slice q := rfl
        rw [heq, hc2, hc1]
        rfl
      have hchain2 : ∀ r : Fin d,
          mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd (Ψ (u, ProdCircle.slice q P.pt))
            (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice q P.pt) (vp r)) =
          mfderiv (𝓡 k) (𝓡 1) (fun x => ψ₂ (u, x)) P.pt (v r) := by
        intro r
        have hc1 := mfderiv_comp (ProdCircle.slice q P.pt) hd2 hdΨ
        have hc2 := mfderiv_comp P.pt (hd2.comp (ProdCircle.slice q P.pt) hdΨ) hdsl
        have heq : (fun x => ψ₂ (u, x)) = (ProdCircle.snd ∘ fun p => Ψ (u, p)) ∘ ProdCircle.slice q := rfl
        rw [heq, hc2, hc1]
        rfl
      rw [hchain1 i, hchain1 j, hchain2 i, hchain2 j]
    -- At `u = 0`, `Amat 0 = Bmat 0` and `Bmat 0` has positive determinant!
    have hB0_pos : 0 < (Bmat 0).det := by
      have hΦ0_deriv : mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (0, x)) P.pt =
          ContinuousLinearMap.id ℝ (TangentSpace (𝓡 k) P.pt) := by
        have heq : (fun x => Φ (0, x)) = id := funext hΦ0
        rw [heq, mfderiv_id]
      have hB0_eq : Bmat 0 = gram s₀ P.pt v := by
        ext i j
        have h0 : Φ (0, P.pt) = P.pt := hΦ0 P.pt
        simp only [Bmat, gram, Matrix.of_apply, hΦ0_deriv, ContinuousLinearMap.id_apply]
        rw [h0]
        rfl
      rw [hB0_eq]
      exact det_gram_pos hs₀ P.pt (by
        have hli := b.linearIndependent
        exact hli.map' P.dir.subtype (Submodule.ker_subtype P.dir))
    -- Express `planeJacobian G (Ψ u) (slicePlane q P)` as `√((Amat u).det / (Bmat 0).det)`
    -- and `planeJacobian s₀ (Φ u) P` as `√((Bmat u).det / (Bmat 0).det)`!
    have hpjG_eq : ∀ u : ℝ,
        planeJacobian G (fun p => Ψ (u, p)) (slicePlane q P) =
          Real.sqrt ((Amat u).det / (Bmat 0).det) := by
      intro u
      unfold planeJacobian
      congr 1
      let β₁ : LinearMap.BilinForm ℝ (slicePlane q P).dir :=
        LinearMap.mk₂ ℝ
          (fun x y => G.1 (Ψ (u, ProdCircle.slice q P.pt))
            (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice q P.pt) x.1)
            (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice q P.pt) y.1))
          (fun x y z => by
            change G.1 _ (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) _ (x.1 + y.1)) _ = _
            rw [map_add, map_add]; rfl)
          (fun c x y => by
            change G.1 _ (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) _ (c • x.1)) _ = _
            rw [map_smul, map_smul]; rfl)
          (fun x y z => by
            change G.1 _ _ (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) _ (y.1 + z.1)) = _
            rw [map_add, map_add]; rfl)
          (fun c x y => by
            change G.1 _ _ (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) _ (c • y.1)) = _
            rw [map_smul, map_smul]; rfl)
      let β₂ : LinearMap.BilinForm ℝ (slicePlane q P).dir :=
        LinearMap.mk₂ ℝ (fun x y => G.1 (ProdCircle.slice q P.pt) x.1 y.1)
          (fun x y z => by
            change G.1 _ (x.1 + y.1) z.1 = _
            rw [map_add]; rfl)
          (fun c x y => by
            change G.1 _ (c • x.1) y.1 = _
            rw [map_smul]; rfl)
          (fun x y z => by
            change G.1 _ x.1 (y.1 + z.1) = _
            rw [map_add]; rfl)
          (fun c x y => by
            change G.1 _ x.1 (c • y.1) = _
            rw [map_smul]; rfl)
      have hrat := gram_det_div_eq bp (Module.finBasis ℝ (slicePlane q P).dir) β₁ β₂
      have hden : (Matrix.of fun i j : Fin d => β₂ (bp i) (bp j)) = Bmat 0 := by
        ext i j
        have hΦ0_deriv : mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (0, x)) P.pt =
            ContinuousLinearMap.id ℝ (TangentSpace (𝓡 k) P.pt) := by
          have heq : (fun x => Φ (0, x)) = id := funext hΦ0
          rw [heq, mfderiv_id]
        simp only [β₂, LinearMap.mk₂_apply, hbp_apply, Bmat, gram, Matrix.of_apply, hΦ0_deriv,
          ContinuousLinearMap.id_apply]
        rw [hΦ0 P.pt]
        change (prodCircleMetric M' γ hγ gS1).1 (ProdCircle.slice q P.pt) (vp i) (vp j) =
          s₀.1 P.pt (v i) (v j)
        rw [prodCircleMetric_apply]
        have hsnd_sl : (ProdCircle.slice q P.pt).snd = q := rfl
        have hfst_sl : (ProdCircle.slice q P.pt).fst = P.pt := rfl
        simp only [vp, L_sl, hsnd_sl, hfst_sl, hγq, ProdCircle.mfderiv_fst_comp_slice,
          ProdCircle.mfderiv_snd_comp_slice, map_zero, zero_apply, add_zero]
        rfl
      rw [← hden]
      exact hrat
    have hpjs_eq : ∀ u : ℝ,
        planeJacobian s₀ (fun x => Φ (u, x)) P =
          Real.sqrt ((Bmat u).det / (Bmat 0).det) := by
      intro u
      unfold planeJacobian
      congr 1
      have hΦ0_deriv : mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (0, x)) P.pt =
          ContinuousLinearMap.id ℝ (TangentSpace (𝓡 k) P.pt) := by
        have heq : (fun x => Φ (0, x)) = id := funext hΦ0
        rw [heq, mfderiv_id]
      have hden : (gram s₀ P.pt fun i => (b i).1) = Bmat 0 := by
        ext i j
        have h0 : Φ (0, P.pt) = P.pt := hΦ0 P.pt
        simp only [Bmat, gram, Matrix.of_apply, hΦ0_deriv, ContinuousLinearMap.id_apply, v]
        rw [h0]
        rfl
      rw [hden]
    -- Show `u ↦ Cmat u i j` has derivative `0` at `u = 0` and `u ↦ Bmat u i j` is differentiable at `u = 0`!
    let vEu : Fin d → Eu k := fun i => v i
    have hC_ent : ∀ i j : Fin d, HasDerivAt (fun u => Cmat u i j) 0 0 := by
      intro i j
      -- Express `Cmat u i j` in charts around `P.pt` and `q`!
      let cM := chartAt (Eu k) P.pt
      let cS := chartAt (Eu 1) q
      let y₀ : Eu k := cM P.pt
      let f_loc : ℝ × Eu k → Eu 1 := fun uy => cS (ψ₂ (uy.1, cM.symm uy.2))
      have hf_sm : ContDiffAt ℝ ∞ f_loc (0, y₀) := by
        have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 k)) (𝓡 1) ∞
            (fun uy : ℝ × Eu k => ψ₂ (uy.1, cM.symm uy.2)) (0, y₀) :=
          hψ₂_sm.contMDiffAt.comp (0, y₀)
            (contMDiffAt_fst.prodMk
              (((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
                (cM.open_target.mem_nhds (mem_chart_target _ _))).comp (0, y₀) contMDiffAt_snd))
        have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 k)) (𝓡 1) ∞ f_loc (0, y₀) := by
          have hψ0 : ψ₂ (0, cM.symm y₀) = q := by
            rw [cM.left_inv (mem_chart_source _ _)]
            change (Ψ (0, ProdCircle.slice q P.pt)).snd = q
            rw [hΨ0 (ProdCircle.slice q P.pt)]; rfl
          refine ((contMDiffOn_chart (n := ∞) (x := q)).contMDiffAt
            (cS.open_source.mem_nhds (by rw [hψ0]; exact mem_chart_source _ _))).comp (0, y₀) h1
        have h2' : ContMDiffAt 𝓘(ℝ, ℝ × Eu k) 𝓘(ℝ, Eu 1) ∞ f_loc (0, y₀) := by
          rw [contMDiffAt_iff] at h2 ⊢; simpa using h2
        exact contMDiffAt_iff_contDiffAt.mp h2'
      -- For `u` near `0`, `ψ₂ (u, P.pt) ∈ cS.source`, and
      -- `Cmat u i j = SymTensor.coord gS1 q (f_loc (u, y₀)) (D₂ f_loc (u, y₀) (vEu i)) (D₂ f_loc (u, y₀) (vEu j))`!
      let D₂f : ℝ → Eu k →L[ℝ] Eu 1 := fun u =>
        (fderiv ℝ f_loc (u, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu k))
      let g_loc : ℝ → Bil 1 := fun u => SymTensor.coord gS1 q (f_loc (u, y₀))
      have hD₂f_diff : DifferentiableAt ℝ D₂f 0 := by
        have hfd : ContDiffAt ℝ 1 (fderiv ℝ f_loc) (0, y₀) :=
          hf_sm.fderiv_right (by simp)
        have h1 : DifferentiableAt ℝ (fun u : ℝ => fderiv ℝ f_loc (u, y₀)) 0 :=
          (hfd.differentiableAt (by simp)).comp (f := fun u : ℝ => (u, y₀)) 0
            (differentiableAt_id.prodMk (differentiableAt_const _))
        exact (((ContinuousLinearMap.compL ℝ (Eu k) (ℝ × Eu k) (Eu 1)).flip
          (ContinuousLinearMap.inr ℝ ℝ (Eu k))).differentiableAt).comp 0 h1
      have hg_loc_diff : DifferentiableAt ℝ g_loc 0 := by
        have h1 : ContDiffOn ℝ ∞ (SymTensor.coord gS1 q) cS.target :=
          (isRep_symTensor (n := 1) (M := circle1)).smooth gS1 q
        have h0 : f_loc (0, y₀) = cS q := by
          change cS (Ψ (0, ProdCircle.slice q (cM.symm y₀))).snd = cS q
          rw [cM.left_inv (mem_chart_source _ _), hΨ0 (ProdCircle.slice q P.pt)]; rfl
        have h2 : DifferentiableAt ℝ (SymTensor.coord gS1 q) (f_loc (0, y₀)) :=
          (h1.contDiffAt (cS.open_target.mem_nhds (by rw [h0]; exact mem_chart_target _ _))).differentiableAt (by simp)
        have h3 : DifferentiableAt ℝ (fun u : ℝ => f_loc (u, y₀)) 0 :=
          (hf_sm.differentiableAt (by simp)).comp (f := fun u : ℝ => (u, y₀)) 0
            (differentiableAt_id.prodMk (differentiableAt_const _))
        exact h2.comp 0 h3
      have hD₂f_zero : D₂f 0 = 0 := by
        have hconst : (fun y : Eu k => f_loc (0, y)) =ᶠ[𝓝 y₀] (fun _ : Eu k => cS q) := by
          filter_upwards [cM.open_target.mem_nhds (mem_chart_target _ _)] with y hy
          change cS (Ψ (0, ProdCircle.slice q (cM.symm y))).snd = cS q
          rw [hΨ0 (ProdCircle.slice q (cM.symm y))]; rfl
        have hfd0 : fderiv ℝ (fun y : Eu k => f_loc (0, y)) y₀ = 0 := by
          rw [hconst.fderiv_eq]; exact fderiv_const_apply (cS q)
        have hchain : fderiv ℝ (fun y : Eu k => f_loc (0, y)) y₀ = D₂f 0 := by
          have hinr : HasFDerivAt (fun y : Eu k => ((0 : ℝ), y))
              (ContinuousLinearMap.inr ℝ ℝ (Eu k)) y₀ := by
            have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀)
            simpa [ContinuousLinearMap.inr] using h
          exact ((hf_sm.differentiableAt (by simp)).hasFDerivAt.comp y₀ hinr).fderiv
        rw [← hchain, hfd0]
      -- Now `HasDerivAt (fun u => g_loc u (D₂f u (vEu i)) (D₂f u (vEu j))) 0 0` by product rule at `0`!
      have hprod_deriv : HasDerivAt (fun u => g_loc u (D₂f u (vEu i)) (D₂f u (vEu j))) 0 0 := by
        have hvi : HasDerivAt (fun u => D₂f u (vEu i)) ((deriv D₂f 0) (vEu i)) 0 := by
          have hd := hD₂f_diff.hasDerivAt
          exact ((ContinuousLinearMap.apply ℝ (Eu 1) (vEu i)).hasFDerivAt.comp_hasDerivAt 0 hd)
        have hvj : HasDerivAt (fun u => D₂f u (vEu j)) ((deriv D₂f 0) (vEu j)) 0 := by
          have hd := hD₂f_diff.hasDerivAt
          exact ((ContinuousLinearMap.apply ℝ (Eu 1) (vEu j)).hasFDerivAt.comp_hasDerivAt 0 hd)
        have hstep1 : HasDerivAt (fun u => g_loc u (D₂f u (vEu i)))
            (g_loc 0 ((deriv D₂f 0) (vEu i))) 0 := by
          have h1 := (hg_loc_diff.hasDerivAt).clm_apply hvi
          simpa [hD₂f_zero] using h1
        have hstep2 := hstep1.clm_apply hvj
        simpa [hD₂f_zero] using hstep2
      -- Finally check `Cmat u i j = g_loc u (D₂f u (vEu i)) (D₂f u (vEu j))` for `u` near `0`!
      have hC_eq : ∀ᶠ u : ℝ in 𝓝 0, Cmat u i j = g_loc u (D₂f u (vEu i)) (D₂f u (vEu j)) := by
        have hmem : ∀ᶠ u : ℝ in 𝓝 0, ψ₂ (u, P.pt) ∈ cS.source := by
          have hcont : Continuous (fun u : ℝ => ψ₂ (u, P.pt)) :=
            hψ₂_sm.continuous.comp (continuous_id.prodMk continuous_const)
          have h0 : ψ₂ (0, P.pt) = q := by simp [ψ₂, hΨ0, ProdCircle.slice]
          exact hcont.continuousAt (cS.open_source.mem_nhds (by rw [h0]; exact mem_chart_source _ _))
        have hdiff_loc : ∀ᶠ u : ℝ in 𝓝 0, DifferentiableAt ℝ f_loc (u, y₀) := by
          have hcd_ev : ∀ᶠ p : ℝ × Eu k in 𝓝 (0, y₀), ContDiffAt ℝ 1 f_loc p :=
            (hf_sm.of_le (by simp)).eventually (by simp)
          have hpair_cont : ContinuousAt (fun u : ℝ => (u, y₀)) 0 :=
            continuousAt_id.prodMk continuousAt_const
          exact (hpair_cont.eventually hcd_ev).mono fun u hu => hu.differentiableAt (by simp)
        filter_upwards [hmem, hdiff_loc] with u hu hdu
        have hd_cS : MDifferentiableAt (𝓡 1) (𝓡 1) cS (ψ₂ (u, P.pt)) :=
          ((contMDiffOn_chart (n := ∞)).contMDiffAt (cS.open_source.mem_nhds hu)).mdifferentiableAt (by simp)
        have hd_ψ₂u : MDifferentiableAt (𝓡 k) (𝓡 1) (fun x => ψ₂ (u, x)) P.pt :=
          (hψ₂_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) P.pt
        have hd_cMs : MDifferentiableAt (𝓡 k) (𝓡 k) cM.symm y₀ :=
          ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (cM.open_target.mem_nhds (mem_chart_target _ _))).mdifferentiableAt (by simp)
        have hcomp_f : ∀ w : Eu k,
            fderiv ℝ (fun y => f_loc (u, y)) y₀ w =
              mfderiv (𝓡 1) (𝓡 1) cS (ψ₂ (u, P.pt))
                (mfderiv (𝓡 k) (𝓡 1) (fun x => ψ₂ (u, x)) P.pt w) := by
          intro w
          have hmf : mfderiv (𝓡 k) (𝓡 1) (fun y => f_loc (u, y)) y₀ =
              fderiv ℝ (fun y => f_loc (u, y)) y₀ := mfderiv_eq_fderiv
          have h1 : (fun y => f_loc (u, y)) = (cS ∘ fun x => ψ₂ (u, x)) ∘ cM.symm := rfl
          have hsymm_eq : cM.symm y₀ = P.pt := cM.left_inv (mem_chart_source _ _)
          have hmd1 : MDifferentiableAt (𝓡 k) (𝓡 1) (cS ∘ fun x => ψ₂ (u, x)) (cM.symm y₀) := by
            rw [hsymm_eq]; exact hd_cS.comp P.pt hd_ψ₂u
          have hc := mfderiv_comp y₀ hmd1 hd_cMs
          have hself : mfderiv (𝓡 k) (𝓡 k) cM.symm y₀ w = w :=
            congrArg (fun L : Eu k →L[ℝ] Eu k => L w) (chartD_self P.pt)
          have hcw : mfderiv (𝓡 k) (𝓡 1) (fun y => f_loc (u, y)) y₀ w =
              mfderiv (𝓡 k) (𝓡 1) (cS ∘ fun x => ψ₂ (u, x)) (cM.symm y₀) (mfderiv (𝓡 k) (𝓡 k) cM.symm y₀ w) :=
            congrArg (fun L => L w) hc
          have hcw' : fderiv ℝ (fun y => f_loc (u, y)) y₀ w =
              mfderiv (𝓡 k) (𝓡 1) (cS ∘ fun x => ψ₂ (u, x)) (cM.symm y₀) w := by
            have hstep1 : fderiv ℝ (fun y => f_loc (u, y)) y₀ w =
                mfderiv (𝓡 k) (𝓡 1) (fun y => f_loc (u, y)) y₀ w :=
              (congrArg (fun L : Eu k →L[ℝ] Eu 1 => L w) hmf).symm
            exact hstep1.trans (hcw.trans (congrArg _ hself))
          have hc2 := mfderiv_comp P.pt hd_cS hd_ψ₂u
          have hcw2 : mfderiv (𝓡 k) (𝓡 1) (cS ∘ fun x => ψ₂ (u, x)) P.pt w =
              mfderiv (𝓡 1) (𝓡 1) cS (ψ₂ (u, P.pt)) (mfderiv (𝓡 k) (𝓡 1) (fun x => ψ₂ (u, x)) P.pt w) :=
            congrArg (fun L => L w) hc2
          refine hcw'.trans ?_
          change mfderiv (𝓡 k) (𝓡 1) (cS ∘ fun x => ψ₂ (u, x)) (cM.symm y₀) w = _
          rw [hsymm_eq]
          exact hcw2
        have hD₂f_eq : ∀ w : Eu k, D₂f u w = fderiv ℝ (fun y => f_loc (u, y)) y₀ w := fun w => by
          have hinr : HasFDerivAt (fun y : Eu k => (u, y))
              (ContinuousLinearMap.inr ℝ ℝ (Eu k)) y₀ := by
            have h := (hasFDerivAt_const (𝕜 := ℝ) u y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀)
            simpa [ContinuousLinearMap.inr] using h
          have hf1 : fderiv ℝ (fun y : Eu k => f_loc (u, y)) y₀ = D₂f u :=
            (hdu.hasFDerivAt.comp y₀ hinr).fderiv
          rw [hf1]
        have hfloc_eq : f_loc (u, y₀) = cS (ψ₂ (u, P.pt)) := by
          simp [f_loc, y₀, cM.left_inv (mem_chart_source _ _)]
        have hf_tgt : f_loc (u, y₀) ∈ cS.target := by rw [hfloc_eq]; exact cS.map_source hu
        have hd_cSs : MDifferentiableAt (𝓡 1) (𝓡 1) cS.symm (f_loc (u, y₀)) :=
          ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (cS.open_target.mem_nhds hf_tgt)).mdifferentiableAt (by simp)
        have hinv_deriv : ∀ z : TangentSpace (𝓡 1) (ψ₂ (u, P.pt)),
            chartD (M := circle1) q (f_loc (u, y₀)) (mfderiv (𝓡 1) (𝓡 1) cS (ψ₂ (u, P.pt)) z) = z := by
          intro z
          have h1 := mfderiv_comp (ψ₂ (u, P.pt)) (by rwa [← hfloc_eq]) hd_cS
          have hev : (cS.symm ∘ cS) =ᶠ[𝓝 (ψ₂ (u, P.pt))] id := by
            filter_upwards [cS.open_source.mem_nhds hu] with x hx
            exact cS.left_inv hx
          rw [hev.mfderiv_eq, mfderiv_id] at h1
          have h2 := congrArg (fun L => L z) h1
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
          change mfderiv (𝓡 1) (𝓡 1) cS.symm (f_loc (u, y₀)) (mfderiv (𝓡 1) (𝓡 1) cS (ψ₂ (u, P.pt)) z) = z
          rw [hfloc_eq]
          exact h2.symm
        have hD_cancel : ∀ w : Eu k,
            chartD (M := circle1) q (f_loc (u, y₀)) (D₂f u w) =
              mfderiv (𝓡 k) (𝓡 1) (fun x => ψ₂ (u, x)) P.pt w := fun w => by
          rw [hD₂f_eq w, hcomp_f w, hinv_deriv]
        have hsymm_pt : cS.symm (f_loc (u, y₀)) = ψ₂ (u, P.pt) := by
          rw [hfloc_eq]; exact cS.left_inv hu
        change gS1.1 (ψ₂ (u, P.pt)) (mfderiv (𝓡 k) (𝓡 1) (fun x => ψ₂ (u, x)) P.pt (vEu i))
            (mfderiv (𝓡 k) (𝓡 1) (fun x => ψ₂ (u, x)) P.pt (vEu j)) =
          gS1.1 (cS.symm (f_loc (u, y₀))) (chartD (M := circle1) q (f_loc (u, y₀)) (D₂f u (vEu i)))
            (chartD (M := circle1) q (f_loc (u, y₀)) (D₂f u (vEu j)))
        rw [hsymm_pt, hD_cancel (vEu i), hD_cancel (vEu j)]
      exact hprod_deriv.congr_of_eventuallyEq hC_eq
    -- Similarly `Bmat u i j` is differentiable at `0`!
    have hB_diff_ent : ∀ i j : Fin d, DifferentiableAt ℝ (fun u => Bmat u i j) 0 := by
      intro i j
      let cM := chartAt (Eu k) P.pt
      let y₀ : Eu k := cM P.pt
      let f_loc : ℝ × Eu k → Eu k := fun uy => cM (Φ (uy.1, cM.symm uy.2))
      have hf_sm : ContDiffAt ℝ ∞ f_loc (0, y₀) := by
        have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞
            (fun uy : ℝ × Eu k => Φ (uy.1, cM.symm uy.2)) (0, y₀) :=
          hΦ_sm.contMDiffAt.comp (0, y₀)
            (contMDiffAt_fst.prodMk
              (((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
                (cM.open_target.mem_nhds (mem_chart_target _ _))).comp (0, y₀) contMDiffAt_snd))
        have hΦ0' : Φ (0, cM.symm y₀) = P.pt := by
          rw [cM.left_inv (mem_chart_source _ _), hΦ0]
        have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞ f_loc (0, y₀) :=
          ((contMDiffOn_chart (n := ∞) (x := P.pt)).contMDiffAt
            (cM.open_source.mem_nhds (by rw [hΦ0']; exact mem_chart_source _ _))).comp (0, y₀) h1
        have h2' : ContMDiffAt 𝓘(ℝ, ℝ × Eu k) 𝓘(ℝ, Eu k) ∞ f_loc (0, y₀) := by
          rw [contMDiffAt_iff] at h2 ⊢; simpa using h2
        exact contMDiffAt_iff_contDiffAt.mp h2'
      let D₂f : ℝ → Eu k →L[ℝ] Eu k := fun u =>
        (fderiv ℝ f_loc (u, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu k))
      let g_loc : ℝ → Bil k := fun u => SymTensor.coord s₀ P.pt (f_loc (u, y₀))
      have hD₂f_diff : DifferentiableAt ℝ D₂f 0 := by
        have hfd : ContDiffAt ℝ 1 (fderiv ℝ f_loc) (0, y₀) := hf_sm.fderiv_right (by simp)
        have h1 : DifferentiableAt ℝ (fun u : ℝ => fderiv ℝ f_loc (u, y₀)) 0 :=
          (hfd.differentiableAt (by simp)).comp (f := fun u : ℝ => (u, y₀)) 0
            (differentiableAt_id.prodMk (differentiableAt_const _))
        exact (((ContinuousLinearMap.compL ℝ (Eu k) (ℝ × Eu k) (Eu k)).flip
          (ContinuousLinearMap.inr ℝ ℝ (Eu k))).differentiableAt).comp 0 h1
      have hg_loc_diff : DifferentiableAt ℝ g_loc 0 := by
        have h1 : ContDiffOn ℝ ∞ (SymTensor.coord s₀ P.pt) cM.target :=
          (isRep_symTensor (n := k) (M := M')).smooth s₀ P.pt
        have h0 : f_loc (0, y₀) = y₀ := by
          simp [f_loc, y₀, cM.left_inv (mem_chart_source _ _), hΦ0]
        have h2 : DifferentiableAt ℝ (SymTensor.coord s₀ P.pt) (f_loc (0, y₀)) :=
          (h1.contDiffAt (cM.open_target.mem_nhds (by rw [h0]; exact mem_chart_target _ _))).differentiableAt (by simp)
        have h3 : DifferentiableAt ℝ (fun u : ℝ => f_loc (u, y₀)) 0 :=
          (hf_sm.differentiableAt (by simp)).comp (f := fun u : ℝ => (u, y₀)) 0
            (differentiableAt_id.prodMk (differentiableAt_const _))
        exact h2.comp 0 h3
      have hprod_diff : DifferentiableAt ℝ (fun u => g_loc u (D₂f u (vEu i)) (D₂f u (vEu j))) 0 :=
        ((hg_loc_diff.clm_apply
          ((ContinuousLinearMap.apply ℝ (Eu k) (vEu i)).differentiableAt.comp 0 hD₂f_diff)).clm_apply
          ((ContinuousLinearMap.apply ℝ (Eu k) (vEu j)).differentiableAt.comp 0 hD₂f_diff))
      have hB_eq : ∀ᶠ u : ℝ in 𝓝 0, Bmat u i j = g_loc u (D₂f u (vEu i)) (D₂f u (vEu j)) := by
        have hmem : ∀ᶠ u : ℝ in 𝓝 0, Φ (u, P.pt) ∈ cM.source := by
          have hcont : Continuous (fun u : ℝ => Φ (u, P.pt)) :=
            hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)
          exact hcont.continuousAt (cM.open_source.mem_nhds (by rw [hΦ0]; exact mem_chart_source _ _))
        have hdiff_loc : ∀ᶠ u : ℝ in 𝓝 0, DifferentiableAt ℝ f_loc (u, y₀) := by
          have hcd_ev : ∀ᶠ p : ℝ × Eu k in 𝓝 (0, y₀), ContDiffAt ℝ 1 f_loc p :=
            (hf_sm.of_le (by simp)).eventually (by simp)
          exact ((continuousAt_id.prodMk continuousAt_const).eventually hcd_ev).mono
            fun u hu => hu.differentiableAt (by simp)
        filter_upwards [hmem, hdiff_loc] with u hu hdu
        have hd_cM : MDifferentiableAt (𝓡 k) (𝓡 k) cM (Φ (u, P.pt)) :=
          ((contMDiffOn_chart (n := ∞)).contMDiffAt (cM.open_source.mem_nhds hu)).mdifferentiableAt (by simp)
        have hd_Φu : MDifferentiableAt (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt :=
          (hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) P.pt
        have hd_cMs : MDifferentiableAt (𝓡 k) (𝓡 k) cM.symm y₀ :=
          ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (cM.open_target.mem_nhds (mem_chart_target _ _))).mdifferentiableAt (by simp)
        have hcomp_f : ∀ w : Eu k,
            fderiv ℝ (fun y => f_loc (u, y)) y₀ w =
              mfderiv (𝓡 k) (𝓡 k) cM (Φ (u, P.pt))
                (mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt w) := by
          intro w
          have hmf : mfderiv (𝓡 k) (𝓡 k) (fun y => f_loc (u, y)) y₀ =
              fderiv ℝ (fun y => f_loc (u, y)) y₀ := mfderiv_eq_fderiv
          have h1 : (fun y => f_loc (u, y)) = (cM ∘ fun x => Φ (u, x)) ∘ cM.symm := rfl
          have hsymm_eq : cM.symm y₀ = P.pt := cM.left_inv (mem_chart_source _ _)
          have hmd1 : MDifferentiableAt (𝓡 k) (𝓡 k) (cM ∘ fun x => Φ (u, x)) (cM.symm y₀) := by
            rw [hsymm_eq]; exact hd_cM.comp P.pt hd_Φu
          have hc := mfderiv_comp y₀ hmd1 hd_cMs
          have hself : mfderiv (𝓡 k) (𝓡 k) cM.symm y₀ w = w :=
            congrArg (fun L : Eu k →L[ℝ] Eu k => L w) (chartD_self P.pt)
          have hcw : mfderiv (𝓡 k) (𝓡 k) (fun y => f_loc (u, y)) y₀ w =
              mfderiv (𝓡 k) (𝓡 k) (cM ∘ fun x => Φ (u, x)) (cM.symm y₀) (mfderiv (𝓡 k) (𝓡 k) cM.symm y₀ w) :=
            congrArg (fun L => L w) hc
          have hcw' : fderiv ℝ (fun y => f_loc (u, y)) y₀ w =
              mfderiv (𝓡 k) (𝓡 k) (cM ∘ fun x => Φ (u, x)) (cM.symm y₀) w := by
            have hstep1 : fderiv ℝ (fun y => f_loc (u, y)) y₀ w =
                mfderiv (𝓡 k) (𝓡 k) (fun y => f_loc (u, y)) y₀ w :=
              (congrArg (fun L : Eu k →L[ℝ] Eu k => L w) hmf).symm
            exact hstep1.trans (hcw.trans (congrArg _ hself))
          have hc2 := mfderiv_comp P.pt hd_cM hd_Φu
          have hcw2 : mfderiv (𝓡 k) (𝓡 k) (cM ∘ fun x => Φ (u, x)) P.pt w =
              mfderiv (𝓡 k) (𝓡 k) cM (Φ (u, P.pt)) (mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt w) :=
            congrArg (fun L => L w) hc2
          refine hcw'.trans ?_
          change mfderiv (𝓡 k) (𝓡 k) (cM ∘ fun x => Φ (u, x)) (cM.symm y₀) w = _
          rw [hsymm_eq]
          exact hcw2
        have hD₂f_eq : ∀ w : Eu k, D₂f u w = fderiv ℝ (fun y => f_loc (u, y)) y₀ w := fun w => by
          have hinr : HasFDerivAt (fun y : Eu k => (u, y))
              (ContinuousLinearMap.inr ℝ ℝ (Eu k)) y₀ := by
            have h := (hasFDerivAt_const (𝕜 := ℝ) u y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀)
            simpa [ContinuousLinearMap.inr] using h
          have hf1 : fderiv ℝ (fun y : Eu k => f_loc (u, y)) y₀ = D₂f u :=
            (hdu.hasFDerivAt.comp y₀ hinr).fderiv
          rw [hf1]
        have hfloc_eq : f_loc (u, y₀) = cM (Φ (u, P.pt)) := by
          simp [f_loc, y₀, cM.left_inv (mem_chart_source _ _)]
        have hf_tgt : f_loc (u, y₀) ∈ cM.target := by rw [hfloc_eq]; exact cM.map_source hu
        have hd_cMs' : MDifferentiableAt (𝓡 k) (𝓡 k) cM.symm (f_loc (u, y₀)) :=
          ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (cM.open_target.mem_nhds hf_tgt)).mdifferentiableAt (by simp)
        have hinv_deriv : ∀ z : TangentSpace (𝓡 k) (Φ (u, P.pt)),
            chartD P.pt (f_loc (u, y₀)) (mfderiv (𝓡 k) (𝓡 k) cM (Φ (u, P.pt)) z) = z := by
          intro z
          have h1 := mfderiv_comp (Φ (u, P.pt)) (by rwa [← hfloc_eq]) hd_cM
          have hev : (cM.symm ∘ cM) =ᶠ[𝓝 (Φ (u, P.pt))] id := by
            filter_upwards [cM.open_source.mem_nhds hu] with x hx
            exact cM.left_inv hx
          rw [hev.mfderiv_eq, mfderiv_id] at h1
          have h2 := congrArg (fun L => L z) h1
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
          change mfderiv (𝓡 k) (𝓡 k) cM.symm (f_loc (u, y₀)) (mfderiv (𝓡 k) (𝓡 k) cM (Φ (u, P.pt)) z) = z
          rw [hfloc_eq]
          exact h2.symm
        have hD_cancel : ∀ w : Eu k,
            chartD P.pt (f_loc (u, y₀)) (D₂f u w) =
              mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt w := fun w => by
          rw [hD₂f_eq w, hcomp_f w, hinv_deriv]
        have hsymm_pt : cM.symm (f_loc (u, y₀)) = Φ (u, P.pt) := by
          rw [hfloc_eq]; exact cM.left_inv hu
        change s₀.1 (Φ (u, P.pt)) (mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt (vEu i))
            (mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt (vEu j)) =
          s₀.1 (cM.symm (f_loc (u, y₀))) (chartD P.pt (f_loc (u, y₀)) (D₂f u (vEu i)))
            (chartD P.pt (f_loc (u, y₀)) (D₂f u (vEu j)))
        rw [hsymm_pt, hD_cancel (vEu i), hD_cancel (vEu j)]
      exact hprod_diff.congr_of_eventuallyEq hB_eq
    -- Combine `hB_diff_ent` and `hC_ent` via `Matrix.det_apply` and `Real.sqrt`!
    have hC0 : Cmat 0 = 0 := by
      ext i j
      have hψ₂0 : mfderiv (𝓡 k) (𝓡 1) (fun x => ψ₂ (0, x)) P.pt = 0 := by
        have heq : (fun x : M' => ψ₂ (0, x)) = fun _ => q := funext fun x => by
          change (Ψ (0, ProdCircle.slice q x)).snd = q
          rw [hΨ0 (ProdCircle.slice q x)]; rfl
        rw [heq]; exact mfderiv_const
      simp only [Cmat, gram, Matrix.of_apply, Matrix.zero_apply, hψ₂0,
        ContinuousLinearMap.zero_apply, map_zero]
    have hA0 : Amat 0 = Bmat 0 := by
      have := hA_eq_BC.self_of_nhds
      rw [this, hC0, add_zero]
    have hB_ent : ∀ i j : Fin d,
        HasDerivAt (fun u => Bmat u i j) (deriv (fun u => Bmat u i j) 0) 0 := fun i j =>
      (hB_diff_ent i j).hasDerivAt
    have hA_ent : ∀ i j : Fin d,
        HasDerivAt (fun u => Amat u i j) (deriv (fun u => Bmat u i j) 0) 0 := by
      intro i j
      have hsum : HasDerivAt (fun u => Bmat u i j + Cmat u i j)
          (deriv (fun u => Bmat u i j) 0 + 0) 0 :=
        (hB_ent i j).add (hC_ent i j)
      rw [add_zero] at hsum
      exact hsum.congr_of_eventuallyEq (hA_eq_BC.mono fun u hu => by dsimp only; rw [hu]; rfl)
    let detDeriv : ℝ := ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
      ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, Bmat 0 (σ j) j) * deriv (fun u => Bmat u (σ i) i) 0
    have hdetA : HasDerivAt (fun u => (Amat u).det) detDeriv 0 := by
      have h1 : (fun u => (Amat u).det) =
          fun u => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, Amat u (σ i) i := by
        funext u; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
      rw [h1]
      refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.const_mul (Equiv.Perm.sign σ : ℝ) ?_
      have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
        (f := fun i u => Amat u (σ i) i) (f' := fun i => deriv (fun u => Bmat u (σ i) i) 0)
        fun i _ => hA_ent (σ i) i
      have hfun : (∏ i : Fin d, fun u => Amat u (σ i) i) = fun u => ∏ i : Fin d, Amat u (σ i) i := by
        funext u; simp [Finset.prod_apply]
      rw [hfun] at hprod
      simpa [hA0, smul_eq_mul] using hprod
    have hdetB : HasDerivAt (fun u => (Bmat u).det) detDeriv 0 := by
      have h1 : (fun u => (Bmat u).det) =
          fun u => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, Bmat u (σ i) i := by
        funext u; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
      rw [h1]
      refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.const_mul (Equiv.Perm.sign σ : ℝ) ?_
      have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
        (f := fun i u => Bmat u (σ i) i) (f' := fun i => deriv (fun u => Bmat u (σ i) i) 0)
        fun i _ => hB_ent (σ i) i
      have hfun : (∏ i : Fin d, fun u => Bmat u (σ i) i) = fun u => ∏ i : Fin d, Bmat u (σ i) i := by
        funext u; simp [Finset.prod_apply]
      rw [hfun] at hprod
      simpa [smul_eq_mul] using hprod
    have hdivA := hdetA.div_const (Bmat 0).det
    have hdivB := hdetB.div_const (Bmat 0).det
    have hrat0 : (Bmat 0).det / (Bmat 0).det = 1 := div_self hB0_pos.ne'
    have hsqrtA : HasDerivAt (fun u => Real.sqrt ((Amat u).det / (Bmat 0).det))
        ((detDeriv / (Bmat 0).det) / (2 * Real.sqrt ((Amat 0).det / (Bmat 0).det))) 0 :=
      hdivA.sqrt (by rw [hA0, hrat0]; norm_num)
    have hsqrtB : HasDerivAt (fun u => Real.sqrt ((Bmat u).det / (Bmat 0).det))
        ((detDeriv / (Bmat 0).det) / (2 * Real.sqrt ((Bmat 0).det / (Bmat 0).det))) 0 :=
      hdivB.sqrt (by rw [hrat0]; norm_num)
    rw [hA0] at hsqrtA
    have hG_eq' : HasDerivAt (fun u => planeJacobian G (fun p => Ψ (u, p)) (slicePlane q P))
        ((detDeriv / (Bmat 0).det) / (2 * Real.sqrt ((Bmat 0).det / (Bmat 0).det))) 0 := by
      simpa [hpjG_eq] using hsqrtA
    have hs_eq' : HasDerivAt (fun u => planeJacobian s₀ (fun x => Φ (u, x)) P)
        ((detDeriv / (Bmat 0).det) / (2 * Real.sqrt ((Bmat 0).det / (Bmat 0).det))) 0 := by
      simpa [hpjs_eq] using hsqrtB
    exact (hdiracG.unique hG_eq').trans (hdiracs.unique hs_eq').symm
  -- Combine `hderivG`, `hJ₁_eq`, and `hint_s0`!
  have hint_G0 : ∫ Q, J₁G Q ∂(V.map (slicePlane q)) = 0 := by
    rw [integral_map (isClosedEmbedding_slicePlane q).continuous.measurable.aemeasurable
      hJ₁G_cont.aestronglyMeasurable]
    simpa [hJ₁_eq] using hint_s0
  rwa [hint_G0] at hderivG

/-! ### Part 8: Main theorem `allard_compactness_varying` -/

set_option maxHeartbeats 800000 in
/-- **Allard compactness for converging metrics** (Lemma 2.1 (C) & Theorem 4.3 Step 2):
on any closed connected smooth `k`-manifold `M'` (`k ≥ 2`, `1 ≤ m ≤ k - 1`), if `s_j → g` in
`Met(M')` and `V_j` are finite `m`-varifolds of uniformly bounded mass that are integral and
stationary for `s_j` in an open set `U ⊆ M'`, then a subsequence converges weakly to a finite
`m`-varifold `W` that is integral and stationary for `g` in `U`. -/
theorem allard_compactness_varying {k m : ℕ} (M' : ClosedManifold k)
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) [ConnectedSpace M']
    (hAllard : AllardCompactnessFixed m)
    (s : ℕ → SymTensor k M') (g : SymTensor k M')
    (hs_mem : ∀ j, s j ∈ Met k M') (hg : g ∈ Met k M')
    (hs : Tendsto s atTop (𝓝 g))
    (U : Set M') (hU : IsOpen U)
    (V : ℕ → Measure (Plane k M')) (Λ : ℝ)
    (hV : ∀ j, IsMVarifold m (V j) ∧ (V j).real univ ≤ Λ ∧
      IsIntegralVarifold m (s j) ((V j).restrict (Plane.pt ⁻¹' U)) ∧
      IsStationaryIn (s j) U (V j)) :
    ∃ (φ : ℕ → ℕ) (W : Measure (Plane k M')), StrictMono φ ∧ IsMVarifold m W ∧
      VarifoldTendsto (fun j => V (φ j)) W ∧
      IsIntegralVarifold m g (W.restrict (Plane.pt ⁻¹' U)) ∧
      IsStationaryIn g U W := by
  classical
  -- Step 1: Construct the locally-constant smooth path `γ` through a subsequence `φ₀` of `s`.
  obtain ⟨φ₀, γ, hφ₀_mono, hγ_sm, hγ0, hγ_met, hγ_const⟩ :=
    exists_locallyConstant_smoothPath hs_mem hg hs
  let PMan : ClosedManifold (k + 1) := ProdCircle.toClosedManifold M'
  have : ConnectedSpace PMan := inferInstanceAs (ConnectedSpace (ProdCircle M'))
  let gS1 : SymTensor 1 circle1 := Witness.defaultMetric circle1
  have hgS1 : gS1 ∈ Met 1 circle1 := Witness.defaultMetric_mem_Met circle1
  let G : SymTensor (k + 1) PMan := prodCircleMetric M' γ hγ_sm gS1
  have hG_met : G ∈ Met (k + 1) PMan := prodCircleMetric_mem_Met M' γ hγ_sm hγ_met gS1 hgS1
  let Up : Set PMan := ProdCircle.fst ⁻¹' U
  have hUp : IsOpen Up := hU.preimage ProdCircle.contMDiff_fst.continuous
  -- Step 2: Embed `V (φ₀ j)` onto the slice `M' × {circle1Seq j}` in `PMan`.
  let Vp : ℕ → Measure (Plane (k + 1) PMan) := fun j =>
    (V (φ₀ j)).map (slicePlane (circle1Seq j))
  have hVp_hyp : ∀ j, IsMVarifold m (Vp j) ∧ (Vp j).real univ ≤ Λ ∧
      IsIntegralVarifold m G ((Vp j).restrict (Plane.pt ⁻¹' Up)) ∧
      IsStationaryIn G Up (Vp j) := by
    intro j
    rcases hV (φ₀ j) with ⟨hVm, hVmass, hVint, hVstat⟩
    have hmeas_sl : Measurable (slicePlane (M' := M') (circle1Seq j)) :=
      (isClosedEmbedding_slicePlane (circle1Seq j)).continuous.measurable
    have hVp_univ : Vp j univ = V (φ₀ j) univ := by
      rw [Measure.map_apply hmeas_sl MeasurableSet.univ, preimage_univ]
    have hγj : γ (circle1Sin (circle1Seq j)) = s (φ₀ j) := by
      rw [circle1Sin_seq]
      exact hγ_const j _ (by simp)
    refine ⟨⟨by rw [hVp_univ]; exact hVm.1, ?_⟩, ?_, ?_, ?_⟩
    · -- `IsMVarifold m (Vp j)`: finrank preserved by `slicePlane`!
      rw [Measure.map_apply hmeas_sl (measurableSet_finrank_ne PMan m)]
      have hpre : slicePlane (M' := M') (circle1Seq j) ⁻¹'
          {Q : Plane (k + 1) PMan | Module.finrank ℝ Q.dir ≠ m} =
          {P : Plane k M' | Module.finrank ℝ P.dir ≠ m} := by
        ext P
        change Module.finrank ℝ (slicePlane (circle1Seq j) P).dir ≠ m ↔ Module.finrank ℝ P.dir ≠ m
        rw [slicePlane_finrank]
      rw [hpre]
      exact hVm.2
    · -- `(Vp j).real univ ≤ Λ`
      simp only [Measure.real, hVp_univ]; exact hVmass
    · -- `IsIntegralVarifold m G ((Vp j).restrict (Plane.pt ⁻¹' Up))`
      rcases hVint with ⟨hVint_fin, F, K, hFK, hVint_eq⟩
      have hU_meas : MeasurableSet (Plane.pt (n := k) (M := M') ⁻¹' U) :=
        (hU.preimage continuous_planePt).measurableSet
      have hUp_meas : MeasurableSet (Plane.pt (n := k + 1) (M := PMan) ⁻¹' Up) :=
        (hUp.preimage continuous_planePt).measurableSet
      have hrestr_eq : (Vp j).restrict (Plane.pt ⁻¹' Up) =
          ((V (φ₀ j)).restrict (Plane.pt ⁻¹' U)).map (slicePlane (circle1Seq j)) := by
        ext t ht
        rw [Measure.restrict_apply ht, Measure.map_apply hmeas_sl (ht.inter hUp_meas),
          Measure.map_apply hmeas_sl ht, Measure.restrict_apply (hmeas_sl ht)]
        rfl
      rw [hrestr_eq]
      refine ⟨?_, fun l => ProdCircle.slice (circle1Seq j) ∘ F l, K, fun l => ?_, ?_⟩
      · rw [Measure.map_apply hmeas_sl MeasurableSet.univ, preimage_univ]
        exact hVint_fin
      · rcases hFK l with ⟨hKl, hInjl, O, hO_open, hKO, hC1, hdF⟩
        refine ⟨hKl, fun a ha b hb hab => hInjl ha hb (congrArg ProdCircle.fst hab),
          O, hO_open, hKO, (ProdCircle.contMDiff_slice (circle1Seq j)).of_le (by simp) |>.comp_contMDiffOn hC1,
          fun y hy => ?_⟩
        have hF_diff : MDifferentiableAt (𝓡 m) (𝓡 k) (F l) y :=
          (hC1.contMDiffAt (hO_open.mem_nhds (hKO hy))).mdifferentiableAt (by simp)
        have hds : MDifferentiableAt (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice (circle1Seq j)) (F l y) :=
          (ProdCircle.contMDiff_slice (circle1Seq j)).mdifferentiable (by simp) _
        rw [mfderiv_comp y hds hF_diff]
        exact (ProdCircle.mfderiv_slice_injective (circle1Seq j) (F l y)).comp (hdF y hy)
      · rw [hVint_eq, Measure.map_sum hmeas_sl.aemeasurable]
        congr 1
        funext l
        rcases hFK l with ⟨hKl, hInjl, O, hO_open, hKO, hC1, hdF⟩
        have hpiece_eq := map_slicePlane_pieceVarifold γ hγ_sm gS1 (circle1Seq j) hKl hInjl
          ⟨O, hO_open, hKO, hC1, hdF⟩
        rw [hγj] at hpiece_eq
        exact hpiece_eq
    · -- `IsStationaryIn G Up (Vp j)`
      exact isStationaryIn_prodCircle_slice γ hγ_sm hγ_met gS1 hgS1 (circle1Seq j)
        (s (φ₀ j)) (hs_mem (φ₀ j)) ((1 / 2 : ℝ) ^ (j + 1) / 8) (by positivity)
        (fun t ht => hγ_const j t (by simpa [circle1Sin_seq] using ht)) U (V (φ₀ j)) hVm hVstat
  -- Step 3: Apply `AllardCompactnessFixed m` on `PMan`!
  obtain ⟨ψ, Wp, hψ_mono, hWp_m, hWp_tendsto, hWp_int, hWp_stat⟩ :=
    hAllard (k + 1) PMan (by omega) hm1 (by omega) inferInstance G hG_met Up hUp Vp Λ hVp_hyp
  -- Step 4: Prove `Wp` is concentrated on `range (slicePlane circle1Base)`.
  let e₀ : Plane k M' → Plane (k + 1) PMan := slicePlane circle1Base
  have he₀_emb : Topology.IsClosedEmbedding e₀ := isClosedEmbedding_slicePlane circle1Base
  have hWp_snd : ∀ᵐ Q ∂Wp, Q.pt.snd = circle1Base := by
    have hval_cont : Continuous (fun q : circle1 => q.1) := continuous_subtype_val
    let f₁_cm : C(Plane (k + 1) PMan, ℝ) :=
      ⟨fun Q => ‖Q.pt.snd.1 - circle1Base.1‖,
        ((hval_cont.comp (ProdCircle.contMDiff_snd.continuous.comp continuous_planePt)).sub
          continuous_const).norm⟩
    let f₁ : BoundedContinuousFunction (Plane (k + 1) PMan) ℝ := BoundedContinuousFunction.mkOfCompact f₁_cm
    have hf₁_nn : ∀ Q, 0 ≤ f₁ Q := fun Q => by
      change 0 ≤ ‖Q.pt.snd.1 - circle1Base.1‖; exact norm_nonneg _
    have htend_int : Tendsto (fun j => ∫ Q, f₁ Q ∂(Vp (ψ j))) atTop (𝓝 (∫ Q, f₁ Q ∂Wp)) :=
      hWp_tendsto f₁
    have htend_zero : Tendsto (fun j => ∫ Q, f₁ Q ∂(Vp (ψ j))) atTop (𝓝 0) := by
      have heval : ∀ j, ∫ Q, f₁ Q ∂(Vp (ψ j)) =
          ‖(circle1Seq (ψ j)).1 - circle1Base.1‖ * (V (φ₀ (ψ j))).real univ := by
        intro j
        rw [integral_map (isClosedEmbedding_slicePlane (circle1Seq (ψ j))).continuous.measurable.aemeasurable
          f₁.continuous.aestronglyMeasurable]
        change ∫ P, ‖(circle1Seq (ψ j)).1 - circle1Base.1‖ ∂(V (φ₀ (ψ j))) = _
        rw [integral_const, smul_eq_mul, mul_comm]
      simp_rw [heval]
      have hdist0 : Tendsto (fun j => ‖(circle1Seq (ψ j)).1 - circle1Base.1‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j => (circle1Seq (ψ j)).1) atTop (𝓝 circle1Base.1) :=
          (hval_cont.tendsto circle1Base).comp (tendsto_circle1Seq.comp hψ_mono.tendsto_atTop)
        simpa [sub_self, norm_zero] using (h1.sub (tendsto_const_nhds (x := circle1Base.1))).norm
      refine squeeze_zero (fun j => mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
        (fun j => mul_le_mul_of_nonneg_left (hV (φ₀ (ψ j))).2.1 (norm_nonneg _)) ?_
      simpa using hdist0.mul_const Λ
    have hint0 : ∫ Q, f₁ Q ∂Wp = 0 := tendsto_nhds_unique htend_int htend_zero
    haveI : IsFiniteMeasure Wp := ⟨lt_top_iff_ne_top.2 hWp_m.1⟩
    have hcont_int : Integrable f₁ Wp := f₁.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hae0 := (integral_eq_zero_iff_of_nonneg hf₁_nn hcont_int).mp hint0
    filter_upwards [hae0] with Q hQ
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hQ))
  have hWp_horiz : ∀ᵐ Q ∂Wp, ∀ v ∈ Q.dir, mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd Q.pt v = 0 := by
    let AP := canonicalAmbient PMan
    let AS := canonicalAmbient circle1
    have hAP_mem : ∀ p : PMan, AP.e.1 p ∈ AP.O := fun p =>
      AP.cutoff_support (subset_tsupport _ (by
        rw [Function.mem_support]
        have h1 : AP.χ (AP.e.1 p) = 1 := AP.cutoff_one _ (AP.range_subset ⟨p, rfl⟩)
        rw [h1]; exact one_ne_zero))
    let F_snd : Eu AP.N → Eu AS.N := fun z => AS.e.1 (AP.ρ z).snd
    have hFsnd_sm : ContDiffOn ℝ ∞ F_snd AP.O := by
      have hmd : ContMDiffOn (𝓡 AP.N) (𝓡 AS.N) ∞ F_snd AP.O :=
        AS.e.2.1.comp_contMDiffOn (ProdCircle.contMDiff_snd.comp_contMDiffOn AP.smooth)
      exact (contMDiffOn_iff_contDiffOn (f := F_snd)).1 hmd
    let D_snd : PMan → (Eu AP.N →L[ℝ] Eu AS.N) := fun p => fderiv ℝ F_snd (AP.e.1 p)
    have hDsnd_cont : Continuous D_snd := by
      rw [continuous_iff_continuousAt]
      intro p
      have h1 := (hFsnd_sm.contDiffAt (AP.isOpen.mem_nhds (hAP_mem p))).continuousAt_fderiv (by simp)
      exact h1.comp AP.e.2.1.continuous.continuousAt
    have hDsnd_chain : ∀ (p : PMan) (v : TangentSpace (𝓡 (k + 1)) p),
        D_snd p (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 p v) =
          mfderiv (𝓡 1) (𝓡 AS.N) AS.e.1 p.snd (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd p v) := by
      intro p v
      have hdF : MDifferentiableAt (𝓡 AP.N) (𝓡 AS.N) F_snd (AP.e.1 p) :=
        ((hFsnd_sm.contDiffAt (AP.isOpen.mem_nhds (hAP_mem p))).contMDiffAt).mdifferentiableAt (by simp)
      have hdeP : MDifferentiableAt (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 p :=
        AP.e.2.1.mdifferentiable (by simp) p
      have hcomp := mfderiv_comp p hdF hdeP
      have heq : F_snd ∘ AP.e.1 = AS.e.1 ∘ ProdCircle.snd := by
        ext x; simp [F_snd, AP.retract x]
      rw [heq, mfderiv_comp p (AS.e.2.1.mdifferentiable (by simp) _)
        (ProdCircle.contMDiff_snd.mdifferentiable (by simp) p), mfderiv_eq_fderiv] at hcomp
      exact (congrArg (fun L : TangentSpace (𝓡 (k + 1)) p →L[ℝ] Eu AS.N => L v) hcomp).symm
    let f₂_cm : C(Plane (k + 1) PMan, ℝ) :=
      ⟨fun Q => ‖(D_snd Q.pt).comp (AP.e.image Q).starProjection‖,
        ((hDsnd_cont.comp continuous_planePt).clm_comp
          (continuous_snd.comp (continuous_planeEmbed AP))).norm⟩
    let f₂ : BoundedContinuousFunction (Plane (k + 1) PMan) ℝ := BoundedContinuousFunction.mkOfCompact f₂_cm
    have hf₂_nn : ∀ Q, 0 ≤ f₂ Q := fun Q => by
      change 0 ≤ ‖(D_snd Q.pt).comp (AP.e.image Q).starProjection‖; exact norm_nonneg _
    have hf₂_slice : ∀ (q : circle1) (P : Plane k M'), f₂ (slicePlane q P) = 0 := by
      intro q P
      change ‖(D_snd (ProdCircle.slice q P.pt)).comp (AP.e.image (slicePlane q P)).starProjection‖ = 0
      rw [norm_eq_zero]
      apply ContinuousLinearMap.ext
      intro u
      have hmem : (AP.e.image (slicePlane q P)).starProjection u ∈ AP.e.image (slicePlane q P) :=
        Submodule.starProjection_apply_mem _ u
      dsimp only [EuclideanEmbedding.image, slicePlane] at hmem
      rcases hmem with ⟨w, hw, hweq⟩
      rcases (Submodule.mem_map.mp hw) with ⟨v, _, rfl⟩
      have h1 : D_snd (ProdCircle.slice q P.pt) ((AP.e.image (slicePlane q P)).starProjection u) =
          D_snd (ProdCircle.slice q P.pt)
            (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 (ProdCircle.slice q P.pt)
              (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt v)) :=
        congrArg (D_snd (ProdCircle.slice q P.pt)) hweq.symm
      change D_snd (ProdCircle.slice q P.pt) ((AP.e.image (slicePlane q P)).starProjection u) = 0
      rw [h1, hDsnd_chain (ProdCircle.slice q P.pt) (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice q) P.pt v),
        ProdCircle.mfderiv_snd_comp_slice, map_zero]
      rfl
    have htend_int : Tendsto (fun j => ∫ Q, f₂ Q ∂(Vp (ψ j))) atTop (𝓝 (∫ Q, f₂ Q ∂Wp)) :=
      hWp_tendsto f₂
    have hzero_j : ∀ j, ∫ Q, f₂ Q ∂(Vp (ψ j)) = 0 := by
      intro j
      rw [integral_map (isClosedEmbedding_slicePlane (circle1Seq (ψ j))).continuous.measurable.aemeasurable
        f₂.continuous.aestronglyMeasurable]
      simp [hf₂_slice]
    have hint0 : ∫ Q, f₂ Q ∂Wp = 0 := by
      simp_rw [hzero_j] at htend_int
      exact tendsto_nhds_unique htend_int tendsto_const_nhds
    have : IsFiniteMeasure Wp := ⟨lt_top_iff_ne_top.2 hWp_m.1⟩
    have hcont_int : Integrable f₂ Wp := f₂.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hae0 := (integral_eq_zero_iff_of_nonneg hf₂_nn hcont_int).mp hint0
    filter_upwards [hae0] with Q hQ v hv
    have hcomp0 : (D_snd Q.pt).comp (AP.e.image Q).starProjection = 0 := norm_eq_zero.mp hQ
    have hfix : (AP.e.image Q).starProjection (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 Q.pt v) =
        mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 Q.pt v :=
      Submodule.starProjection_eq_self_iff.mpr ⟨v, hv, rfl⟩
    have h0 : D_snd Q.pt (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 Q.pt v) = 0 := by
      have h1 := congrArg (fun L : Eu AP.N →L[ℝ] Eu AS.N => L (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 Q.pt v)) hcomp0
      change D_snd Q.pt ((AP.e.image Q).starProjection (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 Q.pt v)) = 0 at h1
      rw [hfix] at h1
      exact h1
    rw [hDsnd_chain Q.pt v] at h0
    have h0' : mfderiv (𝓡 1) (𝓡 AS.N) AS.e.1 Q.pt.snd
        (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd Q.pt v) =
        mfderiv (𝓡 1) (𝓡 AS.N) AS.e.1 Q.pt.snd 0 := by
      rw [map_zero]; exact h0
    exact AS.e.2.2.2 Q.pt.snd h0'
  have hWp_mem_range : ∀ᵐ Q ∂Wp, Q ∈ range e₀ := by
    filter_upwards [hWp_snd, hWp_horiz] with Q hQsnd hQhoriz
    refine ⟨⟨Q.pt.fst, Q.dir.map (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst Q.pt).toLinearMap⟩, ?_⟩
    rcases Q with ⟨⟨x, q⟩, S⟩
    dsimp only at hQsnd hQhoriz
    subst hQsnd
    show (⟨ProdCircle.slice circle1Base x, _⟩ : Plane (k + 1) PMan) = ⟨⟨x, circle1Base⟩, S⟩
    congr 1
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw_snd : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ⟨x, circle1Base⟩ w = 0 := hQhoriz w hw
      have hrec : mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) x
          (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ⟨x, circle1Base⟩ w) = w := by
        rw [ProdCircle.mfderiv_slice_eq, ProdCircle.mfderiv_fst_eq]
        rw [ProdCircle.mfderiv_snd_eq] at hw_snd
        apply (prodEuEquiv k).symm.injective
        refine Prod.ext ?_ ?_
        · change ((prodEuEquiv k).symm (prodEuEquiv k (((prodEuEquiv k).symm w).1, (0 : Eu 1)))).1 =
            ((prodEuEquiv k).symm w).1
          rw [(prodEuEquiv k).symm_apply_apply]
        · change ((prodEuEquiv k).symm (prodEuEquiv k (((prodEuEquiv k).symm w).1, (0 : Eu 1)))).2 =
            ((prodEuEquiv k).symm w).2
          rw [(prodEuEquiv k).symm_apply_apply]
          exact hw_snd.symm
      change mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) x
          (mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ⟨x, circle1Base⟩ w) ∈ S
      rw [hrec]; exact hw
    · intro hv
      have hv_snd : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd ⟨x, circle1Base⟩ v = 0 := hQhoriz v hv
      refine ⟨mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst ⟨x, circle1Base⟩ v, ⟨v, hv, rfl⟩, ?_⟩
      rw [ProdCircle.mfderiv_slice_eq, ProdCircle.mfderiv_fst_eq]
      rw [ProdCircle.mfderiv_snd_eq] at hv_snd
      apply (prodEuEquiv k).symm.injective
      refine Prod.ext ?_ ?_
      · change ((prodEuEquiv k).symm (prodEuEquiv k (((prodEuEquiv k).symm v).1, (0 : Eu 1)))).1 =
          ((prodEuEquiv k).symm v).1
        rw [(prodEuEquiv k).symm_apply_apply]
      · change ((prodEuEquiv k).symm (prodEuEquiv k (((prodEuEquiv k).symm v).1, (0 : Eu 1)))).2 =
          ((prodEuEquiv k).symm v).2
        rw [(prodEuEquiv k).symm_apply_apply]
        exact hv_snd.symm
  -- Step 5: Define Borel-measurable left inverse `invSlice` of `e₀` and `W := Wp.map invSlice`.
  let P₀ : Plane k M' := ⟨Classical.arbitrary M', ⊥⟩
  let invSlice : Plane (k + 1) PMan → Plane k M' := fun Q =>
    if h : Q ∈ range e₀ then (he₀_emb.isEmbedding.toHomeomorph.symm ⟨Q, h⟩) else P₀
  have hinv_left : ∀ P : Plane k M', invSlice (e₀ P) = P := fun P => by
    simp only [invSlice, mem_range_self, ↓reduceDIte]
    exact he₀_emb.isEmbedding.toHomeomorph.symm_apply_apply P
  have hinv_right : ∀ Q ∈ range e₀, e₀ (invSlice Q) = Q := by
    rintro _ ⟨P, rfl⟩
    rw [hinv_left]
  have hinv_meas : Measurable invSlice := by
    have hcl : IsClosed (range e₀) := he₀_emb.isClosed_range
    intro s hs
    have hpre : invSlice ⁻¹' s =
        (e₀ '' s) ∪ (if P₀ ∈ s then (range e₀)ᶜ else ∅) := by
      ext Q
      by_cases hQ : Q ∈ range e₀
      · rcases hQ with ⟨P, rfl⟩
        simp only [mem_preimage, hinv_left, mem_union, mem_image, mem_compl_iff, mem_range_self,
          not_true_eq_false]
        constructor
        · intro hP; left; exact ⟨P, hP, rfl⟩
        · rintro (⟨P', hP', hEq⟩ | h2)
          · rwa [← he₀_emb.injective hEq]
          · split_ifs at h2 <;> simp at h2
      · simp only [mem_preimage, invSlice, hQ, ↓reduceDIte, mem_union, mem_image, mem_compl_iff]
        constructor
        · intro hP₀; right; simp [hP₀, hQ]
        · rintro (⟨P, _, rfl⟩ | h2)
          · exact (hQ ⟨P, rfl⟩).elim
          · split_ifs at h2 with hP₀
            · exact hP₀
            · exact h2.elim
    rw [hpre]
    have hs_e0 : MeasurableSet (e₀ '' s) := he₀_emb.measurableEmbedding.measurableSet_image.mpr hs
    split_ifs
    · exact hs_e0.union hcl.measurableSet.compl
    · exact hs_e0.union MeasurableSet.empty
  let W : Measure (Plane k M') := Wp.map invSlice
  have hW_map_e0 : W.map e₀ = Wp := by
    rw [Measure.map_map he₀_emb.continuous.measurable hinv_meas]
    have hae : (e₀ ∘ invSlice) =ᵐ[Wp] id := by
      filter_upwards [hWp_mem_range] with Q hQ
      exact hinv_right Q hQ
    rw [Measure.map_congr hae, Measure.map_id]
  -- Step 6: Verify `StrictMono (φ₀ ∘ ψ)`, `IsMVarifold m W`, `VarifoldTendsto`, `IsIntegralVarifold`, `IsStationaryIn`!
  refine ⟨φ₀ ∘ ψ, W, hφ₀_mono.comp hψ_mono, ?_, ?_, ?_, ?_⟩
  · -- `IsMVarifold m W`
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply hinv_meas MeasurableSet.univ, preimage_univ]
      exact hWp_m.1
    · rw [Measure.map_apply hinv_meas (measurableSet_finrank_ne M' m)]
      have hsub : invSlice ⁻¹' {P : Plane k M' | Module.finrank ℝ P.dir ≠ m} ⊆
          {Q : Plane (k + 1) PMan | Module.finrank ℝ Q.dir ≠ m} ∪ (range e₀)ᶜ := by
        intro Q hQ
        by_cases hmem : Q ∈ range e₀
        · left
          rcases hmem with ⟨P, rfl⟩
          rw [mem_preimage, hinv_left] at hQ
          change Module.finrank ℝ (slicePlane circle1Base P).dir ≠ m
          rw [slicePlane_finrank]
          exact hQ
        · right; exact hmem
      have hnull_compl : Wp (range e₀)ᶜ = 0 := by rwa [ae_iff] at hWp_mem_range
      exact measure_mono_null hsub (measure_union_null hWp_m.2 hnull_compl)
  · -- `VarifoldTendsto (fun j => V (φ₀ (ψ j))) W` via Tietze extension on `isClosedEmbedding_slicePlane_joint`!
    intro f
    let f_prod : C(circle1 × Plane k M', ℝ) := ⟨fun qp => f qp.2, f.continuous.comp continuous_snd⟩
    obtain ⟨fp_cm, hfp_eq⟩ :=
      ContinuousMap.exists_extension isClosedEmbedding_slicePlane_joint f_prod
    let fp : BoundedContinuousFunction (Plane (k + 1) PMan) ℝ := BoundedContinuousFunction.mkOfCompact fp_cm
    have hlhs : ∀ j, ∫ P, f P ∂(V (φ₀ (ψ j))) = ∫ Q, fp Q ∂(Vp (ψ j)) := by
      intro j
      rw [integral_map (isClosedEmbedding_slicePlane (circle1Seq (ψ j))).continuous.measurable.aemeasurable
        fp.continuous.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
      have h1 := congrArg (fun g : C(circle1 × Plane k M', ℝ) => g (circle1Seq (ψ j), P)) hfp_eq
      exact h1.symm
    have hrhs : ∫ P, f P ∂W = ∫ Q, fp Q ∂Wp := by
      rw [← hW_map_e0, integral_map he₀_emb.continuous.measurable.aemeasurable
        fp.continuous.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
      have h1 := congrArg (fun g : C(circle1 × Plane k M', ℝ) => g (circle1Base, P)) hfp_eq
      exact h1.symm
    change Tendsto (fun j => ∫ P, f P ∂V (φ₀ (ψ j))) atTop (𝓝 (∫ P, f P ∂W))
    simp_rw [hlhs, hrhs]
    exact hWp_tendsto fp
  · -- `IsIntegralVarifold m g (W.restrict (Plane.pt ⁻¹' U))`
    rcases hWp_int with ⟨hWp_int_fin, Fp, K, hFK, hWp_int_eq⟩
    have hU_meas : MeasurableSet (Plane.pt (n := k) (M := M') ⁻¹' U) :=
      (hU.preimage continuous_planePt).measurableSet
    have hUp_meas : MeasurableSet (Plane.pt (n := k + 1) (M := PMan) ⁻¹' Up) :=
      (hUp.preimage continuous_planePt).measurableSet
    have hW_restr_eq : W.restrict (Plane.pt ⁻¹' U) =
        (Wp.restrict (Plane.pt ⁻¹' Up)).map invSlice := by
      ext t ht
      rw [Measure.restrict_apply ht, Measure.map_apply hinv_meas (ht.inter hU_meas),
        Measure.map_apply hinv_meas ht, Measure.restrict_apply (hinv_meas ht)]
      have hsymm : (invSlice ⁻¹' (t ∩ Plane.pt ⁻¹' U) : Set (Plane (k + 1) PMan)) =ᵐ[Wp]
          (invSlice ⁻¹' t ∩ Plane.pt ⁻¹' Up) := by
        filter_upwards [hWp_mem_range] with Q hQ
        rcases hQ with ⟨P, rfl⟩
        exact propext (by
          change (invSlice (e₀ P) ∈ t ∧ (invSlice (e₀ P)).pt ∈ U) ↔
            (invSlice (e₀ P) ∈ t ∧ (e₀ P).pt.fst ∈ U)
          rw [hinv_left]; rfl)
      exact measure_congr hsymm
    -- For each piece `l`, restrict `K l` to the compact subset `K' l` where `(Fp l y).snd = circle1Base`
    -- and `mfderiv (snd ∘ Fp l) y = 0`!
    let K' : ℕ → Set (Eu m) := fun l =>
      K l ∩ {y : Eu m | (Fp l y).snd = circle1Base ∧
        mfderiv (𝓡 m) (𝓡 1) (ProdCircle.snd ∘ Fp l) y = 0}
    let F : ℕ → Eu m → M' := fun l y => (Fp l y).fst
    have hK'_props : ∀ l, IsCompact (K' l) ∧ InjOn (F l) (K' l) ∧
        ∃ O, IsOpen O ∧ K' l ⊆ O ∧ ContMDiffOn (𝓡 m) (𝓡 k) 1 (F l) O ∧
          ∀ y ∈ K' l, Function.Injective (mfderiv (𝓡 m) (𝓡 k) (F l) y) := by
      intro l
      rcases hFK l with ⟨hKl, hInjl, O, hO_open, hKO, hC1, hdF⟩
      have hC1_snd : ContMDiffOn (𝓡 m) (𝓡 1) 1 (ProdCircle.snd ∘ Fp l) O :=
        (ProdCircle.contMDiff_snd.of_le (by simp)).comp_contMDiffOn hC1
      -- Show `{y ∈ O | (Fp l y).snd = circle1Base ∧ mfderiv (snd ∘ Fp l) y = 0}` is relatively closed in `O`
      -- (equivalently `K' l` is closed inside compact `K l` -> `IsCompact (K' l)`!).
      have hK'_closed : IsClosed (K' l) := by
        rw [← isSeqClosed_iff_isClosed]
        intro u y hu hlim
        have hyK : y ∈ K l := hKl.isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hu n).1)
        have hyO : y ∈ O := hKO hyK
        have hy_snd : (Fp l y).snd = circle1Base := by
          have hc : ContinuousAt (ProdCircle.snd ∘ Fp l) y :=
            hC1_snd.continuousOn.continuousAt (hO_open.mem_nhds hyO)
          have h1 : Tendsto (fun n => (Fp l (u n)).snd) atTop (𝓝 (Fp l y).snd) := hc.tendsto.comp hlim
          have h2 : ∀ n, (Fp l (u n)).snd = circle1Base := fun n => (hu n).2.1
          simp_rw [h2] at h1
          exact tendsto_nhds_unique h1 tendsto_const_nhds
        -- Show `mfderiv (snd ∘ Fp l) y = 0` by chart continuity of `fderiv` on `O`!
        have hy_deriv : mfderiv (𝓡 m) (𝓡 1) (ProdCircle.snd ∘ Fp l) y = 0 := by
          let cS := chartAt (Eu 1) circle1Base
          have hnhds : ∀ᶠ z in 𝓝 y, z ∈ O ∧ (Fp l z).snd ∈ cS.source :=
            (Filter.Eventually.and (hO_open.mem_nhds hyO)
              ((hC1_snd.continuousOn.continuousAt (hO_open.mem_nhds hyO))
                (cS.open_source.mem_nhds (by
                  change (Fp l y).snd ∈ cS.source; rw [hy_snd]; exact mem_chart_source _ _))))
          have hcd_loc : ContDiffAt ℝ 1 (cS ∘ ProdCircle.snd ∘ Fp l) y := by
            have h1 : ContMDiffAt (𝓡 m) (𝓡 1) 1 (ProdCircle.snd ∘ Fp l) y :=
              hC1_snd.contMDiffAt (hO_open.mem_nhds hyO)
            have h2 : ContMDiffAt (𝓡 1) (𝓡 1) 1 cS ((ProdCircle.snd ∘ Fp l) y) :=
              (contMDiffOn_chart (n := 1) (x := circle1Base)).contMDiffAt
                (cS.open_source.mem_nhds (by change (Fp l y).snd ∈ cS.source; rw [hy_snd]; exact mem_chart_source _ _))
            exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
          have hfderiv_cont : ContinuousAt (fderiv ℝ (cS ∘ ProdCircle.snd ∘ Fp l)) y :=
            hcd_loc.continuousAt_fderiv (by simp)
          have hfd_un : ∀ᶠ n in atTop, fderiv ℝ (cS ∘ ProdCircle.snd ∘ Fp l) (u n) = 0 := by
            filter_upwards [hlim.eventually hnhds] with n ⟨hnO, hncS⟩
            have hd1 : MDifferentiableAt (𝓡 m) (𝓡 1) (ProdCircle.snd ∘ Fp l) (u n) :=
              (hC1_snd.contMDiffAt (hO_open.mem_nhds hnO)).mdifferentiableAt (by simp)
            have hd2 : MDifferentiableAt (𝓡 1) (𝓡 1) cS ((ProdCircle.snd ∘ Fp l) (u n)) :=
              ((contMDiffOn_chart (n := ∞) (x := circle1Base)).contMDiffAt (cS.open_source.mem_nhds hncS)).mdifferentiableAt (by simp)
            have hmf : mfderiv (𝓡 m) (𝓡 1) (cS ∘ ProdCircle.snd ∘ Fp l) (u n) =
                fderiv ℝ (cS ∘ ProdCircle.snd ∘ Fp l) (u n) := mfderiv_eq_fderiv
            rw [← hmf, mfderiv_comp (u n) hd2 hd1, (hu n).2.2, ContinuousLinearMap.comp_zero]
            rfl
          have hfd_y0 : fderiv ℝ (cS ∘ ProdCircle.snd ∘ Fp l) y = 0 := by
            have h1 : Tendsto (fun n => fderiv ℝ (cS ∘ ProdCircle.snd ∘ Fp l) (u n)) atTop
                (𝓝 (fderiv ℝ (cS ∘ ProdCircle.snd ∘ Fp l) y)) := hfderiv_cont.tendsto.comp hlim
            have h2 : Tendsto (fun n => fderiv ℝ (cS ∘ ProdCircle.snd ∘ Fp l) (u n)) atTop (𝓝 0) :=
              tendsto_const_nhds.congr' (hfd_un.mono fun _ h => h.symm)
            exact tendsto_nhds_unique h1 h2
          have hd1 : MDifferentiableAt (𝓡 m) (𝓡 1) (ProdCircle.snd ∘ Fp l) y :=
            (hC1_snd.contMDiffAt (hO_open.mem_nhds hyO)).mdifferentiableAt (by simp)
          have hd2 : MDifferentiableAt (𝓡 1) (𝓡 1) cS ((ProdCircle.snd ∘ Fp l) y) :=
            ((contMDiffOn_chart (n := ∞) (x := circle1Base)).contMDiffAt
              (cS.open_source.mem_nhds (by change (Fp l y).snd ∈ cS.source; rw [hy_snd]; exact mem_chart_source _ _))).mdifferentiableAt (by simp)
          have hmf_y : mfderiv (𝓡 m) (𝓡 1) (cS ∘ ProdCircle.snd ∘ Fp l) y =
              fderiv ℝ (cS ∘ ProdCircle.snd ∘ Fp l) y := mfderiv_eq_fderiv
          rw [← hmf_y, mfderiv_comp y hd2 hd1] at hfd_y0
          have hcS_self : ∀ z : Eu 1,
              (mfderiv (𝓡 1) (𝓡 1) cS ((ProdCircle.snd ∘ Fp l) y) z : Eu 1) = z := by
            intro z
            have hev : (cS ∘ cS.symm) =ᶠ[𝓝 (cS circle1Base)] id := by
              filter_upwards [cS.open_target.mem_nhds (mem_chart_target _ _)] with w hw
              exact cS.right_inv hw
            have hd2' : MDifferentiableAt (𝓡 1) (𝓡 1) cS (cS.symm (cS circle1Base)) := by
              rw [cS.left_inv (mem_chart_source _ _)]
              change MDifferentiableAt (𝓡 1) (𝓡 1) cS (Fp l y).snd at hd2
              rwa [hy_snd] at hd2
            have h2 := mfderiv_comp (cS circle1Base) hd2'
              (((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
                (cS.open_target.mem_nhds (mem_chart_target _ _))).mdifferentiableAt (by simp))
            rw [hev.mfderiv_eq, mfderiv_id, cS.left_inv (mem_chart_source _ _)] at h2
            have h1 : mfderiv (𝓡 1) (𝓡 1) cS.symm (cS circle1Base) z = z :=
              congrArg (fun L : Eu 1 →L[ℝ] Eu 1 => L z) (chartD_self circle1Base)
            have h3 := congrArg (fun L : Eu 1 →L[ℝ] Eu 1 => L z) h2
            change z = (mfderiv (𝓡 1) (𝓡 1) cS circle1Base (mfderiv (𝓡 1) (𝓡 1) cS.symm (cS circle1Base) z) : Eu 1) at h3
            rw [h1] at h3
            change (mfderiv (𝓡 1) (𝓡 1) cS (Fp l y).snd z : Eu 1) = z
            rw [hy_snd]
            exact h3.symm
          ext w
          have h0 := congrArg (fun L => L w) hfd_y0
          change (mfderiv (𝓡 1) (𝓡 1) cS ((ProdCircle.snd ∘ Fp l) y)
            (mfderiv (𝓡 m) (𝓡 1) (ProdCircle.snd ∘ Fp l) y w) : Eu 1) = (0 : Eu 1) at h0
          exact (hcS_self (mfderiv (𝓡 m) (𝓡 1) (ProdCircle.snd ∘ Fp l) y w)).symm.trans h0
        exact ⟨hyK, hy_snd, hy_deriv⟩
      refine ⟨hKl.of_isClosed_subset hK'_closed inter_subset_left, ?_, O, hO_open,
        inter_subset_left.trans hKO,
        (ProdCircle.contMDiff_fst.of_le (by simp)).comp_contMDiffOn hC1, ?_⟩
      · intro a ha b hb hab
        apply hInjl ha.1 hb.1
        apply ProdCircle.toProdHomeo.injective
        exact Prod.ext hab (ha.2.1.trans hb.2.1.symm)
      · intro y hy v w hvw
        have hFp_diff : MDifferentiableAt (𝓡 m) (𝓡 (k + 1)) (Fp l) y :=
          (hC1.contMDiffAt (hO_open.mem_nhds (hKO hy.1))).mdifferentiableAt (by simp)
        have hsub : mfderiv (𝓡 m) (𝓡 k) (F l) y (v - w) = 0 := by rw [map_sub, hvw, sub_self]
        have h1 : mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst (Fp l y)
            (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (v - w)) = 0 := by
          have hc := mfderiv_comp y (ProdCircle.contMDiff_fst.mdifferentiable (by simp) _) hFp_diff
          have h := congrArg (fun L : TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 k) (F l y) => L (v - w)) hc
          rw [ContinuousLinearMap.comp_apply] at h
          rw [← h]; exact hsub
        have h2 : mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd (Fp l y)
            (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (v - w)) = 0 := by
          have hc := mfderiv_comp y (ProdCircle.contMDiff_snd.mdifferentiable (by simp) _) hFp_diff
          have h := congrArg (fun L : TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 1) (Fp l y).snd => L (v - w)) hc
          rw [ContinuousLinearMap.comp_apply] at h
          rw [← h, hy.2.2]; rfl
        have h0 : mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (v - w) = 0 :=
          ProdCircle.mfderiv_fst_snd_injective (Fp l y) h1 h2
        exact sub_eq_zero.mp (hdF y hy.1 (h0.trans (map_zero _).symm))
    -- Now show `(pieceVarifold G (Fp l) (K l)).map invSlice = pieceVarifold g (F l) (K' l)` for each `l`!
    have hpiece_pull : ∀ l,
        (pieceVarifold G (Fp l) (K l)).map invSlice = pieceVarifold g (F l) (K' l) := by
      intro l
      rcases hFK l with ⟨hKl, hInjl, O, hO_open, hKO, hC1, hdF⟩
      rcases hK'_props l with ⟨hK'l, hInj'l, _, _, _, _, hdF'⟩
      -- First: `pieceVarifold G (Fp l) (K l) ≤ Wp.restrict (Plane.pt ⁻¹' Up) ≤ Wp`, so
      -- `pieceVarifold G (Fp l) (K l) (range e₀)ᶜ = 0`!
      have hle_Wp : pieceVarifold G (Fp l) (K l) ≤ Wp :=
        (Measure.le_sum _ l).trans (hWp_int_eq ▸ Measure.restrict_le_self)
      have hnull_e0 : pieceVarifold G (Fp l) (K l) (range e₀)ᶜ = 0 :=
        measure_mono_null (subset_refl _) (le_antisymm
          ((hle_Wp (range e₀)ᶜ).trans (by
            have h0 : Wp (range e₀)ᶜ = 0 := by rwa [ae_iff] at hWp_mem_range
            rw [h0])) bot_le)
      -- Show `volume (K l \ K' l) = 0`!
      have hvol_diff : volume (K l \ K' l) = 0 := by
        have hpiece_C1 : IsC1Piece m PMan (Fp l) (K l) :=
          ⟨hKl.measurableSet, (hKl.image_of_continuousOn (hC1.continuousOn.mono hKO)).isClosed.measurableSet,
            hInjl, O, hO_open, by rwa [hKl.isClosed.closure_eq], by rwa [hKl.isClosed.closure_eq], hC1,
            by rwa [hKl.isClosed.closure_eq]⟩
        have htp_cont : ContinuousOn (tangentPlaneMap (Fp l)) (K l) :=
          hpiece_C1.continuousOn_tangentPlaneMap
        let μl : Measure (Eu m) :=
          (volume.restrict (K l)).withDensity fun y => ENNReal.ofReal (areaDensity G (Fp l) y)
        have hμl_compl : μl (K l)ᶜ = 0 := by
          rw [withDensity_apply _ hKl.measurableSet.compl,
            Measure.restrict_restrict hKl.measurableSet.compl, compl_inter_self,
            Measure.restrict_empty, lintegral_zero_measure]
        have hμl_restr : μl.restrict (K l) = μl :=
          Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμl_compl)
        have htp_aem : AEMeasurable (tangentPlaneMap (Fp l)) μl := by
          rw [← hμl_restr]; exact htp_cont.aemeasurable hKl.measurableSet
        have hμl_null : μl (tangentPlaneMap (Fp l) ⁻¹' (range e₀)ᶜ) = 0 := by
          have h1 := Measure.map_apply_of_aemeasurable htp_aem he₀_emb.isClosed_range.measurableSet.compl
          change pieceVarifold G (Fp l) (K l) (range e₀)ᶜ = μl (tangentPlaneMap (Fp l) ⁻¹' (range e₀)ᶜ) at h1
          rw [← h1, hnull_e0]
        -- Show `K l \ K' l ⊆ tangentPlaneMap (Fp l) ⁻¹' (range e₀)ᶜ`!
        have hsub_pre : K l \ K' l ⊆ tangentPlaneMap (Fp l) ⁻¹' (range e₀)ᶜ := by
          rintro y ⟨hyK, hyNot⟩ ⟨P, hP⟩
          apply hyNot
          refine ⟨hyK, ?_, ?_⟩
          · have hpt := congrArg Plane.pt hP
            exact (congrArg ProdCircle.snd hpt).symm
          · ext v
            dsimp only [tangentPlaneMap, e₀, slicePlane] at hP
            have hdir_eq : (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y).range =
                P.dir.map (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) P.pt).toLinearMap :=
              ((Plane.mk.injEq _ _ _ _).mp hP.symm).2
            have hex_u : ∃ u : Eu k,
                (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) P.pt) u =
                  (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y) v := by
              have h1 : mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y v ∈ (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y).range := ⟨v, rfl⟩
              have h2 : (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y v : Eu (k + 1)) ∈
                  P.dir.map (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) P.pt).toLinearMap :=
                hdir_eq ▸ h1
              rcases h2 with ⟨u, _, hu⟩
              exact ⟨u, hu⟩
            rcases hex_u with ⟨u, hu⟩
            have hFp_diff : MDifferentiableAt (𝓡 m) (𝓡 (k + 1)) (Fp l) y :=
              (hC1.contMDiffAt (hO_open.mem_nhds (hKO hyK))).mdifferentiableAt (by simp)
            rw [mfderiv_comp y (ProdCircle.contMDiff_snd.mdifferentiable (by simp) _) hFp_diff,
              ContinuousLinearMap.comp_apply]
            change (mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd (Fp l y))
                ((mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y) v) = (0 : Eu 1)
            rw [ProdCircle.mfderiv_snd_eq]
            change ((prodEuEquiv k).symm ((mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y) v : Eu (k + 1))).2 = 0
            rw [← hu]
            change ((prodEuEquiv k).symm
              ((mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) P.pt) u : Eu (k + 1))).2 = 0
            rw [ProdCircle.mfderiv_slice_eq]
            change ((prodEuEquiv k).symm (prodEuEquiv k (u, (0 : Eu 1)))).2 = 0
            rw [(prodEuEquiv k).symm_apply_apply]
        have hμl_diff0 : μl (K l \ K' l) = 0 := measure_mono_null hsub_pre hμl_null
        rw [withDensity_apply _ (hKl.measurableSet.diff hK'l.measurableSet)] at hμl_diff0
        -- Show `areaDensity G (Fp l)` is continuous on `K l` via `A_P.tensor G` and strictly positive on `K l`!
        let AP := canonicalAmbient PMan
        have hAP_mem : ∀ p : PMan, AP.e.1 p ∈ AP.O := fun p =>
          AP.cutoff_support (subset_tsupport _ (by
            rw [Function.mem_support]
            have h1 : AP.χ (AP.e.1 p) = 1 := AP.cutoff_one _ (AP.range_subset ⟨p, rfl⟩)
            rw [h1]; exact one_ne_zero))
        have hG_amb_eq : ∀ y ∈ K l, ∀ i j : Fin m,
            G.1 (Fp l y)
              (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (EuclideanSpace.single i 1))
              (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (EuclideanSpace.single j 1)) =
            BForm.bil (AP.tensor G (AP.e.1 (Fp l y)))
              (fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single i 1))
              (fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single j 1)) := by
          intro y hy i j
          have hFp_diff : MDifferentiableAt (𝓡 m) (𝓡 (k + 1)) (Fp l) y :=
            (hC1.contMDiffAt (hO_open.mem_nhds (hKO hy))).mdifferentiableAt (by simp)
          have hcomp : ∀ r : Fin m,
              fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single r 1) =
                mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 (Fp l y)
                  (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (EuclideanSpace.single r 1)) := fun r => by
            have h1 : mfderiv (𝓡 m) (𝓡 AP.N) (AP.e.1 ∘ Fp l) y = fderiv ℝ (AP.e.1 ∘ Fp l) y :=
              mfderiv_eq_fderiv
            have h2 := mfderiv_comp y (AP.e.2.1.mdifferentiable (by simp) _) hFp_diff
            rw [h1] at h2
            exact congrArg (fun L : Eu m →L[ℝ] Eu AP.N => L (EuclideanSpace.single r 1)) h2
          have hret_d : ∀ w : TangentSpace (𝓡 (k + 1)) (Fp l y),
              AP.dρ (AP.e.1 (Fp l y)) (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 (Fp l y) w) = w := by
            intro w
            have hdρ : MDifferentiableAt (𝓡 AP.N) (𝓡 (k + 1)) AP.ρ (AP.e.1 (Fp l y)) :=
              (AP.smooth.contMDiffAt (AP.isOpen.mem_nhds (hAP_mem (Fp l y)))).mdifferentiableAt (by simp)
            have hc := mfderiv_comp (Fp l y) hdρ (AP.e.2.1.mdifferentiable (by simp) _)
            have hid : AP.ρ ∘ AP.e.1 = id := funext AP.retract
            rw [hid, mfderiv_id] at hc
            exact (congrArg (fun L : TangentSpace (𝓡 (k + 1)) (Fp l y) →L[ℝ] TangentSpace (𝓡 (k + 1)) (Fp l y) => L w) hc).symm
          rw [hcomp i, hcomp j]
          have hbil := AP.bil_tensor G (AP.e.1 (Fp l y))
            (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 (Fp l y)
              (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (EuclideanSpace.single i 1)))
            (mfderiv (𝓡 (k + 1)) (𝓡 AP.N) AP.e.1 (Fp l y)
              (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (EuclideanSpace.single j 1)))
          rw [hbil, AP.cutoff_one _ (AP.range_subset ⟨Fp l y, rfl⟩), one_mul,
            AP.retract, hret_d, hret_d]
        have hdens_cont : ContinuousOn (areaDensity G (Fp l)) (K l) := by
          have hcd1 : ContDiffOn ℝ 1 (AP.e.1 ∘ Fp l) O :=
            (contMDiffOn_iff_contDiffOn (f := AP.e.1 ∘ Fp l)).1
              ((AP.e.2.1.of_le (by simp)).comp_contMDiffOn hC1)
          have hfd_cont : ContinuousOn (fderiv ℝ (AP.e.1 ∘ Fp l)) O :=
            hcd1.continuousOn_fderiv_of_isOpen hO_open le_rfl
          have htensor_cont : Continuous (AP.tensor G) := by
            have hconst_path : IsSmoothPath (fun _ : ℝ => G) := by
              have h1 := isSmoothPath_line G (0 : SymTensor (k + 1) PMan)
              simpa using h1
            have h2 := (AP.contDiff_tensor hconst_path).continuous
            exact h2.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
          have hmat_cont : ContinuousOn
              (fun y : Eu m => Matrix.of fun i j : Fin m =>
                BForm.bil (AP.tensor G (AP.e.1 (Fp l y)))
                  (fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single i 1))
                  (fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single j 1))) (K l) := by
            change ContinuousOn
              (fun (y : Eu m) (i j : Fin m) =>
                BForm.bil (AP.tensor G (AP.e.1 (Fp l y)))
                  (fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single i 1))
                  (fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single j 1))) (K l)
            rw [continuousOn_pi]
            intro i
            rw [continuousOn_pi]
            intro j
            have h1 : ContinuousOn (fun y => BForm.bil (AP.tensor G (AP.e.1 (Fp l y)))) (K l) :=
              (BForm.bil (V := Eu AP.N)).continuous.comp_continuousOn
                (htensor_cont.comp_continuousOn (hcd1.continuousOn.mono hKO))
            have h2 : ContinuousOn (fun y => fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single i 1)) (K l) :=
              (ContinuousLinearMap.apply ℝ (Eu AP.N) (EuclideanSpace.single i 1)).continuous.comp_continuousOn
                (hfd_cont.mono hKO)
            have h3 : ContinuousOn (fun y => fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single j 1)) (K l) :=
              (ContinuousLinearMap.apply ℝ (Eu AP.N) (EuclideanSpace.single j 1)).continuous.comp_continuousOn
                (hfd_cont.mono hKO)
            exact (h1.clm_apply h2).clm_apply h3
          have hsqrt_cont : ContinuousOn
              (fun y : Eu m => Real.sqrt ((Matrix.of fun i j : Fin m =>
                BForm.bil (AP.tensor G (AP.e.1 (Fp l y)))
                  (fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single i 1))
                  (fderiv ℝ (AP.e.1 ∘ Fp l) y (EuclideanSpace.single j 1))).det)) (K l) :=
            Real.continuous_sqrt.comp_continuousOn
              ((continuous_matrix_det_av (ι := Fin m)).comp_continuousOn hmat_cont)
          refine hsqrt_cont.congr fun y hy => ?_
          unfold areaDensity gram
          congr 2; ext i j
          exact hG_amb_eq y hy i j
        have hdens_aem : AEMeasurable (fun y => ENNReal.ofReal (areaDensity G (Fp l) y))
            ((volume.restrict (K l)).restrict (K l \ K' l)) := by
          have hcont' : ContinuousOn (fun y => ENNReal.ofReal (areaDensity G (Fp l) y)) (K l \ K' l) :=
            (ENNReal.continuous_ofReal.comp_continuousOn hdens_cont).mono sdiff_subset
          exact hcont'.aemeasurable (hKl.measurableSet.diff hK'l.measurableSet)
        rw [lintegral_eq_zero_iff' hdens_aem] at hμl_diff0
        have hpos : ∀ y ∈ K l, 0 < areaDensity G (Fp l) y := fun y hy => by
          unfold areaDensity
          refine Real.sqrt_pos.mpr ?_
          exact det_gram_pos hG_met (Fp l y) (linearIndependent_unit.map'
            (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y).toLinearMap (LinearMap.ker_eq_bot.2 (hdF y hy)))
        have hsub_null : K l \ K' l ⊆ {y | ENNReal.ofReal (areaDensity G (Fp l) y) ≠ 0} := by
          intro y hy
          exact ne_of_gt (ENNReal.ofReal_pos.mpr (hpos y hy.1))
        have hzero_restr : ((volume.restrict (K l)).restrict (K l \ K' l)) (K l \ K' l) = 0 := by
          have hae0 : ∀ᵐ y ∂((volume.restrict (K l)).restrict (K l \ K' l)),
              ENNReal.ofReal (areaDensity G (Fp l) y) = 0 := hμl_diff0
          rw [ae_iff] at hae0
          exact measure_mono_null hsub_null hae0
        rw [Measure.restrict_restrict (hKl.measurableSet.diff hK'l.measurableSet),
          inter_eq_left.mpr sdiff_subset, Measure.restrict_apply_self] at hzero_restr
        exact hzero_restr
      -- With `volume (K l \ K' l) = 0`, `volume.restrict (K l) = volume.restrict (K' l)`!
      have hvol_eq : volume.restrict (K l) = volume.restrict (K' l) := by
        ext t ht
        rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
        have h1 : t ∩ K l = (t ∩ K' l) ∪ (t ∩ (K l \ K' l)) := by
          ext y; constructor
          · rintro ⟨hyt, hyK⟩; by_cases h : y ∈ K' l
            · exact Or.inl ⟨hyt, h⟩
            · exact Or.inr ⟨hyt, hyK, h⟩
          · rintro (⟨hyt, hyK'⟩ | ⟨hyt, hyK, _⟩)
            · exact ⟨hyt, hyK'.1⟩
            · exact ⟨hyt, hyK⟩
        rw [h1]
        have hzero : volume (t ∩ (K l \ K' l)) = 0 :=
          measure_mono_null inter_subset_right hvol_diff
        exact le_antisymm
          ((measure_union_le _ _).trans (by rw [hzero, add_zero]))
          (measure_mono subset_union_left)
      -- On `K' l`, `areaDensity G (Fp l) y = areaDensity g (F l) y` and
      -- `invSlice (tangentPlaneMap (Fp l) y) = tangentPlaneMap (F l) y`!
      have hdens_eq : ∀ y ∈ K' l, areaDensity G (Fp l) y = areaDensity g (F l) y := by
        intro y hy
        have hFp_diff : MDifferentiableAt (𝓡 m) (𝓡 (k + 1)) (Fp l) y :=
          (hC1.contMDiffAt (hO_open.mem_nhds (hKO hy.1))).mdifferentiableAt (by simp)
        unfold areaDensity gram
        congr 2
        ext i j
        let ei : Fin m → TangentSpace (𝓡 m) y := fun r => EuclideanSpace.single r 1
        change (prodCircleMetric M' γ hγ_sm gS1).1 (Fp l y)
            (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (ei i))
            (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (ei j)) =
          g.1 (F l y) (mfderiv (𝓡 m) (𝓡 k) (F l) y (ei i))
            (mfderiv (𝓡 m) (𝓡 k) (F l) y (ei j))
        rw [prodCircleMetric_apply]
        have hc1 : ∀ r : Fin m,
            mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst (Fp l y)
              (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (ei r)) =
            mfderiv (𝓡 m) (𝓡 k) (F l) y (ei r) := fun r => by
          have hc := mfderiv_comp y (ProdCircle.contMDiff_fst.mdifferentiable (by simp) _) hFp_diff
          exact (congrArg (fun L : TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 k) (F l y) => L (ei r)) hc).symm
        have hc2 : ∀ r : Fin m,
            mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd (Fp l y)
              (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y (ei r)) = 0 := fun r => by
          have hc := mfderiv_comp y (ProdCircle.contMDiff_snd.mdifferentiable (by simp) _) hFp_diff
          have := congrArg (fun L : TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 1) (Fp l y).snd => L (ei r)) hc
          simpa [hy.2.2] using this.symm
        rw [hc1 i, hc1 j, hc2 i, hc2 j, hy.2.1, circle1Sin_base, hγ0]
        simp [F]
      have htp_eq : ∀ y ∈ K' l, invSlice (tangentPlaneMap (Fp l) y) = tangentPlaneMap (F l) y := by
        intro y hy
        have hFp_diff : MDifferentiableAt (𝓡 m) (𝓡 (k + 1)) (Fp l) y :=
          (hC1.contMDiffAt (hO_open.mem_nhds (hKO hy.1))).mdifferentiableAt (by simp)
        suffices h : tangentPlaneMap (Fp l) y = e₀ (tangentPlaneMap (F l) y) by
          rw [h, hinv_left]
        have hpt_eq : Fp l y = ProdCircle.slice circle1Base (F l y) := by
          apply ProdCircle.toProdHomeo.injective
          exact Prod.ext rfl hy.2.1
        change (⟨Fp l y, (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y).range⟩ : Plane (k + 1) PMan) =
          ⟨ProdCircle.slice circle1Base (F l y),
            (mfderiv (𝓡 m) (𝓡 k) (F l) y).range.map
              (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) (F l y)).toLinearMap⟩
        have hdir_eq : (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y).range =
            (mfderiv (𝓡 m) (𝓡 k) (F l) y).range.map
              (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) (F l y)).toLinearMap := by
          ext w
          simp only [LinearMap.mem_range, Submodule.mem_map]
          constructor
          · rintro ⟨v, rfl⟩
            refine ⟨mfderiv (𝓡 m) (𝓡 k) (F l) y v, ⟨v, rfl⟩, ?_⟩
            have hc1 : (mfderiv (𝓡 m) (𝓡 k) (F l) y v : Eu k) =
                ((prodEuEquiv k).symm (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y v : Eu (k + 1))).1 := by
              have hc := congrArg (fun L : TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 k) (F l y) => L v)
                (mfderiv_comp y (ProdCircle.contMDiff_fst.mdifferentiable (by simp) _) hFp_diff)
              change (mfderiv (𝓡 m) (𝓡 k) (ProdCircle.fst ∘ Fp l) y v : Eu k) = _
              rw [hc, ContinuousLinearMap.comp_apply, ProdCircle.mfderiv_fst_eq]; rfl
            have hc2 : ((prodEuEquiv k).symm (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y v : Eu (k + 1))).2 = 0 := by
              have hc := congrArg (fun L : TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 1) (Fp l y).snd => L v)
                (mfderiv_comp y (ProdCircle.contMDiff_snd.mdifferentiable (by simp) _) hFp_diff)
              rw [hy.2.2, ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
                ProdCircle.mfderiv_snd_eq] at hc
              exact hc.symm
            change (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) (F l y)
              (mfderiv (𝓡 m) (𝓡 k) (F l) y v) : Eu (k + 1)) =
              (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y v : Eu (k + 1))
            rw [ProdCircle.mfderiv_slice_eq]
            apply (prodEuEquiv k).symm.injective
            refine Prod.ext ?_ ?_
            · change ((prodEuEquiv k).symm (prodEuEquiv k ((mfderiv (𝓡 m) (𝓡 k) (F l) y v : Eu k), (0 : Eu 1)))).1 = _
              rw [(prodEuEquiv k).symm_apply_apply]; exact hc1
            · change ((prodEuEquiv k).symm (prodEuEquiv k ((mfderiv (𝓡 m) (𝓡 k) (F l) y v : Eu k), (0 : Eu 1)))).2 = _
              rw [(prodEuEquiv k).symm_apply_apply]; exact hc2.symm
          · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
            refine ⟨v, ?_⟩
            have hc1 : (mfderiv (𝓡 m) (𝓡 k) (F l) y v : Eu k) =
                ((prodEuEquiv k).symm (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y v : Eu (k + 1))).1 := by
              have hc := congrArg (fun L : TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 k) (F l y) => L v)
                (mfderiv_comp y (ProdCircle.contMDiff_fst.mdifferentiable (by simp) _) hFp_diff)
              change (mfderiv (𝓡 m) (𝓡 k) (ProdCircle.fst ∘ Fp l) y v : Eu k) = _
              rw [hc, ContinuousLinearMap.comp_apply, ProdCircle.mfderiv_fst_eq]; rfl
            have hc2 : ((prodEuEquiv k).symm (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y v : Eu (k + 1))).2 = 0 := by
              have hc := congrArg (fun L : TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 1) (Fp l y).snd => L v)
                (mfderiv_comp y (ProdCircle.contMDiff_snd.mdifferentiable (by simp) _) hFp_diff)
              rw [hy.2.2, ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
                ProdCircle.mfderiv_snd_eq] at hc
              exact hc.symm
            change (mfderiv (𝓡 m) (𝓡 (k + 1)) (Fp l) y v : Eu (k + 1)) =
              (mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) (F l y)
                (mfderiv (𝓡 m) (𝓡 k) (F l) y v) : Eu (k + 1))
            rw [ProdCircle.mfderiv_slice_eq]
            apply (prodEuEquiv k).symm.injective
            refine Prod.ext ?_ ?_
            · change _ = ((prodEuEquiv k).symm (prodEuEquiv k ((mfderiv (𝓡 m) (𝓡 k) (F l) y v : Eu k), (0 : Eu 1)))).1
              rw [(prodEuEquiv k).symm_apply_apply]; exact hc1.symm
            · change _ = ((prodEuEquiv k).symm (prodEuEquiv k ((mfderiv (𝓡 m) (𝓡 k) (F l) y v : Eu k), (0 : Eu 1)))).2
              rw [(prodEuEquiv k).symm_apply_apply]; exact hc2
        exact plane_ext_eq hpt_eq hdir_eq
      -- Put it all together!
      unfold pieceVarifold
      rw [hvol_eq]
      let μ' : Measure (Eu m) :=
        (volume.restrict (K' l)).withDensity fun y => ENNReal.ofReal (areaDensity g (F l) y)
      have hμ'_eq : (volume.restrict (K' l)).withDensity (fun y => ENNReal.ofReal (areaDensity G (Fp l) y)) = μ' := by
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem hK'l.measurableSet] with y hy
        rw [hdens_eq y hy]
      rw [hμ'_eq]
      have hμ'_compl : μ' (K' l)ᶜ = 0 := by
        rw [withDensity_apply _ hK'l.measurableSet.compl,
          Measure.restrict_restrict hK'l.measurableSet.compl, compl_inter_self,
          Measure.restrict_empty, lintegral_zero_measure]
      have hμ'_ae : ∀ᵐ y ∂μ', y ∈ K' l := by rw [ae_iff]; exact hμ'_compl
      have hμ'_restr : μ'.restrict (K' l) = μ' := Measure.restrict_eq_self_of_ae_mem hμ'_ae
      have hpiece_C1 : IsC1Piece m PMan (Fp l) (K' l) :=
        ⟨hK'l.measurableSet,
          (hK'l.image_of_continuousOn (hC1.continuousOn.mono (inter_subset_left.trans hKO))).isClosed.measurableSet,
          hInjl.mono inter_subset_left, O, hO_open,
          by rw [hK'l.isClosed.closure_eq]; exact inter_subset_left.trans hKO,
          by rwa [hK'l.isClosed.closure_eq], hC1,
          by rw [hK'l.isClosed.closure_eq]; exact fun y hy => hdF y hy.1⟩
      have htp_aem : AEMeasurable (tangentPlaneMap (Fp l)) μ' := by
        rw [← hμ'_restr]
        exact hpiece_C1.continuousOn_tangentPlaneMap.aemeasurable hK'l.measurableSet
      change (μ'.map (tangentPlaneMap (Fp l))).map invSlice = μ'.map (tangentPlaneMap (F l))
      rw [AEMeasurable.map_map_of_aemeasurable hinv_meas.aemeasurable htp_aem]
      refine Measure.map_congr ?_
      filter_upwards [hμ'_ae] with y hy
      exact htp_eq y hy
    refine ⟨?_, F, K', hK'_props, ?_⟩
    · rw [hW_restr_eq, Measure.map_apply hinv_meas MeasurableSet.univ, preimage_univ]
      exact hWp_int_fin
    · rw [hW_restr_eq, hWp_int_eq, Measure.map_sum hinv_meas.aemeasurable]
      congr 1
      funext l
      exact hpiece_pull l
  · -- `IsStationaryIn g U W`: 5-line exact pullback of `Ψ (u, p) = ⟨Φ (u, p.fst), p.snd⟩`!
    intro Φ K hΦ hΦ0 hK hKU hΦout
    let Ψ : ℝ × PMan → PMan := fun up => ⟨Φ (up.1, up.2.fst), up.2.snd⟩
    have hΨ_sm : ContMDiff (𝓘(ℝ).prod (𝓡 (k + 1))) (𝓡 (k + 1)) ∞ Ψ :=
      ProdCircle.contMDiff_ofProd.comp
        ((hΦ.comp (contMDiff_fst.prodMk (ProdCircle.contMDiff_fst.comp contMDiff_snd))).prodMk
          (ProdCircle.contMDiff_snd.comp contMDiff_snd))
    have hΨ0 : ∀ p : PMan, Ψ (0, p) = p := fun ⟨x, q⟩ => by simp [Ψ, hΦ0]
    let Kp : Set PMan := ProdCircle.ofProd '' (K ×ˢ (univ : Set circle1))
    have hKp : IsCompact Kp := (hK.prod isCompact_univ).image ProdCircle.toProdHomeo.symm.continuous
    have hKp_sub : Kp ⊆ Up := by
      rintro _ ⟨⟨x, q⟩, ⟨hx, _⟩, rfl⟩; exact hKU hx
    have hΨout : ∀ u (p : PMan), p ∉ Kp → Ψ (u, p) = p := by
      intro u ⟨x, q⟩ hp
      have hx : x ∉ K := fun hxK => hp ⟨(x, q), ⟨hxK, mem_univ _⟩, rfl⟩
      simp [Ψ, hΦout u x hx]
    have hstat_Wp := hWp_stat Ψ Kp hΨ_sm hΨ0 hKp hKp_sub hΨout
    -- Show `planeJacobian G (Ψ u) (e₀ P) = planeJacobian g (Φ u) P` for ALL `u, P`!
    have hpj_eq : ∀ (u : ℝ) (P : Plane k M'),
        planeJacobian G (fun p => Ψ (u, p)) (e₀ P) = planeJacobian g (fun x => Φ (u, x)) P := by
      intro u P
      let b := Module.finBasis ℝ P.dir
      let d := Module.finrank ℝ P.dir
      let L_sl := mfderiv (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) P.pt
      let e_dir : P.dir ≃ₗ[ℝ] (e₀ P).dir :=
        LinearEquiv.ofInjective (L_sl.toLinearMap.domRestrict P.dir)
          (fun x y hxy => Subtype.ext (ProdCircle.mfderiv_slice_injective circle1Base P.pt (by simpa using hxy)))
        |>.trans (LinearEquiv.ofEq _ _ (by
          ext w
          simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, e₀, slicePlane, Submodule.mem_map]
          constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩))
      let bp : Module.Basis (Fin d) ℝ (e₀ P).dir := b.map e_dir
      unfold planeJacobian
      congr 1
      let β₁ : LinearMap.BilinForm ℝ (e₀ P).dir :=
        LinearMap.mk₂ ℝ
          (fun x y => G.1 (Ψ (u, ProdCircle.slice circle1Base P.pt))
            (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice circle1Base P.pt) x.1)
            (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice circle1Base P.pt) y.1))
          (fun x y z => by
            change G.1 _ (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) _ (x.1 + y.1)) _ = _
            rw [map_add, map_add]; rfl)
          (fun c x y => by
            change G.1 _ (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) _ (c • x.1)) _ = _
            rw [map_smul, map_smul]; rfl)
          (fun x y z => by
            change G.1 _ _ (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) _ (y.1 + z.1)) = _
            rw [map_add, map_add]; rfl)
          (fun c x y => by
            change G.1 _ _ (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) _ (c • y.1)) = _
            rw [map_smul, map_smul]; rfl)
      let β₂ : LinearMap.BilinForm ℝ (e₀ P).dir :=
        LinearMap.mk₂ ℝ (fun x y => G.1 (ProdCircle.slice circle1Base P.pt) x.1 y.1)
          (fun x y z => by
            change G.1 _ (x.1 + y.1) z.1 = _
            rw [map_add]; rfl)
          (fun c x y => by
            change G.1 _ (c • x.1) y.1 = _
            rw [map_smul]; rfl)
          (fun x y z => by
            change G.1 _ x.1 (y.1 + z.1) = _
            rw [map_add]; rfl)
          (fun c x y => by
            change G.1 _ x.1 (c • y.1) = _
            rw [map_smul]; rfl)
      have hrat := gram_det_div_eq bp (Module.finBasis ℝ (e₀ P).dir) β₁ β₂
      change (Matrix.of fun i j => β₁ (Module.finBasis ℝ (e₀ P).dir i) (Module.finBasis ℝ (e₀ P).dir j)).det /
        (Matrix.of fun i j => β₂ (Module.finBasis ℝ (e₀ P).dir i) (Module.finBasis ℝ (e₀ P).dir j)).det = _
      rw [hrat]
      have hdΨ : MDifferentiableAt (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p))
          (ProdCircle.slice circle1Base P.pt) :=
        (hΨ_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
      have hdsl : MDifferentiableAt (𝓡 k) (𝓡 (k + 1)) (ProdCircle.slice circle1Base) P.pt :=
        (ProdCircle.contMDiff_slice circle1Base).mdifferentiable (by simp) P.pt
      have hd1 := ProdCircle.contMDiff_fst.mdifferentiable (by simp) (Ψ (u, ProdCircle.slice circle1Base P.pt))
      have hd2 := ProdCircle.contMDiff_snd.mdifferentiable (by simp) (Ψ (u, ProdCircle.slice circle1Base P.pt))
      have hnum : (Matrix.of fun i j : Fin d => β₁ (bp i) (bp j)) =
          gram g (Φ (u, P.pt)) fun i => mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt (b i) := by
        ext i j
        simp only [β₁, LinearMap.mk₂_apply, Matrix.of_apply, gram]
        change (prodCircleMetric M' γ hγ_sm gS1).1 (Ψ (u, ProdCircle.slice circle1Base P.pt))
            (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice circle1Base P.pt) (L_sl (b i).1))
            (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice circle1Base P.pt) (L_sl (b j).1)) = _
        rw [prodCircleMetric_apply]
        have hsnd_eq : (Ψ (u, ProdCircle.slice circle1Base P.pt)).snd = circle1Base := rfl
        have hfst_eq : (Ψ (u, ProdCircle.slice circle1Base P.pt)).fst = Φ (u, P.pt) := rfl
        have hchain1 : ∀ r : Fin d,
            mfderiv (𝓡 (k + 1)) (𝓡 k) ProdCircle.fst (Ψ (u, ProdCircle.slice circle1Base P.pt))
              (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice circle1Base P.pt) (L_sl (b r).1)) =
            mfderiv (𝓡 k) (𝓡 k) (fun x => Φ (u, x)) P.pt (b r).1 := fun r => by
          have hc := mfderiv_comp P.pt (hd1.comp (ProdCircle.slice circle1Base P.pt) hdΨ) hdsl
          have hc' := mfderiv_comp (ProdCircle.slice circle1Base P.pt) hd1 hdΨ
          have heq : (fun x => Φ (u, x)) = (ProdCircle.fst ∘ fun p => Ψ (u, p)) ∘ ProdCircle.slice circle1Base := rfl
          rw [heq, hc, hc']; rfl
        have hchain2 : ∀ r : Fin d,
            mfderiv (𝓡 (k + 1)) (𝓡 1) ProdCircle.snd (Ψ (u, ProdCircle.slice circle1Base P.pt))
              (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (fun p => Ψ (u, p)) (ProdCircle.slice circle1Base P.pt) (L_sl (b r).1)) = 0 := fun r => by
          have hc := mfderiv_comp P.pt (hd2.comp (ProdCircle.slice circle1Base P.pt) hdΨ) hdsl
          have hc' := mfderiv_comp (ProdCircle.slice circle1Base P.pt) hd2 hdΨ
          have heq : (fun _ : M' => circle1Base) = (ProdCircle.snd ∘ fun p => Ψ (u, p)) ∘ ProdCircle.slice circle1Base := rfl
          have h0 : mfderiv (𝓡 k) (𝓡 1) (fun _ : M' => circle1Base) P.pt = 0 := mfderiv_const
          rw [heq, hc, hc'] at h0
          exact congrArg (fun L : TangentSpace (𝓡 k) P.pt →L[ℝ] TangentSpace (𝓡 1) circle1Base => L (b r).1) h0
        rw [hchain1 i, hchain1 j, hchain2 i, hchain2 j, hsnd_eq, hfst_eq, circle1Sin_base, hγ0]
        simp
      have hden : (Matrix.of fun i j : Fin d => β₂ (bp i) (bp j)) =
          gram g P.pt fun i => (b i).1 := by
        ext i j
        simp only [β₂, LinearMap.mk₂_apply, Matrix.of_apply, gram]
        change (prodCircleMetric M' γ hγ_sm gS1).1 (ProdCircle.slice circle1Base P.pt) (L_sl (b i).1) (L_sl (b j).1) =
          g.1 P.pt (b i).1 (b j).1
        rw [prodCircleMetric_apply]
        have hsnd_sl : (ProdCircle.slice circle1Base P.pt).snd = circle1Base := rfl
        have hfst_sl : (ProdCircle.slice circle1Base P.pt).fst = P.pt := rfl
        simp only [L_sl, hsnd_sl, circle1Sin_base, hγ0, ProdCircle.mfderiv_fst_comp_slice,
          ProdCircle.mfderiv_snd_comp_slice, map_zero, zero_apply, add_zero]
        rfl
      rw [hnum, hden]
    -- Use `planeJacobian_C2_expansion` on `(g, Φ)` and `(G, Ψ)` to transfer first variation!
    obtain ⟨_, _, J₁g, _, _, _, hJ₁g_cont, _, hExpg⟩ :=
      planeJacobian_C2_expansion g hg Φ hΦ hΦ0
    obtain ⟨_, _, J₁G, _, _, _, hJ₁G_cont, _, hExpG⟩ :=
      planeJacobian_C2_expansion G hG_met Ψ hΨ_sm hΨ0
    have hW_fin : W univ ≠ ⊤ := by
      rw [Measure.map_apply hinv_meas MeasurableSet.univ, preimage_univ]
      exact hWp_m.1
    have hderiv_g := (hExpg W hW_fin).1
    have hderiv_G := (hExpG Wp hWp_m.1).1
    have hJ₁_eq : ∀ P : Plane k M', J₁G (e₀ P) = J₁g P := by
      intro P
      have h1 : HasDerivAt (fun u => planeJacobian G (fun p => Ψ (u, p)) (e₀ P)) (J₁G (e₀ P)) 0 := by
        simpa using (hExpG (Measure.dirac (e₀ P)) (by simp)).1
      have h2 : HasDerivAt (fun u => planeJacobian g (fun x => Φ (u, x)) P) (J₁g P) 0 := by
        simpa using (hExpg (Measure.dirac P) (by simp)).1
      simp_rw [hpj_eq _ P] at h1
      exact h1.unique h2
    have hint_eq : ∫ P, J₁g P ∂W = ∫ Q, J₁G Q ∂Wp := by
      rw [← hW_map_e0, integral_map he₀_emb.continuous.measurable.aemeasurable
        hJ₁G_cont.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun P => (hJ₁_eq P).symm)
    have hint_G0 : ∫ Q, J₁G Q ∂Wp = 0 := hderiv_G.unique hstat_Wp
    rw [hint_eq, hint_G0] at hderiv_g
    exact hderiv_g

end MinimalEquidistribution

