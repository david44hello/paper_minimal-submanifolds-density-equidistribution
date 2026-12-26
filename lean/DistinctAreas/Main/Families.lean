/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Assembly
public import DistinctAreas.Geometry.Weights
public import DistinctAreas.Geometry.AreaVarifold
public import DistinctAreas.Geometry.PlaneTrace
public import DistinctAreas.Main.WeightRelation

/-!
# The space of all metrics and the conformal classes

The two families of metrics of Theorem 1.1 have separating directions (Lemma 2.1 of the paper). So
Theorem 1.1 follows from the existence of local models.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The product of a smooth function and a tensor. -/
noncomputable def mulTensor (φ : SmoothFun n M) (g : SymTensor n M) : SymTensor n M :=
  ⟨⟨fun x => φ x • g.1 x, φ.contMDiff.smul_section g.1.contMDiff⟩, fun x v w => by
    have h := g.2 x v w
    change φ x • (g.1 x v w) = φ x • (g.1 x w v)
    rw [h]⟩

/-- The product with a function commutes with a conformal change. -/
private theorem mulTensor_conformal (φ u : SmoothFun n M) (g : SymTensor n M) :
    mulTensor φ (conformal u g) = conformal u (mulTensor φ g) := by
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change φ x * (Real.exp (2 * u x) * g.1 x v w) =
    Real.exp (2 * u x) * (φ x * g.1 x v w)
  ring

/-- The Gram matrix of the product of a function and a tensor. -/
private theorem gram_mulTensor (φ : SmoothFun n M) (g : SymTensor n M)
    (x : M) {ι : Type} (v : ι → TangentSpace (𝓡 n) x) :
    gram (mulTensor φ g) x v = φ x • gram g x v := by
  ext i j
  change φ x * g.1 x (v i) (v j) = φ x * g.1 x (v i) (v j)
  rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A line in the space of tensors is a smooth path with a constant time derivative. -/
theorem hasPathDeriv_line (p k : SymTensor n M) :
    HasPathDeriv (fun t : ℝ => p + t • k) fun _ => k := by
  refine ⟨isSmoothPath_line p k, ?_, ?_⟩
  · simpa only [smul_zero, add_zero] using
      (isSmoothPath_line k (0 : SymTensor n M))
  · intro t x v w
    change HasDerivAt
      (fun s : ℝ => p.1 x v w + s * k.1 x v w) (k.1 x v w) t
    have hmul :
        HasDerivAt (fun s : ℝ => s * k.1 x v w)
          ((1 : ℝ) * k.1 x v w) t :=
      (hasDerivAt_id t).mul_const (k.1 x v w)
    have hadd :
        HasDerivAt (fun s : ℝ => p.1 x v w + s * k.1 x v w)
          ((1 : ℝ) * k.1 x v w) t :=
      hmul.const_add (p.1 x v w)
    rw [one_mul] at hadd
    exact hadd

/-- The tensor `e^{2u} g₀` is a Riemannian metric if `g₀` is one. -/
theorem conformal_mem_Met (u : SmoothFun n M) {g₀ : SymTensor n M} (h₀ : g₀ ∈ Met n M) :
    conformal u g₀ ∈ Met n M := by
  intro x v hv
  change 0 < Real.exp (2 * u x) * g₀.1 x v v
  exact mul_pos (Real.exp_pos _) (h₀ x v hv)

/-- The product `φ k` depends continuously on the tensor `k`. -/
theorem continuous_mulTensor (φ : SmoothFun n M) :
    Continuous fun k : SymTensor n M => mulTensor φ k := by
  have h5 : FirstCountableTopology (SymTensor n M) :=
    @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _
      secondCountable_symTensor
  rw [continuous_iff_continuousAt]
  intro k
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨ν, hν⟩ := exists_smoothPath hs
  obtain ⟨γ, hγ, hγj, hγ0⟩ := hν ν fun _ => le_rfl
  refine ⟨ν, ?_⟩
  have h0 : IsSmoothPath fun t => mulTensor φ (γ t) := by
    rw [isSmoothPath_iff] at hγ ⊢
    intro p
    have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => funRep φ p z.2)
        (univ ×ˢ (chartAt (Eu n) p).target) :=
      (isRep_smoothFun.smooth φ p).comp contDiffOn_snd fun z hz => hz.2
    exact (h4.smul (hγ p)).congr fun z _ => rfl
  have h1 := isRep_symTensor.continuous_path rfl ((isSmoothPath_iff _).1 h0)
  have h2 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := (h1.tendsto 0).comp h2
  simp only [hγ0] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply, hγj]

/-- The path `e^{2 (u + t φ)} g₀` is smooth and has the time derivative `2 φ e^{2 (u + t φ)} g₀`. -/
theorem hasPathDeriv_conformal (u φ : SmoothFun n M) (g₀ : SymTensor n M) :
    HasPathDeriv (fun t : ℝ => conformal (u + t • φ) g₀)
      fun t => mulTensor ((2 : ℝ) • φ) (conformal (u + t • φ) g₀) := by
  refine ⟨isSmoothPath_conformal u φ g₀, ?_, ?_⟩
  · simpa only [mulTensor_conformal] using
      (isSmoothPath_conformal u φ (mulTensor ((2 : ℝ) • φ) g₀))
  · intro t x v w
    change HasDerivAt
      (fun s : ℝ => Real.exp (2 * (u x + s * φ x)) * g₀.1 x v w)
      ((2 * φ x) * (Real.exp (2 * (u x + t * φ x)) * g₀.1 x v w)) t
    have hlin :
        HasDerivAt (fun s : ℝ => 2 * (u x + s * φ x)) (2 * φ x) t := by
      simpa using
        (((hasDerivAt_id t).mul_const (φ x)).const_add (u x)).const_mul (2 : ℝ)
    convert
      (((Real.hasDerivAt_exp (2 * (u x + t * φ x))).comp t hlin).mul_const
        (g₀.1 x v w)) using 1 <;>
      solve
      | (funext s
         simp [mul_add, mul_left_comm])
      | ring

/-- The family of all metrics, with a sequence of tensors as directions. -/
noncomputable def allMetrics (κ : ℕ → SymTensor n M) : MetricFamily M (SymTensor n M) where
  dom := Met n M
  dom_open := isOpen_Met
  met := id
  met_continuous := continuous_id
  met_mem := fun _ hp => hp
  dir := κ
  field := fun i _ => κ i
  field_continuous := fun _ => continuous_const
  path := fun i p => hasPathDeriv_line p (κ i)

/-- The conformal class of a metric, with a sequence of smooth functions as directions. -/
noncomputable def conformalClass (φ : ℕ → SmoothFun n M) {g₀ : SymTensor n M} (h₀ : g₀ ∈ Met n M) :
    MetricFamily M (SmoothFun n M) where
  dom := univ
  dom_open := isOpen_univ
  met := fun u => conformal u g₀
  met_continuous := continuous_conformal g₀
  met_mem := fun u _ => conformal_mem_Met u h₀
  dir := φ
  field := fun i u => mulTensor ((2 : ℝ) • φ i) (conformal u g₀)
  field_continuous := fun _ => (continuous_mulTensor _).comp (continuous_conformal g₀)
  path := fun i p => hasPathDeriv_conformal p (φ i) g₀

/-- Every element of `S_m(g)` is an integral `m`-varifold. -/
theorem isIntegralVarifold_of_mem {g : SymTensor n M} {m : ℕ} {V : Measure (Plane n M)}
    (hV : V ∈ stationaryClass g m) : IsIntegralVarifold m g V := by
  by_cases hm : m = 1
  · subst m
    have hV' : V ≠ 0 ∧ IsIntegralVarifold 1 g V ∧ IsStationary g V := by
      simpa [stationaryClass] using hV
    exact hV'.2.1
  · simp only [stationaryClass, ite_eq_right hm, Set.mem_ofPred_eq] at hV
    rcases hV with ⟨S, f, hf, hEq⟩
    rw [hEq]
    exact isIntegralVarifold_immersedVarifold g hf.smooth hf.immersion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gram matrix of a Riemannian metric on a tangent plane is positive definite. -/
private theorem gram_posDef_of_mem_Met {g : SymTensor n M} (hg : g ∈ Met n M)
    (P : Plane n M) :
    (gram g P.pt
      fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).PosDef := by
  classical
  let b := Module.finBasis ℝ P.dir
  change (gram g P.pt
    fun i => (b i : TangentSpace (𝓡 n) P.pt)).PosDef
  refine Matrix.PosDef.of_toQuadraticForm' ?_ ?_
  · ext i j
    change g.1 P.pt (b j) (b i) = g.1 P.pt (b i) (b j)
    exact g.2 P.pt _ _
  · intro a ha
    let v : P.dir := ∑ i, a i • b i
    have hv : v ≠ 0 := by
      intro hv
      apply ha
      funext i
      have hi := congrArg (fun z : P.dir => b.repr.toLinearMap z i) hv
      simpa [v, map_sum, map_smul, Finsupp.single_apply] using hi
    have hv' : (v : TangentSpace (𝓡 n) P.pt) ≠ 0 := by
      intro hv'
      apply hv
      exact Subtype.ext hv'
    have hpos := hg P.pt (v : TangentSpace (𝓡 n) P.pt) hv'
    have hquad :
        (gram g P.pt
          fun i => (b i : TangentSpace (𝓡 n) P.pt)).toQuadraticForm' a =
          g.1 P.pt (v : TangentSpace (𝓡 n) P.pt)
            (v : TangentSpace (𝓡 n) P.pt) := by
      change Matrix.toLinearMap₂' ℝ
        (gram g P.pt fun i => (b i : TangentSpace (𝓡 n) P.pt)) a a =
          g.1 P.pt (v : TangentSpace (𝓡 n) P.pt)
            (v : TangentSpace (𝓡 n) P.pt)
      rw [Matrix.toLinearMap₂'_apply]
      simp [v, gram, map_sum, map_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [g.2 P.pt (b j) (b i)]
    change 0 < (gram g P.pt
      fun i => (b i : TangentSpace (𝓡 n) P.pt)).toQuadraticForm' a
    rw [hquad]
    exact hpos

/-- The trace of `φ g` on a tangent plane is `φ` times the dimension of the plane. -/
private theorem planeTrace_mulTensor {g : SymTensor n M} (hg : g ∈ Met n M)
    (φ : SmoothFun n M) (P : Plane n M) :
    planeTrace g (mulTensor φ g) P = φ P.pt * (Module.finrank ℝ P.dir : ℝ) := by
  classical
  let G := gram g P.pt
    fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)
  have hpos : G.PosDef := gram_posDef_of_mem_Met hg P
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  have hG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hdet
  unfold planeTrace
  rw [gram_mulTensor]
  change (G⁻¹ * (φ P.pt • G)).trace =
    φ P.pt * (Module.finrank ℝ P.dir : ℝ)
  rw [Matrix.mul_smul, hG]
  simp [Matrix.trace, nsmul_eq_mul, mul_comm]

/-- If almost all planes of `V` have dimension `m`, then the derivative of the mass in the direction
`φ g` is `m / 2` times the integral of `φ` for the weight of `V`. -/
private theorem massDerivative_mulTensor_of_ae_finrank {g : SymTensor n M}
    (hg : g ∈ Met n M) {m : ℕ} {V : Measure (Plane n M)}
    (hdim : ∀ᵐ P ∂V, Module.finrank ℝ P.dir = m) (φ : SmoothFun n M) :
    massDerivative g (mulTensor φ g) V = m / 2 * ∫ P, φ P.pt ∂V := by
  unfold massDerivative
  calc
    (∫ P, planeTrace g (mulTensor φ g) P / 2 ∂V) =
        ∫ P, ((m : ℝ) / 2) * φ P.pt ∂V := by
      apply integral_congr_ae
      filter_upwards [hdim] with P hP
      rw [planeTrace_mulTensor hg, hP]
      ring
    _ = m / 2 * ∫ P, φ P.pt ∂V := integral_const_mul _ _

/-- The Gram matrix of a basis of a plane is invertible. -/
theorem isUnit_planeGram_det {g : SymTensor n M} (hg : g ∈ Met n M) (P : Plane n M) :
    IsUnit (planeGram g P).det :=
  isUnit_iff_ne_zero.mpr (gram_posDef_of_mem_Met hg P).det_pos.ne'

/-- The product `φ g` depends continuously on the function `φ`. -/
theorem continuous_mulTensor_left (g : SymTensor n M) :
    Continuous fun φ : SmoothFun n M => mulTensor φ g := by
  have h5 : FirstCountableTopology (SmoothFun n M) :=
    @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _
      secondCountable_smoothFun
  rw [continuous_iff_continuousAt]
  intro φ
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨ν, hν⟩ := exists_smoothFunPath hs
  obtain ⟨γ, hγ, hγj, hγ0⟩ := hν ν fun _ => le_rfl
  refine ⟨ν, ?_⟩
  have h0 : IsSmoothPath fun t => mulTensor (γ t) g := by
    rw [isSmoothPath_iff]
    rw [isSmoothFunPath_iff] at hγ
    intro p
    have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => SymTensor.coord g p z.2)
        (univ ×ˢ (chartAt (Eu n) p).target) :=
      (isRep_symTensor.smooth g p).comp contDiffOn_snd fun z hz => hz.2
    exact ((hγ p).smul h4).congr fun z _ => rfl
  have h1 := isRep_symTensor.continuous_path rfl ((isSmoothPath_iff _).1 h0)
  have h2 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := (h1.tendsto 0).comp h2
  simp only [hγ0] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply, hγj]

/-- The derivative of the mass in the direction `φ g` is `(m / 2) ∫ φ d‖V‖`. -/
theorem massDerivative_mulTensor {g : SymTensor n M} (hg : g ∈ Met n M) {m : ℕ}
    {V : Measure (Plane n M)} (hV : IsIntegralVarifold m g V) (φ : SmoothFun n M) :
    massDerivative g (mulTensor φ g) V = m / 2 * ∫ P, φ P.pt ∂V := by
  refine massDerivative_mulTensor_of_ae_finrank hg ?_ φ
  let one : SmoothFun n M := ⟨fun _ => 1, contMDiff_const⟩
  have hfin : ∀ P : Plane n M, planeTrace g (mulTensor one g) P = Module.finrank ℝ P.dir :=
    fun P => (planeTrace_mulTensor hg one P).trans (one_mul _)
  have hmeas : MeasurableSet {P : Plane n M | Module.finrank ℝ P.dir = m} := by
    have h1 : {P : Plane n M | Module.finrank ℝ P.dir = m} =
        planeTrace g (mulTensor one g) ⁻¹' {(m : ℝ)} := by
      ext P
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, hfin, Nat.cast_inj]
    rw [h1]
    exact (isClosed_singleton.preimage
      (continuous_planeTrace hg (isUnit_planeGram_det hg) _)).measurableSet
  obtain ⟨-, F, K, hFK, rfl⟩ := hV
  rw [Measure.ae_sum_iff]
  intro j
  obtain ⟨hK, -, O, hO, hKO, hF, hinj⟩ := hFK j
  have hcont : ContinuousOn (tangentPlane (F j)) (K j) :=
    continuousOn_tangentPlane (fun y hy => hF.contMDiffAt (hO.mem_nhds (hKO hy))) hinj
  have hac := withDensity_absolutelyContinuous (volume.restrict (K j))
    fun y => ENNReal.ofReal (areaDensity g (F j) y)
  have hae : AEMeasurable (tangentPlane (F j)) ((volume.restrict (K j)).withDensity
      fun y => ENNReal.ofReal (areaDensity g (F j) y)) :=
    (hcont.aemeasurable hK.measurableSet).mono_ac hac
  change ∀ᵐ P ∂(Measure.map (tangentPlane (F j)) _), _
  rw [ae_map_iff hae hmeas]
  filter_upwards [hac.ae_le (ae_restrict_mem hK.measurableSet)] with y hy
  exact (LinearMap.finrank_range_of_inj (hinj y hy)).trans finrank_euclideanSpace_fin

/-- The directions of a dense sequence of tensors separate varifolds. -/
theorem separates_allMetrics {κ : ℕ → SymTensor n M} (hκ : DenseRange κ) :
    (allMetrics κ).Separates := by
  classical
  intro g hg N V c hV hrel
  choose m hmpos hmle hmV using hV
  apply varifold_relation_of_weights hg V m (fun a => (c a : ℝ))
  · intro a
    exact ⟨hmpos a, isIntegralVarifold_of_mem (hmV a)⟩
  · have hfin : ∀ a, IsFiniteMeasure (V a) := fun a =>
      ⟨lt_top_iff_ne_top.2 (isIntegralVarifold_of_mem (hmV a)).1⟩
    refine weight_relation_of_smooth V (fun a => (c a : ℝ) * m a) fun φ => ?_
    have hcont : Continuous fun k => ∑ a, (c a : ℝ) * massDerivative g k (V a) :=
      continuous_finsetSum _ fun a _ => continuous_const.mul
        (continuous_massDerivative hg (isUnit_planeGram_det hg) (V a))
    have h0 : (fun k => ∑ a, (c a : ℝ) * massDerivative g k (V a)) = fun _ => 0 :=
      hcont.ext_on hκ continuous_const (by rintro _ ⟨i, rfl⟩; exact hrel i)
    have h1 := congrFun h0 (mulTensor φ g)
    simp only [massDerivative_mulTensor hg (isIntegralVarifold_of_mem (hmV _))] at h1
    rw [← mul_zero (2 : ℝ), ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- The directions of a dense sequence of functions separate varifolds in a conformal class. -/
theorem separates_conformalClass {φ : ℕ → SmoothFun n M} (hφ : DenseRange φ) {g₀ : SymTensor n M}
    (h₀ : g₀ ∈ Met n M) : (conformalClass φ h₀).Separates := by
  classical
  intro u hu N V c hV hrel
  choose m hmpos hmle hmV using hV
  apply varifold_relation_of_weights (conformal_mem_Met u h₀) V m
    (fun a => (c a : ℝ))
  · intro a
    exact ⟨hmpos a, isIntegralVarifold_of_mem (hmV a)⟩
  · have hg := conformal_mem_Met u h₀
    have hfin : ∀ a, IsFiniteMeasure (V a) := fun a =>
      ⟨lt_top_iff_ne_top.2 (isIntegralVarifold_of_mem (hmV a)).1⟩
    refine weight_relation_of_smooth V (fun a => (c a : ℝ) * m a) fun ψ => ?_
    have hcont : Continuous fun ψ : SmoothFun n M => ∑ a, (c a : ℝ) *
        massDerivative (conformal u g₀) (mulTensor ((2 : ℝ) • ψ) (conformal u g₀)) (V a) :=
      continuous_finsetSum _ fun a _ => continuous_const.mul
        ((continuous_massDerivative hg (isUnit_planeGram_det hg) (V a)).comp
          ((continuous_mulTensor_left _).comp (continuous_const_smul (2 : ℝ))))
    have h0 : (fun ψ : SmoothFun n M => ∑ a, (c a : ℝ) * massDerivative (conformal u g₀)
        (mulTensor ((2 : ℝ) • ψ) (conformal u g₀)) (V a)) = fun _ => 0 :=
      hcont.ext_on hφ continuous_const (by rintro _ ⟨i, rfl⟩; exact hrel i)
    have h1 := congrFun h0 ψ
    simp only [massDerivative_mulTensor hg (isIntegralVarifold_of_mem (hmV _))] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : ∫ P, ((2 : ℝ) • ψ) P.pt ∂(V a) = 2 * ∫ P, ψ P.pt ∂(V a) :=
      integral_const_mul (2 : ℝ) fun P : Plane n M => ψ P.pt
    rw [h2]
    ring

/-- Theorem 1.1 with the words "is contained in a shy Borel set" instead of "is shy". -/
def TheoremMainWeak : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 2 ≤ n → ConnectedSpace M →
    {g : Met n M | HasIndependentMasses g.1} ∈ residual (Met n M) ∧
    InShyBorel {g : SymTensor n M | g ∈ Met n M ∧ ¬ HasIndependentMasses g} ∧
    ∀ g₀ ∈ Met n M,
      {u : SmoothFun n M | HasIndependentMasses (conformal u g₀)} ∈ residual (SmoothFun n M) ∧
      InShyBorel {u : SmoothFun n M | ¬ HasIndependentMasses (conformal u g₀)}

set_option synthInstance.maxHeartbeats 200000 in
/-- **Theorem 1.1 from local models,** up to the statement that the complement is a Borel set. The
hypothesis says that for every closed manifold of dimension `n` and `1 ≤ m ≤ n - 1` the elements of
`S_m(g)` are realized by countably many local models. -/
theorem theoremMainWeak_of_models
    (hmod : ∀ (n : ℕ) (M : ClosedManifold n) (m : ℕ), 1 ≤ m → m ≤ n - 1 → HasModels M m) :
    TheoremMainWeak := by
  classical
  intro n M hn hconn
  obtain ⟨κ, hκ⟩ := TopologicalSpace.exists_dense_seq (SymTensor n M)
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (SmoothFun n M)
  have hAll :=
    residual_and_shy_of_models (M := M) (Par := SymTensor n M)
      hn (allMetrics κ) (separates_allMetrics hκ)
      (hasRandomSeries_symTensor κ) (hmod n M)
  refine ⟨hAll.1, hAll.2, ?_⟩
  intro g₀ hg₀
  have hConf :=
    residual_and_shy_of_models (M := M) (Par := SmoothFun n M)
      hn (conformalClass φ hg₀)
      (separates_conformalClass hφ hg₀) (hasRandomSeries_smoothFun φ) (hmod n M)
  refine ⟨?_, ?_⟩
  · let e : SmoothFun n M ≃ₜ (univ : Set (SmoothFun n M)) :=
      { toEquiv :=
          { toFun := fun u => ⟨u, Set.mem_univ u⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => Subtype.ext rfl }
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
    have ht :
        Tendsto e (residual (SmoothFun n M))
          (residual (univ : Set (SmoothFun n M))) :=
      tendsto_residual_of_isOpenMap e.continuous e.isOpenMap
    have hres :
        {u : (univ : Set (SmoothFun n M)) |
          HasIndependentMasses (conformal (u : SmoothFun n M) g₀)} ∈
          residual (univ : Set (SmoothFun n M)) :=
      hConf.1
    exact ht.eventually hres
  · simpa only [conformalClass, Set.mem_univ, true_and] using hConf.2

end DistinctAreas
