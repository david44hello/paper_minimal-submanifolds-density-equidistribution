/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.Superposition

/-!
# Hölder spaces and smooth superposition on them

For a compact metric space `X` and `β > 0` the Hölder space `C^{0,β}(X; V)` is realized as the
closed subspace of all pairs `(f, δ)` of bounded continuous functions, `f` on `X` and `δ` on the
pairs of different points, with `dist (x, y) ^ β • δ (x, y) = f x - f y`. So its norm is the maximum
of the supremum of `|f|` and of the Hölder quotient, and it is a Banach space. For a smooth map
`G : V → W` the map `f ↦ G ∘ f` from `C^{0,β}(X; V)` to `C^{0,β}(X; W)` is smooth.
-/

@[expose] public section

open scoped ContDiff Topology BoundedContinuousFunction
open Filter Set

universe u

namespace DistinctAreas

variable {X : Type u} [MetricSpace X]

/-- The pairs of different points of `X`. -/
abbrev OffDiag (X : Type u) := {p : X × X // p.1 ≠ p.2}

/-- The first point of a pair. -/
def OffDiag.left : C(OffDiag X, X) := ⟨fun p => p.1.1, by fun_prop⟩

/-- The second point of a pair. -/
def OffDiag.right : C(OffDiag X, X) := ⟨fun p => p.1.2, by fun_prop⟩

section Def

variable (β : ℝ) (X) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **Hölder space** `C^{0,β}(X; V)`, as a closed subspace of a product of spaces of bounded
continuous functions: the pairs of a function and its Hölder quotient. -/
def holderSubmodule : Submodule ℝ ((X →ᵇ V) × (OffDiag X →ᵇ V)) where
  carrier := {w | ∀ p : OffDiag X, dist p.1.1 p.1.2 ^ β • w.2 p = w.1 p.1.1 - w.1 p.1.2}
  add_mem' := fun {a b} ha hb p => by
    simp only [Prod.snd_add, Prod.fst_add, BoundedContinuousFunction.coe_add, Pi.add_apply,
      smul_add, ha p, hb p]
    abel
  zero_mem' := fun p => by simp
  smul_mem' := fun c a ha p => by
    simp only [Prod.smul_snd, Prod.smul_fst, BoundedContinuousFunction.coe_smul]
    rw [smul_comm, ha p, smul_sub]

/-- The Hölder space is a closed subspace, so it is a Banach space if `V` is one. -/
theorem isClosed_holderSubmodule :
    IsClosed (holderSubmodule X β V : Set ((X →ᵇ V) × (OffDiag X →ᵇ V))) := by
  have : (holderSubmodule X β V : Set ((X →ᵇ V) × (OffDiag X →ᵇ V))) =
      ⋂ p : OffDiag X, {w | dist p.1.1 p.1.2 ^ β • w.2 p = w.1 p.1.1 - w.1 p.1.2} := by
    ext w; simp [holderSubmodule]
  rw [this]
  refine isClosed_iInter fun p => isClosed_eq ?_ ?_
  · exact continuous_const.smul ((continuous_eval_const p).comp
      continuous_snd)
  · exact ((continuous_eval_const p.1.1).comp continuous_fst).sub
      ((continuous_eval_const p.1.2).comp continuous_fst)

/-- The Hölder space `C^{0,β}(X; V)`. -/
abbrev Holder := holderSubmodule X β V

instance [CompleteSpace V] : CompleteSpace (Holder X β V) :=
  (isClosed_holderSubmodule X β V).completeSpace_coe

end Def

section Superposition

variable {β : ℝ} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The segment `s ↦ q + s (p - q)` between two points, as a bounded continuous function on the unit
interval that depends linearly on `(p, q)`. -/
noncomputable def segmentMap (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    V × V →L[ℝ] (unitInterval →ᵇ V) :=
  LinearMap.mkContinuous
    { toFun := fun p => BoundedContinuousFunction.mkOfCompact
        ⟨fun s : unitInterval => p.2 + (s : ℝ) • (p.1 - p.2), by fun_prop⟩
      map_add' := fun a b => by
        ext s
        simp only [Prod.snd_add, Prod.fst_add, BoundedContinuousFunction.mkOfCompact_apply,
          ContinuousMap.coe_mk, BoundedContinuousFunction.coe_add, Pi.add_apply]
        module
      map_smul' := fun c a => by
        ext s
        simp only [Prod.smul_snd, Prod.smul_fst, BoundedContinuousFunction.mkOfCompact_apply,
          ContinuousMap.coe_mk, BoundedContinuousFunction.coe_smul, RingHom.id_apply]
        module } 3 fun p => by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    change ‖p.2 + (s : ℝ) • (p.1 - p.2)‖ ≤ _
    have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have h3 : ‖(s : ℝ) • (p.1 - p.2)‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      calc (s : ℝ) * ‖p.1 - p.2‖ ≤ 1 * ‖p.1 - p.2‖ := by gcongr; exact s.2.2
        _ ≤ ‖p.1‖ + ‖p.2‖ := by rw [one_mul]; exact norm_sub_le _ _
    calc _ ≤ ‖p.2‖ + ‖(s : ℝ) • (p.1 - p.2)‖ := norm_add_le _ _
      _ ≤ 3 * ‖p‖ := by linarith

/-- The mean of a bounded continuous function over the unit interval. -/
noncomputable def meanMap (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [SecondCountableTopology W] :
    (unitInterval →ᵇ W) →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ s, h s
      map_add' := fun a b => by
        borelize W
        exact MeasureTheory.integral_add (a.integrable _) (b.integrable _)
      map_smul' := fun c a => MeasureTheory.integral_smul c _ } 1 fun h => by
    borelize W
    simpa using h.norm_integral_le_norm (MeasureTheory.volume : MeasureTheory.Measure unitInterval)

/-- **Hadamard's lemma.** A smooth map `G : V → W` between finite-dimensional spaces satisfies
`G a - G b = Φ (a, b) (a - b)` with a smooth map `Φ` into the linear maps. -/
theorem exists_hadamard [FiniteDimensional ℝ W] {G : V → W} (hG : ContDiff ℝ ∞ G) :
    ∃ Φ : V × V → V →L[ℝ] W, ContDiff ℝ ∞ Φ ∧ ∀ a b, G a - G b = Φ (a, b) (a - b) := by
  have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have : ProperSpace (V →L[ℝ] W) := FiniteDimensional.proper ℝ _
  refine ⟨fun p => meanMap (V →L[ℝ] W) (superpose hG'.continuous (segmentMap V p)), ?_, ?_⟩
  · exact (meanMap _).contDiff.comp ((contDiff_superpose hG').comp (segmentMap V).contDiff)
  · intro a b
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => G (b + s • (a - b)))
        (fderiv ℝ G (b + s • (a - b)) (a - b)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => b + s • (a - b)) (a - b) s := by
        simpa using ((hasDerivAt_id s).smul_const (a - b)).const_add b
      exact ((hG.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
    have hc : Continuous fun s : ℝ => fderiv ℝ G (b + s • (a - b)) := hG'.continuous.comp
      (by fun_prop)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hc.clm_apply continuous_const).intervalIntegrable _ _)
    have h3 : ∫ s : unitInterval, fderiv ℝ G (b + (s : ℝ) • (a - b)) =
        ∫ s in (0 : ℝ)..1, fderiv ℝ G (b + s • (a - b)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.integral_subtype measurableSet_Icc
        (fun s : ℝ => fderiv ℝ G (b + s • (a - b)))
    have h4 : meanMap (V →L[ℝ] W) (superpose hG'.continuous (segmentMap V (a, b))) =
        ∫ s in (0 : ℝ)..1, fderiv ℝ G (b + s • (a - b)) := h3
    change _ = (meanMap (V →L[ℝ] W) (superpose hG'.continuous (segmentMap V (a, b)))) (a - b)
    rw [h4, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _), h2]
    simp

/-- **Superposition on Hölder spaces.** For a smooth map `G : V → W` between finite-dimensional
spaces there is a smooth map from `C^{0,β}(X; V)` to `C^{0,β}(X; W)` that sends `f` to `G ∘ f`. -/
theorem exists_contDiff_holder_superpose [FiniteDimensional ℝ W] {G : V → W} (hG : ContDiff ℝ ∞ G) :
    ∃ N : Holder X β V → Holder X β W, ContDiff ℝ ∞ N ∧ ∀ f x, (N f).1.1 x = G (f.1.1 x) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_hadamard hG
  let pl : (X →ᵇ V) →L[ℝ] (OffDiag X →ᵇ V) :=
    BoundedContinuousFunction.compContinuousCLM V ℝ OffDiag.left
  let pt : (X →ᵇ V) →L[ℝ] (OffDiag X →ᵇ V) :=
    BoundedContinuousFunction.compContinuousCLM V ℝ OffDiag.right
  let il : (OffDiag X →ᵇ V) →L[ℝ] (OffDiag X →ᵇ V × V) :=
    (ContinuousLinearMap.inl ℝ V V).compLeftContinuousBounded (OffDiag X)
  let ir : (OffDiag X →ᵇ V) →L[ℝ] (OffDiag X →ᵇ V × V) :=
    (ContinuousLinearMap.inr ℝ V V).compLeftContinuousBounded (OffDiag X)
  let pr : (X →ᵇ V) →L[ℝ] (OffDiag X →ᵇ V × V) := il ∘L pl + ir ∘L pt
  have hpr : ∀ (f : X →ᵇ V) (p : OffDiag X), pr f p = (f p.1.1, f p.1.2) := by
    intro f p
    simp [pr, pl, pt, il, ir, OffDiag.left, OffDiag.right]
  let M : (X →ᵇ V) × (OffDiag X →ᵇ V) → (X →ᵇ W) × (OffDiag X →ᵇ W) := fun w =>
    (superpose hG.continuous w.1, applyBounded _ V W (superpose hΦ.continuous (pr w.1)) w.2)
  have hM : ContDiff ℝ ∞ M := by
    have h1 : ContDiff ℝ ∞ fun w : (X →ᵇ V) × (OffDiag X →ᵇ V) =>
        superpose (Z := X) hG.continuous w.1 := (contDiff_superpose hG).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun w : (X →ᵇ V) × (OffDiag X →ᵇ V) => pr w.1 :=
      pr.contDiff.comp contDiff_fst
    have h3 : ContDiff ℝ ∞ fun w : (X →ᵇ V) × (OffDiag X →ᵇ V) =>
        superpose hΦ.continuous (pr w.1) := (contDiff_superpose hΦ).comp h2
    exact h1.prodMk (contDiff_applyBounded_comp h3 contDiff_snd)
  have hmem : ∀ f : Holder X β V, M f.1 ∈ holderSubmodule X β W := by
    intro f p
    have hf := f.2 p
    change dist p.1.1 p.1.2 ^ β • (Φ (pr f.1.1 p)) (f.1.2 p) = G (f.1.1 p.1.1) - G (f.1.1 p.1.2)
    rw [← map_smul, hf, hpr, hΦG]
  refine ⟨fun f => ⟨M f.1, hmem f⟩, ?_, fun f x => rfl⟩
  refine contDiff_of_isometry (holderSubmodule X β W).subtypeₗᵢ ?_
  exact hM.comp (holderSubmodule X β V).subtypeL.contDiff

end Superposition

end DistinctAreas
