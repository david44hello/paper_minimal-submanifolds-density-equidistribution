/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.C1Lip
public import DistinctAreas.Analysis.HilbertFredholm

/-!
# Quadratic functionals with coefficients that depend on a continuous function

For a compact space `Z` with a finite measure we study `E (w, v) = ∫ m (w z) (v z, v z) + p (w z)`,
where `w` is a bounded continuous function and `v` a square integrable one. The functional is
smooth, and bounded and Lipschitz together with its first two derivatives on bounded sets. For
geodesic nets `v` is the velocity and `w` contains the time, the position and the logarithm of the
length.
-/

@[expose] public section

open scoped ContDiff Topology BoundedContinuousFunction ENNReal
open MeasureTheory Set Metric ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace DistinctAreas

section BForm

/-- The space of bounded bilinear forms on `V`, as a type of its own with a normed structure. -/
def BForm (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type := V →L[ℝ] V →L[ℝ] ℝ

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable instance : NormedAddCommGroup (BForm V) :=
  inferInstanceAs (NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ))

noncomputable instance : NormedSpace ℝ (BForm V) :=
  inferInstanceAs (NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ))

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (BForm V) :=
  inferInstanceAs (FiniteDimensional ℝ (V →L[ℝ] V →L[ℝ] ℝ))

variable {V}

/-- A bilinear form as a bilinear map. -/
noncomputable def BForm.bil : BForm V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  ContinuousLinearMap.id ℝ (V →L[ℝ] V →L[ℝ] ℝ)

theorem BForm.norm_bil (M : BForm V) : ‖BForm.bil M‖ = ‖M‖ := rfl

end BForm

section Velocity

/-- The Hilbert space of square integrable functions on `Z` with values in `V`. -/
def Velocity {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (V : Type) [NormedAddCommGroup V] :
    Type := Lp V 2 μ

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (V : Type) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

noncomputable instance : NormedAddCommGroup (Velocity μ V) :=
  inferInstanceAs (NormedAddCommGroup (Lp V 2 μ))

noncomputable instance : InnerProductSpace ℝ (Velocity μ V) :=
  inferInstanceAs (InnerProductSpace ℝ (Lp V 2 μ))

instance [CompleteSpace V] : CompleteSpace (Velocity μ V) :=
  inferInstanceAs (CompleteSpace (Lp V 2 μ))

variable {μ V} in
/-- A velocity as a function on `Z`. -/
noncomputable def Velocity.fn (v : Velocity μ V) : Z → V :=
  (id v : Lp V 2 μ)

end Velocity

section Forms

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  (μ : Measure Z) [IsFiniteMeasure μ] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The bilinear form `(v, v') ↦ ∫ M z (v z) (v' z)` on the space `L²`. -/
noncomputable def quadFormLp : (Z →ᵇ BForm V) →L[ℝ] Lp V 2 μ →L[ℝ] Lp V 2 μ →L[ℝ] ℝ :=
  (compL ℝ (Lp V 2 μ) (Lp (V →L[ℝ] ℝ) 2 μ) (Lp V 2 μ →L[ℝ] ℝ)
      (lpPairing μ 2 2 (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)))) ∘L
    ((holderL μ ∞ 2 2 (BForm.bil (V := V))) ∘L BoundedContinuousFunction.toLp ∞ μ ℝ)

theorem quadFormLp_apply (M : Z →ᵇ BForm V) (v v' : Lp V 2 μ) :
    quadFormLp μ M v v' = ∫ z, BForm.bil (M z) (v z) (v' z) ∂μ := by
  change lpPairing μ 2 2 (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)) (holderL μ ∞ 2 2
    (BForm.bil (V := V)) (BoundedContinuousFunction.toLp ∞ μ ℝ M) v) v' = _
  rw [lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(BForm.bil (V := V)).coeFn_holder (r := 2)
      (BoundedContinuousFunction.toLp ∞ μ ℝ M) v,
    BoundedContinuousFunction.coeFn_toLp (p := ∞) (𝕜 := ℝ) μ M] with z h1 h2
  have h3 : (holderL μ ∞ 2 2 (BForm.bil (V := V))
      (BoundedContinuousFunction.toLp ∞ μ ℝ M) v) z = BForm.bil (M z) (v z) := by
    rw [← h2]; exact h1
  rw [h3]
  rfl

/-- A lower bound for a field of forms gives the same lower bound for the form on `L²`. -/
theorem quadFormLp_lower {M : Z →ᵇ BForm V} {c : ℝ}
    (hM : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (M z) a a) (v : Lp V 2 μ) :
    c * ‖v‖ ^ 2 ≤ quadFormLp μ M v v := by
  have h1 : ‖v‖ ^ 2 = ∫ z, ‖v z‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => real_inner_self_eq_norm_sq _)
  have h2 : Integrable (fun z => ‖v z‖ ^ 2) μ := (Lp.memLp v).integrable_norm_pow (by norm_num)
  have h3 : Integrable (fun z => BForm.bil (M z) (v z) (v z)) μ := by
    have h4 : AEStronglyMeasurable (fun z => BForm.bil (M z) (v z) (v z)) μ := by
      have h5 : AEStronglyMeasurable (fun z => M z) μ := M.continuous.aestronglyMeasurable
      have h6 := Lp.aestronglyMeasurable v
      have h7 : AEStronglyMeasurable (fun z => BForm.bil (M z) (v z)) μ :=
        (BForm.bil (V := V)).aestronglyMeasurable_comp₂ h5 h6
      exact (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ h7 h6
    refine (h2.const_mul ‖M‖).mono' h4 (Filter.Eventually.of_forall fun z => ?_)
    calc ‖BForm.bil (M z) (v z) (v z)‖ ≤ ‖M z‖ * ‖v z‖ * ‖v z‖ :=
          (BForm.bil (M z)).le_opNorm₂ _ _
      _ ≤ ‖M‖ * ‖v z‖ * ‖v z‖ := by gcongr; exact M.norm_coe_le_norm z
      _ = ‖M‖ * ‖v z‖ ^ 2 := by ring
  rw [h1, quadFormLp_apply, ← integral_const_mul]
  exact integral_mono (h2.const_mul c) h3 fun z => hM z _

/-- The bilinear form `(v, v') ↦ ∫ M z (v z) (v' z)` on velocities, for a bounded continuous field
`M` of bilinear forms. -/
noncomputable def quadForm :
    (Z →ᵇ BForm V) →L[ℝ] Velocity μ V →L[ℝ] Velocity μ V →L[ℝ] ℝ :=
  quadFormLp μ

/-- The form on velocities is the integral of the field on the velocities. -/
theorem quadForm_apply (M : Z →ᵇ BForm V) (v v' : Velocity μ V) :
    quadForm μ M v v' = ∫ z, BForm.bil (M z) (v.fn z) (v'.fn z) ∂μ :=
  quadFormLp_apply μ M v v'

/-- A field of symmetric forms gives a symmetric form on velocities. -/
theorem quadForm_symm {M : Z →ᵇ BForm V} (hM : ∀ z a b, BForm.bil (M z) a b = BForm.bil (M z) b a)
    (v v' : Velocity μ V) : quadForm μ M v v' = quadForm μ M v' v := by
  rw [quadForm_apply, quadForm_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => hM z _ _)

/-- A lower bound for a field of forms gives the same lower bound for the form on velocities. -/
theorem quadForm_lower {M : Z →ᵇ BForm V} {c : ℝ} (hM : ∀ z a, c * ‖a‖ ^ 2 ≤ BForm.bil (M z) a a)
    (v : Velocity μ V) : c * ‖v‖ ^ 2 ≤ quadForm μ M v v :=
  quadFormLp_lower μ hM v

/-- Integration of bounded continuous functions. -/
noncomputable def integralMap : (Z →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ z, h z ∂μ
      map_add' := fun a b => integral_add (a.integrable _) (b.integrable _)
      map_smul' := fun c _ => integral_smul c _ } (μ.real univ) fun h =>
    h.norm_integral_le_mul_norm μ

theorem integralMap_apply (h : Z →ᵇ ℝ) : integralMap μ h = ∫ z, h z ∂μ := rfl

end Forms

section Energy

variable {X B H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (T : B →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) {f : X → B} {g : X → ℝ}

/-- A functional that is quadratic in the second variable: `E (x, v) = T (f x) (v, v) + g x`. -/
noncomputable def quadEnergy (f : X → B) (g : X → ℝ) (x : X × H) : ℝ := T (f x.1) x.2 x.2 + g x.1

/-- The functional is smooth if its coefficients are smooth. -/
theorem contDiff_quadEnergy (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (quadEnergy T f g) := by
  have h0 : ContDiff ℝ ∞ T :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := B) (F := H →L[ℝ] H →L[ℝ] ℝ) T
  have h1 : ContDiff ℝ ∞ fun x : X × H => T (f x.1) := h0.comp (hf.comp contDiff_fst)
  exact ((h1.clm_apply contDiff_snd).clm_apply contDiff_snd).add (hg.comp contDiff_fst)

/-- The functional is bounded and Lipschitz on a ball, together with its derivative, if its
coefficients are. -/
theorem c1lip_quadEnergy {R : ℝ} (hf : C1Lip f (closedBall 0 R)) (hg : C1Lip g (closedBall 0 R)) :
    C1Lip (quadEnergy T f g) (closedBall 0 R) := by
  have hb : Bornology.IsBounded (closedBall (0 : X × H) R) := isBounded_closedBall
  have h1 : C1Lip (fun x : X × H => x.1) (closedBall 0 R) := c1lip_clm (fst ℝ X H) hb
  have h2 : C1Lip (fun x : X × H => x.2) (closedBall 0 R) := c1lip_clm (snd ℝ X H) hb
  have hmaps : MapsTo (fun x : X × H => x.1) (closedBall 0 R) (closedBall 0 R) := by
    intro x hx
    have hx' : ‖x‖ ≤ R := by simpa using hx
    simpa using (norm_fst_le x).trans hx'
  have h3 : C1Lip (fun x : X × H => T (f x.1) x.2) (closedBall 0 R) :=
    C1Lip.bilinear T (hf.comp h1 hmaps) h2
  have h4 : C1Lip (fun x : X × H => T (f x.1) x.2 x.2) (closedBall 0 R) :=
    C1Lip.bilinear (ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)) h3 h2
  exact h4.add (hg.comp h1 hmaps)

/-- The derivative in the direction of the second variable. -/
theorem fderiv_quadEnergy_snd (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsymm : ∀ x a b, T (f x) a b = T (f x) b a) (x : X) (v u : H) :
    fderiv ℝ (quadEnergy T f g) (x, v) (0, u) = 2 * T (f x) v u := by
  have h1 : HasFDerivAt (fun v' : H => quadEnergy T f g (x, v'))
      (fderiv ℝ (quadEnergy T f g) (x, v) ∘L inr ℝ X H) v :=
    ((contDiff_quadEnergy T hf hg).differentiable (by simp) (x, v)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right x v)
  have h2 := ((T (f x)).hasFDerivAt_of_bilinear (hasFDerivAt_id v) (hasFDerivAt_id v)).add_const
    (g x)
  have h3 := congrArg (fun L => L u) (h1.unique h2)
  have h5 : fderiv ℝ (quadEnergy T f g) (x, v) (0, u) = T (f x) v u + T (f x) u v := by
    simpa [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL] using h3
  rw [h5, hsymm x u v]; ring

/-- The second derivative in the direction of the second variable. -/
theorem fderiv_fderiv_quadEnergy_snd (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsymm : ∀ x a b, T (f x) a b = T (f x) b a) (x : X) (v u u' : H) :
    fderiv ℝ (fderiv ℝ (quadEnergy T f g)) (x, v) (0, u) (0, u') = 2 * T (f x) u u' := by
  have h0 : ContDiff ℝ ∞ (fderiv ℝ (quadEnergy T f g)) :=
    (contDiff_quadEnergy T hf hg).fderiv_right (by simp)
  have h2 := (h0.differentiable (by simp) (x, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)
  have h1 : HasFDerivAt (fun v' : H => fderiv ℝ (quadEnergy T f g) (x, v') (0, u'))
      ((ContinuousLinearMap.apply ℝ ℝ ((0, u') : X × H)) ∘L
        (fderiv ℝ (fderiv ℝ (quadEnergy T f g)) (x, v) ∘L inr ℝ X H)) v :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, u') : X × H)).hasFDerivAt.comp v h2
  have h3 : HasFDerivAt (fun v' : H => fderiv ℝ (quadEnergy T f g) (x, v') (0, u'))
      ((2 : ℝ) • (T (f x)).flip u') v := by
    have h4 : (fun v' : H => fderiv ℝ (quadEnergy T f g) (x, v') (0, u')) =
        fun v' => ((2 : ℝ) • (T (f x)).flip u') v' := by
      funext v'
      rw [fderiv_quadEnergy_snd T hf hg hsymm]
      simp
    rw [h4]
    exact ContinuousLinearMap.hasFDerivAt _
  have h5 := congrArg (fun L => L u) (h1.unique h3)
  simpa using h5

end Energy

end DistinctAreas
