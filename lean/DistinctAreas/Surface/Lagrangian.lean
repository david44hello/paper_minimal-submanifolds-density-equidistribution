/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Frame
public import DistinctAreas.Analysis.C1Lip

/-!
# Functionals with a smooth Lagrangian

For a smooth function `ℓ (t, z, ξ)` of the time, of a point of the Euclidean space of the embedding
and of a first jet we study `∫ ℓ (t, x, J¹u (x)) dμ (x)` on the space of jets. This functional is
smooth, and it has a smooth gradient in the space of gradients: the Euler-Lagrange expression, a
smooth function of the second jet.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

/-- `d` is the divergence of the vector fields `X_a` for the measure `μ`, up to the sign:
integration by parts. -/
def IsDivergence (μ : Measure B.Pt) (d : Smth S (Fin B.N → ℝ)) : Prop :=
  ∀ (φ : Smth S ℝ) (a : Fin B.N), ∫ x : B.Pt, B.D φ x a ∂μ = ∫ x : B.Pt, d x a * φ x ∂μ

/-- The functional with the Lagrangian `ℓ`. -/
noncomputable def lagEnergy (μ : Measure B.Pt) (ℓ : Eu B.N × Jet1 B.N (Eu N) → ℝ)
    (u : B.JetSpace (Eu N)) : ℝ :=
  ∫ x : B.Pt, ℓ (B.e.1 x, B.jet1At u x) ∂μ

/-- The values of a gradient are bounded by its norm. -/
theorem norm_gradAt_le (h : B.GradSpace (Eu N)) (x : B.Pt) : ‖B.gradAt h x‖ ≤ ‖h‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm _ x).trans (norm_fst_le (B.gradIncl (Eu N) h).1)

/-- The values of the function of a jet are bounded by the norm of the jet. -/
theorem norm_jet1At_le (v : B.JetSpace (Eu N)) (x : B.Pt) : ‖(B.jet1At v x).1‖ ≤ ‖v‖ :=
  (norm_fst_le (B.jetAt v x)).trans ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans
    (norm_fst_le (B.jetIncl (Eu N) v).1))

/-- The scalar product of a gradient and the function of a jet is integrable. -/
theorem integrable_pairing (μ : Measure B.Pt) [IsFiniteMeasure μ] (h : B.GradSpace (Eu N))
    (v : B.JetSpace (Eu N)) :
    Integrable (fun x : B.Pt => inner ℝ (B.gradAt h x) (B.jet1At v x).1) μ := by
  have h1 : Continuous fun x : B.Pt => B.gradAt h x := (B.holFun _ (B.gradIncl (Eu N) h)).continuous
  have h2 : Continuous fun x : B.Pt => (B.jet1At v x).1 := by
    change Continuous fun x : B.Pt => (B.holFun _ (B.jetIncl (Eu N) v) x).1
    exact continuous_fst.comp (B.holFun _ (B.jetIncl (Eu N) v)).continuous
  exact (h1.inner h2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The pairing of gradients and jets in the space `L²`. -/
noncomputable def pairing (μ : Measure B.Pt) [IsFiniteMeasure μ] :
    B.GradSpace (Eu N) →L[ℝ] B.JetSpace (Eu N) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    { toFun := fun h =>
        { toFun := fun v => ∫ x : B.Pt, inner ℝ (B.gradAt h x) (B.jet1At v x).1 ∂μ
          map_add' := fun v w => by
            rw [← integral_add (B.integrable_pairing μ h v) (B.integrable_pairing μ h w)]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            exact inner_add_right _ _ _
          map_smul' := fun c v => by
            rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            exact real_inner_smul_right _ _ _ }
      map_add' := fun h k => by
        ext v
        change ∫ x : B.Pt, inner ℝ (B.gradAt (h + k) x) (B.jet1At v x).1 ∂μ =
          ∫ x : B.Pt, inner ℝ (B.gradAt h x) (B.jet1At v x).1 ∂μ +
            ∫ x : B.Pt, inner ℝ (B.gradAt k x) (B.jet1At v x).1 ∂μ
        rw [← integral_add (B.integrable_pairing μ h v) (B.integrable_pairing μ k v)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact inner_add_left _ _ _
      map_smul' := fun c h => by
        ext v
        change ∫ x : B.Pt, inner ℝ (B.gradAt (c • h) x) (B.jet1At v x).1 ∂μ =
          c * ∫ x : B.Pt, inner ℝ (B.gradAt h x) (B.jet1At v x).1 ∂μ
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact real_inner_smul_left _ _ _ } (μ.real univ) fun h v => by
    change ‖∫ x : B.Pt, inner ℝ (B.gradAt h x) (B.jet1At v x).1 ∂μ‖ ≤ _
    have h1 : ∀ x : B.Pt, ‖inner ℝ (B.gradAt h x) (B.jet1At v x).1‖ ≤ ‖h‖ * ‖v‖ := fun x =>
      (norm_inner_le_norm _ _).trans (mul_le_mul (B.norm_gradAt_le h x) (B.norm_jet1At_le v x)
        (norm_nonneg _) (norm_nonneg _))
    calc _ ≤ ‖h‖ * ‖v‖ * μ.real univ := norm_integral_le_of_norm_le_const (Eventually.of_forall h1)
      _ = _ := by ring

/-- The pairing is the integral of the scalar product. -/
theorem pairing_apply (μ : Measure B.Pt) [IsFiniteMeasure μ] (h : B.GradSpace (Eu N))
    (v : B.JetSpace (Eu N)) :
    B.pairing μ h v = ∫ x : B.Pt, inner ℝ (B.gradAt h x) (B.jet1At v x).1 ∂μ := rfl

/-- A gradient is determined by its pairings with the smooth functions, if the measure of every
nonempty open set is positive. -/
theorem gradient_unique (μ : Measure B.Pt) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {h h' : B.GradSpace (Eu N)}
    (H : ∀ φ : Smth S (Eu N),
      B.pairing μ h (B.toJet (Eu N) φ) = B.pairing μ h' (B.toJet (Eu N) φ)) :
    h = h' := by
  let Q : B.GradSpace (Eu N) →L[ℝ] ℝ :=
    (integralMap μ) ∘L
      ((applyBounded B.Pt (Eu N) ℝ
          (superpose (innerSL ℝ (E := Eu N)).continuous
            (B.holFun (Eu N) (B.gradIncl (Eu N) (h - h'))))) ∘L
        ((B.holFun (Eu N)) ∘L (B.gradIncl (Eu N))))
  have hQ (k : B.GradSpace (Eu N)) :
      Q k = ∫ x : B.Pt, inner ℝ (B.gradAt (h - h') x) (B.gradAt k x) ∂μ := by
    change integralMap μ
      (applyBounded B.Pt (Eu N) ℝ
        (superpose (innerSL ℝ (E := Eu N)).continuous
          (B.holFun (Eu N) (B.gradIncl (Eu N) (h - h'))))
        (B.holFun (Eu N) (B.gradIncl (Eu N) k))) = _
    rw [integralMap_apply]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [applyBounded_apply, superpose_apply]
    rfl
  have hzero (φ : Smth S (Eu N)) : Q (B.toGrad (Eu N) φ) = 0 := by
    calc
      Q (B.toGrad (Eu N) φ) =
          B.pairing μ (h - h') (B.toJet (Eu N) φ) := by
        rw [hQ, B.pairing_apply]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        change inner ℝ (B.gradAt (h - h') x) (B.gradAt (B.toGrad (Eu N) φ) x) =
          inner ℝ (B.gradAt (h - h') x) (B.jet1At (B.toJet (Eu N) φ) x).1
        have hg :
            B.gradAt (B.toGrad (Eu N) φ) x = φ (show S from x) :=
          B.gradAt_toGrad (W := Eu N) φ (show S from x)
        have hj :
            (B.jet1At (B.toJet (Eu N) φ) x).1 = φ (show S from x) :=
          congrArg Prod.fst (B.jet1At_toJet (W := Eu N) φ (show S from x))
        exact congrArg (fun v : Eu N => inner ℝ (B.gradAt (h - h') x) v)
          (hg.trans hj.symm)
      _ = 0 := by
        rw [map_sub, sub_apply]
        exact sub_eq_zero.mpr (H φ)
  have hall (k : B.GradSpace (Eu N)) : Q k = 0 := by
    exact (B.denseRange_toGrad (W := Eu N)).induction_on k
      (isClosed_eq Q.continuous continuous_const) hzero
  have hself :
      (∫ x : B.Pt, inner ℝ (B.gradAt (h - h') x) (B.gradAt (h - h') x) ∂μ) = 0 :=
    (hQ (h - h')).symm.trans (hall (h - h'))
  have hg : Continuous fun x : B.Pt => B.gradAt (h - h') x :=
    (B.holFun _ (B.gradIncl (Eu N) (h - h'))).continuous
  have hc : Continuous fun x : B.Pt =>
      inner ℝ (B.gradAt (h - h') x) (B.gradAt (h - h') x) :=
    hg.inner hg
  have hn (x : B.Pt) :
      0 ≤ inner ℝ (B.gradAt (h - h') x) (B.gradAt (h - h') x) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hi : Integrable
      (fun x : B.Pt => inner ℝ (B.gradAt (h - h') x) (B.gradAt (h - h') x)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae :
      (fun x : B.Pt => inner ℝ (B.gradAt (h - h') x) (B.gradAt (h - h') x)) =ᵐ[μ]
        (fun _ : B.Pt => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg hn hi).mp hself
  have hevery :
      (fun x : B.Pt => inner ℝ (B.gradAt (h - h') x) (B.gradAt (h - h') x)) =
        (fun _ : B.Pt => (0 : ℝ)) :=
    (hc.ae_eq_iff_eq μ continuous_const).mp hae
  apply Subtype.ext
  apply B.hol_ext
  intro x
  have hx : inner ℝ (B.gradAt (h - h') x) (B.gradAt (h - h') x) = 0 :=
    congrFun hevery x
  have hz : B.gradAt (h - h') x = 0 := by
    apply norm_eq_zero.mp
    rw [real_inner_self_eq_norm_sq] at hx
    nlinarith [norm_nonneg (B.gradAt (h - h') x)]
  have hsub : B.gradAt (h - h') x = B.gradAt h x - B.gradAt h' x := by
    change (B.holFun (Eu N) (B.gradIncl (Eu N) (h - h'))) x = _
    rw [map_sub, map_sub]
    rfl
  change B.gradAt h x = B.gradAt h' x
  exact sub_eq_zero.mp (hsub.symm.trans hz)

/-- The first jet is a continuous function of the point. -/
private theorem continuous_jet1At (u : B.JetSpace (Eu N)) :
    Continuous fun x : B.Pt => B.jet1At u x := by
  have hu : Continuous fun x : B.Pt => B.jetAt u x :=
    (B.holFun _ (B.jetIncl (Eu N) u)).continuous
  exact hu.fst.prodMk hu.snd.fst

/-- The first jet is bounded by the norm of the element of the space of jets. -/
private theorem norm_jet1At_full_le (u : B.JetSpace (Eu N)) (x : B.Pt) :
    ‖B.jet1At u x‖ ≤ ‖u‖ := by
  have hu : ‖B.jetAt u x‖ ≤ ‖u‖ :=
    (BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      (norm_fst_le (B.jetIncl (Eu N) u).1)
  change max ‖(B.jetAt u x).1‖ ‖(B.jetAt u x).2.1‖ ≤ ‖u‖
  exact max_le ((norm_fst_le _).trans hu)
    ((norm_fst_le _).trans ((norm_snd_le _).trans hu))

/-- The function `x ↦ (t, 0, J¹u (x))` as a bounded linear function of `(t, u)`. -/
private noncomputable def lagLinear :
    (ℝ × B.JetSpace (Eu N)) →L[ℝ]
      (B.Pt →ᵇ (ℝ × Eu B.N × Jet1 B.N (Eu N))) :=
  LinearMap.mkContinuous
    { toFun := fun p =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun x : B.Pt => (p.1, (0 : Eu B.N), B.jet1At p.2 x),
            continuous_const.prodMk
              (continuous_const.prodMk (B.continuous_jet1At p.2))⟩
      map_add' := fun p q => by
        apply BoundedContinuousFunction.ext
        intro x
        change (p.1 + q.1, (0 : Eu B.N), B.jet1At (p.2 + q.2) x) =
          (p.1 + q.1, (0 : Eu B.N) + 0, B.jet1At p.2 x + B.jet1At q.2 x)
        simp only [zero_add]
        rfl
      map_smul' := fun c p => by
        apply BoundedContinuousFunction.ext
        intro x
        change (c • p.1, (0 : Eu B.N), B.jet1At (c • p.2) x) =
          (c • p.1, c • (0 : Eu B.N), c • B.jet1At p.2 x)
        simp only [smul_zero]
        rfl } 1 fun p => by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
    change max ‖p.1‖ (max ‖(0 : Eu B.N)‖ ‖B.jet1At p.2 x‖) ≤ 1 * ‖p‖
    rw [one_mul, norm_zero, max_eq_right (norm_nonneg _)]
    exact max_le (norm_fst_le p)
      ((B.norm_jet1At_full_le p.2 x).trans (norm_snd_le p))

/-- The values of this function. -/
private theorem lagLinear_apply (p : ℝ × B.JetSpace (Eu N)) (x : B.Pt) :
    B.lagLinear p x = (p.1, (0 : Eu B.N), B.jet1At p.2 x) := rfl

/-- The function `x ↦ (0, x, 0)`, with the points of `S` in the Euclidean space. -/
private noncomputable def lagBase :
    B.Pt →ᵇ (ℝ × Eu B.N × Jet1 B.N (Eu N)) := by
  have he : Continuous fun x : B.Pt => B.e.1 x := by
    have hi : Isometry (fun x : B.Pt => B.e.1 x) :=
      Isometry.of_dist_eq fun x y => (B.dist_pt x y).symm
    exact hi.continuous
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x : B.Pt => ((0 : ℝ), B.e.1 x, (0 : Jet1 B.N (Eu N))),
      continuous_const.prodMk (he.prodMk continuous_const)⟩

/-- The function `x ↦ (t, x, J¹u (x))` at which the Lagrangian is evaluated. -/
private noncomputable def lagInput (p : ℝ × B.JetSpace (Eu N)) :
    B.Pt →ᵇ (ℝ × Eu B.N × Jet1 B.N (Eu N)) :=
  B.lagLinear p + B.lagBase

/-- The values of this function. -/
private theorem lagInput_apply (p : ℝ × B.JetSpace (Eu N)) (x : B.Pt) :
    B.lagInput p x = (p.1, B.e.1 x, B.jet1At p.2 x) := by
  change (p.1 + 0, (0 : Eu B.N) + B.e.1 x, B.jet1At p.2 x + 0) =
    (p.1, B.e.1 x, B.jet1At p.2 x)
  simp only [add_zero, zero_add]

/-- It depends smoothly on `(t, u)`. -/
private theorem contDiff_lagInput :
    ContDiff ℝ ∞ (B.lagInput (N := N)) := by
  exact (B.lagLinear (N := N)).contDiff.add contDiff_const

/-- The functional is the integral of the composition with the Lagrangian. -/
private theorem integral_superpose_lagInput (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : Continuous ℓ)
    (p : ℝ × B.JetSpace (Eu N)) :
    integralMap μ (superpose hℓ (B.lagInput p)) =
      B.lagEnergy μ (fun z => ℓ (p.1, z)) p.2 := by
  rw [integralMap_apply]
  unfold lagEnergy
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    rw [superpose_apply, B.lagInput_apply]

/-- The functional with a smooth Lagrangian that depends on the time is smooth. -/
theorem contDiff_lagEnergy (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) :
    ContDiff ℝ ∞ fun p : ℝ × B.JetSpace (Eu N) => B.lagEnergy μ (fun z => ℓ (p.1, z)) p.2 := by
  have hh : ContDiff ℝ ∞ fun p : ℝ × B.JetSpace (Eu N) =>
      integralMap μ (superpose hℓ.continuous (B.lagInput p)) :=
    (integralMap μ).contDiff.comp
      ((contDiff_superpose (Z := B.Pt) hℓ).comp (B.contDiff_lagInput (N := N)))
  simpa only [B.integral_superpose_lagInput μ hℓ.continuous] using hh

/-- The functional depends continuously on the time and the jet if the Lagrangian is continuous. -/
theorem continuous_lagEnergy (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : Continuous ℓ) :
    Continuous fun p : ℝ × B.JetSpace (Eu N) => B.lagEnergy μ (fun z => ℓ (p.1, z)) p.2 := by
  have hh : Continuous fun p : ℝ × B.JetSpace (Eu N) =>
      integralMap μ (superpose hℓ (B.lagInput p)) :=
    (integralMap μ).continuous.comp
      ((continuous_superpose (Z := B.Pt) hℓ).comp
        (B.contDiff_lagInput (N := N)).continuous)
  simpa only [B.integral_superpose_lagInput μ hℓ] using hh

/-- The time derivative of the functional. -/
theorem hasDerivAt_lagEnergy (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) (t : ℝ) (u : B.JetSpace (Eu N)) :
    HasDerivAt (fun s => B.lagEnergy μ (fun z => ℓ (s, z)) u)
      (B.lagEnergy μ (fun z => fderiv ℝ ℓ (t, z) (1, 0)) u) t := by
  have h1 : ContDiff ℝ 1 ℓ := hℓ.of_le (by simp)
  let D : B.Pt →ᵇ (ℝ × Eu B.N × Jet1 B.N (Eu N)) :=
    B.lagLinear (1, (0 : B.JetSpace (Eu N)))
  let T : (B.Pt →ᵇ (ℝ × Eu B.N × Jet1 B.N (Eu N))) →L[ℝ] (B.Pt →ᵇ ℝ) :=
    applyBounded B.Pt (ℝ × Eu B.N × Jet1 B.N (Eu N)) ℝ
      (superpose (h1.continuous_fderiv one_ne_zero) (B.lagInput (t, u)))
  have hcurve : HasDerivAt (fun s : ℝ => B.lagInput (s, u)) D t := by
    have hp : HasDerivAt (fun s : ℝ => (s, u)) (1, (0 : B.JetSpace (Eu N))) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
    exact ((B.lagLinear (N := N)).hasFDerivAt.comp_hasDerivAt t hp).add_const
      (B.lagBase (N := N))
  have hs : HasFDerivAt (superpose (Z := B.Pt) hℓ.continuous) T (B.lagInput (t, u)) := by
    exact hasFDerivAt_superpose h1 (B.lagInput (t, u))
  have hsuper : HasDerivAt
      (fun s : ℝ => superpose hℓ.continuous (B.lagInput (s, u))) (T D) t := by
    simpa only [Function.comp_def] using hs.comp_hasDerivAt t hcurve
  have hd : HasDerivAt
      (fun s : ℝ => integralMap μ (superpose hℓ.continuous (B.lagInput (s, u))))
      (integralMap μ (T D)) t := by
    simpa only [Function.comp_def] using
      (integralMap μ).hasFDerivAt.comp_hasDerivAt t hsuper
  have hval : integralMap μ (T D) =
      B.lagEnergy μ (fun z => fderiv ℝ ℓ (t, z) (1, 0)) u := by
    rw [integralMap_apply]
    unfold lagEnergy
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have hz2 : B.jetAt (0 : B.JetSpace (Eu N)) x = 0 := by
      change (B.holFun (Jet2 B.N (Eu N))
        (B.jetIncl (Eu N) (0 : B.JetSpace (Eu N)))) x = 0
      rw [(B.jetIncl (Eu N)).map_zero,
        (B.holFun (Jet2 B.N (Eu N))).map_zero]
      rfl
    have hz : B.jet1At (0 : B.JetSpace (Eu N)) x = 0 := by
      change ((B.jetAt (0 : B.JetSpace (Eu N)) x).1,
        (B.jetAt (0 : B.JetSpace (Eu N)) x).2.1) = 0
      rw [hz2]
      rfl
    simp only [T, D, applyBounded_apply, superpose_apply, B.lagInput_apply,
      B.lagLinear_apply, hz]
    rfl
  rw [hval] at hd
  simpa only [B.integral_superpose_lagInput μ hℓ.continuous] using hd

/-- The second derivative of a composition with an affine and a linear map. -/
private theorem fderiv_fderiv_clm_affine
    {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Y → Z} (hf : ContDiff ℝ ∞ f)
    (A : X →L[ℝ] Y) (b : Y) (L : Z →L[ℝ] W) (u v w : X) :
    fderiv ℝ (fderiv ℝ (fun x : X => L (f (A x + b)))) u v w =
      L (fderiv ℝ (fderiv ℝ f) (A u + b) (A v) (A w)) := by
  let C : (Y →L[ℝ] Z) →L[ℝ] (X →L[ℝ] W) :=
    ((ContinuousLinearMap.compL ℝ X Z W) L).comp
      ((ContinuousLinearMap.compL ℝ X Y Z).flip A)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  have hf₁ : Differentiable ℝ f := hf.differentiable (by simp)
  have hdf₁ : Differentiable ℝ (fderiv ℝ f) :=
    hdf.differentiable (by simp)
  have hfirst (x : X) :
      fderiv ℝ (fun y : X => L (f (A y + b))) x =
        C (fderiv ℝ f (A x + b)) := by
    exact (L.hasFDerivAt.comp x
      ((hf₁ (A x + b)).hasFDerivAt.comp x
        (A.hasFDerivAt.add_const b))).fderiv
  have hfun :
      fderiv ℝ (fun x : X => L (f (A x + b))) =
        (fun x : X => C (fderiv ℝ f (A x + b))) :=
    funext hfirst
  have hd : HasFDerivAt
      (fun x : X => C (fderiv ℝ f (A x + b)))
      (C.comp ((fderiv ℝ (fderiv ℝ f) (A u + b)).comp A)) u :=
    C.hasFDerivAt.comp u
      ((hdf₁ (A u + b)).hasFDerivAt.comp u
        (A.hasFDerivAt.add_const b))
  rw [hfun]
  exact congrArg (fun T : X →L[ℝ] (X →L[ℝ] W) => T v w) hd.fderiv

/-- The second derivative of a superposition operator is computed at every point. -/
private theorem fderiv_fderiv_superpose_apply
    {Z : Type*} [TopologicalSpace Z]
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : V → W} (hG : ContDiff ℝ ∞ G)
    (h a b : Z →ᵇ V) (z : Z) :
    (fderiv ℝ (fderiv ℝ (superpose (Z := Z) hG.continuous)) h a b) z =
      fderiv ℝ (fderiv ℝ G) (h z) (a z) (b z) := by
  have hG₁ : ContDiff ℝ 1 G := hG.of_le (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ G) :=
    hG.fderiv_right (by simp)
  have hD₁ : ContDiff ℝ 1 (fderiv ℝ G) := hD.of_le (by simp)
  have hfirst (k : Z →ᵇ V) :
      fderiv ℝ (superpose (Z := Z) hG.continuous) k =
        applyBounded Z V W (superpose hD.continuous k) := by
    exact (hasFDerivAt_superpose hG₁ k).fderiv
  have hfun :
      fderiv ℝ (superpose (Z := Z) hG.continuous) =
        (fun k : Z →ᵇ V => applyBounded Z V W (superpose hD.continuous k)) :=
    funext hfirst
  have hd := (applyBounded Z V W).hasFDerivAt.comp h
    (hasFDerivAt_superpose hD₁ h)
  have he := congrArg
    (fun T : (Z →ᵇ V) →L[ℝ] ((Z →ᵇ V) →L[ℝ] (Z →ᵇ W)) => T a b z)
    hd.fderiv
  rw [hfun]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    applyBounded_apply, superpose_apply] using he

/-- The second derivative of the functional at the jet `0`, on smooth functions. -/
theorem fderiv_fderiv_lagEnergy (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) (φ ψ : Smth S (Eu N)) :
    fderiv ℝ (fderiv ℝ (B.lagEnergy μ ℓ)) 0 (B.toJet (Eu N) φ) (B.toJet (Eu N) ψ) =
      ∫ x : B.Pt, fderiv ℝ (fderiv ℝ fun ξ => ℓ (B.e.1 x, ξ)) 0 (B.jet1 φ x) (B.jet1 ψ x) ∂μ := by
  let R : (ℝ × Eu B.N × Jet1 B.N (Eu N)) →L[ℝ]
      (Eu B.N × Jet1 B.N (Eu N)) :=
    ContinuousLinearMap.snd ℝ _ _
  let j : B.JetSpace (Eu N) →L[ℝ] (ℝ × B.JetSpace (Eu N)) :=
    (0 : B.JetSpace (Eu N) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ (B.JetSpace (Eu N)))
  let A : B.JetSpace (Eu N) →L[ℝ]
      (B.Pt →ᵇ (Eu B.N × Jet1 B.N (Eu N))) :=
    (R.compLeftContinuousBounded B.Pt).comp
      ((B.lagLinear (N := N)).comp j)
  let c : B.Pt →ᵇ (Eu B.N × Jet1 B.N (Eu N)) :=
    R.compLeftContinuousBounded B.Pt (B.lagBase (N := N))
  have hA (u : B.JetSpace (Eu N)) (x : B.Pt) :
      A u x = ((0 : Eu B.N), B.jet1At u x) := rfl
  have hc (x : B.Pt) :
      c x = (B.e.1 x, (0 : Jet1 B.N (Eu N))) := rfl
  have hE :
      (fun u : B.JetSpace (Eu N) =>
        integralMap μ (superpose hℓ.continuous (A u + c))) =
        B.lagEnergy μ ℓ := by
    funext u
    rw [integralMap_apply]
    unfold lagEnergy
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    rw [superpose_apply]
    apply congrArg ℓ
    change A u x + c x = (B.e.1 x, B.jet1At u x)
    rw [hA, hc]
    simp
  have hh := fderiv_fderiv_clm_affine
    (contDiff_superpose (Z := B.Pt) hℓ) A c (integralMap μ)
    (0 : B.JetSpace (Eu N)) (B.toJet (Eu N) φ) (B.toJet (Eu N) ψ)
  rw [← hE]
  rw [hh, integralMap_apply]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  rw [fderiv_fderiv_superpose_apply hℓ]
  have hb :
      (A (0 : B.JetSpace (Eu N)) + c) x =
        (B.e.1 x, (0 : Jet1 B.N (Eu N))) := by
    rw [A.map_zero, zero_add]
    exact hc x
  rw [hb]
  simp only [hA]
  have hφ :
      B.jet1At (B.toJet (Eu N) φ) x = B.jet1 φ x :=
    B.jet1At_toJet (W := Eu N) φ (show S from x)
  have hψ :
      B.jet1At (B.toJet (Eu N) ψ) x = B.jet1 ψ x :=
    B.jet1At_toJet (W := Eu N) ψ (show S from x)
  rw [hφ, hψ]
  let J : Jet1 B.N (Eu N) →L[ℝ] (Eu B.N × Jet1 B.N (Eu N)) :=
    (0 : Jet1 B.N (Eu N) →L[ℝ] Eu B.N).prod
      (ContinuousLinearMap.id ℝ (Jet1 B.N (Eu N)))
  have hs := fderiv_fderiv_clm_affine hℓ J
    (B.e.1 x, (0 : Jet1 B.N (Eu N))) (ContinuousLinearMap.id ℝ ℝ)
    (0 : Jet1 B.N (Eu N)) (B.jet1 φ x) (B.jet1 ψ x)
  simpa [J] using hs.symm

end Ambient

end DistinctAreas
