/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Frame
public import DistinctAreas.Analysis.HolderBound

/-!
# Operators on the space of jets

Rules for the derivatives `X_a`, multiplication operators, and the operators that take a component
of the jet. The operators that see only the first jet are compact.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter Metric

set_option linter.unusedSectionVars false

namespace DistinctAreas

theorem holderExp_pos : 0 < holderExp := by unfold holderExp; norm_num

theorem holderExp_lt_one : holderExp < 1 := by unfold holderExp; norm_num

variable {m : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

variable {U V W W' : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W']

section Derivatives

theorem mem_O (x : S) : B.e.1 x ∈ B.O := B.subset_O (B.range_subset (mem_range_self x))

theorem contDiffOn_comp_ρ (φ : Smth S W) : ContDiffOn ℝ ∞ (φ ∘ B.ρ) B.O :=
  contMDiffOn_iff_contDiffOn.1 (φ.contMDiff.comp_contMDiffOn B.smooth)

theorem differentiableAt_comp_ρ (φ : Smth S W) {z : Eu B.N} (hz : z ∈ B.O) :
    DifferentiableAt ℝ (φ ∘ B.ρ) z :=
  ((B.contDiffOn_comp_ρ φ).contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)

/-- The product rule for a bounded bilinear map. -/
theorem D_bilinear (T : U →L[ℝ] V →L[ℝ] W) (f : Smth S U) (g : Smth S V) (x : S) (a : Fin B.N) :
    B.D (fun x => T (f x) (g x)) x a = T (B.D f x a) (g x) + T (f x) (B.D g x a) := by
  have h1 := (B.differentiableAt_comp_ρ f (B.mem_O x)).hasFDerivAt
  have h2 := (B.differentiableAt_comp_ρ g (B.mem_O x)).hasFDerivAt
  have h3 := (T.hasFDerivAt_of_bilinear h1 h2).fderiv
  have h4 : B.D (fun x => T (f x) (g x)) x a = fderiv ℝ (fun z => T ((f ∘ B.ρ) z) ((g ∘ B.ρ) z))
      (B.e.1 x) (EuclideanSpace.single a (1 : ℝ)) := rfl
  rw [h4, h3]
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, Function.comp_apply, B.retract]
  rw [add_comm]
  rfl

/-- The derivatives commute with linear maps. -/
theorem D_clm (ℓ : V →L[ℝ] W) (φ : Smth S V) (x : S) (a : Fin B.N) :
    B.D (fun x => ℓ (φ x)) x a = ℓ (B.D φ x a) := by
  have h1 := (B.differentiableAt_comp_ρ φ (B.mem_O x)).hasFDerivAt
  have h2 := (ℓ.hasFDerivAt.comp _ h1).fderiv
  have h4 : B.D (fun x => ℓ (φ x)) x a = fderiv ℝ (ℓ ∘ (φ ∘ B.ρ))
      (B.e.1 x) (EuclideanSpace.single a (1 : ℝ)) := rfl
  rw [h4, h2]
  rfl

/-- The derivative of `φ ∘ ρ` as a linear combination of the derivatives `X_a φ`. -/
theorem fderiv_comp_ρ (φ : Smth S W) (x : S) (v : Eu B.N) :
    fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) v = ∑ a, v a • B.D φ x a := by
  have h1 : v = ∑ a, v a • (EuclideanSpace.single a (1 : ℝ) : Eu B.N) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem norm_fderiv_comp_ρ_le (φ : Smth S W) {R : ℝ} (x : S) (hR : ‖B.D φ x‖ ≤ R) :
    ‖fderiv ℝ (φ ∘ B.ρ) (B.e.1 x)‖ ≤ B.N * R := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [B.fderiv_comp_ρ]
  calc ‖∑ a, v a • B.D φ x a‖ ≤ ∑ a : Fin B.N, ‖v‖ * R := by
        refine norm_sum_le_of_le _ fun a _ => ?_
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v a) ((norm_le_pi_norm _ a).trans hR) (norm_nonneg _)
          (norm_nonneg _)
    _ = B.N * R * ‖v‖ := by simp; ring

/-- **A uniform Lipschitz bound.** A function whose values and derivatives are bounded by `R` has
the Lipschitz constant `C R`. -/
theorem exists_lip_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Smth S W) (R : ℝ), (∀ x, ‖φ x‖ ≤ R) →
    (∀ x, ‖B.D φ x‖ ≤ R) → ∀ x y : S, ‖φ x - φ y‖ ≤ C * R * dist (B.e.1 x) (B.e.1 y) := by
  have hK : IsCompact (range B.e.1) := isCompact_range B.e.2.1.continuous
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open B.isOpen
    (B.range_subset.trans B.subset_O)
  have hK' : IsCompact (cthickening δ (range B.e.1)) := hK.cthickening
  have hg : ContDiffOn ℝ ∞ (B.e.1 ∘ B.ρ) B.O :=
    contMDiffOn_iff_contDiffOn.1 (B.e.2.1.comp_contMDiffOn B.smooth)
  have hg' : ContinuousOn (fderiv ℝ (B.e.1 ∘ B.ρ)) (cthickening δ (range B.e.1)) :=
    (hg.continuousOn_fderiv_of_isOpen B.isOpen (by simp)).mono hδO
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hg'
  obtain ⟨z₀⟩ := S.nonempty
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (B.e.1 z₀) (self_subset_cthickening _ ⟨z₀, rfl⟩))
  refine ⟨B.N * M + 2 / δ, by positivity, fun φ R h0 h1 x y => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (h0 x)
  have hfd : ∀ z ∈ cthickening δ (range B.e.1), ‖fderiv ℝ (φ ∘ B.ρ) z‖ ≤ B.N * R * M := by
    intro z hz
    have h2 : (φ ∘ B.ρ) ∘ (B.e.1 ∘ B.ρ) = φ ∘ B.ρ := by
      funext w; simp [B.retract]
    have h3 : DifferentiableAt ℝ (B.e.1 ∘ B.ρ) z :=
      (hg.contDiffAt (B.isOpen.mem_nhds (hδO hz))).differentiableAt (by simp)
    have h4 := fderiv_comp z (g := φ ∘ B.ρ) (f := B.e.1 ∘ B.ρ)
      (B.differentiableAt_comp_ρ φ (B.mem_O _)) h3
    rw [h2] at h4
    rw [h4]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (B.norm_fderiv_comp_ρ_le φ _ (h1 _)) (hM z hz) (norm_nonneg _) (by positivity)
  rcases lt_or_ge (dist (B.e.1 x) (B.e.1 y)) δ with hd | hd
  · have hsub : ball (B.e.1 x) δ ⊆ cthickening δ (range B.e.1) := by
      intro w hw
      exact thickening_subset_cthickening _ _
        (mem_thickening_iff.2 ⟨B.e.1 x, ⟨x, rfl⟩, hw⟩)
    have h5 := (convex_ball (B.e.1 x) δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := φ ∘ B.ρ) (C := B.N * R * M)
      (fun w hw => B.differentiableAt_comp_ρ φ (hδO (hsub hw)))
      (fun w hw => hfd w (hsub hw))
      (show B.e.1 y ∈ ball (B.e.1 x) δ by rwa [mem_ball, dist_comm]) (mem_ball_self hδ)
    simp only [Function.comp_apply, B.retract, ← dist_eq_norm] at h5
    rw [← dist_eq_norm]
    refine h5.trans ?_
    have h6 : 0 ≤ 2 / δ * R * dist (B.e.1 x) (B.e.1 y) := by positivity
    linarith [show (B.N * M + 2 / δ) * R * dist (B.e.1 x) (B.e.1 y) =
      B.N * R * M * dist (B.e.1 x) (B.e.1 y) + 2 / δ * R * dist (B.e.1 x) (B.e.1 y) by ring]
  · have h6 : ‖φ x - φ y‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [h0 x, h0 y])
    have h7 : 2 * R ≤ 2 / δ * R * dist (B.e.1 x) (B.e.1 y) := by
      calc 2 * R = 2 / δ * R * δ := by field_simp
        _ ≤ _ := by gcongr
    have h8 : 0 ≤ B.N * M * R * dist (B.e.1 x) (B.e.1 y) := by positivity
    linarith [show (B.N * M + 2 / δ) * R * dist (B.e.1 x) (B.e.1 y) =
      B.N * M * R * dist (B.e.1 x) (B.e.1 y) + 2 / δ * R * dist (B.e.1 x) (B.e.1 y) by ring]

end Derivatives

section Values

theorem gradAt_add (h h' : B.GradSpace W) (x : B.Pt) :
    B.gradAt (h + h') x = B.gradAt h x + B.gradAt h' x := rfl

theorem gradAt_sub (h h' : B.GradSpace W) (x : B.Pt) :
    B.gradAt (h - h') x = B.gradAt h x - B.gradAt h' x := rfl

theorem gradAt_smul (c : ℝ) (h : B.GradSpace W) (x : B.Pt) :
    B.gradAt (c • h) x = c • B.gradAt h x := rfl

theorem jetAt_add (u u' : B.JetSpace W) (x : B.Pt) :
    B.jetAt (u + u') x = B.jetAt u x + B.jetAt u' x := rfl

theorem jetAt_smul (c : ℝ) (u : B.JetSpace W) (x : B.Pt) :
    B.jetAt (c • u) x = c • B.jetAt u x := rfl

/-- An element of the space of gradients is determined by its values. -/
theorem grad_ext {h h' : B.GradSpace W} (H : ∀ x, B.gradAt h x = B.gradAt h' x) : h = h' :=
  Subtype.ext (B.hol_ext H)

theorem gradAt_sum {ι : Type*} (t : Finset ι) (h : ι → B.GradSpace W) (x : B.Pt) :
    B.gradAt (∑ i ∈ t, h i) x = ∑ i ∈ t, B.gradAt (h i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, gradAt_add, ih]

/-- The values of a gradient have a Hölder bound by its norm. -/
theorem gradAt_hbd (h : B.GradSpace W) : HBd holderExp ‖h‖ (B.gradAt h) univ :=
  Holder.hbd (B.gradIncl W h) univ

/-- The values of a jet have a Hölder bound by its norm. -/
theorem jetAt_hbd (u : B.JetSpace W) : HBd holderExp ‖u‖ (B.jetAt u) univ :=
  Holder.hbd (B.jetIncl W u) univ

theorem continuous_gradAt (h : B.GradSpace W) : Continuous (B.gradAt h) :=
  (B.holFun _ (B.gradIncl W h)).continuous

theorem continuous_jetAt_left (x : B.Pt) : Continuous fun u : B.JetSpace W => B.jetAt u x :=
  (continuous_eval_const (F := B.Pt →ᵇ Jet2 B.N W) x).comp
    ((B.holFun _).continuous.comp (B.jetIncl W).continuous)

theorem continuous_gradAt_left (x : B.Pt) : Continuous fun h : B.GradSpace W => B.gradAt h x :=
  (continuous_eval_const (F := B.Pt →ᵇ W) x).comp
    ((B.holFun _).continuous.comp (B.gradIncl W).continuous)

/-- A smooth function is bounded with a Hölder bound. -/
theorem exists_hbd (φ : Smth S W) :
    ∃ C : ℝ, 0 ≤ C ∧ HBd holderExp C (fun x : B.Pt => φ x) univ :=
  ⟨‖B.hol φ‖, norm_nonneg _, (Holder.hbd (B.hol φ) univ).congr fun x _ => (B.hol_apply φ x).symm⟩

/-- An operator into the Hölder space that has smooth values on a dense set is an operator into the
space of gradients. -/
theorem exists_lift {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ι → E}
    (hd : DenseRange d) (T : E →L[ℝ] B.Hol W) (F : ι → Smth S W)
    (h : ∀ (i : ι) (x : B.Pt), (T (d i)).1.1 x = F i x) :
    ∃ L : E →L[ℝ] B.GradSpace W, (∀ e x, B.gradAt (L e) x = (T e).1.1 x) ∧
      (IsCompactOperator T → IsCompactOperator L) := by
  have hcl : IsClosed (B.gradSubmodule W : Set (B.Hol W)) :=
    Submodule.isClosed_topologicalClosure _
  have hmem : ∀ e, T e ∈ B.gradSubmodule W := by
    intro e
    have h1 : IsClosed {e | T e ∈ B.gradSubmodule W} := hcl.preimage T.continuous
    refine hd.induction_on (p := fun e => T e ∈ B.gradSubmodule W) e h1 fun i => ?_
    refine Submodule.le_topologicalClosure _ ⟨F i, ?_⟩
    exact B.hol_ext fun x => (B.hol_apply (F i) x).trans (h i x).symm
  exact ⟨T.codRestrict (B.gradSubmodule W) hmem, fun e x => rfl,
    fun hT => IsCompactOperator.codRestrict hT hmem hcl⟩

/-- **Multiplication operators** with smooth coefficients on the spaces of gradients. -/
theorem exists_mulGrad (A : Smth S (W →L[ℝ] W')) : ∃ M : B.GradSpace W →L[ℝ] B.GradSpace W',
    ∀ h x, B.gradAt (M h) x = A x (B.gradAt h x) := by
  obtain ⟨C, hC, hA⟩ := B.exists_hbd A
  let T : B.GradSpace W →ₗ[ℝ] B.Pt → W' :=
    { toFun := fun h x => A x (B.gradAt h x)
      map_add' := fun a b => by funext x; exact map_add _ _ _
      map_smul' := fun c a => by funext x; exact map_smul _ _ _ }
  have h1 : ∀ h, HBd holderExp (2 * (‖ContinuousLinearMap.id ℝ (W →L[ℝ] W')‖ * C) * ‖h‖) (T h)
      univ := by
    intro h
    have h2 := HBd.bilinear (ContinuousLinearMap.id ℝ (W →L[ℝ] W')) hA (B.gradAt_hbd h)
    rwa [← mul_assoc] at h2
  obtain ⟨L, hL⟩ := exists_clm_holder holderExp_pos T (by positivity) h1
  obtain ⟨M, hM, -⟩ := B.exists_lift (B.denseRange_toGrad (W := W)) L
    (fun φ => ⟨fun x => A x (φ x), A.contMDiff.clm_apply φ.contMDiff⟩) fun φ x => by
      rw [hL]
      exact congrArg (A x) (B.gradAt_toGrad φ x)
  exact ⟨M, fun h x => (hM h x).trans (hL h x)⟩

/-- The multiplication with a smooth field of linear maps. -/
noncomputable def mulG (A : Smth S (W →L[ℝ] W')) : B.GradSpace W →L[ℝ] B.GradSpace W' :=
  (B.exists_mulGrad A).choose

theorem mulG_apply (A : Smth S (W →L[ℝ] W')) (h : B.GradSpace W) (x : B.Pt) :
    B.gradAt (B.mulG A h) x = A x (B.gradAt h x) := (B.exists_mulGrad A).choose_spec h x

/-- A linear map of the second jet gives an operator on the space of jets. -/
theorem exists_jetOp (ℓ : Jet2 B.N W →L[ℝ] W') : ∃ L : B.JetSpace W →L[ℝ] B.GradSpace W',
    ∀ u x, B.gradAt (L u) x = ℓ (B.jetAt u x) := by
  let T : B.JetSpace W →ₗ[ℝ] B.Pt → W' :=
    { toFun := fun h x => ℓ (B.jetAt h x)
      map_add' := fun a b => by funext x; exact map_add ℓ (B.jetAt a x) (B.jetAt b x)
      map_smul' := fun c a => by funext x; exact map_smul ℓ c (B.jetAt a x) }
  obtain ⟨L, hL⟩ := exists_clm_holder holderExp_pos T (norm_nonneg ℓ)
    fun u => (B.jetAt_hbd u).clm ℓ
  obtain ⟨M, hM, -⟩ := B.exists_lift (B.denseRange_toJet (W := W)) L
    (fun φ => ⟨fun x => ℓ (B.jetS (W := W) φ x), ℓ.contMDiff.comp (B.jetS (W := W) φ).contMDiff⟩)
    fun φ x => by
      rw [hL]
      exact congrArg ℓ (B.jetAt_toJet φ x)
  exact ⟨M, fun h x => (hM h x).trans (hL h x)⟩

end Values

section Compact

/-- The projection of the second jets to the first jets. -/
noncomputable def jetProj (K : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Jet2 K W →L[ℝ] Jet1 K W :=
  (ContinuousLinearMap.fst ℝ W ((Fin K → W) × (Fin K → Fin K → W))).prod
    ((ContinuousLinearMap.fst ℝ (Fin K → W) (Fin K → Fin K → W)) ∘L
      (ContinuousLinearMap.snd ℝ W ((Fin K → W) × (Fin K → Fin K → W))))

theorem jet1At_eq (u : B.JetSpace W) (x : B.Pt) : B.jet1At u x = jetProj B.N W (B.jetAt u x) := rfl

/-- The first jets of a bounded set of jets have a common Lipschitz constant. -/
theorem exists_jet1_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : B.JetSpace W) (x y : B.Pt),
    ‖B.jet1At u x - B.jet1At u y‖ ≤ C * ‖u‖ * dist x y := by
  obtain ⟨C, hC, h1⟩ := B.exists_lip_const (W := Jet1 B.N W)
  refine ⟨C, hC, fun u x y => ?_⟩
  refine (B.denseRange_toJet (W := W)).induction_on
    (p := fun u => ‖B.jet1At u x - B.jet1At u y‖ ≤ C * ‖u‖ * dist x y) u ?_ fun φ => ?_
  · refine isClosed_le (Continuous.norm (Continuous.sub ?_ ?_))
      ((continuous_const.mul continuous_norm).mul continuous_const)
    · exact (jetProj B.N W).continuous.comp (B.continuous_jetAt_left x)
    · exact (jetProj B.N W).continuous.comp (B.continuous_jetAt_left y)
  · let f : Smth S (Jet1 B.N W) :=
      ⟨B.jet1 φ, φ.contMDiff.prodMk_space (B.DS (W := W) φ).contMDiff⟩
    have h2 : ∀ x : S, ‖B.jet2 φ x‖ ≤ ‖B.toJet W φ‖ := fun x =>
      (congrArg norm (B.jetAt_toJet φ x).symm).le.trans ((B.jetAt_hbd _).1 x (mem_univ _))
    have h3 := h1 f ‖B.toJet W φ‖ (fun x => ?_) (fun x => ?_) x y
    · exact (congrArg₂ (fun a b => ‖a - b‖) (B.jet1At_toJet φ x) (B.jet1At_toJet φ y)).le.trans h3
    · exact max_le ((norm_fst_le (B.jet2 φ x)).trans (h2 x))
        (((norm_fst_le _).trans (norm_snd_le (B.jet2 φ x))).trans (h2 x))
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
      have h4 : (B.D f x a).1 = B.D φ x a :=
        (B.D_clm (ContinuousLinearMap.fst ℝ W (Fin B.N → W)) f x a).symm
      have h5 : (B.D f x a).2 = B.D (B.D φ) x a :=
        (B.D_clm (ContinuousLinearMap.snd ℝ W (Fin B.N → W)) f x a).symm
      refine max_le ?_ ?_
      · rw [h4]
        exact ((norm_le_pi_norm _ a).trans
          ((norm_fst_le _).trans (norm_snd_le (B.jet2 φ x)))).trans (h2 x)
      · rw [h5]
        exact ((norm_le_pi_norm _ a).trans
          ((norm_snd_le _).trans (norm_snd_le (B.jet2 φ x)))).trans (h2 x)

variable (W) in
/-- **Compactness of the first jets.** The map from the jets of second order to the jets of first
order is a compact operator into the Hölder space. -/
theorem exists_jet1_compact [FiniteDimensional ℝ W] :
    ∃ J : B.JetSpace W →L[ℝ] B.Hol (Jet1 B.N W),
      (∀ u (x : B.Pt), (J u).1.1 x = B.jet1At u x) ∧ IsCompactOperator J := by
  let T : B.JetSpace W →ₗ[ℝ] B.Pt → Jet1 B.N W :=
    { toFun := fun u x => jetProj B.N W (B.jetAt u x)
      map_add' := fun a b => by
        funext x; exact map_add (jetProj B.N W) (B.jetAt a x) (B.jetAt b x)
      map_smul' := fun c a => by funext x; exact map_smul (jetProj B.N W) c (B.jetAt a x) }
  obtain ⟨J, hJ⟩ := exists_clm_holder holderExp_pos T (norm_nonneg (jetProj B.N W))
    fun u => (B.jetAt_hbd u).clm (jetProj B.N W)
  refine ⟨J, hJ, ?_⟩
  obtain ⟨C, hC, h1⟩ := B.exists_jet1_lip (W := W)
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
    ⟨closedBall 0 1, closedBall_mem_nhds _ one_pos, _,
      isCompact_holder_lip holderExp_pos holderExp_lt_one (‖jetProj B.N W‖ + C), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  have hn := norm_nonneg (jetProj B.N W)
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [hJ]
    refine (((B.jetAt_hbd u).clm (jetProj B.N W)).1 x (mem_univ _)).trans ?_
    calc _ ≤ ‖jetProj B.N W‖ * 1 := by gcongr
      _ ≤ _ := by linarith
  · rw [hJ, hJ]
    refine (h1 u x y).trans ?_
    gcongr
    calc C * ‖u‖ ≤ C * 1 := by gcongr
      _ ≤ _ := by linarith

/-- A linear map of the first jet gives a compact operator on the space of jets. -/
theorem exists_jet1Op [FiniteDimensional ℝ W] (ℓ : Jet1 B.N W →L[ℝ] W') :
    ∃ L : B.JetSpace W →L[ℝ] B.GradSpace W',
      (∀ u x, B.gradAt (L u) x = ℓ (B.jet1At u x)) ∧ IsCompactOperator L := by
  obtain ⟨J, hJ, hJc⟩ := B.exists_jet1_compact W
  let T : B.Hol (Jet1 B.N W) →ₗ[ℝ] B.Pt → W' :=
    { toFun := fun h x => ℓ (h.1.1 x)
      map_add' := fun a b => by funext x; exact map_add ℓ (a.1.1 x) (b.1.1 x)
      map_smul' := fun c a => by funext x; exact map_smul ℓ c (a.1.1 x) }
  obtain ⟨L, hL⟩ := exists_clm_holder holderExp_pos T (norm_nonneg ℓ)
    fun h => (Holder.hbd h univ).clm ℓ
  have h1 : ∀ u x, ((L ∘L J) u).1.1 x = ℓ (B.jet1At u x) := fun u x => by
    rw [← hJ]; exact hL (J u) x
  obtain ⟨M, hM, hMc⟩ := B.exists_lift (B.denseRange_toJet (W := W)) (L ∘L J)
    (fun φ => ⟨fun x => ℓ (jetProj B.N W (B.jetS (W := W) φ x)),
      (ℓ ∘L jetProj B.N W).contMDiff.comp (B.jetS (W := W) φ).contMDiff⟩)
    fun φ x => (h1 _ x).trans (congrArg ℓ (B.jet1At_toJet φ x))
  exact ⟨M, fun h x => (hM h x).trans (h1 h x), hMc (hJc.clm_comp L)⟩

end Compact

end Ambient

end DistinctAreas
