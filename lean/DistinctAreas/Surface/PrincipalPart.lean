/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.LaplaceFredholm
public import DistinctAreas.Analysis.HilbertFredholm

/-!
# Operators with the principal part of a metric

An operator whose quadratic form is the principal form of a metric and a field of scalar products,
plus terms of lower order, is the Laplace operator followed by a multiplication operator, up to a
compact operator.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

set_option linter.unusedSectionVars false

namespace DistinctAreas

section Forms

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A bilinear form on `E` gives a linear map of `V` for every two linear maps from `V` to `E`. -/
theorem exists_sandwich (i j : V →L[ℝ] E) : ∃ T : BForm E →L[ℝ] V →L[ℝ] V,
    ∀ (β : BForm E) (v w : V), inner ℝ (T β v) w = BForm.bil β (i v) (j w) := by
  let R : (V →L[ℝ] ℝ) →L[ℝ] V := ((rieszEquiv V).symm : (V →L[ℝ] ℝ) →L[ℝ] V)
  have hR : ∀ (f : V →L[ℝ] ℝ) (w : V), inner ℝ (R f) w = f w := inner_rieszEquiv_symm
  let T₀ : BForm E →ₗ[ℝ] V →L[ℝ] V :=
    { toFun := fun β => R ∘L (BForm.bil β).bilinearComp i j
      map_add' := fun β β' => by
        ext1 v
        refine ext_inner_right ℝ fun w => ?_
        change (inner ℝ (R _) w : ℝ) = inner ℝ (R _ + R _) w
        rw [inner_add_left, hR, hR, hR, map_add]
        rfl
      map_smul' := fun a β => by
        ext1 v
        refine ext_inner_right ℝ fun w => ?_
        change (inner ℝ (R _) w : ℝ) = inner ℝ (a • R _) w
        rw [real_inner_smul_left, hR, hR, map_smul]
        rfl }
  exact ⟨LinearMap.toContinuousLinearMap T₀, fun β v w => hR _ w⟩

end Forms

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

/-- A smooth field of scalar products as a smooth field of invertible linear maps. -/
theorem exists_multiplier (b : Smth S (BForm (Eu N)))
    (hbp : ∀ x v, v ≠ 0 → 0 < BForm.bil (b x) v v) :
    ∃ (A A' : Smth S (Eu N →L[ℝ] Eu N)), (∀ x v w, inner ℝ (A x v) w = BForm.bil (b x) v w) ∧
      (∀ x v, A' x (A x v) = v) ∧ ∀ x v, A x (A' x v) = v := by
  obtain ⟨T, hT⟩ := exists_sandwich (ContinuousLinearMap.id ℝ (Eu N))
    (ContinuousLinearMap.id ℝ (Eu N))
  let A : Smth S (Eu N →L[ℝ] Eu N) := ⟨fun x => T (b x), T.contMDiff.comp b.contMDiff⟩
  have hA : ∀ x v w, inner ℝ (A x v) w = BForm.bil (b x) v w := fun x v w => hT (b x) v w
  have hinj : ∀ x, Function.Injective (A x) := by
    intro x
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra h0
    have h1 := hbp x v h0
    rw [← hA, hv, inner_zero_left] at h1
    exact lt_irrefl _ h1
  have hex : ∀ x, ∃ e : Eu N ≃L[ℝ] Eu N, (e : Eu N →L[ℝ] Eu N) = A x := fun x =>
    ⟨(LinearEquiv.ofInjectiveEndo (A x).toLinearMap (hinj x)).toContinuousLinearEquiv, by
      ext1 v; rfl⟩
  choose e he using hex
  have hinv : ∀ x, ContinuousLinearMap.inverse (A x) = ((e x).symm : Eu N →L[ℝ] Eu N) := fun x => by
    rw [← he, ContinuousLinearMap.inverse_equiv]
  refine ⟨A, ⟨fun x => ContinuousLinearMap.inverse (A x), fun x => ?_⟩, hA, fun x v => ?_,
    fun x v => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A x) := by
      rw [← he]; exact contDiffAt_map_inverse (e x)
    exact ContMDiffAt.comp x h1.contMDiffAt (A.contMDiff x)
  · change ContinuousLinearMap.inverse (A x) (A x v) = v
    rw [hinv, ← he]
    exact (e x).symm_apply_apply v
  · change A x (ContinuousLinearMap.inverse (A x) v) = v
    rw [hinv, ← he]
    exact (e x).apply_symm_apply v

/-- Multiplication with an invertible smooth field is an isomorphism of the space of gradients. -/
theorem exists_mulG_equiv {A A' : Smth S (Eu N →L[ℝ] Eu N)} (h1 : ∀ x v, A' x (A x v) = v)
    (h2 : ∀ x v, A x (A' x v) = v) : ∃ M : B.GradSpace (Eu N) ≃L[ℝ] B.GradSpace (Eu N),
      ∀ g (x : S), B.gradAt (M g) x = A x (B.gradAt g x) := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse (B.mulG A) (B.mulG A') (fun g => ?_) fun g => ?_,
    fun g x => B.mulG_apply A g x⟩
  · refine B.grad_ext fun x => (B.mulG_apply A' _ x).trans ?_
    exact (congrArg (A' x) (B.mulG_apply A g x)).trans (h1 x _)
  · refine B.grad_ext fun x => (B.mulG_apply A _ x).trans ?_
    exact (congrArg (A x) (B.mulG_apply A' g x)).trans (h2 x _)

/-- The derivative of a field of symmetric maps is symmetric. -/
theorem D_symm (A : Smth S (Eu N →L[ℝ] Eu N))
    (hA : ∀ x v w, inner ℝ (A x v) w = inner ℝ v (A x w)) (x : S) (a : Fin B.N) (v w : Eu N) :
    (inner ℝ (B.D A x a v) w : ℝ) = inner ℝ v (B.D A x a w) := by
  let ℓ₁ : (Eu N →L[ℝ] Eu N) →L[ℝ] ℝ :=
    ((innerSL ℝ (E := Eu N)) w) ∘L (ContinuousLinearMap.apply ℝ (Eu N) v)
  let ℓ₂ : (Eu N →L[ℝ] Eu N) →L[ℝ] ℝ :=
    ((innerSL ℝ (E := Eu N)) v) ∘L (ContinuousLinearMap.apply ℝ (Eu N) w)
  have h1 := B.D_clm ℓ₁ A x a
  have h2 := B.D_clm ℓ₂ A x a
  have h3 : (fun x => ℓ₁ (A x)) = fun x => ℓ₂ (A x) := by
    funext y
    change (inner ℝ w (A y v) : ℝ) = inner ℝ v (A y w)
    rw [real_inner_comm, hA]
  rw [h3] at h1
  have h4 : (inner ℝ w (B.D A x a v) : ℝ) = inner ℝ v (B.D A x a w) := h1.symm.trans h2
  rw [real_inner_comm, h4]

/-- **Fredholm criterion.** An operator whose quadratic form is the sum of the principal form of a
Riemannian metric `h` with a smooth field `b` of scalar products and of a form `R` of lower order is
a Fredholm operator. The solvability of the Laplace equation and the Schauder estimate are
hypotheses, and `S` has dimension `m ≥ 1`. -/
theorem isFredholm_of_principal_form (hL : LaplaceSolvability) (hE : SchauderEstimate)
    {h : SymTensor m S} (hm : 1 ≤ m) (hh : h ∈ Met m S) (b : Smth S (BForm (Eu N)))
    (hbs : ∀ x v w, BForm.bil (b x) v w = BForm.bil (b x) w v)
    (hbp : ∀ x v, v ≠ 0 → 0 < BForm.bil (b x) v v) (R : Smth S (BForm (Jet1 B.N (Eu N))))
    (hR : ∀ x C C', BForm.bil (R x) (0, C) (0, C') = 0)
    (J : B.JetSpace (Eu N) →L[ℝ] B.GradSpace (Eu N))
    (hJ : ∀ φ ψ : Smth S (Eu N),
      ∫ x : S, inner ℝ (B.gradAt (J (B.toJet (Eu N) φ)) x) (ψ x) ∂(areaMeasure h S id) =
        ∫ x : S, (B.gradForm h x (b x) (B.D φ x) (B.D ψ x) +
          BForm.bil (R x) (B.jet1 φ x) (B.jet1 ψ x)) ∂(areaMeasure h S id)) : J.IsFredholm := by
  have hfin : IsFiniteMeasure (B.vol h) := isFiniteMeasure_areaMeasure h
  have hpos : (B.vol h).IsOpenPosMeasure := isOpenPosMeasure_areaMeasure hh
  obtain ⟨Λ, hΛF, hΛ⟩ := B.exists_laplace_op hL hE hm hh N
  obtain ⟨A, A', hA, hA1, hA2⟩ := exists_multiplier b hbp
  have hAs : ∀ x v w, inner ℝ (A x v) w = inner ℝ v (A x w) := fun x v w => by
    rw [hA, hbs, ← hA, real_inner_comm]
  obtain ⟨Mb, hMb⟩ := B.exists_mulG_equiv hA1 hA2
  obtain ⟨d, hd⟩ := B.exists_divergence_vol hh
  -- the coefficients of the form of lower order
  let i₀ : Eu N →L[ℝ] Jet1 B.N (Eu N) := ContinuousLinearMap.inl ℝ (Eu N) (Fin B.N → Eu N)
  let i₁ : Fin B.N → Eu N →L[ℝ] Jet1 B.N (Eu N) := fun a =>
    (ContinuousLinearMap.inr ℝ (Eu N) (Fin B.N → Eu N)) ∘L
      (ContinuousLinearMap.single ℝ (fun _ : Fin B.N => Eu N) a)
  have hi : ∀ ξ : Jet1 B.N (Eu N), ξ = i₀ ξ.1 + ∑ a, i₁ a (ξ.2 a) := by
    intro ξ
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      simp [i₀, i₁]
    · rw [Prod.snd_add, Prod.snd_sum]
      funext c
      simp [i₀, i₁, Finset.sum_apply, Pi.single_apply]
  obtain ⟨T₀, hT₀⟩ := exists_sandwich i₀ i₀
  choose T₁ hT₁ using fun a => exists_sandwich (i₁ a) i₀
  choose T₂ hT₂ using fun a => exists_sandwich i₀ (i₁ a)
  let p₀ : Smth S (Eu N →L[ℝ] Eu N) := ⟨fun x => T₀ (R x), T₀.contMDiff.comp R.contMDiff⟩
  let p₁ : Fin B.N → Smth S (Eu N →L[ℝ] Eu N) := fun a =>
    ⟨fun x => T₁ a (R x), (T₁ a).contMDiff.comp R.contMDiff⟩
  let q : Fin B.N → Smth S (Eu N →L[ℝ] Eu N) := fun a =>
    ⟨fun x => T₂ a (R x), (T₂ a).contMDiff.comp R.contMDiff⟩
  have hRe : ∀ x (ξ η : Jet1 B.N (Eu N)), BForm.bil (R x) ξ η = inner ℝ (p₀ x ξ.1) η.1 +
      ∑ a, inner ℝ (p₁ a x (ξ.2 a)) η.1 + ∑ a, inner ℝ (q a x ξ.1) (η.2 a) := by
    intro x ξ η
    have h1 : ∀ v w, (inner ℝ (p₀ x v) w : ℝ) = BForm.bil (R x) (i₀ v) (i₀ w) := hT₀ (R x)
    have h2 : ∀ a v w, (inner ℝ (p₁ a x v) w : ℝ) = BForm.bil (R x) (i₁ a v) (i₀ w) := fun a =>
      hT₁ a (R x)
    have h3 : ∀ a v w, (inner ℝ (q a x v) w : ℝ) = BForm.bil (R x) (i₀ v) (i₁ a w) := fun a =>
      hT₂ a (R x)
    have h4 : ∀ a c v w, BForm.bil (R x) (i₁ a v) (i₁ c w) = 0 := fun a c v w => hR x _ _
    simp only [h1, h2, h3]
    conv_lhs => rw [hi ξ, hi η]
    simp only [map_add, map_sum, add_apply, sum_apply, h4, Finset.sum_const_zero, add_zero]
  have hDc : ∀ (F : Smth S (Eu N →L[ℝ] Eu N)) (φ : Smth S (Eu N)) (x : S) (a : Fin B.N),
      B.D (fun x => F x (φ x)) x a = B.D F x a (φ x) + F x (B.D φ x a) := fun F φ x a =>
    B.D_bilinear (ContinuousLinearMap.id ℝ (Eu N →L[ℝ] Eu N)) F φ x a
  -- the compact operator of order one
  let dq : Fin B.N → Smth S (Eu N →L[ℝ] Eu N) := fun a =>
    ⟨fun x => B.D (q a) x a, contMDiff_pi_module_iff.1 (B.contMDiff_D (q a).contMDiff) a⟩
  let dA : Fin B.N → Smth S (Eu N →L[ℝ] Eu N) := fun a =>
    ⟨fun x => B.D A x a, contMDiff_pi_module_iff.1 (B.contMDiff_D A.contMDiff) a⟩
  have hda : ∀ a, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => d x a := fun a =>
    contMDiff_pi_module_iff.1 d.contMDiff a
  let c₀ : Smth S (Eu N →L[ℝ] Eu N) := ⟨fun x => p₀ x + ∑ a, (d x a • q a x - dq a x),
    p₀.contMDiff.add (contMDiff_finsetSum fun a _ =>
      ((hda a).smul (q a).contMDiff).sub (dq a).contMDiff)⟩
  let c₁ : Fin B.N → Smth S (Eu N →L[ℝ] Eu N) := fun a =>
    ⟨fun x => p₁ a x - q a x - ∑ a', B.kco h a a' x • dA a' x,
      ((p₁ a).contMDiff.sub (q a).contMDiff).sub (contMDiff_finsetSum fun a' _ =>
        (B.contMDiff_kco hh a a').smul (dA a').contMDiff)⟩
  obtain ⟨T, hTc, hT⟩ := B.exists_op1 (W := Eu N) c₀ c₁
  -- the identity on smooth functions
  have key : ∀ φ : Smth S (Eu N), J (B.toJet (Eu N) φ) =
      ((Mb : B.GradSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)) ∘L Λ + T) (B.toJet (Eu N) φ) := by
    intro φ
    refine B.gradient_unique (B.vol h) fun ψ => ?_
    rw [B.pairing_apply, B.pairing_apply]
    have hψ1 : ∀ x : S, (B.jet1At (B.toJet (Eu N) ψ) x).1 = ψ x := fun x =>
      congrArg Prod.fst (B.jet1At_toJet ψ x)
    set u := B.toJet (Eu N) φ with hu
    let Aψ : Smth S (Eu N) := ⟨fun x => A x (ψ x), A.contMDiff.clm_apply ψ.contMDiff⟩
    let g : Fin B.N → Smth S (Eu N) := fun a =>
      ⟨fun x => q a x (φ x), (q a).contMDiff.clm_apply φ.contMDiff⟩
    have hDφ : ∀ a, ContMDiff (𝓡 m) 𝓘(ℝ, Eu N) ∞ fun x => B.D φ x a := fun a =>
      contMDiff_pi_module_iff.1 (B.contMDiff_D φ.contMDiff) a
    -- three functions
    let E₀ : S → ℝ := fun x => ∑ a, ∑ a', B.kco h a a' x * inner ℝ (A x (B.D φ x a)) (B.D ψ x a') +
      inner ℝ (p₀ x (φ x)) (ψ x) + ∑ a, inner ℝ (p₁ a x (B.D φ x a)) (ψ x)
    let E₁ : S → ℝ := fun x => ∑ a, inner ℝ (g a x) (B.D ψ x a)
    let E₂ : S → ℝ := fun x => ∑ a, (d x a * inner ℝ (g a x) (ψ x) - inner ℝ (B.D (g a) x a) (ψ x))
    let E₃ : S → ℝ := fun x => ∑ a, ∑ a', B.kco h a a' x * inner ℝ (B.D φ x a) (B.D Aψ x a')
    let E₄ : S → ℝ := fun x => inner ℝ (c₀ x (φ x) + ∑ a, c₁ a x (B.D φ x a)) (ψ x)
    have hψc := ψ.contMDiff.continuous
    have hE₀ : Continuous E₀ := by
      refine ((continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun a' _ =>
        (B.contMDiff_kco hh a a').continuous.mul
          ((A.contMDiff.clm_apply (hDφ a)).continuous.inner (B.continuous_D ψ a'))).add
        ((p₀.contMDiff.clm_apply φ.contMDiff).continuous.inner hψc)).add
        (continuous_finsetSum _ fun a _ =>
          ((p₁ a).contMDiff.clm_apply (hDφ a)).continuous.inner hψc)
    have hE₁' : ∀ a, Continuous fun x : S => (inner ℝ (g a x) (B.D ψ x a) : ℝ) := fun a =>
      (g a).contMDiff.continuous.inner (B.continuous_D ψ a)
    have hE₁ : Continuous E₁ := continuous_finsetSum _ fun a _ => hE₁' a
    have hE₂' : ∀ a, Continuous fun x : S =>
        d x a * inner ℝ (g a x) (ψ x) - inner ℝ (B.D (g a) x a) (ψ x) := fun a =>
      ((hda a).continuous.mul ((g a).contMDiff.continuous.inner hψc)).sub
        ((B.continuous_D (g a) a).inner hψc)
    have hE₂ : Continuous E₂ := continuous_finsetSum _ fun a _ => hE₂' a
    have hE₃ : Continuous E₃ := continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun a' _ =>
      (B.contMDiff_kco hh a a').continuous.mul
        ((B.continuous_D φ a).inner (B.continuous_D Aψ a'))
    have hE₄ : Continuous E₄ := by
      have h1 : Continuous fun x : S => c₀ x (φ x) + ∑ a, c₁ a x (B.D φ x a) :=
        (c₀.contMDiff.clm_apply φ.contMDiff).continuous.add (continuous_finsetSum _ fun a _ =>
          ((c₁ a).contMDiff.clm_apply (hDφ a)).continuous)
      exact h1.inner hψc
    have hI : ∀ {E : S → ℝ}, Continuous E → Integrable E (areaMeasure h S id) := fun hE =>
      integrable_smth hE
    have h12 : ∫ x, E₁ x ∂(areaMeasure h S id) = ∫ x, E₂ x ∂(areaMeasure h S id) := by
      change ∫ x, ∑ a, inner ℝ (g a x) (B.D ψ x a) ∂(areaMeasure h S id) =
        ∫ x, ∑ a, (d x a * inner ℝ (g a x) (ψ x) - inner ℝ (B.D (g a) x a) (ψ x))
          ∂(areaMeasure h S id)
      rw [integral_finsetSum _ fun a _ => hI (hE₁' a), integral_finsetSum _ fun a _ => hI (hE₂' a)]
      exact Finset.sum_congr rfl fun a _ => B.integral_inner_D hd (g a) ψ a
    have hbil : ∀ x v w, BForm.bil (b x) v w = inner ℝ (A x v) w := fun x v w => (hA x v w).symm
    -- the left-hand side
    have hl : ∫ x : S, inner ℝ (B.gradAt (J u) x) (ψ x) ∂(areaMeasure h S id) =
        ∫ x, E₀ x ∂(areaMeasure h S id) + ∫ x, E₁ x ∂(areaMeasure h S id) := by
      rw [hJ φ ψ, ← integral_add (hI hE₀) (hI hE₁)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change B.gradForm h x (b x) (B.D φ x) (B.D ψ x) +
        BForm.bil (R x) (B.jet1 φ x) (B.jet1 ψ x) = E₀ x + E₁ x
      rw [gradForm_eq, hRe]
      simp only [hbil]
      change _ + (inner ℝ (p₀ x (φ x)) (ψ x) + ∑ a, inner ℝ (p₁ a x (B.D φ x a)) (ψ x) +
        ∑ a, inner ℝ (q a x (φ x)) (B.D ψ x a)) = _ + _ + _ + ∑ a, inner ℝ (q a x (φ x)) (B.D ψ x a)
      ring
    -- the right-hand side
    have hr1 : ∫ x : S, inner ℝ (B.gradAt (Λ u) x) (Aψ x) ∂(areaMeasure h S id) =
        ∫ x, E₃ x ∂(areaMeasure h S id) := by
      rw [hΛ φ Aψ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact B.gradForm_eq h x (euclid N) (B.D φ x) (B.D Aψ x)
    have h34 : ∀ x, E₃ x + E₄ x = E₀ x + E₂ x := by
      intro x
      have e1 : ∀ a', B.D Aψ x a' = dA a' x (ψ x) + A x (B.D ψ x a') := fun a' => hDc A ψ x a'
      have e2 : ∀ a, B.D (g a) x a = dq a x (φ x) + q a x (B.D φ x a) := fun a => hDc (q a) φ x a
      have e3 : ∀ a a', (inner ℝ (B.D φ x a) (B.D Aψ x a') : ℝ) =
          inner ℝ (dA a' x (B.D φ x a)) (ψ x) + inner ℝ (A x (B.D φ x a)) (B.D ψ x a') := by
        intro a a'
        rw [e1, inner_add_right, hAs x (B.D φ x a)]
        congr 1
        exact (B.D_symm A hAs x a' (B.D φ x a) (ψ x)).symm
      have e4 : E₄ x = inner ℝ (p₀ x (φ x)) (ψ x) +
          ∑ a, (d x a * inner ℝ (q a x (φ x)) (ψ x) - inner ℝ (dq a x (φ x)) (ψ x)) +
          ∑ a, (inner ℝ (p₁ a x (B.D φ x a)) (ψ x) - inner ℝ (q a x (B.D φ x a)) (ψ x) -
            ∑ a', B.kco h a a' x * inner ℝ (dA a' x (B.D φ x a)) (ψ x)) := by
        change (inner ℝ ((p₀ x + ∑ a, (d x a • q a x - dq a x)) (φ x) +
          ∑ a, (p₁ a x - q a x - ∑ a', B.kco h a a' x • dA a' x) (B.D φ x a)) (ψ x) : ℝ) = _
        simp only [add_apply, sub_apply, sum_apply, smul_apply, inner_add_left, inner_sub_left,
          sum_inner, real_inner_smul_left]
      have e5 : E₃ x = ∑ a, ∑ a', B.kco h a a' x * inner ℝ (dA a' x (B.D φ x a)) (ψ x) +
          ∑ a, ∑ a', B.kco h a a' x * inner ℝ (A x (B.D φ x a)) (B.D ψ x a') := by
        change ∑ a, ∑ a', B.kco h a a' x * inner ℝ (B.D φ x a) (B.D Aψ x a') = _
        simp only [e3, mul_add, Finset.sum_add_distrib]
      have e6 : E₂ x = ∑ a, (d x a * inner ℝ (q a x (φ x)) (ψ x) - inner ℝ (dq a x (φ x)) (ψ x)) -
          ∑ a, inner ℝ (q a x (B.D φ x a)) (ψ x) := by
        change ∑ a, (d x a * inner ℝ (q a x (φ x)) (ψ x) - inner ℝ (B.D (g a) x a) (ψ x)) = _
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [e2, inner_add_left]
        ring
      have e7 : E₀ x = ∑ a, ∑ a', B.kco h a a' x * inner ℝ (A x (B.D φ x a)) (B.D ψ x a') +
        inner ℝ (p₀ x (φ x)) (ψ x) + ∑ a, inner ℝ (p₁ a x (B.D φ x a)) (ψ x) := rfl
      rw [e4, e5, e6, e7]
      simp only [Finset.sum_sub_distrib]
      ring
    have hr : ∫ x : S, inner ℝ (B.gradAt
        (((Mb : B.GradSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)) ∘L Λ + T) u) x) (ψ x)
          ∂(areaMeasure h S id) =
        ∫ x, E₀ x ∂(areaMeasure h S id) + ∫ x, E₂ x ∂(areaMeasure h S id) := by
      have hc5 : Continuous fun x : S => (inner ℝ (B.gradAt (Λ u) x) (Aψ x) : ℝ) :=
        (B.continuous_gradAt (Λ u)).inner Aψ.contMDiff.continuous
      rw [← integral_add (hI hE₀) (hI hE₂)]
      refine Eq.trans ?_ ((integral_add (hI hE₃) (hI hE₄)).symm.trans
        (integral_congr_ae (Eventually.of_forall h34)))
      rw [← hr1, ← integral_add (hI hc5) (hI hE₄)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e1 : B.gradAt (((Mb : B.GradSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)) ∘L Λ + T) u) x =
          A x (B.gradAt (Λ u) x) + (c₀ x (φ x) + ∑ a, c₁ a x (B.D φ x a)) :=
        congrArg₂ (fun v w : Eu N => v + w) (hMb (Λ u) x) (hT φ x)
      refine (congrArg (fun v : Eu N => (inner ℝ v (ψ x) : ℝ)) e1).trans ?_
      refine (inner_add_left _ _ _).trans ?_
      exact congrArg (fun s : ℝ => s + E₄ x) (hAs x _ _)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      ((hl.trans ((congrArg (fun s : ℝ => ∫ x, E₀ x ∂(areaMeasure h S id) + s) h12).trans
        hr.symm)).trans (integral_congr_ae (Eventually.of_forall fun x => ?_)))
    · exact congrArg (fun w : Eu N => (inner ℝ (B.gradAt (J u) x) w : ℝ)) (hψ1 x)
    · exact congrArg (fun w : Eu N => (inner ℝ (B.gradAt
        (((Mb : B.GradSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)) ∘L Λ + T) u) x) w : ℝ)) (hψ1 x).symm
  have hJe : J = (Mb : B.GradSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)) ∘L Λ + T := by
    have h1 := (B.denseRange_toJet (W := Eu N)).equalizer J.continuous
      ((Mb : B.GradSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)) ∘L Λ + T).continuous (funext key)
    exact DFunLike.coe_injective h1
  rw [hJe]
  exact isFredholm_add_compact (ContinuousLinearMap.isFredholm_equiv_comp.2 hΛF) hTc

end Ambient

end DistinctAreas
