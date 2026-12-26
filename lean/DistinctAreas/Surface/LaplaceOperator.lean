/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Divergence
public import DistinctAreas.Inputs.Laplace

/-!
# The Laplace operator of a metric as a linear differential operator

The principal form `gradForm` has smooth coefficients `k a b` in the derivatives `X_a`. Integration
by parts gives the Laplace operator as a differential operator of order two with smooth
coefficients, and this operator acts on the space of jets.
-/

@[expose] public section

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter

set_option linter.unusedSectionVars false

namespace DistinctAreas

variable {m : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

section Coefficients

/-- The derivative of the embedding in the direction of a basis vector. -/
noncomputable def dι (x : S) (i : Fin m) : Eu B.N :=
  mfderiv (𝓡 m) (𝓡 B.N) B.e.1 x (stdE i : Eu m)

/-- The coefficients of the scalar product of covectors in the derivatives `X_a`. -/
noncomputable def kco (h : SymTensor m S) (a b : Fin B.N) (x : S) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    (gram h x fun l : Fin m => (stdE l : Eu m))⁻¹ i j * B.dι x i a * B.dι x j b

/-- The principal form in the derivatives `X_a`. -/
theorem gradForm_eq {N : ℕ} (h : SymTensor m S) (x : S) (b : BForm (Eu N))
    (C C' : Fin B.N → Eu N) : B.gradForm h x b C C' =
      ∑ a, ∑ a', B.kco h a a' x * BForm.bil b (C a) (C' a') := by
  have h1 := sum_form_comm ((gram h x fun l : Fin m => (stdE l : Eu m))⁻¹)
    (fun i a => B.dι x i a) (fun i a => B.dι x i a) (fun a a' => BForm.bil b (C a) (C' a'))
  refine Eq.trans ?_ h1.symm
  unfold gradForm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change BForm.bil b (∑ a, B.dι x i a • C a) (∑ a, B.dι x j a • C' a) = _
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

/-- The scalar product of the derivatives of two functions in the derivatives `X_a`. -/
theorem covectorInner_eq (h : SymTensor m S) (x : S) (u v : Smth S ℝ) :
    covectorInner h x (mfderiv (𝓡 m) 𝓘(ℝ) u x) (mfderiv (𝓡 m) 𝓘(ℝ) v x) =
      ∑ a, ∑ b, B.kco h a b x * (B.D u x a * B.D v x b) := by
  have h1 := sum_form_comm ((gram h x fun l : Fin m => (stdE l : Eu m))⁻¹)
    (fun i a => B.dι x i a) (fun i a => B.dι x i a) (fun a b => B.D u x a * B.D v x b)
  refine Eq.trans ?_ h1.symm
  unfold covectorInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ (w : Smth S ℝ) (i : Fin m), mfderiv (𝓡 m) 𝓘(ℝ) w x (stdE i : Eu m) =
      ∑ a, B.dι x i a * B.D w x a := fun w i => B.mfderiv_eq_along w.contMDiff x (stdE i : Eu m)
  have e1 := e u i
  have e2 := e v j
  rw [mul_assoc]
  congr 1
  refine (congrArg₂ (fun s t : ℝ => s * t) e1 e2).trans ?_
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The coefficients are symmetric. -/
theorem kco_symm (h : SymTensor m S) (a b : Fin B.N) (x : S) : B.kco h a b x = B.kco h b a x := by
  have h1 : ((gram h x fun l : Fin m => (stdE l : Eu m))⁻¹)ᵀ =
      (gram h x fun l : Fin m => (stdE l : Eu m))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact h.2 x _ _
  unfold kco
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h2 : (gram h x fun l : Fin m => (stdE l : Eu m))⁻¹ j i =
      (gram h x fun l : Fin m => (stdE l : Eu m))⁻¹ i j := congrFun (congrFun h1 i) j
  rw [h2]
  ring

/-- The derivative of the embedding in a chart. -/
theorem mfderiv_e_chartD (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target) (v : Eu m) :
    mfderiv (𝓡 m) (𝓡 B.N) B.e.1 ((chartAt (Eu m) p).symm y) (chartD p y v) =
      fderiv ℝ (B.e.1 ∘ (chartAt (Eu m) p).symm) y v := by
  have h1 : MDifferentiableAt (𝓡 m) (𝓡 m) (chartAt (Eu m) p).symm y :=
    (mdifferentiable_chart (I := 𝓡 m) p).symm.mdifferentiableAt hy
  have h2 : MDifferentiableAt (𝓡 m) (𝓡 B.N) B.e.1 ((chartAt (Eu m) p).symm y) :=
    (B.e.2.1 _).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp y (I := 𝓡 m) (I' := 𝓡 m) (I'' := 𝓡 B.N) h2 h1
  rw [mfderiv_eq_fderiv] at h3
  exact (congrArg (fun L : Eu m →L[ℝ] Eu B.N => L v) h3).symm

/-- The coefficients in a chart. -/
theorem kco_chart (h : SymTensor m S) (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target)
    (a b : Fin B.N) : B.kco h a b ((chartAt (Eu m) p).symm y) =
      ∑ i, ∑ j, (chartGram h p y)⁻¹ i j *
        (fderiv ℝ (B.e.1 ∘ (chartAt (Eu m) p).symm) y (stdE i)) a *
        (fderiv ℝ (B.e.1 ∘ (chartAt (Eu m) p).symm) y (stdE j)) b := by
  let L : Eu m →L[ℝ] Eu B.N := mfderiv (𝓡 m) (𝓡 B.N) B.e.1 ((chartAt (Eu m) p).symm y)
  have h1 := dual_invariance (form h ((chartAt (Eu m) p).symm y)) (chartD p y)
    (chartD_injective p hy) ((EuclideanSpace.proj (𝕜 := ℝ) a) ∘L L)
    ((EuclideanSpace.proj (𝕜 := ℝ) b) ∘L L)
  refine Eq.trans h1.symm ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← B.mfderiv_e_chartD p hy (stdE i), ← B.mfderiv_e_chartD p hy (stdE j)]
  rfl

/-- The coefficients are smooth. -/
theorem contMDiff_kco {h : SymTensor m S} (hh : h ∈ Met m S) (a b : Fin B.N) :
    ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (B.kco h a b) := by
  refine contMDiff_of_chart fun p => ?_
  have h0 : ContDiffOn ℝ ∞ (B.e.1 ∘ (chartAt (Eu m) p).symm) (chartAt (Eu m) p).target :=
    fun y hy => (contDiffAt_comp_chart_symm S B.e.2.1 p hy).contDiffWithinAt
  have h1 : ∀ (i : Fin m) (a : Fin B.N), ContDiffOn ℝ ∞ (fun y =>
      (fderiv ℝ (B.e.1 ∘ (chartAt (Eu m) p).symm) y (stdE i)) a) (chartAt (Eu m) p).target := by
    intro i a
    have h2 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (B.e.1 ∘ (chartAt (Eu m) p).symm) y (stdE i))
        (chartAt (Eu m) p).target :=
      (h0.fderiv_of_isOpen (chartAt (Eu m) p).open_target (by simp)).clm_apply contDiffOn_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn h2
  refine ContDiffOn.congr ?_ fun y hy => B.kco_chart h p hy a b
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((contDiffOn_matrix_inv (contDiffOn_chartGram h p)
      (fun y hy => (posDef_chartGram hh p hy).det_pos.ne') i j).mul (h1 i a)).mul (h1 j b)

/-- **Ellipticity** of the principal part in a chart. -/
theorem kco_elliptic {h : SymTensor m S} (hh : h ∈ Met m S) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) (ξ : Fin m → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ a, ∑ b, B.kco h a b ((chartAt (Eu m) p).symm y) *
      ((∑ i, B.chartX p a y i * ξ i) * ∑ i, B.chartX p b y i * ξ i) := by
  set x := (chartAt (Eu m) p).symm y with hx
  have hxs : x ∈ (chartAt (Eu m) p).source := (chartAt (Eu m) p).map_target hy
  let T : Eu m →L[ℝ] Eu m := mfderiv (𝓡 m) (𝓡 m) (chartAt (Eu m) p) x
  have hT : Function.Bijective T := (mdifferentiable_chart (I := 𝓡 m) p).mfderiv_bijective hxs
  let ℓ : Eu m →L[ℝ] ℝ := ∑ i, ξ i • (EuclideanSpace.proj i : Eu m →L[ℝ] ℝ)
  have hℓ : ∀ v : Eu m, ℓ v = ∑ i, v i * ξ i := by
    intro v
    simp [ℓ, sum_apply, mul_comm]
  have hTe : ∀ i : Fin m, T (stdE i) = ∑ a, B.dι x i a • B.chartX p a y := by
    intro i
    have h1 : MDifferentiableAt (𝓡 m) (𝓡 B.N) B.e.1 x := (B.e.2.1 _).mdifferentiableAt (by simp)
    have h2 := (B.contDiffAt_chart_ρ p hxs).differentiableAt (by simp)
    have h3 := mfderiv_comp x (I := 𝓡 m) (I' := 𝓡 B.N) (I'' := 𝓡 m) h2.mdifferentiableAt h1
    have h4 : (chartAt (Eu m) p ∘ B.ρ) ∘ B.e.1 = chartAt (Eu m) p := by
      funext z; simp [B.retract]
    rw [h4, mfderiv_eq_fderiv] at h3
    have h5 : T (stdE i) = fderiv ℝ (chartAt (Eu m) p ∘ B.ρ) (B.e.1 x) (B.dι x i) :=
      congrArg (fun L : Eu m →L[ℝ] Eu m => L (stdE i)) h3
    rw [h5]
    conv_lhs => rw [eq_sum_stdE (B.dι x i)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have h1 := sum_form_comm ((gram h x fun l : Fin m => (stdE l : Eu m))⁻¹)
    (fun i a => B.dι x i a) (fun i a => B.dι x i a)
    (fun a b => (∑ i, B.chartX p a y i * ξ i) * ∑ i, B.chartX p b y i * ξ i)
  have h2 : ∀ i j : Fin m, (∑ a, ∑ b, B.dι x i a * B.dι x j b *
      ((∑ i, B.chartX p a y i * ξ i) * ∑ i, B.chartX p b y i * ξ i)) =
      ℓ (T (stdE i)) * ℓ (T (stdE j)) := by
    intro i j
    rw [hTe, hTe, map_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_smul, hℓ, hℓ, smul_eq_mul, smul_eq_mul]
    ring
  have h3 : ∑ a, ∑ b, B.kco h a b x *
      ((∑ i, B.chartX p a y i * ξ i) * ∑ i, B.chartX p b y i * ξ i) =
      (fun i => ℓ (T (stdE i))) ⬝ᵥ (gram h x fun l : Fin m => (stdE l : Eu m))⁻¹ *ᵥ
        (fun i => ℓ (T (stdE i))) := by
    refine h1.trans ?_
    rw [← sum_sum_eq_dotProduct]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h2, mul_assoc]
  rw [h3]
  have h4 : (fun i => ℓ (T (stdE i))) ≠ 0 := by
    intro h0
    apply hξ
    have h5 : ∀ v : Eu m, ℓ (T v) = 0 := by
      intro v
      rw [eq_sum_stdE v, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul]
      have : ℓ (T (stdE i)) = 0 := congrFun h0 i
      rw [this, smul_zero]
    funext i
    obtain ⟨v, hv⟩ := hT.2 (stdE i)
    have h6 := h5 v
    rw [hv, hℓ] at h6
    simpa [stdE, Pi.single_apply] using h6
  have h7 := (posDef_gram hh x).inv.dotProduct_mulVec_pos h4
  simpa using h7

end Coefficients

section Operator

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W']

/-- A linear differential operator of order two on the jet at a point. -/
noncomputable def lapJ {K : ℕ} (c k : Fin K → Fin K → Smth S ℝ) (x : S) (ξ : Jet2 K W) : W :=
  ∑ a, ∑ b, (c a b x • ξ.2.1 a - k a b x • ξ.2.2 b a)

/-- The operator maps smooth functions to smooth functions. -/
noncomputable def lapS (c k : Fin B.N → Fin B.N → Smth S ℝ) (φ : Smth S W) : Smth S W :=
  ⟨fun x => lapJ c k x (B.jet2 φ x), by
    have h1 := (B.jetS (W := W) φ).contMDiff
    have h2 : ∀ a, ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ fun x => (B.jet2 φ x).2.1 a := fun a =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => W) a) ∘L
        (ContinuousLinearMap.fst ℝ (Fin B.N → W) (Fin B.N → Fin B.N → W)) ∘L
        (ContinuousLinearMap.snd ℝ W ((Fin B.N → W) × (Fin B.N → Fin B.N → W)))).contMDiff.comp h1
    have h3 : ∀ b a, ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ fun x => (B.jet2 φ x).2.2 b a := fun b a =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => W) a) ∘L
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => Fin B.N → W) b) ∘L
        (ContinuousLinearMap.snd ℝ (Fin B.N → W) (Fin B.N → Fin B.N → W)) ∘L
        (ContinuousLinearMap.snd ℝ W ((Fin B.N → W) × (Fin B.N → Fin B.N → W)))).contMDiff.comp h1
    exact contMDiff_finsetSum fun a _ => contMDiff_finsetSum fun b _ =>
      ((c a b).contMDiff.smul (h2 a)).sub ((k a b).contMDiff.smul (h3 b a))⟩

/-- The formula for the operator. -/
theorem lapS_apply (c k : Fin B.N → Fin B.N → Smth S ℝ) (φ : Smth S W) (x : S) :
    B.lapS c k φ x = ∑ a, ∑ b, (c a b x • B.D φ x a - k a b x • B.D (B.D φ) x b a) := rfl

/-- The operator commutes with linear maps of the values. -/
theorem lapS_clm (c k : Fin B.N → Fin B.N → Smth S ℝ) (ℓ : W →L[ℝ] W') (φ : Smth S W)
    (φ' : Smth S W') (h : ∀ x, φ' x = ℓ (φ x)) (x : S) :
    B.lapS c k φ' x = ℓ (B.lapS c k φ x) := by
  have h0 : (φ' : S → W') = fun x => ℓ (φ x) := funext h
  have h1 : ∀ x a, B.D φ' x a = ℓ (B.D φ x a) := fun x a => by rw [h0]; exact B.D_clm ℓ φ x a
  let ℓ' : (Fin B.N → W) →L[ℝ] (Fin B.N → W') :=
    ContinuousLinearMap.pi fun a => ℓ ∘L ContinuousLinearMap.proj a
  have h2 : ∀ x b a, B.D (B.D φ') x b a = ℓ (B.D (B.D φ) x b a) := by
    intro x b a
    have h3 : B.D φ' = fun x => ℓ' (B.DS (W := W) φ x) := by
      funext x a; exact h1 x a
    rw [h3, B.D_clm ℓ' (B.DS (W := W) φ) x b]
    rfl
  rw [lapS_apply, lapS_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sub, map_smul, map_smul, h1, h2]

/-- The multiplication with a smooth real function as a field of linear maps. -/
noncomputable def smulField (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Smth S ℝ) :
    Smth S (W →L[ℝ] W) :=
  ⟨fun x => f x • ContinuousLinearMap.id ℝ W, f.contMDiff.smul contMDiff_const⟩

/-- **The operator on the space of jets.** The differential operator of order two with smooth
coefficients is a bounded operator from the space of jets to the space of gradients. -/
theorem exists_lapOp (c k : Fin B.N → Fin B.N → Smth S ℝ) :
    ∃ L : B.JetSpace W →L[ℝ] B.GradSpace W, ∀ u (x : B.Pt),
      B.gradAt (L u) x = lapJ c k x (B.jetAt u x) := by
  choose L1 hL1 using fun a : Fin B.N => B.exists_jetOp (W := W)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => W) a) ∘L
      (ContinuousLinearMap.fst ℝ (Fin B.N → W) (Fin B.N → Fin B.N → W)) ∘L
      (ContinuousLinearMap.snd ℝ W ((Fin B.N → W) × (Fin B.N → Fin B.N → W))))
  choose L2 hL2 using fun b a : Fin B.N => B.exists_jetOp (W := W)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => W) a) ∘L
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => Fin B.N → W) b) ∘L
      (ContinuousLinearMap.snd ℝ (Fin B.N → W) (Fin B.N → Fin B.N → W)) ∘L
      (ContinuousLinearMap.snd ℝ W ((Fin B.N → W) × (Fin B.N → Fin B.N → W))))
  refine ⟨∑ a, ∑ b, (B.mulG (smulField W (c a b)) ∘L L1 a -
    B.mulG (smulField W (k a b)) ∘L L2 b a), fun u x => ?_⟩
  rw [sum_apply, gradAt_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_apply, gradAt_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sub_apply, gradAt_sub]
  refine congrArg₂ (fun s t : W => s - t) ?_ ?_
  · refine (B.mulG_apply _ _ x).trans ?_
    exact congrArg (fun w : W => c a b x • w) (hL1 a u x)
  · refine (B.mulG_apply _ _ x).trans ?_
    exact congrArg (fun w : W => k a b x • w) (hL2 b a u x)

/-- **Differential operators of order one** are compact operators on the space of jets. -/
theorem exists_op1 [FiniteDimensional ℝ W] (c₀ : Smth S (W →L[ℝ] W'))
    (c : Fin B.N → Smth S (W →L[ℝ] W')) :
    ∃ L : B.JetSpace W →L[ℝ] B.GradSpace W', IsCompactOperator L ∧ ∀ (φ : Smth S W) (x : B.Pt),
      B.gradAt (L (B.toJet W φ)) x = c₀ x (φ x) + ∑ a, c a x (B.D φ x a) := by
  obtain ⟨L0, hL0, hL0c⟩ := B.exists_jet1Op (W := W) (ContinuousLinearMap.fst ℝ W (Fin B.N → W))
  choose L1 hL1 hL1c using fun a : Fin B.N => B.exists_jet1Op (W := W)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => W) a) ∘L
      (ContinuousLinearMap.snd ℝ W (Fin B.N → W)))
  refine ⟨B.mulG c₀ ∘L L0 + ∑ a, B.mulG (c a) ∘L L1 a, ?_, fun φ x => ?_⟩
  · refine (hL0c.clm_comp (B.mulG c₀)).add ?_
    have h1 : ∀ t : Finset (Fin B.N), IsCompactOperator
        ⇑(∑ a ∈ t, B.mulG (c a) ∘L L1 a : B.JetSpace W →L[ℝ] B.GradSpace W') := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using isCompactOperator_zero
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hL1c a).clm_comp (B.mulG (c a))).add ih
    exact h1 _
  · have hj := B.jet1At_toJet φ x
    rw [add_apply, gradAt_add, sum_apply, gradAt_sum]
    refine congrArg₂ (fun s t : W' => s + t) ?_ (Finset.sum_congr rfl fun a _ => ?_)
    · refine (B.mulG_apply _ _ x).trans (congrArg _ ?_)
      exact (hL0 _ x).trans (congrArg Prod.fst hj)
    · refine (B.mulG_apply _ _ x).trans (congrArg _ ?_)
      exact (hL1 a _ x).trans (congrArg (fun ξ : Jet1 B.N W => ξ.2 a) hj)

end Operator

section Parts

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem integrable_smth {h : SymTensor m S} {f : S → ℝ} (hf : Continuous f) :
    Integrable f (areaMeasure h S id) :=
  have := isFiniteMeasure_areaMeasure h
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_D (φ : Smth S W) (a : Fin B.N) : Continuous fun x : S => B.D φ x a :=
  (continuous_apply a).comp (B.contMDiff_D φ.contMDiff).continuous

/-- **Integration by parts** for functions with values in a space with a scalar product. -/
theorem integral_inner_D {h : SymTensor m S} {d : Smth S (Fin B.N → ℝ)}
    (hd : B.IsDivergence (B.vol h) d) (g ψ : Smth S W) (b : Fin B.N) :
    ∫ x, inner ℝ (g x) (B.D ψ x b) ∂(areaMeasure h S id) =
      ∫ x, (d x b * inner ℝ (g x) (ψ x) - inner ℝ (B.D g x b) (ψ x)) ∂(areaMeasure h S id) := by
  let f : Smth S ℝ := ⟨fun x => innerSL ℝ (g x) (ψ x),
    ((innerSL ℝ (E := W)).contMDiff.comp g.contMDiff).clm_apply ψ.contMDiff⟩
  have hc1 : Continuous fun x : S => (inner ℝ (g x) (B.D ψ x b) : ℝ) :=
    g.contMDiff.continuous.inner (B.continuous_D ψ b)
  have hc2 : Continuous fun x : S => (inner ℝ (B.D g x b) (ψ x) : ℝ) :=
    (B.continuous_D g b).inner ψ.contMDiff.continuous
  have hc3 : Continuous fun x : S => d x b * inner ℝ (g x) (ψ x) :=
    ((continuous_apply b).comp d.contMDiff.continuous).mul
      (g.contMDiff.continuous.inner ψ.contMDiff.continuous)
  have h1 : ∫ x, B.D f x b ∂(areaMeasure h S id) = ∫ x, d x b * f x ∂(areaMeasure h S id) :=
    hd f b
  have h2 : ∀ x, B.D f x b = inner ℝ (B.D g x b) (ψ x) + inner ℝ (g x) (B.D ψ x b) := fun x =>
    B.D_bilinear (innerSL ℝ (E := W)) g ψ x b
  simp only [h2] at h1
  rw [integral_add (integrable_smth hc2) (integrable_smth hc1)] at h1
  rw [integral_sub (integrable_smth hc3) (integrable_smth hc2)]
  have h3 : ∫ x, d x b * f x ∂(areaMeasure h S id) =
    ∫ x, d x b * inner ℝ (g x) (ψ x) ∂(areaMeasure h S id) := rfl
  rw [← h3, ← h1]
  ring

/-- The coefficients of the Laplace operator. -/
structure IsLapCoeff (h : SymTensor m S) (c k : Fin B.N → Fin B.N → Smth S ℝ)
    (d : Smth S (Fin B.N → ℝ)) : Prop where
  div : B.IsDivergence (B.vol h) d
  k_eq : ∀ a b x, k a b x = B.kco h a b x
  c_eq : ∀ a b x, c a b x = d x b * k a b x - B.D (k a b) x b

/-- The Laplace operator of a Riemannian metric has smooth coefficients. -/
theorem exists_lapCoeff {h : SymTensor m S} (hh : h ∈ Met m S) :
    ∃ c k d, B.IsLapCoeff h c k d := by
  obtain ⟨d, hd⟩ := B.exists_divergence_vol hh
  let k : Fin B.N → Fin B.N → Smth S ℝ := fun a b => ⟨B.kco h a b, B.contMDiff_kco hh a b⟩
  refine ⟨fun a b => ⟨fun x => d x b * k a b x - B.D (k a b) x b, ?_⟩, k, d, hd, fun a b x => rfl,
    fun a b x => rfl⟩
  exact ((contMDiff_pi_module_iff.1 d.contMDiff b).mul (k a b).contMDiff).sub
    (contMDiff_pi_module_iff.1 (B.contMDiff_D (k a b).contMDiff) b)

variable {B}

/-- **The Laplace operator.** The operator with these coefficients satisfies
`∫ ⟨L φ, ψ⟩ = ∫ ∑ k^{ab} ⟨X_a φ, X_b ψ⟩`. -/
theorem IsLapCoeff.integral_eq {h : SymTensor m S} {c k : Fin B.N → Fin B.N → Smth S ℝ}
    {d : Smth S (Fin B.N → ℝ)} (H : B.IsLapCoeff h c k d) (φ ψ : Smth S W) :
    ∫ x, inner ℝ (B.lapS c k φ x) (ψ x) ∂(areaMeasure h S id) =
      ∫ x, ∑ a, ∑ b, B.kco h a b x * inner ℝ (B.D φ x a) (B.D ψ x b) ∂(areaMeasure h S id) := by
  let g : Fin B.N → Fin B.N → Smth S W := fun a b =>
    ⟨fun x => k a b x • B.D φ x a,
      (k a b).contMDiff.smul (contMDiff_pi_module_iff.1 (B.contMDiff_D φ.contMDiff) a)⟩
  have hg : ∀ a b x, B.D (g a b) x b = B.D (k a b) x b • B.D φ x a +
      k a b x • B.D (B.D φ) x b a := by
    intro a b x
    let φa : Smth S W :=
      ⟨fun x => B.D φ x a, contMDiff_pi_module_iff.1 (B.contMDiff_D φ.contMDiff) a⟩
    have h1 := B.D_bilinear (ContinuousLinearMap.lsmul ℝ ℝ (E := W)) (k a b) φa x b
    have h2 : B.D φa x b = B.D (B.D φ) x b a :=
      B.D_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => W) a)
        (B.DS (W := W) φ) x b
    rw [← h2]
    exact h1
  have h1 : ∀ x, (inner ℝ (B.lapS c k φ x) (ψ x) : ℝ) =
      ∑ a, ∑ b, (d x b * inner ℝ (g a b x) (ψ x) - inner ℝ (B.D (g a b) x b) (ψ x)) := by
    intro x
    rw [lapS_apply, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : g a b x = k a b x • B.D φ x a := rfl
    rw [hg, h2, H.c_eq, inner_sub_left, inner_add_left]
    simp only [real_inner_smul_left]
    ring
  have hc1 : ∀ a b, Continuous fun x : S =>
      d x b * inner ℝ (g a b x) (ψ x) - inner ℝ (B.D (g a b) x b) (ψ x) := fun a b =>
    (((continuous_apply b).comp d.contMDiff.continuous).mul
      ((g a b).contMDiff.continuous.inner ψ.contMDiff.continuous)).sub
      ((B.continuous_D (g a b) b).inner ψ.contMDiff.continuous)
  have hc2 : ∀ a b, Continuous fun x : S => (inner ℝ (g a b x) (B.D ψ x b) : ℝ) := fun a b =>
    (g a b).contMDiff.continuous.inner (B.continuous_D ψ b)
  have h3 : ∀ x, ∑ a, ∑ b, B.kco h a b x * inner ℝ (B.D φ x a) (B.D ψ x b) =
      ∑ a, ∑ b, (inner ℝ (g a b x) (B.D ψ x b) : ℝ) := by
    intro x
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h2 : g a b x = k a b x • B.D φ x a := rfl
    rw [h2, real_inner_smul_left, H.k_eq]
  simp only [h1, h3]
  rw [integral_finsetSum _ fun a _ => integrable_smth (continuous_finsetSum _ fun b _ => hc1 a b),
    integral_finsetSum _ fun a _ => integrable_smth (continuous_finsetSum _ fun b _ => hc2 a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_smth (hc1 a b),
    integral_finsetSum _ fun b _ => integrable_smth (hc2 a b)]
  exact Finset.sum_congr rfl fun b _ => (B.integral_inner_D H.div (g a b) ψ b).symm

end Parts

end Ambient

end DistinctAreas
