/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.Ambient
public import DistinctAreas.Analysis.HolderSpace

/-!
# Derivatives and Hölder jets of functions on a closed manifold

Let `ι : S → ℝ^K` be the embedding and `ρ` the retraction of the data `B : Ambient S`. The vector
fields `X_a = dρ (e_a)` span the tangent spaces of `S`, and `X_a φ` is the partial derivative of
`φ ∘ ρ` in the direction `e_a`. With these derivatives we define the jets of a function, and the
Banach space of jets of order two: the closure of the jets of smooth functions in a Hölder space. No
theory of the spaces `C^{2,β}` is needed.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m : ℕ} {S : ClosedManifold m}

/-- The smooth functions on `S` with values in `W`. -/
abbrev Smth (S : ClosedManifold m) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : Type :=
  C^∞⟮𝓡 m, S; 𝓘(ℝ, W), W⟯

/-- The first jets: a value and its derivatives in `K` directions. -/
abbrev Jet1 (K : ℕ) (W : Type) : Type := W × (Fin K → W)

/-- The second jets: a value, its derivatives, and the derivatives of the derivatives. -/
abbrev Jet2 (K : ℕ) (W : Type) : Type := W × (Fin K → W) × (Fin K → Fin K → W)

/-- The Hölder exponent that we use. Every number between `0` and `1` is possible. -/
noncomputable def holderExp : ℝ := 1 / 2

namespace Ambient

variable (B : Ambient S)

/-- The embedding of `S` is a homeomorphism onto its image. -/
theorem isEmbedding_e : Topology.IsEmbedding B.e.1 :=
  (B.e.2.1.continuous.isClosedEmbedding B.e.2.2.1).isEmbedding

/-- The points of `S`, with the distance of their images in the Euclidean space. -/
def Pt (_ : Ambient S) : Type := S

/-- The distance of two points of `S` is the distance of their images. -/
@[reducible]
noncomputable def distS : MetricSpace S := B.isEmbedding_e.comapMetricSpace B.e.1

noncomputable instance : MetricSpace B.Pt := B.distS

instance : CompactSpace B.Pt := (inferInstance : CompactSpace S)

instance : MeasurableSpace B.Pt := inferInstanceAs (MeasurableSpace S)

instance : BorelSpace B.Pt := (inferInstance : BorelSpace S)

theorem dist_pt (x y : B.Pt) : dist x y = dist (B.e.1 x) (B.e.1 y) := rfl

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivatives `X_a φ` of a function on `S`. -/
noncomputable def D (φ : S → W) (x : S) (a : Fin B.N) : W :=
  fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) (EuclideanSpace.single a (1 : ℝ))

/-- The derivatives of a smooth function are smooth. -/
theorem contMDiff_D {φ : S → W} (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ φ) :
    ContMDiff (𝓡 m) 𝓘(ℝ, Fin B.N → W) ∞ (B.D φ) := by
  have h1 : ContDiffOn ℝ ∞ (φ ∘ B.ρ) B.O :=
    contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn B.smooth)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (φ ∘ B.ρ)) B.O := h1.fderiv_of_isOpen B.isOpen (by simp)
  have h3 : ContDiffOn ℝ ∞ (fun z => fun a : Fin B.N =>
      fderiv ℝ (φ ∘ B.ρ) z (EuclideanSpace.single a (1 : ℝ))) B.O :=
    contDiffOn_pi.2 fun a => h2.clm_apply contDiffOn_const
  have h4 : ∀ x, B.e.1 x ∈ B.O := fun x => B.subset_O (B.range_subset (mem_range_self x))
  intro x
  have h5 : ContMDiffAt (𝓡 B.N) 𝓘(ℝ, Fin B.N → W) ∞ (fun z => fun a : Fin B.N =>
      fderiv ℝ (φ ∘ B.ρ) z (EuclideanSpace.single a (1 : ℝ))) (B.e.1 x) :=
    (h3.contDiffAt (B.isOpen.mem_nhds (h4 x))).contMDiffAt
  exact h5.comp x (B.e.2.1 x)

/-- The derivatives of a smooth function as a smooth function. -/
noncomputable def DS : Smth S W →ₗ[ℝ] Smth S (Fin B.N → W) where
  toFun φ := ⟨B.D φ, B.contMDiff_D φ.contMDiff⟩
  map_add' φ ψ := by
    ext x a
    have h1 : ∀ θ : Smth S W, DifferentiableAt ℝ (θ ∘ B.ρ) (B.e.1 x) := fun θ =>
      ((contMDiffOn_iff_contDiffOn.1 (θ.contMDiff.comp_contMDiffOn B.smooth)).contDiffAt
        (B.isOpen.mem_nhds (B.subset_O (B.range_subset (mem_range_self x))))).differentiableAt
        (by simp)
    change fderiv ℝ ((φ ∘ B.ρ) + (ψ ∘ B.ρ)) (B.e.1 x) _ = _
    rw [fderiv_add (h1 φ) (h1 ψ)]
    rfl
  map_smul' c φ := by
    ext x a
    have h1 : DifferentiableAt ℝ (φ ∘ B.ρ) (B.e.1 x) :=
      ((contMDiffOn_iff_contDiffOn.1 (φ.contMDiff.comp_contMDiffOn B.smooth)).contDiffAt
        (B.isOpen.mem_nhds (B.subset_O (B.range_subset (mem_range_self x))))).differentiableAt
        (by simp)
    change fderiv ℝ (c • (φ ∘ B.ρ)) (B.e.1 x) _ = _
    rw [fderiv_const_smul h1]
    rfl

theorem DS_apply (φ : Smth S W) (x : S) : B.DS (W := W) φ x = B.D φ x := rfl

/-- The first jet of a function. -/
noncomputable def jet1 (φ : S → W) (x : S) : Jet1 B.N W := (φ x, B.D φ x)

/-- The second jet of a function. -/
noncomputable def jet2 (φ : S → W) (x : S) : Jet2 B.N W := (φ x, B.D φ x, B.D (B.D φ) x)

/-- The second jet of a smooth function as a smooth function. -/
noncomputable def jetS : Smth S W →ₗ[ℝ] Smth S (Jet2 B.N W) where
  toFun φ := ⟨B.jet2 φ, φ.contMDiff.prodMk_space
    ((B.DS (W := W) φ).contMDiff.prodMk_space
      (B.DS (W := Fin B.N → W) (B.DS (W := W) φ)).contMDiff)⟩
  map_add' φ ψ := by
    ext x : 1
    have h0 : B.DS (W := W) (φ + ψ) = B.DS (W := W) φ + B.DS (W := W) ψ := map_add _ _ _
    have h1 : B.DS (W := Fin B.N → W) (B.DS (W := W) (φ + ψ)) =
        B.DS (W := Fin B.N → W) (B.DS (W := W) φ) +
          B.DS (W := Fin B.N → W) (B.DS (W := W) ψ) := by rw [h0, map_add]
    exact Prod.ext rfl (Prod.ext (DFunLike.congr_fun h0 x) (DFunLike.congr_fun h1 x))
  map_smul' c φ := by
    ext x : 1
    have h0 : B.DS (W := W) (c • φ) = c • B.DS (W := W) φ := map_smul _ _ _
    have h1 : B.DS (W := Fin B.N → W) (B.DS (W := W) (c • φ)) =
        c • B.DS (W := Fin B.N → W) (B.DS (W := W) φ) := by rw [h0, map_smul]
    exact Prod.ext rfl (Prod.ext (DFunLike.congr_fun h0 x) (DFunLike.congr_fun h1 x))

/-- A smooth function on `S` satisfies a Lipschitz condition for the distance in the Euclidean
space. -/
theorem exists_lipschitz (φ : Smth S W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : S, ‖φ x - φ y‖ ≤ C * dist (B.e.1 x) (B.e.1 y) := by
  let g : Eu B.N → W := fun z => B.χ z • φ (B.ρ z)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_cutoff B.isOpen B.cutoff_smooth B.cutoff_support
      (contMDiffOn_iff_contDiffOn.1 (φ.contMDiff.comp_contMDiffOn B.smooth))
  let eb : S →ᵇ Eu B.N :=
    BoundedContinuousFunction.mkOfCompact ⟨B.e.1, B.e.2.1.continuous⟩
  rcases blip_superpose (Z := Unit) (hg.of_le (by simp)) ‖eb‖ with
    ⟨C, hC, _, hLip⟩
  refine ⟨C, hC, ?_⟩
  intro x y
  let cx : Unit →ᵇ Eu B.N := BoundedContinuousFunction.const Unit (B.e.1 x)
  let cy : Unit →ᵇ Eu B.N := BoundedContinuousFunction.const Unit (B.e.1 y)
  have hcx : cx ∈ Metric.closedBall 0 ‖eb‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
      fun _ => eb.norm_coe_le_norm x
  have hcy : cy ∈ Metric.closedBall 0 ‖eb‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
      fun _ => eb.norm_coe_le_norm y
  have hxy : ‖cx - cy‖ ≤ ‖B.e.1 x - B.e.1 y‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun _ => le_rfl
  have hvalue :
      (superpose hg.continuous cx - superpose hg.continuous cy) () = φ x - φ y := by
    change B.χ (B.e.1 x) • φ (B.ρ (B.e.1 x)) -
      B.χ (B.e.1 y) • φ (B.ρ (B.e.1 y)) = φ x - φ y
    simp only [B.retract,
      B.cutoff_one _ (B.range_subset (mem_range_self x)),
      B.cutoff_one _ (B.range_subset (mem_range_self y)), one_smul]
  calc
    ‖φ x - φ y‖ =
        ‖(superpose hg.continuous cx - superpose hg.continuous cy) ()‖ :=
      congrArg norm hvalue.symm
    _ ≤ ‖superpose hg.continuous cx - superpose hg.continuous cy‖ :=
      (superpose hg.continuous cx - superpose hg.continuous cy).norm_coe_le_norm ()
    _ ≤ C * ‖cx - cy‖ := hLip cx hcx cy hcy
    _ ≤ C * ‖B.e.1 x - B.e.1 y‖ := mul_le_mul_of_nonneg_left hxy hC
    _ = C * dist (B.e.1 x) (B.e.1 y) := by rw [dist_eq_norm]

variable (W) in
/-- The Hölder space of functions on `S`. -/
abbrev Hol : Type := Holder B.Pt holderExp W

/-- A smooth function is an element of the Hölder space. -/
theorem exists_hol (φ : Smth S W) : ∃ h : B.Hol W, ∀ x : S, h.1.1 x = φ x := by
  rcases B.exists_lipschitz φ with ⟨C, hC, hLip⟩
  let f : B.Pt →ᵇ W :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : B.Pt => φ x, by exact φ.contMDiff.continuous⟩
  have hLip' : ∀ x y : B.Pt, ‖f x - f y‖ ≤ C * dist x y := by
    intro x y
    change ‖φ x - φ y‖ ≤ C * dist (B.e.1 x) (B.e.1 y)
    exact hLip x y
  let q : OffDiag B.Pt → W := fun p =>
    (Real.sqrt (dist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2)
  have hq : Continuous q := by
    have hd : Continuous (fun p : OffDiag B.Pt => dist p.1.1 p.1.2) :=
      OffDiag.left.continuous.dist OffDiag.right.continuous
    exact ((Real.continuous_sqrt.comp hd).inv₀ fun p =>
      (Real.sqrt_pos.2 (dist_pos.2 p.2)).ne').smul
        ((f.continuous.comp OffDiag.left.continuous).sub
          (f.continuous.comp OffDiag.right.continuous))
  let A : ℝ := C + 2 * ‖f‖
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hCA : C ≤ A := by
    dsimp [A]
    linarith [norm_nonneg f]
  have hqbound : ∀ p : OffDiag B.Pt, ‖q p‖ ≤ A := by
    intro p
    let d : ℝ := dist p.1.1 p.1.2
    have hd : 0 < d := dist_pos.2 p.2
    have ht : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
    have hs : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd.le
    change ‖(Real.sqrt d)⁻¹ • (f p.1.1 - f p.1.2)‖ ≤ A
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ ht).2
    by_cases ht1 : Real.sqrt d ≤ 1
    · have hdle : d ≤ Real.sqrt d := by
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
      calc
        ‖f p.1.1 - f p.1.2‖ ≤ C * d := hLip' _ _
        _ ≤ C * Real.sqrt d := mul_le_mul_of_nonneg_left hdle hC
        _ ≤ A * Real.sqrt d := mul_le_mul_of_nonneg_right hCA ht.le
    · have h1 : 1 ≤ Real.sqrt d := le_of_lt (lt_of_not_ge ht1)
      calc
        ‖f p.1.1 - f p.1.2‖ ≤ ‖f p.1.1‖ + ‖f p.1.2‖ := norm_sub_le _ _
        _ ≤ 2 * ‖f‖ := by
          have hleft := f.norm_coe_le_norm p.1.1
          have hright := f.norm_coe_le_norm p.1.2
          linarith
        _ ≤ A := by
          dsimp [A]
          linarith
        _ ≤ A * Real.sqrt d := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hA
  let δ : OffDiag B.Pt →ᵇ W :=
    BoundedContinuousFunction.ofNormedAddCommGroup q hq A hqbound
  refine ⟨⟨(f, δ), ?_⟩, ?_⟩
  · intro p
    change dist p.1.1 p.1.2 ^ holderExp •
      ((Real.sqrt (dist p.1.1 p.1.2))⁻¹ • (f p.1.1 - f p.1.2)) =
        f p.1.1 - f p.1.2
    have ht : Real.sqrt (dist p.1.1 p.1.2) ≠ 0 :=
      (Real.sqrt_pos.2 (dist_pos.2 p.2)).ne'
    have he : dist p.1.1 p.1.2 ^ holderExp = Real.sqrt (dist p.1.1 p.1.2) := by
      rw [Real.sqrt_eq_rpow]
      rfl
    rw [he, smul_smul, mul_inv_cancel₀ ht, one_smul]
  · intro x
    rfl

/-- An element of the Hölder space is determined by its values. -/
theorem hol_ext {h h' : B.Hol W} (H : ∀ x : B.Pt, h.1.1 x = h'.1.1 x) : h = h' := by
  have h1 : h.1.1 = h'.1.1 := by ext x; exact H x
  refine Subtype.ext (Prod.ext h1 ?_)
  ext p
  have h2 := h.2 p
  have h3 := h'.2 p
  rw [h1] at h2
  have h4 : dist p.1.1 p.1.2 ^ holderExp ≠ 0 :=
    (Real.rpow_pos_of_pos (dist_pos.2 p.2) _).ne'
  exact smul_right_injective W h4 (h2.trans h3.symm)

/-- The inclusion of the smooth functions into the Hölder space. -/
noncomputable def hol : Smth S W →ₗ[ℝ] B.Hol W where
  toFun φ := (B.exists_hol φ).choose
  map_add' φ ψ := B.hol_ext fun x => by
    have h1 := (B.exists_hol (φ + ψ)).choose_spec x
    have h2 := (B.exists_hol φ).choose_spec x
    have h3 := (B.exists_hol ψ).choose_spec x
    refine h1.trans ?_
    change φ x + ψ x = (B.exists_hol φ).choose.1.1 x + (B.exists_hol ψ).choose.1.1 x
    rw [h2, h3]
  map_smul' c φ := B.hol_ext fun x => by
    have h1 := (B.exists_hol (c • φ)).choose_spec x
    have h2 := (B.exists_hol φ).choose_spec x
    refine h1.trans ?_
    change c • φ x = c • (B.exists_hol φ).choose.1.1 x
    rw [h2]

/-- The values of a smooth function as an element of the Hölder space. -/
theorem hol_apply (φ : Smth S W) (x : S) : (B.hol φ).1.1 x = φ x := (B.exists_hol φ).choose_spec x

variable (W)

/-- The closure of the second jets of the smooth functions in the Hölder space. -/
noncomputable def jetSubmodule : Submodule ℝ (B.Hol (Jet2 B.N W)) :=
  (LinearMap.range (B.hol (W := Jet2 B.N W) ∘ₗ B.jetS (W := W))).topologicalClosure

/-- The **space of jets**: the Banach space in which the unknown functions vary. -/
def JetSpace : Type := B.jetSubmodule W

noncomputable instance : NormedAddCommGroup (B.JetSpace W) :=
  inferInstanceAs (NormedAddCommGroup (B.jetSubmodule W))

noncomputable instance : NormedSpace ℝ (B.JetSpace W) :=
  inferInstanceAs (NormedSpace ℝ (B.jetSubmodule W))

instance [CompleteSpace W] : CompleteSpace (B.JetSpace W) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The closure of the smooth functions in the Hölder space. -/
noncomputable def gradSubmodule : Submodule ℝ (B.Hol W) :=
  (LinearMap.range (B.hol (W := W))).topologicalClosure

/-- The **space of gradients**: the Banach space for the gradients of functionals. -/
def GradSpace : Type := B.gradSubmodule W

noncomputable instance : NormedAddCommGroup (B.GradSpace W) :=
  inferInstanceAs (NormedAddCommGroup (B.gradSubmodule W))

noncomputable instance : NormedSpace ℝ (B.GradSpace W) :=
  inferInstanceAs (NormedSpace ℝ (B.gradSubmodule W))

instance [CompleteSpace W] : CompleteSpace (B.GradSpace W) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The inclusion of the space of jets into the Hölder space. -/
noncomputable def jetIncl : B.JetSpace W →L[ℝ] B.Hol (Jet2 B.N W) := (B.jetSubmodule W).subtypeL

/-- The inclusion of the space of gradients into the Hölder space. -/
noncomputable def gradIncl : B.GradSpace W →L[ℝ] B.Hol W := (B.gradSubmodule W).subtypeL

/-- The jet of a smooth function as an element of the space of jets. -/
noncomputable def toJet : Smth S W →ₗ[ℝ] B.JetSpace W :=
  (Submodule.inclusion (Submodule.le_topologicalClosure _)) ∘ₗ
    (B.hol (W := Jet2 B.N W) ∘ₗ B.jetS (W := W)).rangeRestrict

/-- A smooth function as an element of the space of gradients. -/
noncomputable def toGrad : Smth S W →ₗ[ℝ] B.GradSpace W :=
  (Submodule.inclusion (Submodule.le_topologicalClosure _)) ∘ₗ (B.hol (W := W)).rangeRestrict

/-- The values of the elements of the Hölder space. -/
noncomputable def holFun : B.Hol W →L[ℝ] (B.Pt →ᵇ W) :=
  (ContinuousLinearMap.fst ℝ _ _) ∘L (holderSubmodule B.Pt holderExp W).subtypeL

variable {W}

theorem jetIncl_toJet (φ : Smth S W) : B.jetIncl W (B.toJet W φ) = B.hol (B.jetS (W := W) φ) :=
  rfl

theorem gradIncl_toGrad (φ : Smth S W) : B.gradIncl W (B.toGrad W φ) = B.hol φ := rfl

/-- The second jet at a point. -/
noncomputable def jetAt (u : B.JetSpace W) (x : B.Pt) : Jet2 B.N W := B.holFun _ (B.jetIncl W u) x

/-- The first jet at a point. -/
noncomputable def jet1At (u : B.JetSpace W) (x : B.Pt) : Jet1 B.N W :=
  ((B.jetAt u x).1, (B.jetAt u x).2.1)

/-- The value of a gradient at a point. -/
noncomputable def gradAt (h : B.GradSpace W) (x : B.Pt) : W := B.holFun _ (B.gradIncl W h) x

/-- The jet of a smooth function as an element of the space of jets has the expected values. -/
theorem jetAt_toJet (φ : Smth S W) (x : S) : B.jetAt (B.toJet W φ) x = B.jet2 φ x :=
  B.hol_apply (B.jetS (W := W) φ) x

theorem jet1At_toJet (φ : Smth S W) (x : S) : B.jet1At (B.toJet W φ) x = B.jet1 φ x := by
  unfold jet1At
  rw [jetAt_toJet]
  rfl

/-- A smooth function as an element of the space of gradients has the expected values. -/
theorem gradAt_toGrad (φ : Smth S W) (x : S) : B.gradAt (B.toGrad W φ) x = φ x := B.hol_apply φ x

private theorem denseRange_closureRange
    {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) :
    DenseRange
      ((Submodule.inclusion (Submodule.le_topologicalClosure (LinearMap.range L))) ∘ₗ
        L.rangeRestrict) := by
  intro y
  apply Metric.mem_closure_iff.2
  intro ε hε
  have hy : (y : F) ∈ closure (Set.range L) := by
    have hy := y.property
    change (y : F) ∈ (L.range.topologicalClosure : Set F) at hy
    rw [Submodule.topologicalClosure_coe] at hy
    exact hy
  rcases Metric.mem_closure_iff.1 hy ε hε with ⟨z, hz, hzε⟩
  rcases hz with ⟨e, rfl⟩
  refine ⟨_, ⟨e, rfl⟩, ?_⟩
  exact hzε

/-- The jets of the smooth functions are dense. -/
theorem denseRange_toJet : DenseRange (B.toJet W) := by
  exact denseRange_closureRange
    (B.hol (W := Jet2 B.N W) ∘ₗ B.jetS (W := W))

/-- The smooth functions are dense in the space of gradients. -/
theorem denseRange_toGrad : DenseRange (B.toGrad W) := by
  exact denseRange_closureRange (B.hol (W := W))

/-- The volume measure of a metric on `S`. -/
noncomputable def vol (h : SymTensor m S) : Measure B.Pt := areaMeasure h S id

/-- A linear combination of derivatives: the derivative in the direction of `v`. -/
def along {K : ℕ} (C : Fin K → W) (v : Eu K) : W := ∑ a, v a • C a

/-- The derivative of a smooth function in the direction of a tangent vector is a linear combination
of the derivatives `X_a`. -/
theorem mfderiv_eq_along {φ : S → W} (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ φ) (x : S)
    (v : TangentSpace (𝓡 m) x) :
    mfderiv (𝓡 m) 𝓘(ℝ, W) φ x v = along (B.D φ x) (mfderiv (𝓡 m) (𝓡 B.N) B.e.1 x v) := by
  classical
  have h1 : ContDiffAt ℝ ∞ (φ ∘ B.ρ) (B.e.1 x) :=
    (contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn B.smooth)).contDiffAt
      (B.isOpen.mem_nhds (B.subset_O (B.range_subset (mem_range_self x))))
  have h2 : (φ ∘ B.ρ) ∘ B.e.1 = φ := by
    funext y
    simp only [Function.comp_apply, B.retract]
  have h3 :
      mfderiv (𝓡 m) 𝓘(ℝ, W) φ x =
        (fderiv ℝ (φ ∘ B.ρ) (B.e.1 x)).comp
          (mfderiv (𝓡 m) (𝓡 B.N) B.e.1 x) := by
    calc
      _ = mfderiv (𝓡 m) 𝓘(ℝ, W) ((φ ∘ B.ρ) ∘ B.e.1) x := by rw [h2]
      _ = _ := by
        rw [mfderiv_comp x (h1.contMDiffAt.mdifferentiableAt (by simp))
          ((B.e.2.1 x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        ext u
        rfl
  let w : Eu B.N := mfderiv (𝓡 m) (𝓡 B.N) B.e.1 x v
  have hw : (∑ a : Fin B.N, w a • EuclideanSpace.single a (1 : ℝ)) = w := by
    ext a
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [h3]
  change fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) w =
    ∑ a : Fin B.N, w a • fderiv ℝ (φ ∘ B.ρ) (B.e.1 x)
      (EuclideanSpace.single a (1 : ℝ))
  calc
    _ = fderiv ℝ (φ ∘ B.ρ) (B.e.1 x)
        (∑ a : Fin B.N, w a • EuclideanSpace.single a (1 : ℝ)) :=
      congrArg (fderiv ℝ (φ ∘ B.ρ) (B.e.1 x)) hw.symm
    _ = _ := by simp only [map_sum, map_smul]

/-- The principal form: `∑ h^{ij} b (C (e_i), C' (e_j))` for the derivatives `C`, `C'` of two
functions at `x`, a metric `h` on `S` and a bilinear form `b`. -/
noncomputable def gradForm {N : ℕ} (h : SymTensor m S) (x : S) (b : BForm (Eu N))
    (C C' : Fin B.N → Eu N) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    ((gram h x fun l : Fin m => (EuclideanSpace.single l (1 : ℝ) : Eu m))⁻¹ i j) *
      BForm.bil b
        (along C (mfderiv (𝓡 m) (𝓡 B.N) B.e.1 x (EuclideanSpace.single i (1 : ℝ) : Eu m)))
        (along C' (mfderiv (𝓡 m) (𝓡 B.N) B.e.1 x (EuclideanSpace.single j (1 : ℝ) : Eu m)))

end Ambient

end DistinctAreas
