/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Lagrangian
public import DistinctAreas.Analysis.HolderParam

/-!
# The gradient of a functional with a smooth Lagrangian

The gradient of the functional with the Lagrangian `ℓ (t, x, J¹u)` is the Euler-Lagrange expression,
a smooth function of the time, the point and the second jet. We derive it by integration by parts
for smooth functions `u`, and both sides are continuous on the space of jets.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

/-- The extension of a smooth function on `S` to the Euclidean space, by the retraction and the
cut-off function. -/
private noncomputable def lagGradExtension
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : Smth S W) (z : Eu B.N) : W :=
  B.χ z • φ (B.ρ z)

/-- The extension is smooth. -/
private theorem contDiff_lagGradExtension
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : Smth S W) :
    ContDiff ℝ ∞ (lagGradExtension B φ) := by
  apply contDiff_cutoff B.isOpen B.cutoff_smooth B.cutoff_support
  exact contMDiffOn_iff_contDiffOn.1
    (φ.contMDiff.comp_contMDiffOn B.smooth)

/-- The extension has the given values on `S`. -/
private theorem lagGradExtension_apply
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : Smth S W) (x : S) :
    lagGradExtension B φ (B.e.1 x) = φ x := by
  change B.χ (B.e.1 x) • φ (B.ρ (B.e.1 x)) = φ x
  rw [B.cutoff_one _ (B.range_subset (mem_range_self x)), B.retract, one_smul]

/-- The first jet of a second jet, together with the time and the point. -/
private def lagGradJetProjection :
    ℝ × Eu B.N × Jet2 B.N (Eu N) →
      ℝ × Eu B.N × Jet1 B.N (Eu N) :=
  fun p => (p.1, p.2.1, (p.2.2.1, p.2.2.2.1))

/-- This projection is smooth. -/
private theorem contDiff_lagGradJetProjection :
    ContDiff ℝ ∞ (lagGradJetProjection (N := N) B) := by
  unfold lagGradJetProjection
  fun_prop

/-- The derivative of the Lagrangian with respect to the component `c` of the derivative `X_a u`. -/
private noncomputable def lagGradMomentum
    (ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ)
    (a : Fin B.N) (c : Fin N)
    (p : ℝ × Eu B.N × Jet1 B.N (Eu N)) : ℝ :=
  fderiv ℝ ℓ p
    (0, 0, (0, Pi.single a (EuclideanSpace.single c (1 : ℝ))))

/-- This derivative is smooth. -/
private theorem contDiff_lagGradMomentum
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) (a : Fin B.N) (c : Fin N) :
    ContDiff ℝ ∞ (lagGradMomentum B ℓ a c) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ ℓ) :=
    hℓ.fderiv_right (by simp)
  unfold lagGradMomentum
  exact hf.clm_apply contDiff_const

/-- The derivative of `(t, x, J¹u (x))` in the direction `X_a`, as a function of the second jet of
`u`. -/
private noncomputable def lagGradDirection
    (a : Fin B.N) (p : ℝ × Eu B.N × Jet2 B.N (Eu N)) :
    ℝ × Eu B.N × Jet1 B.N (Eu N) :=
  (0,
    lagGradExtension B
      (B.DS (W := Eu B.N) ⟨B.e.1, B.e.2.1⟩) p.2.1 a,
    (p.2.2.2.1 a, p.2.2.2.2 a))

/-- This function is smooth. -/
private theorem contDiff_lagGradDirection (a : Fin B.N) :
    ContDiff ℝ ∞ (lagGradDirection (N := N) B a) := by
  have he :
      ContDiff ℝ ∞
        (lagGradExtension B
          (B.DS (W := Eu B.N) ⟨B.e.1, B.e.2.1⟩)) :=
    contDiff_lagGradExtension B _
  unfold lagGradDirection
  fun_prop

/-- One coordinate of the Euler-Lagrange expression. -/
private noncomputable def lagGradComponent
    (d : Smth S (Fin B.N → ℝ))
    (ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ)
    (c : Fin N) (p : ℝ × Eu B.N × Jet2 B.N (Eu N)) : ℝ :=
  fderiv ℝ ℓ (lagGradJetProjection B p)
      (0, 0, (EuclideanSpace.single c (1 : ℝ), 0)) +
    ∑ a : Fin B.N,
      (lagGradExtension B d p.2.1 a *
          lagGradMomentum B ℓ a c (lagGradJetProjection B p) -
        fderiv ℝ (lagGradMomentum B ℓ a c)
          (lagGradJetProjection B p) (lagGradDirection B a p))

/-- The components of the Euler-Lagrange expression are smooth. -/
private theorem contDiff_lagGradComponent
    (d : Smth S (Fin B.N → ℝ))
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) (c : Fin N) :
    ContDiff ℝ ∞ (lagGradComponent B d ℓ c) := by
  classical
  have hπ := contDiff_lagGradJetProjection (N := N) B
  have hd : ContDiff ℝ ∞ (lagGradExtension B d) :=
    contDiff_lagGradExtension B d
  have hf : ContDiff ℝ ∞ (fderiv ℝ ℓ) :=
    hℓ.fderiv_right (by simp)
  unfold lagGradComponent
  refine ((hf.comp hπ).clm_apply contDiff_const).add ?_
  apply ContDiff.sum
  intro a ha
  have hg : ContDiff ℝ ∞ (lagGradMomentum B ℓ a c) :=
    contDiff_lagGradMomentum B hℓ a c
  have hfg : ContDiff ℝ ∞ (fderiv ℝ (lagGradMomentum B ℓ a c)) :=
    hg.fderiv_right (by simp)
  have hda :
      ContDiff ℝ ∞
        (fun p : ℝ × Eu B.N × Jet2 B.N (Eu N) =>
          lagGradExtension B d p.2.1 a) := by
    fun_prop
  exact (hda.mul (hg.comp hπ)).sub
    ((hfg.comp hπ).clm_apply (contDiff_lagGradDirection B a))

/-- The Euler-Lagrange expression, assembled in the standard orthonormal basis. -/
private noncomputable def lagGradExpression
    (d : Smth S (Fin B.N → ℝ))
    (ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ)
    (p : ℝ × Eu B.N × Jet2 B.N (Eu N)) : Eu N :=
  ∑ c : Fin N,
    lagGradComponent B d ℓ c p • EuclideanSpace.single c (1 : ℝ)

/-- The Euler-Lagrange expression is smooth. -/
private theorem contDiff_lagGradExpression
    (d : Smth S (Fin B.N → ℝ))
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) :
    ContDiff ℝ ∞ (lagGradExpression B d ℓ) := by
  classical
  unfold lagGradExpression
  apply ContDiff.sum
  intro c hc
  exact (contDiff_lagGradComponent B d hℓ c).smul contDiff_const

/-- A smooth expression in the second jet induces a smooth map into the gradient
space. This map is bounded and Lipschitz on balls. -/
private theorem exists_lagGrad_of_jet_expression
    {b : ℝ × Eu B.N × Jet2 B.N (Eu N) → Eu N}
    (hb : ContDiff ℝ ∞ b) :
    ∃ H : ℝ × B.JetSpace (Eu N) → B.GradSpace (Eu N),
      ContDiff ℝ ∞ H ∧
        (∀ R : ℝ, BLip H (closedBall 0 R)) ∧
        ∀ (t : ℝ) (u : B.JetSpace (Eu N)) (x : B.Pt),
          B.gradAt (H (t, u)) x = b (t, B.e.1 x, B.jetAt u x) := by
  let emb : Smth S (Eu B.N) := ⟨B.e.1, B.e.2.1⟩
  obtain ⟨Nb, hNb, hNbLip, hNb_apply⟩ :=
    exists_holder_superpose_param (B.hol emb) hb
  have hmem (t : ℝ) (u : B.JetSpace (Eu N)) :
      Nb (t, B.jetIncl (Eu N) u) ∈ B.gradSubmodule (Eu N) := by
    let A : Set (B.Hol (Jet2 B.N (Eu N))) :=
      {f | Nb (t, f) ∈ B.gradSubmodule (Eu N)}
    have hgradClosed :
        IsClosed (B.gradSubmodule (Eu N) : Set (B.Hol (Eu N))) :=
      Submodule.isClosed_topologicalClosure _
    have hA : IsClosed A :=
      hgradClosed.preimage
        (hNb.continuous.comp (continuous_const.prodMk continuous_id))
    have hArange :
        (LinearMap.range
          (B.hol (W := Jet2 B.N (Eu N)) ∘ₗ B.jetS (W := Eu N)) :
          Set (B.Hol (Jet2 B.N (Eu N)))) ⊆ A := by
      rintro _ ⟨φ, rfl⟩
      let ψ : Smth S (Eu N) :=
        ⟨fun x => b (t, B.e.1 x, B.jet2 φ x),
          hb.contMDiff.comp
            (contMDiff_const.prodMk_space
              (B.e.2.1.prodMk_space
                (B.jetS (W := Eu N) φ).contMDiff))⟩
      have heq :
          Nb (t, B.hol (B.jetS (W := Eu N) φ)) = B.hol ψ := by
        apply B.hol_ext
        intro x
        calc
          (Nb (t, B.hol (B.jetS (W := Eu N) φ))).1.1 x =
              b (t, (B.hol emb).1.1 x,
                (B.hol (B.jetS (W := Eu N) φ)).1.1 x) :=
            hNb_apply t (B.hol (B.jetS (W := Eu N) φ)) x
          _ = b (t, emb x, (B.jetS (W := Eu N) φ) x) :=
            congrArg
              (fun q : Eu B.N × Jet2 B.N (Eu N) => b (t, q))
              (Prod.ext (B.hol_apply emb x)
                (B.hol_apply (B.jetS (W := Eu N) φ) x))
          _ = (B.hol ψ).1.1 x := (B.hol_apply ψ x).symm
      change Nb (t, B.hol (B.jetS (W := Eu N) φ)) ∈
        B.gradSubmodule (Eu N)
      rw [heq]
      exact (Submodule.le_topologicalClosure _) ⟨ψ, rfl⟩
    exact (closure_minimal hArange hA) u.property
  let H : ℝ × B.JetSpace (Eu N) → B.GradSpace (Eu N) :=
    fun p => ⟨Nb (p.1, B.jetIncl (Eu N) p.2), hmem p.1 p.2⟩
  have hH : ContDiff ℝ ∞ H := by
    apply contDiff_of_isometry
      (S := B.GradSpace (Eu N)) (B.gradSubmodule (Eu N)).subtypeₗᵢ
    exact hNb.comp
      (contDiff_fst.prodMk
        ((B.jetIncl (Eu N)).contDiff.comp contDiff_snd))
  refine ⟨H, hH, ?_, ?_⟩
  · intro R
    obtain ⟨C, hC, hbound, hlip⟩ := hNbLip R
    have hmap (p : ℝ × B.JetSpace (Eu N))
        (hp : p ∈ closedBall 0 R) :
        (p.1, B.jetIncl (Eu N) p.2) ∈ closedBall 0 R := by
      have hnorm : ‖(p.1, B.jetIncl (Eu N) p.2)‖ = ‖p‖ := rfl
      simpa only [mem_closedBall_zero_iff, hnorm] using hp
    refine ⟨C, hC, ?_, ?_⟩
    · intro p hp
      exact hbound (p.1, B.jetIncl (Eu N) p.2) (hmap p hp)
    · intro p hp q hq
      exact hlip
        (p.1, B.jetIncl (Eu N) p.2) (hmap p hp)
        (q.1, B.jetIncl (Eu N) q.2) (hmap q hq)
  · intro t u x
    change (Nb (t, B.jetIncl (Eu N) u)).1.1 x =
      b (t, B.e.1 x, B.jetAt u x)
    calc
      (Nb (t, B.jetIncl (Eu N) u)).1.1 x =
          b (t, (B.hol emb).1.1 x, (B.jetIncl (Eu N) u).1.1 x) :=
        hNb_apply t (B.jetIncl (Eu N) u) x
      _ = b (t, B.e.1 x, B.jetAt u x) :=
        congrArg (fun z : Eu B.N => b (t, z, B.jetAt u x))
          (B.hol_apply emb x)

/-- The function `φ ∘ ρ` is differentiable at the points of `S`, for smooth `φ`. -/
private theorem hasFDerivAt_comp_ρ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : Smth S W) (x : S) :
    HasFDerivAt (φ ∘ B.ρ) (fderiv ℝ (φ ∘ B.ρ) (B.e.1 x)) (B.e.1 x) := by
  have h1 : ContDiffOn ℝ ∞ (φ ∘ B.ρ) B.O :=
    contMDiffOn_iff_contDiffOn.1 (φ.contMDiff.comp_contMDiffOn B.smooth)
  have h2 : B.e.1 x ∈ B.O := B.subset_O (B.range_subset (mem_range_self x))
  exact ((h1.contDiffAt (B.isOpen.mem_nhds h2)).differentiableAt (by simp)).hasFDerivAt

/-- The first jet of a smooth function as a smooth function. -/
private noncomputable def jet1S (φ : Smth S (Eu N)) : Smth S (Jet1 B.N (Eu N)) :=
  ⟨B.jet1 φ, φ.contMDiff.prodMk_space (B.DS (W := Eu N) φ).contMDiff⟩

/-- The point at which the Lagrangian is evaluated, as a smooth function. -/
private noncomputable def lagPoint (t : ℝ) (φ : Smth S (Eu N)) :
    Smth S (ℝ × Eu B.N × Jet1 B.N (Eu N)) :=
  ⟨fun x => (t, B.e.1 x, B.jet1 φ x),
    contMDiff_const.prodMk_space (B.e.2.1.prodMk_space (B.jet1S φ).contMDiff)⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- The derivative of the evaluation point in the direction `X_a`. -/
private theorem fderiv_lagPoint (t : ℝ) (φ : Smth S (Eu N)) (x : S) (a : Fin B.N) :
    fderiv ℝ (B.lagPoint t φ ∘ B.ρ) (B.e.1 x) (EuclideanSpace.single a (1 : ℝ)) =
      lagGradDirection B a (t, B.e.1 x, B.jet2 φ x) := by
  let emb : Smth S (Eu B.N) := ⟨B.e.1, B.e.2.1⟩
  have h1 := (hasFDerivAt_const t (B.e.1 x)).prodMk ((hasFDerivAt_comp_ρ B emb x).prodMk
    ((hasFDerivAt_comp_ρ B φ x).prodMk (hasFDerivAt_comp_ρ B (B.DS (W := Eu N) φ) x)))
  have h2 : HasFDerivAt (B.lagPoint t φ ∘ B.ρ) _ (B.e.1 x) := h1
  rw [h2.fderiv]
  unfold lagGradDirection
  rw [lagGradExtension_apply]
  rfl

/-- The coordinate `c` of a smooth function. -/
private noncomputable def coordS (ψ : Smth S (Eu N)) (c : Fin N) : Smth S ℝ :=
  ⟨fun x => ψ x c, ((EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.contMDiff).comp ψ.contMDiff⟩

/-- The derivative of a coordinate is the coordinate of the derivative. -/
private theorem D_coordS (ψ : Smth S (Eu N)) (c : Fin N) (x : S) (a : Fin B.N) :
    B.D (coordS ψ c) x a = B.D ψ x a c := by
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt (x := (ψ ∘ B.ρ) (B.e.1 x))).comp
    (B.e.1 x) (hasFDerivAt_comp_ρ B ψ x)
  have h2 : HasFDerivAt (coordS ψ c ∘ B.ρ) _ (B.e.1 x) := h1
  unfold D
  rw [h2.fderiv]
  rfl

/-- The product of a momentum with a coordinate of the test function. -/
private noncomputable def momentumS {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ)
    (t : ℝ) (φ ψ : Smth S (Eu N)) (a : Fin B.N) (c : Fin N) : Smth S ℝ :=
  ⟨fun x => lagGradMomentum B ℓ a c (B.lagPoint t φ x) * ψ x c,
    ((contDiff_lagGradMomentum B hℓ a c).contMDiff.comp (B.lagPoint t φ).contMDiff).mul
      (coordS ψ c).contMDiff⟩

/-- The product rule and the chain rule for this product. -/
private theorem D_momentumS {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ)
    (t : ℝ) (φ ψ : Smth S (Eu N)) (a : Fin B.N) (c : Fin N) (x : S) :
    B.D (B.momentumS hℓ t φ ψ a c) x a =
      lagGradMomentum B ℓ a c (B.lagPoint t φ x) * B.D ψ x a c +
      fderiv ℝ (lagGradMomentum B ℓ a c) (B.lagPoint t φ x)
        (lagGradDirection B a (t, B.e.1 x, B.jet2 φ x)) * ψ x c := by
  have hρ : B.ρ (B.e.1 x) = x := B.retract x
  have h0 : HasFDerivAt (lagGradMomentum B ℓ a c)
      (fderiv ℝ (lagGradMomentum B ℓ a c) (B.lagPoint t φ x))
      ((B.lagPoint t φ ∘ B.ρ) (B.e.1 x)) := by
    rw [Function.comp_apply, hρ]
    exact ((contDiff_lagGradMomentum B hℓ a c).differentiable (by simp) _).hasFDerivAt
  have h1 := h0.comp (B.e.1 x) (hasFDerivAt_comp_ρ B (B.lagPoint t φ) x)
  have h2 := h1.mul (hasFDerivAt_comp_ρ B (coordS ψ c) x)
  have h3 : HasFDerivAt (B.momentumS hℓ t φ ψ a c ∘ B.ρ) _ (B.e.1 x) := h2
  have h4 := fderiv_lagPoint B t φ x a
  have h5 := D_coordS B ψ c x a
  unfold D at h5 ⊢
  rw [h3.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply, hρ,
    smul_eq_mul, h4]
  rw [h5]
  change _ + ψ x c * _ = _
  ring

/-- A linear function of a first jet in coordinates. -/
private theorem apply_jet1_eq_sum {K : ℕ} (T : ℝ × Eu K × Jet1 K (Eu N) →L[ℝ] ℝ) (w : Eu N)
    (C : Fin K → Eu N) :
    T (0, 0, (w, C)) = ∑ c, (w c * T (0, 0, (EuclideanSpace.single c (1 : ℝ), 0)) +
      ∑ a, C a c * T (0, 0, (0, Pi.single a (EuclideanSpace.single c (1 : ℝ))))) := by
  have hsum : ∀ v : Eu N, v = ∑ c, v c • EuclideanSpace.single c (1 : ℝ) := fun v => by
    have h := (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v
    simpa using h.symm
  let T₁ : Eu N →ₗ[ℝ] ℝ := T.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ (Eu K × Jet1 K (Eu N)) ∘ₗ
    LinearMap.inr ℝ (Eu K) (Jet1 K (Eu N)) ∘ₗ LinearMap.inl ℝ (Eu N) (Fin K → Eu N)
  let T₂ : (Fin K → Eu N) →ₗ[ℝ] ℝ := T.toLinearMap ∘ₗ
    LinearMap.inr ℝ ℝ (Eu K × Jet1 K (Eu N)) ∘ₗ LinearMap.inr ℝ (Eu K) (Jet1 K (Eu N)) ∘ₗ
      LinearMap.inr ℝ (Eu N) (Fin K → Eu N)
  have h1 : T (0, 0, (w, C)) = T₁ w + T₂ C := by
    change _ = T (0, 0, (w, 0)) + T (0, 0, (0, C))
    rw [← map_add]
    simp
  have h2 : T₁ w = ∑ c, w c * T (0, 0, (EuclideanSpace.single c (1 : ℝ), 0)) := by
    conv_lhs => rw [hsum w, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]
    rfl
  have h3 : T₂ C =
      ∑ a, ∑ c, C a c * T (0, 0, (0, Pi.single a (EuclideanSpace.single c (1 : ℝ)))) := by
    have h4 : C = ∑ a, LinearMap.single ℝ (fun _ : Fin K => Eu N) a (C a) := by
      have h5 := Finset.univ_sum_single C
      exact h5.symm
    conv_lhs => rw [h4, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [hsum (C a), map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul]
    rfl
  rw [h1, h2, h3, Finset.sum_comm, Finset.sum_add_distrib]

/-- The two integrands differ by derivatives and their divergence terms. -/
private theorem lagGrad_pointwise (d : Smth S (Fin B.N → ℝ))
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) (t : ℝ) (φ ψ : Smth S (Eu N))
    (x : S) :
    fderiv ℝ ℓ (B.lagPoint t φ x) (0, 0, B.jet1 ψ x) -
        inner ℝ (lagGradExpression B d ℓ (t, B.e.1 x, B.jet2 φ x)) (ψ x) =
      ∑ c, ∑ a, (B.D (B.momentumS hℓ t φ ψ a c) x a - d x a * B.momentumS hℓ t φ ψ a c x) := by
  have h1 : inner ℝ (lagGradExpression B d ℓ (t, B.e.1 x, B.jet2 φ x)) (ψ x) =
      ∑ c, lagGradComponent B d ℓ c (t, B.e.1 x, B.jet2 φ x) * ψ x c := by
    unfold lagGradExpression
    rw [sum_inner]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hpr : lagGradJetProjection B (t, B.e.1 x, B.jet2 φ x) = B.lagPoint t φ x := rfl
  rw [h1, show B.jet1 ψ x = (ψ x, B.D ψ x) from rfl, apply_jet1_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 : ∀ a, B.D (B.momentumS hℓ t φ ψ a c) x a - d x a * B.momentumS hℓ t φ ψ a c x =
      B.D ψ x a c * lagGradMomentum B ℓ a c (B.lagPoint t φ x) -
        (d x a * lagGradMomentum B ℓ a c (B.lagPoint t φ x) -
          fderiv ℝ (lagGradMomentum B ℓ a c) (B.lagPoint t φ x)
            (lagGradDirection B a (t, B.e.1 x, B.jet2 φ x))) * ψ x c := by
    intro a
    rw [D_momentumS]
    change _ - d x a * (lagGradMomentum B ℓ a c (B.lagPoint t φ x) * ψ x c) = _
    ring
  rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold lagGradComponent
  rw [hpr, lagGradExtension_apply]
  change _ + ∑ a, B.D ψ x a c * lagGradMomentum B ℓ a c (B.lagPoint t φ x) - _ = _
  ring

/-- **Integration by parts:** the derivative of the functional on smooth functions is the integral
of the Euler-Lagrange expression. -/
private theorem integral_lagGrad (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {d : Smth S (Fin B.N → ℝ)} (hd : B.IsDivergence μ d)
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) (t : ℝ) (φ ψ : Smth S (Eu N)) :
    ∫ x : B.Pt, fderiv ℝ ℓ (B.lagPoint t φ x) (0, 0, B.jet1 ψ x) ∂μ =
      ∫ x : B.Pt, inner ℝ (lagGradExpression B d ℓ (t, B.e.1 x, B.jet2 φ x)) (ψ x) ∂μ := by
  have hint : ∀ f : S → ℝ, Continuous f → Integrable (fun x : B.Pt => f x) μ := fun f hf => by
    have hf' : Continuous fun x : B.Pt => f x := hf
    exact hf'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc1 : Continuous fun x : S => fderiv ℝ ℓ (B.lagPoint t φ x) (0, 0, B.jet1 ψ x) :=
    ((hℓ.continuous_fderiv (by simp)).comp (B.lagPoint t φ).contMDiff.continuous).clm_apply
      (continuous_const.prodMk (continuous_const.prodMk (B.jet1S ψ).contMDiff.continuous))
  have hc2 : Continuous fun x : S =>
      inner ℝ (lagGradExpression B d ℓ (t, B.e.1 x, B.jet2 φ x)) (ψ x) :=
    ((contDiff_lagGradExpression B d hℓ).continuous.comp (continuous_const.prodMk
      (B.e.2.1.continuous.prodMk (B.jetS (W := Eu N) φ).contMDiff.continuous))).inner
      ψ.contMDiff.continuous
  have hc3 : ∀ (θ : Smth S ℝ) (a : Fin B.N), Continuous fun x : S => B.D θ x a := fun θ a =>
    (continuous_apply a).comp (B.DS (W := ℝ) θ).contMDiff.continuous
  have hc4 : ∀ (θ : Smth S ℝ) (a : Fin B.N), Continuous fun x : S => d x a * θ x := fun θ a =>
    ((continuous_apply a).comp d.contMDiff.continuous).mul θ.contMDiff.continuous
  rw [← sub_eq_zero, ← integral_sub (hint _ hc1) (hint _ hc2)]
  let G : Fin N → Fin B.N → S → ℝ := fun c a x =>
    B.D (B.momentumS hℓ t φ ψ a c) x a - d x a * B.momentumS hℓ t φ ψ a c x
  have hG : ∀ c a, Continuous (G c a) := fun c a => (hc3 _ a).sub (hc4 _ a)
  have h1 : ∀ x : B.Pt, fderiv ℝ ℓ (B.lagPoint t φ x) (0, 0, B.jet1 ψ x) -
      inner ℝ (lagGradExpression B d ℓ (t, B.e.1 x, B.jet2 φ x)) (ψ x) = ∑ c, ∑ a, G c a x :=
    fun x => lagGrad_pointwise B d hℓ t φ ψ x
  have h2 : ∫ x : B.Pt, ∑ c, ∑ a, G c a x ∂μ = ∑ c, ∑ a, ∫ x : B.Pt, G c a x ∂μ := by
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => hint _ (hG c a)]
    exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun a _ => hint _ (hG c a)
  refine (integral_congr_ae (Eventually.of_forall h1)).trans (h2.trans ?_)
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
  exact (integral_sub (hint _ (hc3 (B.momentumS hℓ t φ ψ a c) a))
    (hint _ (hc4 (B.momentumS hℓ t φ ψ a c) a))).trans
      (sub_eq_zero.2 (hd (B.momentumS hℓ t φ ψ a c) a))

/-- The time derivative of a function of `(z, ξ + s J z)` at the time `s = 0`. -/
private theorem fderiv_moved {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ℓ : ℝ × Z × W → ℝ} (hℓ : Differentiable ℝ ℓ) (t : ℝ)
    {J : Z → W} (hℓ' : Differentiable ℝ fun p : ℝ × Z × W => ℓ (t, p.2.1, p.2.2 + p.1 • J p.2.1))
    (z : Z) (ξ : W) :
    fderiv ℝ (fun p : ℝ × Z × W => ℓ (t, p.2.1, p.2.2 + p.1 • J p.2.1)) (0, z, ξ) (1, 0) =
      fderiv ℝ ℓ (t, z, ξ) (0, 0, J z) := by
  have h5 : HasDerivAt (fun s : ℝ => ℓ (t, z, ξ + s • J z))
      (fderiv ℝ (fun p : ℝ × Z × W => ℓ (t, p.2.1, p.2.2 + p.1 • J p.2.1)) (0, z, ξ) (1, 0)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (s, z, ξ)) ((1, 0) : ℝ × (Z × W)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (z, ξ))
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hℓ' (0, z, ξ)).hasFDerivAt h2
    exact h3
  have h1 : HasDerivAt (fun s : ℝ => ξ + s • J z) (J z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (J z)).const_add ξ
  have h6 : HasDerivAt (fun s : ℝ => (t, z, ξ + s • J z)) ((0, 0, J z) : ℝ × Z × W) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk ((hasDerivAt_const (0 : ℝ) z).prodMk h1)
  have h7 : HasFDerivAt ℓ (fderiv ℝ ℓ (t, z, ξ)) (t, z, ξ + (0 : ℝ) • J z) := by
    rw [zero_smul, add_zero]
    exact (hℓ _).hasFDerivAt
  exact h5.unique (h7.comp_hasDerivAt (0 : ℝ) h6)

/-- The derivative of the functional on smooth functions. The motion of the function is seen as a
motion of the Lagrangian. -/
private theorem fderiv_lagEnergy_toJet (μ : Measure B.Pt) [IsFiniteMeasure μ]
    {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) (t : ℝ) (φ ψ : Smth S (Eu N)) :
    fderiv ℝ (B.lagEnergy μ fun z => ℓ (t, z)) (B.toJet (Eu N) φ) (B.toJet (Eu N) ψ) =
      ∫ x : B.Pt, fderiv ℝ ℓ (B.lagPoint t φ x) (0, 0, B.jet1 ψ x) ∂μ := by
  have hE : ContDiff ℝ ∞ (B.lagEnergy μ fun z => ℓ (t, z)) :=
    (B.contDiff_lagEnergy μ hℓ).comp (contDiff_const.prodMk contDiff_id)
  let J : Eu B.N → Jet1 B.N (Eu N) := lagGradExtension B (B.jet1S ψ)
  have hJ : ContDiff ℝ ∞ J := contDiff_lagGradExtension B _
  let ℓ' : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ := fun p => ℓ (t, p.2.1, p.2.2 + p.1 • J p.2.1)
  have hℓ' : ContDiff ℝ ∞ ℓ' := hℓ.comp (contDiff_const.prodMk
    (contDiff_snd.fst.prodMk (contDiff_snd.snd.add (contDiff_fst.smul (hJ.comp contDiff_snd.fst)))))
  have h1 := B.hasDerivAt_lagEnergy μ hℓ' 0 (B.toJet (Eu N) φ)
  have hline : ∀ s : ℝ, B.lagEnergy μ (fun z => ℓ' (s, z)) (B.toJet (Eu N) φ) =
      B.lagEnergy μ (fun z => ℓ (t, z)) (B.toJet (Eu N) φ + s • B.toJet (Eu N) ψ) := by
    intro s
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h2 : B.jet1At (B.toJet (Eu N) φ + s • B.toJet (Eu N) ψ) x =
        B.jet1At (B.toJet (Eu N) φ) x + s • B.jet1At (B.toJet (Eu N) ψ) x := by
      unfold jet1At jetAt
      rw [map_add, map_smul, map_add, map_smul]
      rfl
    change ℓ (t, B.e.1 x, B.jet1At (B.toJet (Eu N) φ) x + s • J (B.e.1 x)) = ℓ (t, B.e.1 x, _)
    rw [h2, B.jet1At_toJet ψ x]
    congr 5
    exact lagGradExtension_apply B (B.jet1S ψ) x
  simp only [hline] at h1
  have h3 : HasDerivAt (fun s : ℝ => B.toJet (Eu N) φ + s • B.toJet (Eu N) ψ)
      (B.toJet (Eu N) ψ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (B.toJet (Eu N) ψ)).const_add
      (B.toJet (Eu N) φ)
  have h4 : HasFDerivAt (B.lagEnergy μ fun z => ℓ (t, z))
      (fderiv ℝ (B.lagEnergy μ fun z => ℓ (t, z)) (B.toJet (Eu N) φ))
      (B.toJet (Eu N) φ + (0 : ℝ) • B.toJet (Eu N) ψ) := by
    rw [zero_smul, add_zero]
    exact (hE.differentiable (by simp) _).hasFDerivAt
  have h9 := h4.comp_hasDerivAt (0 : ℝ) h3
  have h10 : HasDerivAt (fun s : ℝ => B.lagEnergy μ (fun z => ℓ (t, z))
      (B.toJet (Eu N) φ + s • B.toJet (Eu N) ψ)) _ 0 := h9
  rw [h10.unique h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change fderiv ℝ ℓ' (0, B.e.1 x, B.jet1At (B.toJet (Eu N) φ) x) (1, 0) =
    fderiv ℝ ℓ (t, B.e.1 x, B.jet1 φ x) (0, 0, B.jet1 ψ x)
  rw [B.jet1At_toJet φ x]
  have h8 : J (B.e.1 x) = B.jet1 ψ x := lagGradExtension_apply B (B.jet1S ψ) x
  exact (fderiv_moved (hℓ.differentiable (by simp)) t (hℓ'.differentiable (by simp)) (B.e.1 x)
    (B.jet1 φ x)).trans (congrArg (fun w => fderiv ℝ ℓ (t, B.e.1 x, B.jet1 φ x) (0, 0, w)) h8)

/-- **The gradient of a functional with a smooth Lagrangian.** Let `μ` be a finite measure on `S`
for which the fields `X_a` have a smooth divergence. The derivative in `u` of the functional with
the Lagrangian `ℓ (t, ·)` is the pairing with `H (t, u)`, where `H` is a smooth map into the space
of gradients that is bounded and Lipschitz on bounded sets. -/
theorem exists_lagGrad (μ : Measure B.Pt) [IsFiniteMeasure μ] {d : Smth S (Fin B.N → ℝ)}
    (hd : B.IsDivergence μ d) {ℓ : ℝ × Eu B.N × Jet1 B.N (Eu N) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) :
    ∃ H : ℝ × B.JetSpace (Eu N) → B.GradSpace (Eu N), ContDiff ℝ ∞ H ∧
      (∀ R : ℝ, BLip H (closedBall 0 R)) ∧
      ∀ t u v, fderiv ℝ (B.lagEnergy μ fun z => ℓ (t, z)) u v = B.pairing μ (H (t, u)) v := by
  obtain ⟨H, hH, hHL, hHv⟩ :=
    exists_lagGrad_of_jet_expression B (contDiff_lagGradExpression B d hℓ)
  refine ⟨H, hH, hHL, fun t u v => ?_⟩
  have hE : ContDiff ℝ ∞ (B.lagEnergy μ fun z => ℓ (t, z)) :=
    (B.contDiff_lagEnergy μ hℓ).comp (contDiff_const.prodMk contDiff_id)
  have h1 : Continuous fun p : B.JetSpace (Eu N) × B.JetSpace (Eu N) =>
      fderiv ℝ (B.lagEnergy μ fun z => ℓ (t, z)) p.1 p.2 :=
    ((hE.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  have h2 : Continuous fun p : B.JetSpace (Eu N) × B.JetSpace (Eu N) =>
      B.pairing μ (H (t, p.1)) p.2 :=
    ((B.pairing μ).continuous.comp
      (hH.continuous.comp (continuous_const.prodMk continuous_fst))).clm_apply continuous_snd
  have h3 : DenseRange (Prod.map (B.toJet (Eu N)) (B.toJet (Eu N))) :=
    B.denseRange_toJet.prodMap B.denseRange_toJet
  refine congrFun (h3.equalizer h1 h2 (funext fun q => ?_)) (u, v)
  obtain ⟨φ, ψ⟩ := q
  change fderiv ℝ (B.lagEnergy μ fun z => ℓ (t, z)) (B.toJet (Eu N) φ) (B.toJet (Eu N) ψ) =
    B.pairing μ (H (t, B.toJet (Eu N) φ)) (B.toJet (Eu N) ψ)
  rw [fderiv_lagEnergy_toJet B μ hℓ, integral_lagGrad B μ hd hℓ, B.pairing_apply]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change inner ℝ (lagGradExpression B d ℓ (t, B.e.1 x, B.jet2 φ x)) (ψ x) =
    inner ℝ (B.gradAt (H (t, B.toJet (Eu N) φ)) x) (B.jet1At (B.toJet (Eu N) ψ) x).1
  rw [hHv, B.jetAt_toJet φ x, B.jet1At_toJet ψ x]
  rfl

end Ambient

end DistinctAreas
