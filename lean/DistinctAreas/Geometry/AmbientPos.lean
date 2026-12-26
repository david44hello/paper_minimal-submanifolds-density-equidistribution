/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.Ambient

/-!
# Existence of the embedding data, and positivity of the field of a metric

Every closed manifold `M` has an embedding in a Euclidean space `ℝ^N` with a smooth retraction of a
neighbourhood and a cut-off function. For these data and a Riemannian metric `g` the field of
bilinear forms of `g` on `ℝ^N` is uniformly positive: `c |v|² ≤ g_z (v, v)` with one constant
`c > 0` for all points `z`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open Metric

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- For a compact subset `K` of an open set `O` there is a smooth cut-off function with compact
support in `O` and values in the unit interval that is `1` on a neighbourhood of `K`. -/
private theorem ambient_exists_cutoff {N : ℕ} {K O : Set (Eu N)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (χ : Eu N → ℝ) (O₁ : Set (Eu N)),
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ O ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsOpen O₁ ∧
      K ⊆ O₁ ∧
      ∀ z ∈ O₁, χ z = 1 := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨L₂, hL₂, hLL₂, hL₂O⟩ := exists_compact_between hL hO hLO
  obtain ⟨χ, hχsmooth, hχrange, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_interior : IsOpen (interior L₂)) hL.isClosed hLL₂
  have hsupport : tsupport χ ⊆ L₂ := by
    change closure (Function.support χ) ⊆ L₂
    rw [hχsupport]
    exact closure_minimal interior_subset hL₂.isClosed
  have hχcompact : HasCompactSupport χ :=
    hL₂.of_isClosed_subset isClosed_closure hsupport
  refine ⟨χ, interior L, hχsmooth, hχcompact,
    hsupport.trans hL₂O, ?_, isOpen_interior, hKL, ?_⟩
  · intro z
    exact hχrange (mem_range_self (f := χ) z)
  · intro z hz
    exact (hχone z).mp (interior_subset hz)

variable (M) in
/-- Every closed manifold has an embedding with a retraction and a cut-off function. -/
theorem nonempty_ambient : Nonempty (Ambient M) := by
  obtain ⟨N, e, O, ρ, hO, heO, hρ, hretract⟩ :=
    exists_embedding_retraction M
  have hK : IsCompact (range e.1) :=
    isCompact_range e.2.1.continuous
  obtain ⟨χ, O₁, hχsmooth, hχcompact, hχsupport, hχrange,
      hO₁, heO₁, hχone⟩ :=
    ambient_exists_cutoff hK hO heO
  exact ⟨{
    N := N
    e := e
    O := O
    ρ := ρ
    χ := χ
    O₁ := O₁
    isOpen := hO
    smooth := hρ
    retract := hretract
    cutoff_smooth := hχsmooth
    cutoff_compact := hχcompact
    cutoff_support := hχsupport
    cutoff_range := hχrange
    isOpen_one := hO₁
    range_subset := heO₁
    cutoff_one := hχone
  }⟩

/-- A nonzero vector divided by its norm lies on the unit sphere. -/
private theorem ambient_normalized_mem_sphere {N : ℕ} {v : Eu N}
    (hv : v ≠ 0) :
    (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : Eu N) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

/-- The value `b (v, v)` is `|v|²` times the value at the unit vector `v / |v|`. -/
private theorem ambient_bilinear_norm_rescale {N : ℕ}
    (b : Eu N →L[ℝ] Eu N →L[ℝ] ℝ) {v : Eu N} (hv : v ≠ 0) :
    b v v =
      ‖v‖ ^ 2 * b ((‖v‖⁻¹ : ℝ) • v) ((‖v‖⁻¹ : ℝ) • v) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hrescale : ‖v‖ • ((‖v‖⁻¹ : ℝ) • v) = v := by
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  calc
    b v v =
        b (‖v‖ • ((‖v‖⁻¹ : ℝ) • v))
          (‖v‖ • ((‖v‖⁻¹ : ℝ) • v)) := by
      rw [hrescale]
    _ = ‖v‖ ^ 2 *
        b ((‖v‖⁻¹ : ℝ) • v) ((‖v‖⁻¹ : ℝ) • v) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring

/-- Compactness upgrades pointwise positivity to a uniform quadratic lower bound.
The empty product case also covers a zero-dimensional vector space. -/
private theorem ambient_compact_bilinear_lower_bound
    {X : Type*} [TopologicalSpace X] {N : ℕ}
    (K : Set X) (hK : IsCompact K)
    (b : X → Eu N →L[ℝ] Eu N →L[ℝ] ℝ)
    (hcont : ContinuousOn
      (fun p : X × Eu N => b p.1 p.2 p.2)
      (K ×ˢ Metric.sphere (0 : Eu N) 1))
    (hpos : ∀ z ∈ K, ∀ v : Eu N, v ≠ 0 → 0 < b z v v) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ K, ∀ v : Eu N, c * ‖v‖ ^ 2 ≤ b z v v := by
  classical
  let T : Set (X × Eu N) := K ×ˢ Metric.sphere (0 : Eu N) 1
  have hT : IsCompact T := hK.prod (isCompact_sphere (0 : Eu N) 1)
  by_cases hne : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hT.exists_isMinOn hne hcont
    have hp_norm : ‖p.2‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
    have hp_ne : p.2 ≠ 0 := by
      intro hp_zero
      simp [hp_zero] at hp_norm
    refine ⟨b p.1 p.2 p.2, hpos p.1 hp.1 p.2 hp_ne, ?_⟩
    intro z hz v
    by_cases hv : v = 0
    · simp [hv]
    · let w : Eu N := (‖v‖⁻¹ : ℝ) • v
      have hw : w ∈ Metric.sphere (0 : Eu N) 1 :=
        ambient_normalized_mem_sphere hv
      have hzw : (z, w) ∈ T := ⟨hz, hw⟩
      have hm : b p.1 p.2 p.2 ≤ b z w w := by
        exact hmin hzw
      calc
        b p.1 p.2 p.2 * ‖v‖ ^ 2 ≤ b z w w * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hm (sq_nonneg ‖v‖)
        _ = ‖v‖ ^ 2 * b z w w := mul_comm _ _
        _ = b z v v := (ambient_bilinear_norm_rescale (b z) hv).symm
  · refine ⟨1, zero_lt_one, ?_⟩
    intro z hz v
    have hv : v = 0 := by
      by_contra hv
      apply hne
      exact ⟨(z, (‖v‖⁻¹ : ℝ) • v), hz,
        ambient_normalized_mem_sphere hv⟩
    simp [hv]

/-- The bilinear form `g (dρ v, dρ w) + ⟨dq v, dq w⟩` of a metric, without the cut-off function. -/
private noncomputable def ambientCore (A : Ambient M)
    (g : SymTensor n M) (z : Eu A.N) :
    Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ :=
  BForm.bil (A.pulled g z) + BForm.bil (A.pulledNormal z)

/-- The formula for the form without the cut-off function. -/
private theorem ambientCore_apply (A : Ambient M) (g : SymTensor n M)
    (z v w : Eu A.N) :
    ambientCore A g z v w =
      g.1 (A.ρ z) (A.dρ z v) (A.dρ z w) +
        inner ℝ (fderiv ℝ A.q z v) (fderiv ℝ A.q z w) := by
  change BForm.bil (A.pulled g z) v w +
    BForm.bil (A.pulledNormal z) v w = _
  rw [A.bil_pulled, A.bil_pulledNormal]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the decomposition into the retracted and normal parts. -/
private theorem ambient_q_fderiv (A : Ambient M) {z : Eu A.N}
    (hz : z ∈ A.O) (v : Eu A.N) :
    fderiv ℝ A.q z v =
      v - (by
        exact mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (A.ρ z)
          (A.dρ z v) : Eu A.N) := by
  have hρ : MDifferentiableAt (𝓡 A.N) (𝓡 n) A.ρ z :=
    (A.smooth.contMDiffAt (A.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (A.ρ z) :=
    A.e.2.1.contMDiffAt.mdifferentiableAt (by simp)
  let D : Eu n →L[ℝ] Eu A.N :=
    mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (A.ρ z)
  have hid : HasMFDerivAt (𝓡 A.N) (𝓡 A.N)
      (fun y : Eu A.N => y) z (ContinuousLinearMap.id ℝ (Eu A.N)) := by
    exact hasMFDerivAt_id z
  have hq : HasMFDerivAt (𝓡 A.N) (𝓡 A.N) A.q z
      (ContinuousLinearMap.id ℝ (Eu A.N) - D.comp (A.dρ z)) := by
    exact hid.sub (he.hasMFDerivAt.comp z hρ.hasMFDerivAt)
  have hqv := congrArg (fun L : Eu A.N →L[ℝ] Eu A.N => L v) hq.mfderiv
  have hqf :
      mfderiv (𝓡 A.N) (𝓡 A.N) A.q z = fderiv ℝ A.q z := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hqf] at hqv
  exact hqv

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of the tangential quadratic term, evaluated in the tangent bundle. -/
private theorem ambient_pulled_continuous (A : Ambient M) (g : SymTensor n M) :
    ContinuousOn
      (fun p : Eu A.N × Eu A.N =>
        g.1 (A.ρ p.1) (A.dρ p.1 p.2) (A.dρ p.1 p.2))
      (A.O ×ˢ (univ : Set (Eu A.N))) := by
  have hmodel : Continuous
      (fun r : Eu A.N × Eu A.N =>
        (Bundle.TotalSpace.mk' (Eu A.N) r.1 r.2 :
          TangentBundle (𝓡 A.N) (Eu A.N))) := by
    let e : TangentBundle (𝓡 A.N) (Eu A.N) ≃ₜ Eu A.N × Eu A.N := by
      apply tangentBundleModelSpaceHomeomorph
    exact e.symm.continuous
  intro p hp
  have hρ : ContMDiffAt (𝓡 A.N) (𝓡 n) ∞ A.ρ p.1 :=
    A.smooth.contMDiffAt (A.isOpen.mem_nhds hp.1)
  have hT : ContinuousAt
      (tangentMap (𝓡 A.N) (𝓡 n) A.ρ)
      (Bundle.TotalSpace.mk' (Eu A.N) p.1 p.2) := by
    exact hρ.continuousAt_tangentMap (by simp)
  have hV : ContinuousAt
      (fun r : Eu A.N × Eu A.N =>
        Bundle.TotalSpace.mk' (Eu n)
          (E := fun x : M => TangentSpace (𝓡 n) x)
          (A.ρ r.1) (A.dρ r.1 r.2)) p := by
    exact hT.comp
      (f := fun r : Eu A.N × Eu A.N =>
        (Bundle.TotalSpace.mk' (Eu A.N) r.1 r.2 :
          TangentBundle (𝓡 A.N) (Eu A.N)))
      hmodel.continuousAt
  have hB : ContinuousAt
      (fun r : Eu A.N × Eu A.N =>
        Bundle.TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
          (E := fun x : M =>
            TangentSpace (𝓡 n) x →L[ℝ]
              TangentSpace (𝓡 n) x →L[ℝ] ℝ)
          (A.ρ r.1) (g.1 (A.ρ r.1))) p := by
    exact g.1.contMDiff.continuous.continuousAt.comp
      (hρ.continuousAt.comp continuousAt_fst)
  have hvalue :=
    hB.clm_bundle_apply₂ (F₁ := Eu n) (F₂ := Eu n) (F₃ := ℝ) hV hV
  exact
    ((Bundle.Trivial.homeomorphProd M ℝ).continuous.snd.continuousAt.comp
      hvalue).continuousWithinAt

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of the uncut quadratic form on the retraction neighbourhood. -/
private theorem ambientCore_continuous (A : Ambient M) (g : SymTensor n M) :
    ContinuousOn
      (fun p : Eu A.N × Eu A.N => ambientCore A g p.1 p.2 p.2)
      (A.O ×ˢ (univ : Set (Eu A.N))) := by
  have hnormal : ContinuousOn
      (fun p : Eu A.N × Eu A.N =>
        inner ℝ (fderiv ℝ A.q p.1 p.2) (fderiv ℝ A.q p.1 p.2))
      (A.O ×ˢ (univ : Set (Eu A.N))) := by
    intro p hp
    have hρ : ContMDiffAt (𝓡 A.N) (𝓡 n) ∞ A.ρ p.1 :=
      A.smooth.contMDiffAt (A.isOpen.mem_nhds hp.1)
    have hqM : ContMDiffAt (𝓡 A.N) (𝓡 A.N) ∞ A.q p.1 := by
      exact contMDiffAt_id.sub (A.e.2.1.contMDiffAt.comp p.1 hρ)
    have hq : ContDiffAt ℝ ∞ A.q p.1 :=
      contMDiffAt_iff_contDiffAt.mp hqM
    have hD : ContinuousAt (fderiv ℝ A.q) p.1 :=
      hq.continuousAt_fderiv (by simp)
    have hDv : ContinuousAt
        (fun r : Eu A.N × Eu A.N => fderiv ℝ A.q r.1 r.2) p :=
      (hD.comp continuousAt_fst).clm_apply continuousAt_snd
    exact (hDv.inner hDv).continuousWithinAt
  have hsum := (ambient_pulled_continuous A g).add hnormal
  apply hsum.congr
  intro p hp
  simpa only [Pi.add_apply] using
    (ambientCore_apply A g p.1 p.2 p.2)

set_option backward.isDefEq.respectTransparency false in
/-- The quadratic form without the cut-off function is continuous and positive definite on the
neighbourhood of `M`, for a Riemannian metric. -/
private theorem ambientCore_continuous_pos (A : Ambient M)
    {g : SymTensor n M} (hg : g ∈ Met n M) :
    ContinuousOn
      (fun p : Eu A.N × Eu A.N => ambientCore A g p.1 p.2 p.2)
      (A.O ×ˢ (univ : Set (Eu A.N))) ∧
    (∀ z ∈ A.O, ∀ v : Eu A.N, v ≠ 0 →
      0 < ambientCore A g z v v) := by
  constructor
  · exact ambientCore_continuous A g
  · intro z hz v hv
    rw [ambientCore_apply, real_inner_self_eq_norm_sq]
    by_cases hw : A.dρ z v = 0
    · have hqv : fderiv ℝ A.q z v = v := by
        let D : Eu n →L[ℝ] Eu A.N :=
          mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (A.ρ z)
        calc
          fderiv ℝ A.q z v = v - D (A.dρ z v) :=
            ambient_q_fderiv A hz v
          _ = v := by
            rw [hw, map_zero, sub_zero]
      have hgzero :
          g.1 (A.ρ z) (A.dρ z v) (A.dρ z v) = 0 := by
        let b : Eu n →L[ℝ] Eu n →L[ℝ] ℝ := g.1 (A.ρ z)
        change b (A.dρ z v) (A.dρ z v) = 0
        simp only [hw, map_zero]
      rw [hgzero, hqv, zero_add]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
    · exact add_pos_of_pos_of_nonneg
        (hg (A.ρ z) (A.dρ z v) hw) (sq_nonneg _)

/-- The field of a Riemannian metric is uniformly positive. -/
theorem Ambient.exists_metric_pos (A : Ambient M) {g : SymTensor n M} (hg : g ∈ Met n M) :
    ∃ c : ℝ, 0 < c ∧ ∀ z v : Eu A.N, c * ‖v‖ ^ 2 ≤ BForm.bil (A.metric g z) v v := by
  obtain ⟨hcontinuous, hpositive⟩ := ambientCore_continuous_pos A hg
  have hK : IsCompact (tsupport A.χ) := A.cutoff_compact
  have hcontinuousK : ContinuousOn
      (fun p : Eu A.N × Eu A.N => ambientCore A g p.1 p.2 p.2)
      (tsupport A.χ ×ˢ Metric.sphere (0 : Eu A.N) 1) :=
    hcontinuous.mono (by
      rintro ⟨z, v⟩ ⟨hz, hv⟩
      exact ⟨A.cutoff_support hz, mem_univ v⟩)
  obtain ⟨c₁, hc₁, hbound⟩ :=
    ambient_compact_bilinear_lower_bound (tsupport A.χ) hK
      (ambientCore A g) hcontinuousK
      (fun z hz v hv => hpositive z (A.cutoff_support hz) v hv)
  refine ⟨min c₁ 1, lt_min hc₁ zero_lt_one, ?_⟩
  intro z v
  rw [A.bil_metric, ← ambientCore_apply A g z v v,
    real_inner_self_eq_norm_sq]
  have hunit : min c₁ 1 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right c₁ 1) (sq_nonneg ‖v‖)
  by_cases hz : z ∈ tsupport A.χ
  · have hcore : min c₁ 1 * ‖v‖ ^ 2 ≤ ambientCore A g z v v :=
      (mul_le_mul_of_nonneg_right
        (min_le_left c₁ 1) (sq_nonneg ‖v‖)).trans (hbound z hz v)
    have hχ_nonneg : 0 ≤ A.χ z := (A.cutoff_range z).1
    have hχ_le : A.χ z ≤ 1 := (A.cutoff_range z).2
    have hfirst := mul_le_mul_of_nonneg_left hcore hχ_nonneg
    have hsecond :=
      mul_le_mul_of_nonneg_left hunit (sub_nonneg.mpr hχ_le)
    calc
      min c₁ 1 * ‖v‖ ^ 2 =
          A.χ z * (min c₁ 1 * ‖v‖ ^ 2) +
            (1 - A.χ z) * (min c₁ 1 * ‖v‖ ^ 2) := by
        ring
      _ ≤ A.χ z * ambientCore A g z v v +
          (1 - A.χ z) * ‖v‖ ^ 2 :=
        add_le_add hfirst hsecond
  · have hχ_zero : A.χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simpa only [hχ_zero, zero_mul, sub_zero, one_mul, zero_add] using hunit

end DistinctAreas
