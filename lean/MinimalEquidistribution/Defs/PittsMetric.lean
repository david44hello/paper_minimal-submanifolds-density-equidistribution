/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.AmbientPos

/-!
# Pitts' varifold metric on the plane bundle

We equip the bundle `Plane n M` of unoriented tangent planes of a closed smooth manifold `M` with
the canonical metric induced by an ambient Euclidean embedding, and define Pitts' flat-varifold
metric `pittsDist` (`\mathbf F`) on finite Borel measures on `Plane n M`.
-/

@[expose] public section

open scoped Topology
open MeasureTheory Set

namespace MinimalEquidistribution

open DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The embedding map `Plane n M → ℝ^N × End(ℝ^N)` associated to an ambient embedding `A`. -/
noncomputable def planeEmbed (A : Ambient M) (P : Plane n M) :
    Eu A.N × (Eu A.N →L[ℝ] Eu A.N) :=
  (A.e.1 P.pt, (A.e.image P).starProjection)

/-- The embedding map `planeEmbed A` is continuous for the topology of `Plane n M`. -/
theorem continuous_planeEmbed (A : Ambient M) : Continuous (planeEmbed A) := by
  have hle : (inferInstance : TopologicalSpace (Plane n M)) ≤
      TopologicalSpace.induced (planeEmbed A) inferInstance :=
    iInf_le_of_le A.N (iInf_le _ A.e)
  exact continuous_iff_le_induced.2 hle

/-- The distance between two tangent planes induced by an ambient Euclidean embedding `A`. -/
noncomputable def planeDist (A : Ambient M) (P Q : Plane n M) : ℝ :=
  embeddedPlaneDist A.e P Q


theorem planeDist_nonneg (A : Ambient M) (P Q : Plane n M) : 0 ≤ planeDist A P Q :=
  add_nonneg dist_nonneg dist_nonneg

theorem planeDist_self (A : Ambient M) (P : Plane n M) : planeDist A P P = 0 := by
  simp [planeDist, embeddedPlaneDist]

theorem planeDist_symm (A : Ambient M) (P Q : Plane n M) :
    planeDist A P Q = planeDist A Q P := by
  simp [planeDist, embeddedPlaneDist, dist_comm]

theorem planeDist_triangle (A : Ambient M) (P Q R : Plane n M) :
    planeDist A P R ≤ planeDist A P Q + planeDist A Q R := by
  unfold planeDist embeddedPlaneDist
  linarith [dist_triangle (A.e.1 P.pt) (A.e.1 Q.pt) (A.e.1 R.pt),
    dist_triangle ((A.e.image P).starProjection) ((A.e.image Q).starProjection)
      ((A.e.image R).starProjection)]

/-- The canonical ambient embedding chosen for a closed manifold `M`. -/
noncomputable def canonicalAmbient (M : ClosedManifold n) : Ambient M :=
  (nonempty_ambient M).some

/-- The canonical distance on `Plane n M`. -/
noncomputable abbrev planeDist0 (M : ClosedManifold n) (P Q : Plane n M) : ℝ :=
  planeDist (canonicalAmbient M) P Q

theorem continuous_planeDist (A : Ambient M) (P : Plane n M) :
    Continuous (fun Q : Plane n M => planeDist A P Q) := by
  have hc := continuous_planeEmbed A
  have h1 : Continuous fun Q : Plane n M => dist (A.e.1 P.pt) (A.e.1 Q.pt) :=
    continuous_const.dist (continuous_fst.comp hc)
  have h2 : Continuous fun Q : Plane n M =>
      dist ((A.e.image P).starProjection) ((A.e.image Q).starProjection) :=
    continuous_const.dist (continuous_snd.comp hc)
  exact h1.add h2

/-- A function `f : Plane n M → ℝ` that is `1`-Lipschitz for `planeDist A` is continuous. -/
theorem continuous_of_planeDist_lip {A : Ambient M} {f : Plane n M → ℝ}
    (hf : ∀ P Q, |f P - f Q| ≤ planeDist A P Q) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro P
  change Filter.Tendsto f (𝓝 P) (𝓝 (f P))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 : planeDist A P P = 0 := planeDist_self A P
  have hnhds : ∀ᶠ Q in 𝓝 P, planeDist A P Q < ε := by
    have hcont : ContinuousAt (fun Q : Plane n M => planeDist A P Q) P :=
      (continuous_planeDist A P).continuousAt
    rw [ContinuousAt, h0] at hcont
    exact hcont (Iio_mem_nhds hε)
  filter_upwards [hnhds] with Q hQ
  rw [Real.dist_eq, abs_sub_comm]
  exact (hf P Q).trans_lt hQ

/-- Admissible test functions for Pitts' varifold metric `\mathbf F`: bounded by `1` and
`1`-Lipschitz for `planeDist0 M`. -/
def IsPittsTest (M : ClosedManifold n) (f : Plane n M → ℝ) : Prop :=
  (∀ P, |f P| ≤ 1) ∧ ∀ P Q, |f P - f Q| ≤ planeDist0 M P Q

theorem IsPittsTest.continuous {f : Plane n M → ℝ} (hf : IsPittsTest M f) : Continuous f :=
  continuous_of_planeDist_lip hf.2

theorem IsPittsTest.integrable {f : Plane n M → ℝ} (hf : IsPittsTest M f)
    {V : Measure (Plane n M)} (hV : V univ ≠ ⊤) : Integrable f V := by
  have : IsFiniteMeasure V := ⟨lt_top_iff_ne_top.2 hV⟩
  exact Integrable.of_bound hf.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun P => by simpa [Real.norm_eq_abs] using hf.1 P)

theorem isPittsTest_zero : IsPittsTest M (fun _ => 0) :=
  ⟨fun _ => by simp, fun _ _ => by simpa using planeDist_nonneg (canonicalAmbient M) _ _⟩

/-- **Pitts' varifold metric** `\mathbf F(V, W)` on finite Borel measures on `Plane n M`. -/
noncomputable def pittsDist (V W : Measure (Plane n M)) : ℝ :=
  sSup {r : ℝ | ∃ f : Plane n M → ℝ, IsPittsTest M f ∧ r = |∫ P, f P ∂V - ∫ P, f P ∂W|}

/-- The Pitts distance `\mathbf F(V, K)` from a varifold `V` to a set `K` of varifolds. -/
noncomputable def pittsDistSet (V : Measure (Plane n M)) (K : Set (Measure (Plane n M))) : ℝ :=
  sInf (pittsDist V '' K)

theorem pittsDist_bddAbove {V W : Measure (Plane n M)} (hV : V univ ≠ ⊤) (hW : W univ ≠ ⊤) :
    BddAbove {r : ℝ | ∃ f : Plane n M → ℝ, IsPittsTest M f ∧ r = |∫ P, f P ∂V - ∫ P, f P ∂W|} := by
  have : IsFiniteMeasure V := ⟨lt_top_iff_ne_top.2 hV⟩
  have : IsFiniteMeasure W := ⟨lt_top_iff_ne_top.2 hW⟩
  refine ⟨V.real univ + W.real univ, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  have h1 : |∫ P, f P ∂V| ≤ V.real univ := by
    have := norm_integral_le_of_norm_le_const (μ := V) (f := f) (C := 1)
      (Filter.Eventually.of_forall fun P => by simpa [Real.norm_eq_abs] using hf.1 P)
    simpa [Real.norm_eq_abs, one_mul] using this
  have h2 : |∫ P, f P ∂W| ≤ W.real univ := by
    have := norm_integral_le_of_norm_le_const (μ := W) (f := f) (C := 1)
      (Filter.Eventually.of_forall fun P => by simpa [Real.norm_eq_abs] using hf.1 P)
    simpa [Real.norm_eq_abs, one_mul] using this
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem pittsDist_nonneg {V W : Measure (Plane n M)} (hV : V univ ≠ ⊤) (hW : W univ ≠ ⊤) :
    0 ≤ pittsDist V W := by
  refine le_csSup (pittsDist_bddAbove hV hW) ?_
  exact ⟨fun _ => 0, isPittsTest_zero, by simp⟩

theorem pittsDist_self (V : Measure (Plane n M)) : pittsDist V V = 0 := by
  have hS : {r : ℝ | ∃ f : Plane n M → ℝ, IsPittsTest M f ∧ r = |∫ P, f P ∂V - ∫ P, f P ∂V|} =
      {0} := by
    ext r
    simp only [sub_self, abs_zero, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun _ => 0, isPittsTest_zero, h⟩⟩
  rw [pittsDist, hS, csSup_singleton]

theorem pittsDist_symm (V W : Measure (Plane n M)) : pittsDist V W = pittsDist W V := by
  unfold pittsDist
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  constructor <;> rintro ⟨f, hf, rfl⟩ <;> exact ⟨f, hf, abs_sub_comm _ _⟩

theorem abs_integral_sub_le_pittsDist {V W : Measure (Plane n M)}
    (hV : V univ ≠ ⊤) (hW : W univ ≠ ⊤) {f : Plane n M → ℝ} (hf : IsPittsTest M f) :
    |∫ P, f P ∂V - ∫ P, f P ∂W| ≤ pittsDist V W :=
  le_csSup (pittsDist_bddAbove hV hW) ⟨f, hf, rfl⟩

theorem pittsDist_triangle {U V W : Measure (Plane n M)}
    (hU : U univ ≠ ⊤) (hV : V univ ≠ ⊤) (hW : W univ ≠ ⊤) :
    pittsDist U W ≤ pittsDist U V + pittsDist V W := by
  refine csSup_le ⟨0, fun _ => 0, isPittsTest_zero, by simp⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  calc |∫ P, f P ∂U - ∫ P, f P ∂W|
      ≤ |∫ P, f P ∂U - ∫ P, f P ∂V| + |∫ P, f P ∂V - ∫ P, f P ∂W| := abs_sub_le _ _ _
    _ ≤ pittsDist U V + pittsDist V W :=
        add_le_add (abs_integral_sub_le_pittsDist hU hV hf)
          (abs_integral_sub_le_pittsDist hV hW hf)

theorem pittsDist_le_add_mass {V W : Measure (Plane n M)}
    (hV : V univ ≠ ⊤) (hW : W univ ≠ ⊤) :
    pittsDist V W ≤ V.real univ + W.real univ := by
  refine csSup_le ⟨0, fun _ => 0, isPittsTest_zero, by simp⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  have : IsFiniteMeasure V := ⟨lt_top_iff_ne_top.2 hV⟩
  have : IsFiniteMeasure W := ⟨lt_top_iff_ne_top.2 hW⟩
  have h1 : |∫ P, f P ∂V| ≤ V.real univ := by
    have := norm_integral_le_of_norm_le_const (μ := V) (f := f) (C := 1)
      (Filter.Eventually.of_forall fun P => by simpa [Real.norm_eq_abs] using hf.1 P)
    simpa [Real.norm_eq_abs, one_mul] using this
  have h2 : |∫ P, f P ∂W| ≤ W.real univ := by
    have := norm_integral_le_of_norm_le_const (μ := W) (f := f) (C := 1)
      (Filter.Eventually.of_forall fun P => by simpa [Real.norm_eq_abs] using hf.1 P)
    simpa [Real.norm_eq_abs, one_mul] using this
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Cancelling a common finite part `U`: `\mathbf F(U + V, U + W) ≤ \|V\|(M) + \|W\|(M)`.
This is the core estimate behind equation `(5)` of the paper, `\mathbf F(|S|, |T|) ≤ \mathbf M(S - T)`. -/
theorem pittsDist_add_left_le {U V W : Measure (Plane n M)}
    (hU : U univ ≠ ⊤) (hV : V univ ≠ ⊤) (hW : W univ ≠ ⊤) :
    pittsDist (U + V) (U + W) ≤ V.real univ + W.real univ := by
  refine csSup_le ⟨0, fun _ => 0, isPittsTest_zero, by simp⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  have h1 : ∫ P, f P ∂(U + V) = (∫ P, f P ∂U) + ∫ P, f P ∂V :=
    integral_add_measure (hf.integrable hU) (hf.integrable hV)
  have h2 : ∫ P, f P ∂(U + W) = (∫ P, f P ∂U) + ∫ P, f P ∂W :=
    integral_add_measure (hf.integrable hU) (hf.integrable hW)
  rw [h1, h2, add_sub_add_left_eq_sub]
  exact (abs_integral_sub_le_pittsDist hV hW hf).trans (pittsDist_le_add_mass hV hW)

/-- Mass difference is bounded by Pitts' metric (testing against the constant function `1`). -/
theorem abs_mass_sub_le_pittsDist {V W : Measure (Plane n M)}
    (hV : V univ ≠ ⊤) (hW : W univ ≠ ⊤) :
    |V.real univ - W.real univ| ≤ pittsDist V W := by
  have h1 : IsPittsTest M (fun _ => 1) :=
    ⟨fun _ => by simp, fun P Q => by simpa using planeDist_nonneg (canonicalAmbient M) P Q⟩
  have h := abs_integral_sub_le_pittsDist hV hW h1
  simpa [integral_const, smul_eq_mul, mul_one] using h

end MinimalEquidistribution
