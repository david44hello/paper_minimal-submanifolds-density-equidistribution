/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Equidistribution.Exceptional
public import DistinctAreas.Equidistribution.Density
public import DistinctAreas.Width.Continuity
public import DistinctAreas.Surface.PlaneMap

/-!
# The trace defect as a function of the tensor

The trace defect is linear in the tensor, and it is small if the traces on all planes are small. The
traces of the members of a dense sequence of smooth tensors are dense in the traces of the
continuous tensors.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-! ### The trace is linear in the tensor -/

theorem planeTrace_add (g k l : SymTensor n M) (P : Plane n M) :
    planeTrace g (k + l) P = planeTrace g k P + planeTrace g l P := by
  have h : (gram (k + l) P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) =
      (gram k P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) +
        gram l P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt) := rfl
  rw [planeTrace, h, Matrix.mul_add, Matrix.trace_add]
  rfl

theorem planeTrace_smul (g : SymTensor n M) (c : ℝ) (k : SymTensor n M) (P : Plane n M) :
    planeTrace g (c • k) P = c * planeTrace g k P := by
  have h : (gram (c • k) P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) =
      c • gram k P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt) := rfl
  rw [planeTrace, h, Matrix.mul_smul, Matrix.trace_smul]
  rfl

/-- The trace of a linear combination of tensors is the linear combination of the traces. -/
theorem planeTrace_sum (g : SymTensor n M) {R : ℕ} (a : Fin R → ℝ) (k : Fin R → SymTensor n M)
    (P : Plane n M) :
    planeTrace g (∑ r, a r • k r) P = ∑ r, a r * planeTrace g (k r) P := by
  let T : SymTensor n M →ₗ[ℝ] ℝ :=
    { toFun := fun k => planeTrace g k P
      map_add' := fun k l => planeTrace_add g k l P
      map_smul' := fun c k => planeTrace_smul g c k P }
  change T (∑ r, a r • k r) = ∑ r, a r * T (k r)
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]

/-- The whole tangent space, as a plane, depends continuously on the point. -/
theorem continuous_topPlane : Continuous fun x : M => (⟨x, ⊤⟩ : Plane n M) := by
  have hi : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (id : M → M) x) := fun x => by
    rw [mfderiv_id]
    exact Function.injective_id
  refine (continuous_planeMap contMDiff_id hi).congr fun x => ?_
  have h : (mfderiv (𝓡 n) (𝓡 n) (id : M → M) x).range = ⊤ := by
    rw [mfderiv_id]
    exact LinearMap.range_id
  exact congrArg (fun W => (⟨x, W⟩ : Plane n M)) h

/-- The trace of a tensor on the tangent spaces is integrable for the volume. -/
theorem integrable_topTrace {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M) :
    Integrable (fun x : M => planeTrace g k ⟨x, ⊤⟩) (areaMeasure g M id) := by
  have : IsFiniteMeasure (areaMeasure g M id) :=
    ⟨(areaMeasure_univ_ne_top g M contMDiff_id).lt_top⟩
  exact ((continuous_planeTrace hg (isUnit_planeGram_det hg) k).comp
    continuous_topPlane).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- If two functions differ by at most `ε`, then their averages differ by at most `ε`. -/
private theorem abs_average_sub_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (hμ : 0 < μ.real univ) {ε : ℝ} (h : ∀ x, |u x - v x| ≤ ε) :
    |(∫ x, u x ∂μ) / μ.real univ - (∫ x, v x ∂μ) / μ.real univ| ≤ ε := by
  rw [← sub_div, ← integral_sub hu hv, abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
  exact norm_integral_le_of_norm_le_const (f := fun x => u x - v x) (C := ε)
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x))

/-! ### The trace defect -/

/-- The traces of a smooth tensor are uniformly close to the traces of a member of a dense sequence
of tensors. -/
theorem exists_dense_near_smooth {κ : ℕ → SymTensor n M} (hκ : DenseRange κ) {g : SymTensor n M}
    (hg : g ∈ Met n M) (k : SymTensor n M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ P : Plane n M, |planeTrace g k P - planeTrace g (κ i) P| ≤ ε := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hη : 0 < ε / (n + 1) := by positivity
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := ((mem_closure_iff_frequently.1 (hκ k)).and_eventually
    (Continuity.eventually_abs_sub_le hg k hη)).exists
  let L : ContinuousTensor M := ⟨fun x => k.1 x, k.2, k.1.contMDiff.continuous⟩
  refine ⟨i, fun P => ?_⟩
  have h1 : |planeTrace g k P - planeTrace g (κ i) P| ≤ ε / (n + 1) * n :=
    Density.abs_trace_sub_le hg L (κ i) hη.le
      (fun x v => (abs_sub_comm _ _).trans_le (hi x v)) P
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- The trace of a tensor on planes is uniformly close to the trace of a member of a dense sequence
of tensors. -/
theorem exists_dense_near {κ : ℕ → SymTensor n M} (hκ : DenseRange κ) {g : SymTensor n M}
    (hg : g ∈ Met n M) (k : ContinuousTensor M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ P : Plane n M, |k.trace g P - planeTrace g (κ i) P| ≤ ε := by
  obtain ⟨l, hl⟩ := k.exists_symTensor_near hg (half_pos hε)
  obtain ⟨i, hi⟩ := exists_dense_near_smooth hκ hg l (half_pos hε)
  refine ⟨i, fun P => (abs_sub_le _ (planeTrace g l P) _).trans ?_⟩
  linarith [hl P, hi P]

/-- The derivative of the mass is linear in the direction. -/
theorem massDerivative_sum {g : SymTensor n M} (hg : g ∈ Met n M) {V : Measure (Plane n M)}
    (hV : V univ ≠ ⊤) {R : ℕ} (a : Fin R → ℝ) (k : Fin R → SymTensor n M) :
    massDerivative g (∑ r, a r • k r) V = ∑ r, a r * massDerivative g (k r) V := by
  have : IsFiniteMeasure V := ⟨hV.lt_top⟩
  have h1 : ∀ P, planeTrace g (∑ r, a r • k r) P / 2 = ∑ r, a r * (planeTrace g (k r) P / 2) := by
    intro P
    rw [planeTrace_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by rw [mul_div_assoc]
  simp_rw [massDerivative, h1]
  rw [integral_finsetSum _ fun r _ =>
    ((integrable_planeTrace hg (isUnit_planeGram_det hg) (k r) V).div_const 2).const_mul (a r)]
  simp_rw [integral_const_mul]

/-- The mean trace is linear in the tensor. -/
theorem meanTrace_sum {g : SymTensor n M} (hg : g ∈ Met n M) {R : ℕ} (a : Fin R → ℝ)
    (k : Fin R → SymTensor n M) :
    meanTrace g (∑ r, a r • k r) = ∑ r, a r * meanTrace g (k r) := by
  simp_rw [meanTrace, planeTrace_sum]
  rw [integral_finsetSum _ fun r _ => (integrable_topTrace hg (k r)).const_mul (a r)]
  simp_rw [integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The trace defects for two tensors with close traces are close. -/
theorem abs_traceDefect_sub_le {g : SymTensor n M} (hg : g ∈ Met n M) (hn : 2 ≤ n)
    {V : Measure (Plane n M)} (hV : 0 < V univ) (hV' : V univ ≠ ⊤) {k l : SymTensor n M} {ε : ℝ}
    (h : ∀ P : Plane n M, |planeTrace g k P - planeTrace g l P| ≤ ε) :
    |traceDefect g k V - traceDefect g l V| ≤ 2 * ε := by
  have : IsFiniteMeasure V := ⟨hV'.lt_top⟩
  have : IsFiniteMeasure (areaMeasure g M id) :=
    ⟨(areaMeasure_univ_ne_top g M contMDiff_id).lt_top⟩
  have hint := fun k : SymTensor n M => integrable_planeTrace hg (isUnit_planeGram_det hg) k V
  have h1 := abs_average_sub_le (hint k) (hint l) (ENNReal.toReal_pos hV.ne' hV') h
  have h2 := abs_average_sub_le (integrable_topTrace hg k) (integrable_topTrace hg l)
    (totalVolume_pos hg) fun x => h ⟨x, ⊤⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h ⟨Classical.arbitrary M, ⊤⟩)
  have hmass : ∀ k : SymTensor n M,
      2 * massDerivative g k V / V.real univ = (∫ P, planeTrace g k P ∂V) / V.real univ := by
    intro k
    rw [massDerivative, integral_div]
    ring
  have hmean : ∀ k : SymTensor n M, meanTrace g k = (n - 1 : ℝ) / n *
      ((∫ x, planeTrace g k ⟨x, ⊤⟩ ∂(areaMeasure g M id)) / (areaMeasure g M id).real univ) := by
    intro k
    rw [meanTrace, totalVolume]
    ring
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 ≤ (n - 1 : ℝ) / n := div_nonneg (by linarith) (by linarith)
  have hc1 : (n - 1 : ℝ) / n ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h3 : |meanTrace g k - meanTrace g l| ≤ ε := by
    rw [hmean, hmean, ← mul_sub, abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h2
  rw [traceDefect, traceDefect, hmass, hmass, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

/-- The trace defects for one tensor are bounded. -/
theorem exists_bound_traceDefect {g : SymTensor n M} (hg : g ∈ Met n M) (hn : 2 ≤ n)
    (k : SymTensor n M) : ∃ C, ∀ V : Measure (Plane n M), 0 < V univ → V univ ≠ ⊤ →
      |traceDefect g k V| ≤ C := by
  obtain ⟨C, hC⟩ := Density.exists_abs_planeTrace_le hg k
  refine ⟨2 * C, fun V hV hV' => ?_⟩
  have hz : ∀ P : Plane n M, planeTrace g ((0 : ℝ) • k) P = 0 := fun P => by
    rw [planeTrace_smul, zero_mul]
  have h0 : traceDefect g ((0 : ℝ) • k) V = 0 := by
    simp only [traceDefect, massDerivative, meanTrace, hz, zero_div, integral_zero, mul_zero,
      sub_zero]
  have h1 := abs_traceDefect_sub_le hg hn hV hV' (k := k) (l := (0 : ℝ) • k) (ε := C) fun P => by
    rw [hz, sub_zero]
    exact hC P
  rwa [h0, sub_zero] at h1

end DistinctAreas
