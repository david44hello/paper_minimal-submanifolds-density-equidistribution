/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Paper.WidthStatements
public import DistinctAreas.Main.Families

/-!
# Continuous tensors are limits of smooth tensors

The traces of a continuous symmetric 2-tensor on all tangent planes are uniform limits of the traces
of smooth symmetric 2-tensors. Near a point a continuous tensor is close to the form with constant
coefficients in a chart, and a partition of unity gives a smooth tensor that is close everywhere as
a quadratic form. The trace of `G⁻¹ H` is a sum of values of the quadratic form of `H`, so the
traces are close as well.
-/

@[expose] public section

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter Bundle

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

namespace Density

/-! ### Traces and quadratic forms -/

/-- The quadratic form of the Gram matrix of vectors. -/
theorem dotProduct_gram {ι : Type} [Fintype ι] (b : Bil n) (v : ι → Eu n) (a : ι → ℝ) :
    a ⬝ᵥ (Matrix.of fun i j => b (v i) (v j)) *ᵥ a =
      b (∑ i, a i • v i) (∑ i, a i • v i) := by
  simp only [map_sum, map_smul, sum_apply, _root_.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If the quadratic form of `H` is at most `η` times the one of the positive form `G`, then the
trace of `G⁻¹ H` is at most `η` times the dimension. -/
theorem abs_trace_inv_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] {G H : Matrix ι ι ℝ} {η : ℝ}
    (hG : G.PosSemidef) (hdet : IsUnit G.det)
    (h : ∀ a : ι → ℝ, |a ⬝ᵥ H *ᵥ a| ≤ η * (a ⬝ᵥ G *ᵥ a)) :
    |(G⁻¹ * H).trace| ≤ η * Fintype.card ι := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hG.inv
  have key : ∀ K : Matrix ι ι ℝ, (G⁻¹ * K).trace = ∑ i, v i ⬝ᵥ K *ᵥ v i := by
    intro K
    rw [hv, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, star_trivial, dotProduct_comm,
      Matrix.dotProduct_mulVec]
  have h1 : ∑ i, v i ⬝ᵥ G *ᵥ v i = Fintype.card ι := by
    rw [← key, Matrix.nonsing_inv_mul _ hdet, Matrix.trace_one]
  rw [key, ← h1, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h (v i))

/-- The dimension of a tangent plane is at most `n`. -/
theorem finrank_dir_le (P : Plane n M) : Module.finrank ℝ P.dir ≤ n := by
  have h1 : FiniteDimensional ℝ (TangentSpace (𝓡 n) P.pt) :=
    inferInstanceAs (FiniteDimensional ℝ (Eu n))
  exact (Submodule.finrank_le P.dir).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))

/-- The quadratic form of a metric is not negative. -/
theorem form_nonneg {g : SymTensor n M} (hg : g ∈ Met n M) (x : M) (v : Eu n) :
    0 ≤ form g x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero]
  · exact (hg x v hv).le

/-- The Gram matrix of a metric on a tangent plane is positive. -/
theorem posSemidef_planeGram {g : SymTensor n M} (hg : g ∈ Met n M) (P : Plane n M) :
    (planeGram g P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · ext i j
    exact g.2 P.pt _ _
  · rw [star_trivial]
    refine le_of_le_of_eq ?_ (dotProduct_gram (form g P.pt)
      (fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) a).symm
    exact form_nonneg hg P.pt _

/-- If two tensors are close as quadratic forms, then their traces are close. -/
theorem abs_trace_sub_le {g : SymTensor n M} (hg : g ∈ Met n M) (k : ContinuousTensor M)
    (l : SymTensor n M) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x), |k.form x v v - l.1 x v v| ≤ η * g.1 x v v)
    (P : Plane n M) : |k.trace g P - planeTrace g l P| ≤ η * n := by
  let w : Fin (Module.finrank ℝ P.dir) → Eu n :=
    fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)
  let b : Bil n := k.form P.pt
  let c : Bil n := form l P.pt
  have h1 : k.trace g P - planeTrace g l P = ((planeGram g P)⁻¹ *
      ((Matrix.of fun i j => b (w i) (w j)) - Matrix.of fun i j => c (w i) (w j))).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
    rfl
  rw [h1]
  refine (abs_trace_inv_mul_le (η := η) (posSemidef_planeGram hg P)
    (isUnit_planeGram_det hg P) fun a => ?_).trans ?_
  · rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_gram, dotProduct_gram]
    refine (h P.pt _).trans_eq ?_
    exact congrArg (η * ·) (dotProduct_gram (form g P.pt) w a).symm
  · rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast finrank_dir_le P) hη

/-! ### Approximation of the quadratic forms -/

/-- The bundle of bilinear forms on the tangent spaces. -/
abbrev BilFiber (M : ClosedManifold n) (x : M) : Type :=
  TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ

/-- Two bilinear forms with close coefficients are close as quadratic forms. -/
theorem abs_apply_sub_le {b c : Bil n} {δ : ℝ} (h : dist b c ≤ δ) (v : Eu n) :
    |b v v - c v v| ≤ δ * ‖v‖ ^ 2 := by
  rw [dist_eq_norm] at h
  have h1 := (b - c).le_opNorm₂ v v
  rw [Real.norm_eq_abs, mul_assoc, ← sq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

set_option synthInstance.maxHeartbeats 400000 in
/-- The bilinear form near `p` with constant coefficients in the chart at `p`. -/
noncomputable def constSection (p : M) (b : Bil n) (x : M) : BilFiber M x :=
  (trivializationAt (Bil n) (BilFiber M) p).symm x b

set_option synthInstance.maxHeartbeats 400000 in
theorem mem_baseSet {p x : M} (hx : x ∈ (chartAt (Eu n) p).source) :
    x ∈ (trivializationAt (Bil n) (BilFiber M) p).baseSet := by
  simp only [hom_trivializationAt_baseSet]
  simpa using hx

set_option synthInstance.maxHeartbeats 400000 in
theorem trivialization_constSection {p x : M} (hx : x ∈ (chartAt (Eu n) p).source) (b : Bil n) :
    (trivializationAt (Bil n) (BilFiber M) p ⟨x, constSection p b x⟩).2 = b := by
  rw [constSection, Trivialization.apply_mk_symm _ (mem_baseSet hx)]

/-- The section with constant coefficients in a chart, evaluated on the vectors of the chart. -/
theorem constSection_apply {p x : M} (hx : x ∈ (chartAt (Eu n) p).source) (b : Bil n)
    (v w : Eu n) :
    constSection p b x (chartD p (chartAt (Eu n) p x) v) (chartD p (chartAt (Eu n) p x) w) =
      b v w := by
  have h1 := (trivialization_eq p x hx (constSection p b x)).symm.trans
    (trivialization_constSection hx b)
  exact congrArg (fun c : Bil n => c v w) h1

set_option synthInstance.maxHeartbeats 400000 in
/-- The section with constant coefficients in a chart is smooth on the chart. -/
theorem contMDiffOn_constSection (p : M) (b : Bil n) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Bil n)) ∞
      (fun x : M => TotalSpace.mk' (Bil n) (E := BilFiber M) x (constSection p b x))
      (chartAt (Eu n) p).source := by
  refine ((trivializationAt (Bil n) (BilFiber M) p).contMDiffOn_section_iff
    (chartAt (Eu n) p).open_source fun x hx => mem_baseSet hx).2 ?_
  exact contMDiffOn_const.congr fun x hx => trivialization_constSection hx b

set_option synthInstance.maxHeartbeats 400000 in
/-- The coefficients of a continuous section in the chart at `p` are continuous at `p`. -/
theorem tendsto_coeff (s : ∀ x : M, BilFiber M x) (p : M)
    (hs : ContinuousAt (fun x : M => TotalSpace.mk' (Bil n) (E := BilFiber M) x (s x)) p) :
    Tendsto (fun x : M => pull (chartD p (chartAt (Eu n) p x)) (s x)) (𝓝 p) (𝓝 (s p)) := by
  have h1 := (FiberBundle.continuousAt_section (Bil n) (E := BilFiber M) p).1 hs
  have h2 : pull (chartD p (chartAt (Eu n) p p)) (s p) = s p := by rw [chartD_self]; rfl
  have h3 : (fun x : M => (trivializationAt (Bil n) (BilFiber M) p ⟨x, s x⟩).2) =ᶠ[𝓝 p]
      fun x : M => pull (chartD p (chartAt (Eu n) p x)) (s x) := by
    filter_upwards [(chartAt (Eu n) p).open_source.mem_nhds (mem_chart_source _ p)] with x hx
    exact trivialization_eq p x hx (s x)
  have h4 : ContinuousAt (fun x : M => pull (chartD p (chartAt (Eu n) p x)) (s x)) p :=
    h1.congr h3
  have h5 : Tendsto (fun x : M => pull (chartD p (chartAt (Eu n) p x)) (s x)) (𝓝 p)
    (𝓝 (pull (chartD p (chartAt (Eu n) p p)) (s p))) := h4
  rwa [h2] at h5

/-- Near a point a continuous tensor is close to a form with constant coefficients. -/
theorem eventually_near {g : SymTensor n M} (hg : g ∈ Met n M) (k : ContinuousTensor M) {η : ℝ}
    (hη : 0 < η) (p : M) : ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace (𝓡 n) x,
      |k.form x v v - constSection p (k.form p) x v v| ≤ η * g.1 x v v := by
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_le_coord hg p (isCompact_singleton (x := chartAt (Eu n) p p))
    (singleton_subset_iff.2 (mem_chart_target _ p))
  have hpos' : ∀ v : Eu n, δ * ‖v‖ ^ 2 ≤ form g p v v := fun v => by
    rw [← coord_self]; exact hpos _ rfl v
  have h1 := Metric.tendsto_nhds.1 (tendsto_coeff k.form p k.continuous.continuousAt)
    (η * (δ / 2)) (by positivity)
  have h2 := Metric.tendsto_nhds.1 (tendsto_coeff (fun x => g.1 x) p
    g.1.contMDiff.continuous.continuousAt) (δ / 2) (by positivity)
  filter_upwards [h1, h2, (chartAt (Eu n) p).open_source.mem_nhds (mem_chart_source _ p)]
    with x hk hg' hx v
  obtain ⟨w, rfl⟩ := (chartD_bijective p x hx).2 v
  have h3 := abs_apply_sub_le hk.le w
  have h4 := (abs_le.1 (abs_apply_sub_le hg'.le w)).1
  have h5 := hpos' w
  have h6 : δ / 2 * ‖w‖ ^ 2 ≤ form g x (chartD p (chartAt (Eu n) p x) w)
      (chartD p (chartAt (Eu n) p x) w) := by
    change -(δ / 2 * ‖w‖ ^ 2) ≤ form g x (chartD p (chartAt (Eu n) p x) w)
      (chartD p (chartAt (Eu n) p x) w) - form g p w w at h4
    linarith
  have h7 := constSection_apply hx (k.form p) w w
  have h8 := (h3.trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left h6 hη.le)
  exact (congrArg (fun r : ℝ => |k.form x (chartD p (chartAt (Eu n) p x) w)
    (chartD p (chartAt (Eu n) p x) w) - r|) h7).trans_le h8

set_option synthInstance.maxHeartbeats 400000 in
/-- **Smooth tensors are dense in the continuous tensors,** uniformly as quadratic forms. -/
theorem exists_symTensor_form_near {g : SymTensor n M} (hg : g ∈ Met n M) (k : ContinuousTensor M)
    {η : ℝ} (hη : 0 < η) : ∃ l : SymTensor n M, ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      |k.form x v v - l.1 x v v| ≤ η * g.1 x v v := by
  let t : ∀ x : M, Set (BilFiber M x) := fun x =>
    {b | (∀ v w, b v w = b w v) ∧ ∀ v, |k.form x v v - b v v| ≤ η * g.1 x v v}
  have ht : ∀ x, Convex ℝ (t x) := by
    rintro x b ⟨hb1, hb2⟩ c ⟨hc1, hc2⟩ α β hα hβ hαβ
    refine ⟨fun v w => ?_, fun v => ?_⟩
    · change α * b v w + β * c v w = α * b w v + β * c w v
      rw [hb1, hc1]
    · change |k.form x v v - (α * b v v + β * c v v)| ≤ _
      have h1 : k.form x v v - (α * b v v + β * c v v) =
          α * (k.form x v v - b v v) + β * (k.form x v v - c v v) := by
        linear_combination (-(k.form x v v)) * hαβ
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      calc α * |k.form x v v - b v v| + β * |k.form x v v - c v v|
          ≤ α * (η * g.1 x v v) + β * (η * g.1 x v v) := by gcongr <;> [exact hb2 v; exact hc2 v]
        _ = η * g.1 x v v := by rw [← add_mul, hαβ, one_mul]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := (⊤ : ℕ∞))
    (F_fiber := Bil n) (BilFiber M) t ht fun p => by
      have h1 := (chartAt (Eu n) p).open_source.mem_nhds (mem_chart_source _ p)
      refine ⟨_, inter_mem h1 (eventually_near hg k hη p), constSection p (k.form p),
        (contMDiffOn_constSection p _).mono inter_subset_left, ?_⟩
      rintro x ⟨hx, hx'⟩
      refine ⟨fun v w => ?_, hx'⟩
      obtain ⟨v, rfl⟩ := (chartD_bijective p x hx).2 v
      obtain ⟨w, rfl⟩ := (chartD_bijective p x hx).2 w
      exact (constSection_apply hx (k.form p) v w).trans
        ((k.symm p v w).trans (constSection_apply hx (k.form p) w v).symm)
  exact ⟨⟨s, fun x => (hs x).1⟩, fun x => (hs x).2⟩

/-- The trace of a smooth tensor is bounded on the space of planes. -/
theorem exists_abs_planeTrace_le {g : SymTensor n M} (hg : g ∈ Met n M) (l : SymTensor n M) :
    ∃ C, ∀ P : Plane n M, |planeTrace g l P| ≤ C := by
  obtain ⟨A⟩ := nonempty_ambient (M := M)
  obtain ⟨R, C, -, hC, hl⟩ := exists_planeTrace_kernel A hg (isUnit_planeGram_det hg)
  have hF : Continuous fun z : Eu A.N => ∑ i, ∑ j, |stdMat (A.tensor l z) j i| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_stdMat.comp (A.continuous_tensor l)).matrix_elem j i).abs
  obtain ⟨D, hD⟩ :=
    (isCompact_range A.e.2.1.continuous).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨|C| * D, fun P => ?_⟩
  have h1 := abs_trace_mul_le (H := stdMat (A.tensor l (A.e.1 P.pt)))
    fun i j => (hC P i j).trans (le_abs_self C)
  have h2 := (le_abs_self _).trans (hD (A.e.1 P.pt) (mem_range_self _))
  rw [hl]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))

end Density

/-- **Approximation by smooth tensors.** For every continuous symmetric 2-tensor `k` and `ε > 0`
there is a smooth one whose trace on every tangent plane differs from the trace of `k` by at most
`ε`. -/
theorem ContinuousTensor.exists_symTensor_near {g : SymTensor n M} (hg : g ∈ Met n M)
    (k : ContinuousTensor M) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : SymTensor n M, ∀ P : Plane n M, |k.trace g P - planeTrace g l P| ≤ ε := by
  have h1 : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨l, hl⟩ := Density.exists_symTensor_form_near hg k (div_pos hε h1)
  refine ⟨l, fun P => (Density.abs_trace_sub_le hg k l (div_pos hε h1).le hl P).trans ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ h1]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- The trace of a continuous tensor is a bounded continuous function on the space of planes. -/
theorem ContinuousTensor.continuous_trace {g : SymTensor n M} (hg : g ∈ Met n M)
    (k : ContinuousTensor M) : Continuous (k.trace g) ∧ ∃ C, ∀ P, |k.trace g P| ≤ C := by
  constructor
  · refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨l, hl⟩ := k.exists_symTensor_near hg (half_pos hε)
    refine ⟨planeTrace g l, continuous_planeTrace hg (isUnit_planeGram_det hg) l, fun P => hu ?_⟩
    rw [Real.dist_eq]
    exact (hl P).trans_lt (half_lt_self hε)
  · obtain ⟨l, hl⟩ := k.exists_symTensor_near hg one_pos
    obtain ⟨C, hC⟩ := Density.exists_abs_planeTrace_le hg l
    refine ⟨1 + C, fun P => ?_⟩
    have h1 := abs_add_le (k.trace g P - planeTrace g l P) (planeTrace g l P)
    rw [sub_add_cancel] at h1
    exact h1.trans (add_le_add (hl P) (hC P))

end DistinctAreas
