/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Width.Continuity
public import DistinctAreas.Width.Sums
public import DistinctAreas.Geometry.PlaneTrace

/-!
# Limits of varifolds that realize a width

The derivative of the mass is continuous in the metric, the direction and the varifold together, and
the varifolds that realize a width for converging metrics have a subsequence with a limit that
realizes the width of the limit metric.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

namespace Limits

/-! ### Symmetric projections -/

/-- The matrices of the orthogonal projections of `ℝ^N`. -/
def projections (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) := {Q | Q.transpose = Q ∧ Q * Q = Q}

/-- The entries of an orthogonal projection are at most one. -/
theorem abs_entry_le_one {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ projections N)
    (i j : Fin N) : |Q i j| ≤ 1 := by
  have h1 : Q i i = ∑ l, Q i l ^ 2 := by
    have h2 := congrFun (congrFun hQ.2 i) i
    rw [Matrix.mul_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : Q l i = Q i l := congrFun (congrFun hQ.1 i) l
    rw [h3, sq]
  have h4 : ∀ l, Q i l ^ 2 ≤ Q i i := fun l => by
    rw [h1]
    exact Finset.single_le_sum (f := fun l => Q i l ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
  have h5 := h4 i
  have h6 := h4 j
  have h7 : Q i i ≤ 1 := by nlinarith
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-- The set of the orthogonal projections is compact. -/
theorem isCompact_projections (N : ℕ) : IsCompact (projections N) := by
  have h1 : IsCompact (univ.pi fun _ : Fin N => univ.pi fun _ : Fin N => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsClosed (projections N) :=
    (isClosed_eq (continuous_id.matrix_transpose) continuous_id).inter
      (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id)
  exact h1.of_isClosed_subset h2 fun Q hQ i _ j _ => abs_le.1 (abs_entry_le_one hQ i j)

/-- The matrix of the orthogonal projection onto a subspace. -/
theorem linMat_mem_projections {N : ℕ} (W : Submodule ℝ (Eu N)) :
    linMat W.starProjection ∈ projections N := by
  refine ⟨linMat_starProjection_transpose W, ?_⟩
  refine (linMat_mul_colMat W.starProjection
    fun j : Fin N => W.starProjection (EuclideanSpace.single j 1)).trans ?_
  change _ = colMat fun j : Fin N => W.starProjection (EuclideanSpace.single j 1)
  congr 1
  funext j
  exact Submodule.starProjection_eq_self_iff.2 (W.starProjection_apply_mem _)

/-- For a positive form `K` and an orthogonal projection `Q` the matrix `Q K Q + (1 - Q)` is
invertible. -/
theorem det_ne_zero {N : ℕ} {K : BForm (Eu N)} (hK : ∀ v : Eu N, v ≠ 0 → 0 < BForm.bil K v v)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ projections N) :
    (Q * stdMat K * Q + (1 - Q)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have e1 : Q * (Q * stdMat K * Q + (1 - Q)) = Q * stdMat K * Q := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hQ.2, sub_self, add_zero,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ.2]
  have e2 : (Q * stdMat K * Q).mulVec v = 0 := by
    rw [← e1, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
  let w : Unit → Eu N := fun _ => WithLp.toLp 2 (Q.mulVec v)
  have e3 : colMat w = Q * Matrix.replicateCol Unit v := by
    ext i j
    simp [colMat, w, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have e4 : (colMat w).transpose * stdMat K * colMat w = 0 := by
    have e5 : (Q * stdMat K * Q) * Matrix.replicateCol Unit v = 0 := by
      ext i j
      have := congrFun e2 i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    calc (colMat w).transpose * stdMat K * colMat w
        = (Matrix.replicateCol Unit v).transpose *
            ((Q * stdMat K * Q) * Matrix.replicateCol Unit v) := by
          rw [e3, Matrix.transpose_mul, hQ.1]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [e5, Matrix.mul_zero]
  have e6 : BForm.bil K (w ()) (w ()) = 0 := by
    have := congrFun (congrFun (e4.symm.trans (colMat_gram K w)) ()) ()
    exact this.symm
  have e7 : w () = 0 := by
    by_contra h
    exact (hK _ h).ne' e6
  have e8 : Q.mulVec v = 0 := by
    have := congrArg WithLp.ofLp e7
    simpa [w] using this
  apply hv
  have e9 : (Q * stdMat K * Q + (1 - Q)).mulVec v = v := by
    rw [Matrix.add_mulVec, e2, zero_add, Matrix.sub_mulVec, Matrix.one_mulVec, e8, sub_zero]
  rw [← e9, hv0]

variable {n : ℕ} {M : ClosedManifold n}

/-! ### The trace on a plane as a function of the metric, the direction and the plane -/

/-- The trace of the tensor `k` for the metric `g` at the point `z` of `ℝ^N` on the image of the
projection `Q`. -/
noncomputable def traceField (A : Ambient M) (g k : SymTensor n M)
    (p : Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) : ℝ :=
  (((p.2 * stdMat (A.metric g p.1) * p.2 + (1 - p.2))⁻¹ - (1 - p.2)) *
    stdMat (A.tensor k p.1)).trace

/-- The point of `ℝ^N` and the projection that belong to a tangent plane. -/
noncomputable def planePoint (A : Ambient M) (P : Plane n M) :
    Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ :=
  (A.e.1 P.pt, linMat (A.e.image P).starProjection)

/-- The trace on a tangent plane is the value of the field. -/
theorem planeTrace_eq (A : Ambient M) {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M)
    (P : Plane n M) : planeTrace g k P = traceField A g k (planePoint A P) := by
  have hgram : (colMat (planeFrame A P)).transpose * stdMat (A.metric g (A.e.1 P.pt)) *
      colMat (planeFrame A P) = planeGram g P := by
    rw [colMat_gram]
    ext i j
    exact A.bil_metric_de g P.pt _ _
  have hsymm : (stdMat (A.metric g (A.e.1 P.pt))).transpose = stdMat (A.metric g (A.e.1 P.pt)) := by
    ext i j
    exact A.bil_metric_symm g _ _ _
  obtain ⟨X, hX⟩ := exists_colMat_mul A P
  have hQB : linMat (A.e.image P).starProjection * colMat (planeFrame A P) =
      colMat (planeFrame A P) := by
    rw [linMat_mul_colMat]
    congr 1
    funext i
    exact Submodule.starProjection_eq_self_iff.2 (planeFrame_mem A P i)
  obtain ⟨R, hR1, hR2, -⟩ := exists_trace_kernel hQB hX (linMat_starProjection_transpose _) hsymm
    (by rw [hgram]; exact isUnit_planeGram_det hg P)
  have h1 := Matrix.inv_eq_right_inv hR2
  have h2 : traceField A g k (planePoint A P) =
      (R * stdMat (A.tensor k (A.e.1 P.pt))).trace := by
    unfold traceField planePoint
    dsimp only
    rw [h1, add_sub_cancel_right]
  rw [h2, ← hR1, hgram, colMat_gram]
  unfold planeTrace
  congr 2
  ext i j
  exact (A.bil_tensor_de k P.pt _ _).symm

/-- The points that belong to tangent planes lie in a compact set. -/
theorem planePoint_mem (A : Ambient M) (P : Plane n M) :
    planePoint A P ∈ range A.e.1 ×ˢ projections A.N :=
  ⟨mem_range_self _, linMat_mem_projections _⟩

/-- Along smooth paths of metrics and directions the field is continuous in the time, the point and
the projection together. -/
theorem continuousOn_traceField (A : Ambient M) {γ κ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ)
    (hκ : IsSmoothPath κ) :
    ContinuousOn (Function.uncurry fun t => traceField A (γ t) (κ t))
      ({t | γ t ∈ Met n M} ×ˢ (range A.e.1 ×ˢ projections A.N)) := by
  have hQ : Continuous fun p : ℝ × Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ => p.2.2 :=
    continuous_snd.snd
  have hz : Continuous fun p : ℝ × Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hT : Continuous fun p : ℝ × Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ =>
      stdMat (A.tensor (κ p.1) p.2.1) :=
    continuous_stdMat.comp ((A.contDiff_tensor hκ).continuous.comp hz)
  have hG : Continuous fun p : ℝ × Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ =>
      stdMat (A.metric (γ p.1) p.2.1) :=
    continuous_stdMat.comp (((A.contDiff_tensor hγ).continuous.comp hz).add
      (A.contDiff_normal.continuous.comp continuous_snd.fst))
  have hQ1 : Continuous fun p : ℝ × Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ =>
      (1 : Matrix (Fin A.N) (Fin A.N) ℝ) - p.2.2 := continuous_const.sub hQ
  have hS : Continuous fun p : ℝ × Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ =>
      p.2.2 * stdMat (A.metric (γ p.1) p.2.1) * p.2.2 + (1 - p.2.2) :=
    ((hQ.matrix_mul hG).matrix_mul hQ).add hQ1
  have hne : ∀ p ∈ {t | γ t ∈ Met n M} ×ˢ (range A.e.1 ×ˢ projections A.N),
      (p.2.2 * stdMat (A.metric (γ p.1) p.2.1) * p.2.2 + (1 - p.2.2)).det ≠ 0 := by
    rintro ⟨t, z, Q⟩ ⟨ht, -, hQm⟩
    obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos ht
    refine det_ne_zero (fun v hv => ?_) hQm
    have h1 := norm_pos_iff.2 hv
    exact lt_of_lt_of_le (by positivity) (hpos z v)
  have hinv : ContinuousOn (fun p : ℝ × Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ =>
      (p.2.2 * stdMat (A.metric (γ p.1) p.2.1) * p.2.2 + (1 - p.2.2))⁻¹)
      ({t | γ t ∈ Met n M} ×ˢ (range A.e.1 ×ˢ projections A.N)) := by
    have h1 := (hS.matrix_det.continuousOn.inv₀ hne).smul hS.matrix_adjugate.continuousOn
    refine h1.congr fun p _ => ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  have hprod : ContinuousOn (fun p : ℝ × Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ =>
      ((p.2.2 * stdMat (A.metric (γ p.1) p.2.1) * p.2.2 + (1 - p.2.2))⁻¹ - (1 - p.2.2)) *
        stdMat (A.tensor (κ p.1) p.2.1))
      ({t | γ t ∈ Met n M} ×ˢ (range A.e.1 ×ˢ projections A.N)) :=
    (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      ((hinv.sub hQ1.continuousOn).prodMk hT.continuousOn)
  exact (continuous_id.matrix_trace).comp_continuousOn hprod

/-- **The traces converge uniformly** on the space of planes along a subsequence, if the metrics and
the directions converge. The limit is bounded. -/
theorem exists_uniform_planeTrace {s k : ℕ → SymTensor n M} {g k₀ : SymTensor n M}
    (hsM : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g))
    (hk : Tendsto k atTop (𝓝 k₀)) :
    ∃ φ : ℕ → ℕ, (∀ j, j ≤ φ j) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, ∀ P : Plane n M,
        |planeTrace (s (φ j)) (k (φ j)) P - planeTrace g k₀ P| ≤ ε) ∧
      ∃ C : ℝ, ∀ P : Plane n M, |planeTrace g k₀ P| ≤ C := by
  obtain ⟨A⟩ := nonempty_ambient (M := M)
  obtain ⟨ν₁, hν₁⟩ := exists_smoothPath hs
  obtain ⟨ν₂, hν₂⟩ := exists_smoothPath hk
  let φ : ℕ → ℕ := fun j => max j (max (ν₁ j) (ν₂ j))
  obtain ⟨γ, hγ, hγj, hγ0⟩ := hν₁ φ fun j => (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨κ, hκ, hκj, hκ0⟩ := hν₂ φ fun j => (le_max_right _ _).trans (le_max_right _ _)
  have hcont := continuousOn_traceField A hγ hκ
  have hcomp : IsCompact (range A.e.1 ×ˢ projections A.N) :=
    (isCompact_range A.e.2.1.continuous).prod (isCompact_projections _)
  have h0 : (0 : ℝ) ∈ {t | γ t ∈ Met n M} := by
    change γ 0 ∈ Met n M
    rw [hγ0]
    exact hg
  have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝[{t | γ t ∈ Met n M}] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun j => ?_⟩
    change γ _ ∈ Met n M
    rw [hγj]
    exact hsM _
  refine ⟨φ, fun j => le_max_left _ _, fun ε hε => ?_, ?_⟩
  · obtain ⟨v, hv, hvε⟩ := hcomp.mem_uniformity_of_prod hcont h0 (Metric.dist_mem_uniformity hε)
    filter_upwards [hpow hv] with j hj P
    have h1 := hvε _ hj _ (planePoint_mem A P)
    simp only [hγj, hκj, hγ0, hκ0, mem_ofPred_eq] at h1
    rw [planeTrace_eq A (hsM _), planeTrace_eq A hg, ← Real.dist_eq]
    exact h1.le
  · have h1 : ContinuousOn (traceField A g k₀) (range A.e.1 ×ˢ projections A.N) := by
      have h2 := hcont.comp (f := fun p => ((0 : ℝ), p))
        (s := range A.e.1 ×ˢ projections A.N) (by fun_prop) fun p hp => ⟨h0, hp⟩
      refine h2.congr fun p _ => ?_
      simp only [Function.comp_apply, Function.uncurry_apply_pair, hγ0, hκ0]
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn h1
    refine ⟨C, fun P => ?_⟩
    rw [planeTrace_eq A hg, ← Real.norm_eq_abs]
    exact hC _ (planePoint_mem A P)

end Limits

variable {n : ℕ} {M : ClosedManifold n}

/-- The masses of converging varifolds converge. -/
theorem VarifoldTendsto.tendsto_mass {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (h : VarifoldTendsto V W) : Tendsto (fun j => (V j).real univ) atTop (𝓝 (W.real univ)) := by
  have h1 := h (BoundedContinuousFunction.const _ 1)
  simpa using h1

namespace Limits

/-- If functions converge uniformly to zero and the masses of measures converge, the integrals
converge to zero. -/
theorem tendsto_integral_zero {X : Type} [MeasurableSpace X] {V : ℕ → Measure X}
    (hV : ∀ j, V j univ ≠ ⊤) {f : ℕ → X → ℝ}
    (hf : ∀ ε > 0, ∀ᶠ j in atTop, ∀ x, |f j x| ≤ ε) {m : ℝ}
    (hm : Tendsto (fun j => (V j).real univ) atTop (𝓝 m)) :
    Tendsto (fun j => ∫ x, f j x ∂V j) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm0 : 0 < |m| + 1 := by positivity
  have h1 : ∀ᶠ j in atTop, (V j).real univ < |m| + 1 :=
    hm.eventually_lt_const ((le_abs_self m).trans_lt (lt_add_one _))
  filter_upwards [h1, hf (ε / (2 * (|m| + 1))) (by positivity)] with j hj hfj
  have :IsFiniteMeasure (V j) := ⟨(hV j).lt_top⟩
  have h2 : ‖∫ x, f j x ∂V j‖ ≤ ε / (2 * (|m| + 1)) * (V j).real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall hfj)
  rw [dist_zero_right]
  refine h2.trans_lt ?_
  calc ε / (2 * (|m| + 1)) * (V j).real univ ≤ ε / (2 * (|m| + 1)) * (|m| + 1) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end Limits

/-- **The derivative of the mass is continuous** in the metric, the direction and the varifold. -/
theorem VarifoldTendsto.tendsto_massDerivative {V : ℕ → Measure (Plane n M)}
    {W : Measure (Plane n M)} (h : VarifoldTendsto V W) (hV : ∀ j, V j univ ≠ ⊤) (_ : W univ ≠ ⊤)
    {s k : ℕ → SymTensor n M} {g k₀ : SymTensor n M} (hsM : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M)
    (hs : Tendsto s atTop (𝓝 g)) (hk : Tendsto k atTop (𝓝 k₀)) :
    Tendsto (fun j => massDerivative (s j) (k j) (V j)) atTop (𝓝 (massDerivative g k₀ W)) := by
  refine tendsto_of_subseq_tendsto fun ν hν => ?_
  obtain ⟨φ, hφ, hunif, C, hC⟩ :=
    Limits.exists_uniform_planeTrace (fun j => hsM (ν j)) hg (hs.comp hν) (hk.comp hν)
  refine ⟨φ, ?_⟩
  have hφt : Tendsto (fun j => ν (φ j)) atTop atTop :=
    hν.comp (tendsto_atTop_mono hφ tendsto_id)
  have hcont : Continuous fun P : Plane n M => planeTrace g k₀ P / 2 :=
    (continuous_planeTrace hg (isUnit_planeGram_det hg) k₀).div_const 2
  let F : BoundedContinuousFunction (Plane n M) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (C / 2) fun P => by
      rw [norm_div, Real.norm_eq_abs, Real.norm_two]
      linarith [hC P]
  have h1 : Tendsto (fun j => ∫ P, planeTrace g k₀ P / 2 ∂V (ν (φ j))) atTop
      (𝓝 (massDerivative g k₀ W)) := (h F).comp hφt
  have h2 := Limits.tendsto_integral_zero (V := fun j => V (ν (φ j))) (fun j => hV _)
    (f := fun j P => planeTrace (s (ν (φ j))) (k (ν (φ j))) P / 2 - planeTrace g k₀ P / 2)
    (fun ε hε => by
      filter_upwards [hunif ε hε] with j hj P
      have h3 := hj P
      simp only [Function.comp_apply] at h3
      rw [← sub_div, abs_div, abs_two]
      linarith [abs_nonneg (planeTrace (s (ν (φ j))) (k (ν (φ j))) P - planeTrace g k₀ P)])
    (h.tendsto_mass.comp hφt)
  have h4 := h2.add h1
  rw [zero_add] at h4
  refine h4.congr fun j => ?_
  have :IsFiniteMeasure (V (ν (φ j))) := ⟨(hV _).lt_top⟩
  rw [integral_sub
    ((integrable_planeTrace (hsM _) (isUnit_planeGram_det (hsM _)) _ _).div_const 2)
    ((integrable_planeTrace hg (isUnit_planeGram_det hg) _ _).div_const 2), sub_add_cancel]
  rfl

variable {p : ℕ} {B : SymTensor n M → Set (Measure (Plane n M))}

/-- Every width that is realized by a class is finite and positive. -/
theorem RealizesWidth.width_pos (hB : RealizesWidth p B) (hn : 2 ≤ n) {g : SymTensor n M}
    (hg : g ∈ Met n M) : 0 < width g p ∧ width g p ≠ ⊤ := by
  obtain ⟨N, V, hN, hV, hw⟩ := hB.realized g hg
  have h1 := fun a => mass_pos_of_mem_stationaryClass hg (by omega) (hB.mem g hg _ (hV a))
  rw [hw]
  refine ⟨(h1 ⟨0, hN⟩).1.trans_le ?_, ENNReal.sum_ne_top.2 fun a _ => (h1 a).2⟩
  exact Finset.single_le_sum (f := fun a => V a univ) (fun _ _ => zero_le) (Finset.mem_univ _)

/-- The set `T_p(g)` is not empty, and its elements belong to `S_{n-1}(g)`. -/
theorem RealizesWidth.realizers_nonempty (hB : RealizesWidth p B) (hn : 2 ≤ n) {g : SymTensor n M}
    (hg : g ∈ Met n M) : (realizers B p g).Nonempty ∧
      ∀ V ∈ realizers B p g, V ∈ stationaryClass g (n - 1) := by
  constructor
  · obtain ⟨N, V, hN, hV, hw⟩ := hB.realized g hg
    exact ⟨∑ a, V a, ⟨N, V, hN, hV, rfl⟩, by rw [Measure.finsetSum_apply, hw]⟩
  · rintro V ⟨⟨N, W, hN, hW, rfl⟩, -⟩
    exact sum_mem_stationaryClass hg (by omega) hN fun a => hB.mem g hg _ (hW a)

namespace Limits

/-- The mass of a multiple of a varifold. -/
theorem nsmul_univ (q : ℕ) (W : Measure (Plane n M)) : (q • W) univ = q * W univ := by
  simp

/-- A finite sum of converging sequences of finite varifolds converges. -/
theorem varifoldTendsto_sum {N : ℕ} {V : ℕ → Fin N → Measure (Plane n M)}
    {W : Fin N → Measure (Plane n M)} (hV : ∀ j a, V j a univ ≠ ⊤) (hW : ∀ a, W a univ ≠ ⊤)
    (h : ∀ a, VarifoldTendsto (fun j => V j a) (W a)) :
    VarifoldTendsto (fun j => ∑ a, V j a) (∑ a, W a) := by
  intro f
  have h1 : ∀ {U : Fin N → Measure (Plane n M)}, (∀ a, U a univ ≠ ⊤) →
      ∫ P, f P ∂(∑ a, U a) = ∑ a, ∫ P, f P ∂U a := by
    intro U hU
    refine integral_finsetSum_measure fun a _ => ?_
    have :IsFiniteMeasure (U a) := ⟨(hU a).lt_top⟩
    exact f.integrable _
  rw [h1 hW]
  simp only [h1 (hV _)]
  exact tendsto_finsetSum _ fun a _ => h a f

/-- **The masses of the elements of the class have a positive lower bound** for metrics that
converge to a metric. -/
theorem exists_mass_lower (hB : RealizesWidth p B) (hn : 2 ≤ n) {s : ℕ → SymTensor n M}
    {g : SymTensor n M} (hsM : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M)
    (hs : Tendsto s atTop (𝓝 g)) :
    ∃ m₀ > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ U ∈ B (s j), m₀ ≤ U.real univ := by
  by_contra! hcon
  choose j hj U hU hlt using fun i : ℕ => hcon (1 / ((i : ℝ) + 1)) (by positivity) i
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨φ, W, q, hφ, hq, hW, hlim⟩ := hB.compact (fun i => s (j i)) g (fun i => hsM _) hg
    (hs.comp hjt) U 1 fun i => ⟨hU i, (hlt i).le.trans (by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])⟩
  have h1 : Tendsto (fun i => (U (φ i)).real univ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => (hlt (φ i)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h2 := tendsto_nhds_unique h1 hlim.tendsto_mass
  have h3 := mass_pos_of_mem_stationaryClass hg (by omega) (hB.mem g hg W hW)
  have h4 : 0 < (q • W).real univ := by
    rw [measureReal_def, nsmul_univ, ENNReal.toReal_mul]
    exact mul_pos (by simpa using Nat.lt_of_lt_of_le one_pos hq) (ENNReal.toReal_pos h3.1.ne' h3.2)
  exact h4.ne h2

/-- The number of summands is bounded, so along a subsequence the realizers are sums of the same
number of elements of the class. -/
theorem exists_const_number (hB : RealizesWidth p B) (hn : 2 ≤ n) {s : ℕ → SymTensor n M}
    {g : SymTensor n M} (hsM : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g))
    {V : ℕ → Measure (Plane n M)} (hV : ∀ j, V j ∈ realizers B p (s j)) {Λ : ℝ}
    (hΛ : ∀ j, (V j).real univ ≤ Λ) :
    ∃ (N : ℕ) (φ : ℕ → ℕ), 1 ≤ N ∧ StrictMono φ ∧ ∀ j, ∃ W : Fin N → Measure (Plane n M),
      (∀ a, W a ∈ B (s (φ j))) ∧ V (φ j) = ∑ a, W a := by
  obtain ⟨m₀, hm₀, j₀, hlow⟩ := exists_mass_lower hB hn hsM hg hs
  let Q : ℕ → ℕ → Prop := fun N j => 1 ≤ N ∧ ∃ W : Fin N → Measure (Plane n M),
    (∀ a, W a ∈ B (s j)) ∧ V j = ∑ a, W a
  have hex : ∀ j, ∃ N, Q N j := fun j => by
    obtain ⟨⟨N, W, hN, hW, hVW⟩, -⟩ := hV j
    exact ⟨N, hN, W, hW, hVW⟩
  have hbd : ∀ j ≥ j₀, ∀ N, Q N j → N ≤ ⌊Λ / m₀⌋₊ := by
    rintro j hj N ⟨-, W, hW, hVW⟩
    refine Nat.le_floor ((le_div_iff₀ hm₀).2 (le_trans ?_ (hΛ j)))
    have h1 : (V j).real univ = ∑ a, (W a).real univ := by
      rw [hVW, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum fun a _ =>
        (mass_pos_of_mem_stationaryClass (hsM j) (by omega) (hB.mem _ (hsM j) _ (hW a))).2]
      rfl
    rw [h1]
    calc (N : ℝ) * m₀ = ∑ _a : Fin N, m₀ := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => hlow j hj _ (hW a)
  obtain ⟨N, hN⟩ : ∃ N, ∃ᶠ j in atTop, Q N j := by
    by_contra! hcon
    have h1 : ∀ᶠ j in atTop, ∀ N ∈ Finset.range (⌊Λ / m₀⌋₊ + 1), ¬ Q N j :=
      (eventually_all_finset _).2 fun N _ => hcon N
    obtain ⟨j, hj, hj0⟩ := (h1.and (eventually_ge_atTop j₀)).exists
    obtain ⟨N, hN⟩ := hex j
    exact hj N (Finset.mem_range.2 (Nat.lt_succ_of_le (hbd j hj0 N hN))) hN
  obtain ⟨φ, hφ, hQ⟩ := extraction_of_frequently_atTop hN
  exact ⟨N, φ, (hQ 0).1, hφ, fun j => (hQ j).2⟩

/-- A sum of multiples of elements of the class is a sum of elements of the class. -/
theorem exists_flat_sum {g : SymTensor n M} {N : ℕ} (hN : 1 ≤ N) {q : Fin N → ℕ}
    (hq : ∀ a, 1 ≤ q a) {U : Fin N → Measure (Plane n M)} (hU : ∀ a, U a ∈ B g) :
    ∃ (K : ℕ) (W : Fin K → Measure (Plane n M)), 1 ≤ K ∧ (∀ a, W a ∈ B g) ∧
      ∑ a, q a • U a = ∑ a, W a := by
  let e : (Σ a : Fin N, Fin (q a)) ≃ Fin (∑ a, q a) := finSigmaFinEquiv
  refine ⟨∑ a, q a, fun x => U (e.symm x).1, ?_, fun x => hU _, ?_⟩
  · exact (hq ⟨0, hN⟩).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  · rw [e.symm.sum_comp (fun y : Σ a : Fin N, Fin (q a) => U y.1), Fintype.sum_sigma]
    simp

end Limits

/-- **The property (T).** Elements of `T_p(s j)` for metrics `s j → g` have a subsequence that
converges to an element of `T_p(g)`. -/
theorem RealizesWidth.exists_tendsto (hB : RealizesWidth p B) (hn : 2 ≤ n) {s : ℕ → SymTensor n M}
    {g : SymTensor n M} (hsM : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g))
    {V : ℕ → Measure (Plane n M)} (hV : ∀ j, V j ∈ realizers B p (s j)) :
    ∃ (φ : ℕ → ℕ) (W : Measure (Plane n M)), StrictMono φ ∧ W ∈ realizers B p g ∧
      VarifoldTendsto (fun j => V (φ j)) W := by
  have hwg := (hB.width_pos hn hg).2
  have hmass : Tendsto (fun j => (V j).real univ) atTop (𝓝 (width g p).toReal) := by
    have h1 := (ENNReal.tendsto_toReal hwg).comp (tendsto_width hsM hg hs hwg)
    refine h1.congr fun j => ?_
    rw [Function.comp_apply, measureReal_def, (hV j).2]
  obtain ⟨Λ, hΛ⟩ := hmass.bddAbove_range
  obtain ⟨N, φ₀, hN, hφ₀, hW⟩ := Limits.exists_const_number hB hn hsM hg hs hV
    fun j => hΛ (mem_range_self j)
  choose W hWB hVW using hW
  have hfin : ∀ j a, W j a univ ≠ ⊤ := fun j a =>
    (mass_pos_of_mem_stationaryClass (hsM _) (by omega) (hB.mem _ (hsM _) _ (hWB j a))).2
  have hle : ∀ j a, (W j a).real univ ≤ Λ := by
    intro j a
    refine le_trans ?_ (hΛ (mem_range_self (φ₀ j)))
    have h1 : W j a univ ≤ V (φ₀ j) univ := by
      rw [hVW, Measure.finsetSum_apply]
      exact Finset.single_le_sum (f := fun a => W j a univ) (fun _ _ => zero_le)
        (Finset.mem_univ a)
    refine ENNReal.toReal_mono ?_ h1
    rw [(hV _).2]
    exact (hB.width_pos hn (hsM _)).2
  obtain ⟨φ, hφ, hlim⟩ := exists_common_subseq
    (fun (a : Fin N) (φ : ℕ → ℕ) => ∃ (U : Measure (Plane n M)) (q : ℕ), 1 ≤ q ∧ U ∈ B g ∧
      VarifoldTendsto (fun j => W (φ j) a) (q • U))
    (fun a φ ψ hψ ⟨U, q, hq, hU, h⟩ => ⟨U, q, hq, hU, fun f => (h f).comp hψ.tendsto_atTop⟩)
    (fun a φ hφ => by
      obtain ⟨ψ, U, q, hψ, hq, hU, h⟩ := hB.compact (fun j => s (φ₀ (φ j))) g (fun j => hsM _) hg
        (hs.comp (hφ₀.comp hφ).tendsto_atTop) (fun j => W (φ j) a) Λ
        fun j => ⟨hWB _ _, hle _ _⟩
      exact ⟨ψ, hψ, U, q, hq, hU, h⟩)
  choose U q hq hU hUlim using hlim
  have hUfin : ∀ a, (q a • U a) univ ≠ ⊤ := fun a => by
    rw [Limits.nsmul_univ]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (mass_pos_of_mem_stationaryClass hg (by omega) (hB.mem _ hg _ (hU a))).2
  have hconv : VarifoldTendsto (fun j => V (φ₀ (φ j))) (∑ a, q a • U a) := by
    simp only [hVW]
    exact Limits.varifoldTendsto_sum (fun j a => hfin _ _) hUfin hUlim
  refine ⟨φ₀ ∘ φ, ∑ a, q a • U a, hφ₀.comp hφ, ⟨?_, ?_⟩, hconv⟩
  · obtain ⟨K, X, hK, hX, hsum⟩ := Limits.exists_flat_sum hN hq hU
    exact ⟨K, X, hK, hX, hsum⟩
  · have h1 := tendsto_nhds_unique hconv.tendsto_mass
      (hmass.comp (hφ₀.comp hφ).tendsto_atTop)
    refine (ENNReal.toReal_eq_toReal_iff' ?_ hwg).1 h1
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_ne_top.2 fun a _ => hUfin a

end DistinctAreas
