/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.SchauderGlobal
public import DistinctAreas.Surface.Component

/-!
# The Laplace operator is a Fredholm operator

The Laplace equation can be solved on every connected component. So the range of the Laplace
operator and the locally constant functions span a dense subspace, and with the a priori estimate
the operator is a Fredholm operator.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric TopologicalSpace

set_option linter.unusedSectionVars false

namespace DistinctAreas

variable {m : ℕ} {S : ClosedManifold m}

/-- The volume of every nonempty open set is positive. -/
theorem isOpenPosMeasure_areaMeasure {h : SymTensor m S} (hh : h ∈ Met m S) :
    (areaMeasure h S id).IsOpenPosMeasure :=
  ⟨fun _ hU hne => areaMeasure_pos_of_isOpen hh hU hne⟩

/-- A continuous function on `S` with vanishing integral of the square is zero. -/
theorem eq_zero_of_integral_sq {h : SymTensor m S} (hh : h ∈ Met m S) {f : S → ℝ}
    (hf : Continuous f) (h0 : ∫ x, f x * f x ∂(areaMeasure h S id) = 0) : f = 0 := by
  have := isOpenPosMeasure_areaMeasure hh
  have h1 : Continuous fun x => f x * f x := hf.mul hf
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x))
    (Ambient.integrable_smth h1)).1 h0
  have h3 : (fun x => f x * f x) = 0 := (Continuous.ae_eq_iff_eq _ h1 continuous_const).1 h2
  funext x
  exact mul_self_eq_zero.1 (congrFun h3 x)

/-- The connected component with a given name. -/
def compSet (S : ClosedManifold m) (q : ConnectedComponents S) : Set S :=
  (ConnectedComponents.mk : S → ConnectedComponents S) ⁻¹' {q}

theorem locallyConnectedSpace_closedManifold (S : ClosedManifold m) : LocallyConnectedSpace S :=
  ChartedSpace.locallyConnectedSpace (Eu m) S

/-- The connected components of a closed manifold are open and closed. -/
theorem isClopen_compSet (q : ConnectedComponents S) : IsClopen (compSet S q) := by
  have := locallyConnectedSpace_closedManifold S
  exact (isClopen_discrete {q}).preimage ConnectedComponents.continuous_coe

/-- The connected components are connected. -/
theorem isConnected_compSet (q : ConnectedComponents S) : IsConnected (compSet S q) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  unfold compSet
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

/-- All points near `x` lie in the component of `x`. -/
theorem eventually_mk_eq (x : S) : ∀ᶠ y in 𝓝 x,
    (ConnectedComponents.mk y : ConnectedComponents S) = ConnectedComponents.mk x :=
  (isClopen_compSet (ConnectedComponents.mk x)).isOpen.mem_nhds rfl

namespace Ambient

variable (B : Ambient S)

/-- The Laplace equation with a right-hand side on one component. -/
theorem exists_lap_solution (hL : LaplaceSolvability) (hm : 1 ≤ m) {h : SymTensor m S}
    (hh : h ∈ Met m S) {c k : Fin B.N → Fin B.N → Smth S ℝ} {d : Smth S (Fin B.N → ℝ)}
    (H : B.IsLapCoeff h c k d) (q : ConnectedComponents S) (f : Smth S ℝ)
    (hf : ∀ x, x ∉ compSet S q → f x = 0)
    (h0 : ∫ x in compSet S q, f x ∂(areaMeasure h S id) = 0) :
    ∃ u : Smth S ℝ, ∀ x, B.lapS c k u x = f x := by
  obtain ⟨u, hu⟩ := exists_solution_part hL hm hh ⟨compSet S q, (isClopen_compSet q).isOpen⟩
    (isClopen_compSet q).isClosed (isConnected_compSet q) f hf h0
  refine ⟨u, ?_⟩
  have h1 : ∀ v : Smth S ℝ, ∫ x, B.lapS c k u x * v x ∂(areaMeasure h S id) =
      ∫ x, f x * v x ∂(areaMeasure h S id) := by
    intro v
    rw [← hu v]
    have h2 := H.integral_eq u v
    simp only [B.covectorInner_eq]
    refine Eq.trans ?_ (h2.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact mul_comm _ _
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact congrArg (fun s : ℝ => B.kco h a b x * s) (mul_comm _ _)
  let g : Smth S ℝ := ⟨fun x => B.lapS c k u x - f x,
    (B.lapS c k u).contMDiff.sub f.contMDiff⟩
  have hi : ∀ w v : Smth S ℝ, Integrable (fun x => w x * v x) (areaMeasure h S id) := fun w v =>
    integrable_smth (w.contMDiff.continuous.mul v.contMDiff.continuous)
  have h3 : ∫ x, g x * g x ∂(areaMeasure h S id) = 0 := by
    have h4 : ∀ x, g x * g x = B.lapS c k u x * g x - f x * g x := fun x => sub_mul _ _ _
    simp only [h4]
    rw [integral_sub (hi _ g) (hi f g), h1 g, sub_self]
  have h5 := eq_zero_of_integral_sq hh g.contMDiff.continuous h3
  exact fun x => sub_eq_zero.1 (congrFun h5 x)

/-- The locally constant functions as gradients. -/
theorem exists_locConst (N : ℕ) : ∃ Q : (ConnectedComponents S → Eu N) →ₗ[ℝ] B.GradSpace (Eu N),
    ∀ g (x : S), B.gradAt (Q g) x = g (ConnectedComponents.mk x) := by
  let T : (ConnectedComponents S → Eu N) →ₗ[ℝ] Smth S (Eu N) :=
    { toFun := fun g => ⟨fun x => g (ConnectedComponents.mk x), fun x =>
        (contMDiffAt_const (c := g (ConnectedComponents.mk x))).congr_of_eventuallyEq
          ((eventually_mk_eq x).mono fun y hy => congrArg g hy)⟩
      map_add' := fun g g' => rfl
      map_smul' := fun a g => rfl }
  exact ⟨B.toGrad (Eu N) ∘ₗ T, fun g x => B.gradAt_toGrad (T g) x⟩

/-- **The range of the Laplace operator** together with a suitable finite-dimensional space is
dense. The solvability of the Laplace equation is a hypothesis, and `S` has dimension `m ≥ 1`. -/
theorem exists_dense_range (hL : LaplaceSolvability) (hm : 1 ≤ m) {h : SymTensor m S}
    (hh : h ∈ Met m S) {c k : Fin B.N → Fin B.N → Smth S ℝ} {d : Smth S (Fin B.N → ℝ)}
    (H : B.IsLapCoeff h c k d) (N : ℕ) {L : B.JetSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)}
    (hLk : ∀ u (x : B.Pt), B.gradAt (L u) x = lapJ c k x (B.jetAt u x)) :
    ∃ M : Submodule ℝ (B.GradSpace (Eu N)), FiniteDimensional ℝ M ∧
      Dense ((L.range ⊔ M : Submodule ℝ (B.GradSpace (Eu N))) : Set (B.GradSpace (Eu N))) := by
  classical
  have := isFiniteMeasure_areaMeasure h
  have := locallyConnectedSpace_closedManifold S
  have hfin : Finite (ConnectedComponents S) := inferInstance
  have := Fintype.ofFinite (ConnectedComponents S)
  obtain ⟨Q, hQ⟩ := B.exists_locConst N
  refine ⟨LinearMap.range Q, inferInstance, ?_⟩
  refine (B.denseRange_toGrad (W := Eu N)).mono ?_
  rintro _ ⟨f, rfl⟩
  set μ := areaMeasure h S id with hμ
  have hμpos : ∀ q, μ.real (compSet S q) ≠ 0 := fun q =>
    (ENNReal.toReal_pos (areaMeasure_pos_of_isOpen hh (isClopen_compSet q).isOpen
      (isConnected_compSet q).nonempty) (measure_ne_top _ _)).ne'
  let mean : Fin N → ConnectedComponents S → ℝ := fun n q =>
    (∫ x in compSet S q, f x n ∂μ) / μ.real (compSet S q)
  have hfn : ∀ n, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => f x n := fun n =>
    (EuclideanSpace.proj n : Eu N →L[ℝ] ℝ).contMDiff.comp f.contMDiff
  let F : Fin N → ConnectedComponents S → Smth S ℝ := fun n q =>
    ⟨fun x => if ConnectedComponents.mk x = q then f x n - mean n q else 0, fun x => by
      by_cases hx : ConnectedComponents.mk x = q
      · refine ((hfn n x).sub (contMDiffAt_const (c := mean n q))).congr_of_eventuallyEq ?_
        filter_upwards [eventually_mk_eq x] with y hy
        rw [ite_eq_left (hy.trans hx)]
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [eventually_mk_eq x] with y hy
        rw [ite_eq_right fun h => hx (hy.symm.trans h)]⟩
  have hFa : ∀ n q x, F n q x = if ConnectedComponents.mk x = q then f x n - mean n q else 0 :=
    fun _ _ _ => rfl
  have hF0 : ∀ n q x, x ∉ compSet S q → F n q x = 0 := fun n q x hx =>
    (hFa n q x).trans (ite_eq_right hx)
  have hFi : ∀ n q, ∫ x in compSet S q, F n q x ∂μ = 0 := by
    intro n q
    have h1 : ∫ x in compSet S q, F n q x ∂μ = ∫ x in compSet S q, (f x n - mean n q) ∂μ := by
      refine setIntegral_congr_fun (isClopen_compSet q).isOpen.measurableSet fun x hx => ?_
      exact ite_eq_left hx
    rw [h1, integral_sub (integrable_smth (hfn n).continuous).integrableOn
      (integrable_const _).integrableOn, setIntegral_const, smul_eq_mul, sub_eq_zero]
    exact (mul_div_cancel₀ _ (hμpos q)).symm
  choose u hu using fun n q => B.exists_lap_solution hL hm hh H q (F n q) (hF0 n q) (hFi n q)
  let ℓ : Fin N → ℝ →L[ℝ] Eu N := fun n => ContinuousLinearMap.toSpanSingleton ℝ (stdE n)
  let φ : Fin N → ConnectedComponents S → Smth S (Eu N) := fun n q =>
    ⟨fun x => ℓ n (u n q x), (ℓ n).contMDiff.comp (u n q).contMDiff⟩
  have hφ : ∀ n q (x : S), B.gradAt (L (B.toJet (Eu N) (φ n q))) x = F n q x • stdE n := by
    intro n q x
    have h1 : B.gradAt (L (B.toJet (Eu N) (φ n q))) x = B.lapS c k (φ n q) x :=
      (hLk _ x).trans (congrArg (lapJ c k x) (B.jetAt_toJet (φ n q) x))
    rw [h1, B.lapS_clm c k (ℓ n) (u n q) (φ n q) (fun _ => rfl) x, hu]
    rfl
  have key : B.toGrad (Eu N) f = (∑ n, ∑ q, L (B.toJet (Eu N) (φ n q))) +
      Q (fun q => WithLp.toLp 2 fun n => mean n q) := by
    refine B.grad_ext fun x => ?_
    have h1 : B.gradAt (∑ n, ∑ q, L (B.toJet (Eu N) (φ n q))) x =
        ∑ n, ∑ q, F n q x • stdE n := by
      rw [gradAt_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [gradAt_sum]
      exact Finset.sum_congr rfl fun q _ => hφ n q x
    have h2 : ∀ n (x : S), ∑ q, F n q x = f x n - mean n (ConnectedComponents.mk x) := by
      intro n x
      simp only [hFa]
      rw [Finset.sum_ite_eq]
      simp
    have h3 : ∀ x : S, f x = ∑ n, ∑ q, F n q x • stdE n +
        (WithLp.toLp 2 fun n => mean n (ConnectedComponents.mk x) : Eu N) := by
      intro x
      have h4 : ∀ n, ∑ q, F n q x • (stdE n : Eu N) =
          (f x n - mean n (ConnectedComponents.mk x)) • stdE n := fun n => by
        rw [← Finset.sum_smul, h2]
      rw [Finset.sum_congr rfl fun n _ => h4 n]
      conv_lhs => rw [eq_sum_stdE (f x)]
      rw [eq_sum_stdE (WithLp.toLp 2 fun n => mean n (ConnectedComponents.mk x) : Eu N),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← add_smul]
      congr 1
      exact (sub_add_cancel _ _).symm
    refine (B.gradAt_toGrad f x).trans ((h3 x).trans ?_)
    rw [gradAt_add, h1]
    exact congrArg (fun w : Eu N => (∑ n, ∑ q, F n q x • stdE n) + w)
      (hQ (fun q => WithLp.toLp 2 fun n => mean n q) x).symm
  rw [key]
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right ⟨_, rfl⟩)
  exact Submodule.mem_sup_left (Submodule.sum_mem _ fun n _ => Submodule.sum_mem _ fun q _ =>
    ⟨_, rfl⟩)

/-- **The Laplace operator is a Fredholm operator** on functions with values in `ℝ^N`. The
solvability of the Laplace equation and the Schauder estimate are hypotheses, and `S` has dimension
`m ≥ 1`. -/
theorem exists_laplace_op (hL : LaplaceSolvability) (hE : SchauderEstimate) {h : SymTensor m S}
    (hm : 1 ≤ m) (hh : h ∈ Met m S) (N : ℕ) :
    ∃ Λ : B.JetSpace (Eu N) →L[ℝ] B.GradSpace (Eu N), Λ.IsFredholm ∧
      ∀ φ ψ : Smth S (Eu N),
        ∫ x : S, inner ℝ (B.gradAt (Λ (B.toJet (Eu N) φ)) x) (ψ x) ∂(areaMeasure h S id) =
          ∫ x : S, B.gradForm h x (euclid N) (B.D φ x) (B.D ψ x) ∂(areaMeasure h S id) := by
  obtain ⟨c, k, d, H⟩ := B.exists_lapCoeff hh
  obtain ⟨L, hLk⟩ := B.exists_lapOp (W := Eu N) c k
  obtain ⟨C, V, hVc, hC⟩ := B.exists_jet_estimate hE hh H.k_eq N hLk
  obtain ⟨M, hMf, hMd⟩ := B.exists_dense_range hL hm hh H N hLk
  refine ⟨L, isFredholm_of_estimate hVc hC M hMd, fun φ ψ => ?_⟩
  refine Eq.trans ?_ ((H.integral_eq φ ψ).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : B.gradAt (L (B.toJet (Eu N) φ)) x = B.lapS c k φ x :=
      (hLk _ x).trans (congrArg (lapJ c k x) (B.jetAt_toJet φ x))
    exact congrArg (fun w : Eu N => (inner ℝ w (ψ x) : ℝ)) h1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (B.gradForm_eq h x (euclid N) (B.D φ x) (B.D ψ x)).symm

end Ambient

end DistinctAreas
