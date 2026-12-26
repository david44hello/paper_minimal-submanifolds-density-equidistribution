/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.LaplaceOperator
public import DistinctAreas.Inputs.Laplace

/-!
# The Schauder estimate on a closed manifold

The interior Schauder estimate in charts gives a bound for the Hölder norm of the second jet of a
smooth function by the Hölder norm of its Laplacian and its maximum.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

set_option linter.unusedSectionVars false

namespace DistinctAreas

section Local

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {β : ℝ} {I : Type*} {Λ : I → ℝ}

/-- Hölder bounds on the sets of a finite open cover give a Hölder bound on the whole space. -/
theorem uhbd_of_cover [CompactSpace X] {ι : Type*} [Fintype ι] (hβ : 0 < β) (hΛ : ∀ i, 0 ≤ Λ i)
    {F : I → X → V} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ i, UHBd β Λ F (U i)) : UHBd β Λ F univ := by
  choose C hC h1 using h
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X)) hU
    fun x _ => mem_iUnion.2 (hc x)
  set D := ∑ i, C i with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => hC i
  have hCD : ∀ i, C i ≤ D := fun i =>
    Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)
  have hδβ : 0 < δ ^ β := Real.rpow_pos_of_pos hδ _
  have hsup : ∀ i x, ‖F i x‖ ≤ D * Λ i := by
    intro i x
    obtain ⟨j, hj⟩ := hc x
    exact ((h1 j i).1 x hj).trans (mul_le_mul_of_nonneg_right (hCD j) (hΛ i))
  refine ⟨D + 2 * D / δ ^ β, by positivity, fun i => ⟨fun x _ => (hsup i x).trans ?_,
    fun x _ y _ => ?_⟩⟩
  · have := mul_nonneg (div_nonneg (mul_nonneg zero_le_two hD0) hδβ.le) (hΛ i)
    linarith [add_mul D (2 * D / δ ^ β) (Λ i)]
  · have hd0 : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
    have hΛi := hΛ i
    have e : (D + 2 * D / δ ^ β) * Λ i * dist x y ^ β =
        D * Λ i * dist x y ^ β + 2 * D / δ ^ β * Λ i * dist x y ^ β := by ring
    rw [e]
    rcases lt_or_ge (dist x y) δ with hd | hd
    · obtain ⟨j, hj⟩ := hδU x (mem_univ x)
      have h2 := (h1 j i).2 x (hj (mem_ball_self hδ)) y (hj (by rwa [mem_ball, dist_comm]))
      have h3 : C j * Λ i * dist x y ^ β ≤ D * Λ i * dist x y ^ β := by
        gcongr
        exact hCD j
      have h4 : 0 ≤ 2 * D / δ ^ β * Λ i * dist x y ^ β := by positivity
      linarith
    · have h2 : ‖F i x - F i y‖ ≤ 2 * D * Λ i :=
        (norm_sub_le _ _).trans (by linarith [hsup i x, hsup i y])
      have h3 : δ ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hδ.le hd hβ.le
      have h4 : 2 * D * Λ i ≤ 2 * D / δ ^ β * Λ i * dist x y ^ β := by
        calc 2 * D * Λ i = 2 * D / δ ^ β * Λ i * δ ^ β := by field_simp
          _ ≤ _ := by gcongr
      have h5 : 0 ≤ D * Λ i * dist x y ^ β := by positivity
      linarith

/-- Hölder bounds are transported by a map whose inverse is Lipschitz. -/
theorem UHBd.transfer (h0 : 0 ≤ β) (hΛ : ∀ i, 0 ≤ Λ i) {F : I → X → V} {G : I → Y → V}
    {s : Set X} {t : Set Y} {M : ℝ} {σ : Y → X} (hσ : ∀ y ∈ t, σ y ∈ s)
    (hM : ∀ y ∈ t, ∀ z ∈ t, dist (σ y) (σ z) ≤ M * dist y z)
    (hG : ∀ i, ∀ y ∈ t, G i y = F i (σ y)) (h : UHBd β Λ F s) : UHBd β Λ G t := by
  obtain ⟨C, hC, h1⟩ := h
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hMβ : 0 ≤ M' ^ β := Real.rpow_nonneg hM0 _
  refine ⟨C * (1 + M' ^ β), by positivity, fun i => ⟨fun y hy => ?_, fun y hy z hz => ?_⟩⟩
  · rw [hG i y hy]
    refine ((h1 i).1 _ (hσ y hy)).trans ?_
    have := mul_nonneg (mul_nonneg hC hMβ) (hΛ i)
    linarith [show C * (1 + M' ^ β) * Λ i = C * Λ i + C * M' ^ β * Λ i by ring]
  · rw [hG i y hy, hG i z hz]
    refine ((h1 i).2 _ (hσ y hy) _ (hσ z hz)).trans ?_
    have h2 : dist (σ y) (σ z) ^ β ≤ M' ^ β * dist y z ^ β := by
      rw [← Real.mul_rpow hM0 dist_nonneg]
      refine Real.rpow_le_rpow dist_nonneg ((hM y hy z hz).trans ?_) h0
      gcongr
      exact le_max_left _ _
    have h3 := mul_nonneg hC (hΛ i)
    have h4 : 0 ≤ C * Λ i * dist y z ^ β := mul_nonneg h3 (Real.rpow_nonneg dist_nonneg _)
    have h5 : C * (1 + M' ^ β) * Λ i * dist y z ^ β =
        C * Λ i * dist y z ^ β + C * Λ i * (M' ^ β * dist y z ^ β) := by ring
    calc C * Λ i * dist (σ y) (σ z) ^ β ≤ C * Λ i * (M' ^ β * dist y z ^ β) := by gcongr
      _ ≤ _ := by linarith

end Local

section Euclid

variable {m : ℕ}

/-- A smooth function on an open set, multiplied with a cut-off function, is smooth. -/
theorem contDiff_smul_cutoff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {t : Set (Eu m)}
    (ht : IsOpen t) {χ : Eu m → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ t) {g : Eu m → W}
    (hg : ContDiffOn ℝ ∞ g t) : ContDiff ℝ ∞ fun y => χ y • g y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ t
  · exact hχ.contDiffAt.smul (hg.contDiffAt (ht.mem_nhds hy))
  · have h1 : ∀ᶠ z in 𝓝 y, χ z = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hs h)
    refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with z hz
    rw [hz, zero_smul]

/-- A smooth function on an open set has a Hölder bound on every closed ball in this set. -/
theorem exists_hbd_of_contDiffOn {t : Set (Eu m)} (ht : IsOpen t) {c : Eu m} {r : ℝ} (hr : 0 < r)
    (hc : closedBall c (2 * r) ⊆ t) {g : Eu m → ℝ} (hg : ContDiffOn ℝ ∞ g t) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) : ∃ A : ℝ, HBd β A g (closedBall c r) := by
  let χ : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  have h2 : ContDiff ℝ ∞ fun y => χ y • g y :=
    contDiff_smul_cutoff ht χ.contDiff (by rw [χ.tsupport_eq]; exact hc) hg
  have h3 : HasCompactSupport fun y => χ y • g y := χ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := h3.exists_bound_of_continuous h2.continuous
  obtain ⟨L, hL⟩ := h2.lipschitzWith_of_hasCompactSupport h3 (by simp)
  have h4 : HBd β (2 * max C L) (fun y => χ y • g y) (closedBall c r) := by
    refine hbd_of_lip h0 h1 (fun y _ => (hC y).trans (le_max_left _ _)) fun y _ z _ => ?_
    rw [← dist_eq_norm]
    refine (hL.dist_le_mul y z).trans ?_
    gcongr
    exact le_max_right _ _
  refine ⟨_, h4.congr fun y hy => ?_⟩
  rw [χ.one_of_mem_closedBall hy, one_smul]

theorem fderiv_eq_sum_partial (g : Eu m → ℝ) (y v : Eu m) :
    fderiv ℝ g y v = ∑ i, v i * partialDeriv i g y := by
  conv_lhs => rw [eq_sum_stdE v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem contDiff_partialDeriv {g : Eu m → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin m) :
    ContDiff ℝ ∞ (partialDeriv i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Bounds for the partial derivatives give Hölder bounds. -/
theorem uhbd_of_partial {I : Type*} {Λ : I → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) {g : I → Eu m → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {c : Eu m} {r C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ∀ y ∈ closedBall c r, |g i y| ≤ C * Λ i)
    (h' : ∀ i, ∀ y ∈ closedBall c r, ∀ j, |partialDeriv j (g i) y| ≤ C * Λ i) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) : UHBd β Λ g (closedBall c r) := by
  refine ⟨2 * ((1 + m) * C), by positivity, fun i => ?_⟩
  have hCi : 0 ≤ C * Λ i := mul_nonneg hC (hΛ i)
  have h2 : ∀ y ∈ closedBall c r, ‖fderiv ℝ (g i) y‖ ≤ (1 + m) * C * Λ i := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hΛ i; positivity) fun v => ?_
    rw [fderiv_eq_sum_partial]
    calc ‖∑ j, v j * partialDeriv j (g i) y‖ ≤ ∑ j : Fin m, ‖v‖ * (C * Λ i) := by
          refine norm_sum_le_of_le _ fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (PiLp.norm_apply_le v j) (h' i y hy j) (norm_nonneg _) (norm_nonneg _)
      _ = m * (C * Λ i) * ‖v‖ := by simp; ring
      _ ≤ _ := by
        have : 0 ≤ C * Λ i * ‖v‖ := by positivity
        linarith [show (1 + m) * C * Λ i * ‖v‖ = C * Λ i * ‖v‖ + m * (C * Λ i) * ‖v‖ by ring]
  rw [show 2 * ((1 + m) * C) * Λ i = 2 * ((1 + m) * C * Λ i) by ring]
  refine hbd_of_lip h0 h1 (fun y hy => (h i y hy).trans ?_) fun y hy z hz => ?_
  · have : 0 ≤ (m : ℝ) * (C * Λ i) := by positivity
    linarith [show (1 + m) * C * Λ i = C * Λ i + m * (C * Λ i) by ring]
  · rw [dist_eq_norm]
    exact (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => (hg i).differentiable (by simp) w) h2 hz hy

end Euclid

variable {m : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

section Chart

/-- The coefficients of second order in a chart. -/
noncomputable def coefA (k : Fin B.N → Fin B.N → Smth S ℝ) (p : S) (y : Eu m) (i j : Fin m) : ℝ :=
  ∑ a, ∑ b, k a b ((chartAt (Eu m) p).symm y) * (B.chartX p b y i * B.chartX p a y j)

/-- The coefficients of first order in a chart. -/
noncomputable def coefB (c k : Fin B.N → Fin B.N → Smth S ℝ) (p : S) (y : Eu m) (j : Fin m) : ℝ :=
  ∑ a, ∑ b, (k a b ((chartAt (Eu m) p).symm y) *
    fderiv ℝ (fun z => B.chartX p a z j) y (B.chartX p b y) -
      c a b ((chartAt (Eu m) p).symm y) * B.chartX p a y j)

theorem contDiffOn_chartX_apply (p : S) (a : Fin B.N) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun y => B.chartX p a y i) (chartAt (Eu m) p).target :=
  (EuclideanSpace.proj i : Eu m →L[ℝ] ℝ).contDiff.comp_contDiffOn (B.contDiffOn_chartX p a)

theorem contDiffOn_fderiv_chartX (p : S) (a b : Fin B.N) (j : Fin m) :
    ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun z => B.chartX p a z j) y (B.chartX p b y))
      (chartAt (Eu m) p).target :=
  ((B.contDiffOn_chartX_apply p a j).fderiv_of_isOpen (chartAt (Eu m) p).open_target
    (by simp)).clm_apply (B.contDiffOn_chartX p b)

/-- The coefficients of second order are smooth in the chart. -/
theorem contDiffOn_coefA (k : Fin B.N → Fin B.N → Smth S ℝ) (p : S) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun y => B.coefA k p y i j) (chartAt (Eu m) p).target :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (contDiffOn_chart (k a b).contMDiff p).mul
    ((B.contDiffOn_chartX_apply p b i).mul (B.contDiffOn_chartX_apply p a j))

/-- The coefficients of first order are smooth in the chart. -/
theorem contDiffOn_coefB (c k : Fin B.N → Fin B.N → Smth S ℝ) (p : S) (j : Fin m) :
    ContDiffOn ℝ ∞ (fun y => B.coefB c k p y j) (chartAt (Eu m) p).target :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    ((contDiffOn_chart (k a b).contMDiff p).mul (B.contDiffOn_fderiv_chartX p a b j)).sub
      ((contDiffOn_chart (c a b).contMDiff p).mul (B.contDiffOn_chartX_apply p a j))

/-- The first derivatives in a chart. -/
theorem D_partial (φ : Smth S ℝ) (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target)
    {v : Eu m → ℝ} (hv : v =ᶠ[𝓝 y] fun y => φ ((chartAt (Eu m) p).symm y)) (a : Fin B.N) :
    B.D φ ((chartAt (Eu m) p).symm y) a = ∑ i, B.chartX p a y i * partialDeriv i v y := by
  rw [B.D_chart φ p hy a, ← hv.fderiv_eq, fderiv_eq_sum_partial]

/-- The second derivatives in a chart. -/
theorem DD_partial (φ : Smth S ℝ) (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target)
    {v : Eu m → ℝ} (hvs : ContDiff ℝ ∞ v)
    (hv : v =ᶠ[𝓝 y] fun y => φ ((chartAt (Eu m) p).symm y)) (a b : Fin B.N) :
    B.D (B.D φ) ((chartAt (Eu m) p).symm y) b a =
      ∑ j, (∑ i, (B.chartX p b y i * B.chartX p a y j) * partialDeriv i (partialDeriv j v) y +
        fderiv ℝ (fun z => B.chartX p a z j) y (B.chartX p b y) * partialDeriv j v y) := by
  have ho := (chartAt (Eu m) p).open_target
  let φa : Smth S ℝ := ⟨fun x => B.D φ x a, contMDiff_pi_module_iff.1 (B.contMDiff_D φ.contMDiff) a⟩
  have h2 : ∀ x, B.D φa x b = B.D (B.D φ) x b a := fun x =>
    B.D_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.N => ℝ) a)
      (B.DS (W := ℝ) φ) x b
  have h3 : (fun z => φa ((chartAt (Eu m) p).symm z)) =ᶠ[𝓝 y]
      fun z => ∑ j, B.chartX p a z j * partialDeriv j v z := by
    filter_upwards [ho.mem_nhds hy, hv.eventuallyEq_nhds] with z hz hvz
    exact B.D_partial φ p hz hvz a
  rw [← h2, B.D_chart φa p hy b, h3.fderiv_eq]
  have h4 : ∀ j, DifferentiableAt ℝ (fun z => B.chartX p a z j) y := fun j =>
    ((B.contDiffOn_chartX_apply p a j).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have h5 : ∀ j, DifferentiableAt ℝ (partialDeriv j v) y := fun j =>
    (contDiff_partialDeriv hvs j).differentiable (by simp) y
  rw [fderiv_fun_sum (A := fun j z => B.chartX p a z j * partialDeriv j v z)
    fun j _ => (h4 j).mul (h5 j), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (h4 j) (h5 j)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_eq_sum_partial (partialDeriv j v), Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- **The operator in a chart** is an elliptic operator in the sense of the Schauder estimate. -/
theorem lapS_chart (c k : Fin B.N → Fin B.N → Smth S ℝ) (φ : Smth S ℝ) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) {v : Eu m → ℝ} (hvs : ContDiff ℝ ∞ v)
    (hv : v =ᶠ[𝓝 y] fun y => φ ((chartAt (Eu m) p).symm y)) :
    B.lapS c k φ ((chartAt (Eu m) p).symm y) =
      -ellipticOperator (B.coefA k p) (B.coefB c k p) v y := by
  rw [lapS_apply, ellipticOperator]
  simp only [B.D_partial φ p hy hv, B.DD_partial φ p hy hvs hv, smul_eq_mul, coefA, coefB]
  set x := (chartAt (Eu m) p).symm y
  have e1 : ∑ i, ∑ j, (∑ a, ∑ b, k a b x * (B.chartX p b y i * B.chartX p a y j)) *
      partialDeriv i (partialDeriv j v) y = ∑ a, ∑ b, ∑ j, ∑ i,
        k a b x *
          ((B.chartX p b y i * B.chartX p a y j) * partialDeriv i (partialDeriv j v) y) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc _ = ∑ j, ∑ a, ∑ i, ∑ b, k a b x * (B.chartX p b y i * B.chartX p a y j) *
          partialDeriv i (partialDeriv j v) y := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ i, ∑ b, k a b x * (B.chartX p b y i * B.chartX p a y j) *
          partialDeriv i (partialDeriv j v) y := Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ b, ∑ i, k a b x * (B.chartX p b y i * B.chartX p a y j) *
          partialDeriv i (partialDeriv j v) y := Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ j, ∑ i, k a b x * (B.chartX p b y i * B.chartX p a y j) *
          partialDeriv i (partialDeriv j v) y := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ j, (∑ a, ∑ b, (k a b x * fderiv ℝ (fun z => B.chartX p a z j) y (B.chartX p b y) -
      c a b x * B.chartX p a y j)) * partialDeriv j v y = ∑ a, ∑ b, ∑ j,
        (k a b x * fderiv ℝ (fun z => B.chartX p a z j) y (B.chartX p b y) -
          c a b x * B.chartX p a y j) * partialDeriv j v y := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, Finset.mul_sum]
  ring

/-- The coefficients of second order are positive definite. -/
theorem coefA_pos {h : SymTensor m S} (hh : h ∈ Met m S) {k : Fin B.N → Fin B.N → Smth S ℝ}
    (hk : ∀ a b x, k a b x = B.kco h a b x) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) (ξ : Fin m → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, B.coefA k p y i j * ξ i * ξ j := by
  have h1 := B.kco_elliptic hh p hy ξ hξ
  convert h1 using 1
  simp only [coefA, hk]
  set x := (chartAt (Eu m) p).symm y
  calc ∑ i, ∑ j, (∑ a, ∑ b, B.kco h a b x * (B.chartX p b y i * B.chartX p a y j)) * ξ i * ξ j
      = ∑ i, ∑ j, ∑ a, ∑ b,
          B.kco h a b x * ((B.chartX p a y j * ξ j) * (B.chartX p b y i * ξ i)) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ i, ∑ a, ∑ j, ∑ b, B.kco h a b x * ((B.chartX p a y j * ξ j) * (B.chartX p b y i * ξ i)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, B.kco h a b x * ((B.chartX p a y j * ξ j) * (B.chartX p b y i * ξ i)) :=
        Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, B.kco h a b x * ((B.chartX p a y j * ξ j) * (B.chartX p b y i * ξ i)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, B.kco h a b x * ((B.chartX p a y j * ξ j) * (B.chartX p b y i * ξ i)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]

end Chart

end Ambient

end DistinctAreas
