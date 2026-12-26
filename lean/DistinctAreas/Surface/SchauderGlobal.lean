/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.LaplaceEstimate

/-!
# The global Schauder estimate

The estimate in the charts, a finite cover and the density of the smooth functions give an a priori
estimate for the Laplace operator on the space of jets.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

set_option linter.unusedSectionVars false

namespace DistinctAreas

variable {m : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

/-- A smooth function together with a bound for its values and for the Hölder norm of its
Laplacian. -/
def LapData (c k : Fin B.N → Fin B.N → Smth S ℝ) : Type :=
  {i : Smth S ℝ × ℝ // HBd holderExp i.2 (fun x : B.Pt => B.lapS c k i.1 x) univ ∧
    ∀ x, |i.1 x| ≤ i.2}

theorem LapData.nonneg {B : Ambient S} {c k : Fin B.N → Fin B.N → Smth S ℝ}
    (i : B.LapData c k) : 0 ≤ i.1.2 := by
  obtain ⟨x⟩ := S.nonempty
  exact (abs_nonneg _).trans (i.2.2 x)

/-- **The Schauder estimate near a point of `S`,** for the Laplace operator of a Riemannian metric.
If a smooth function is bounded by `Λ`, and its Laplacian is bounded by `Λ` with a Hölder constant
at most `Λ`, then on a neighbourhood of the point, which does not depend on the function, the second
jet and its Hölder constant are bounded by a constant times `Λ`. The interior Schauder estimate in
`ℝ^m` is a hypothesis. -/
theorem exists_chart_estimate (hE : SchauderEstimate) {h : SymTensor m S} (hh : h ∈ Met m S)
    {c k : Fin B.N → Fin B.N → Smth S ℝ} (hk : ∀ a b x, k a b x = B.kco h a b x) (p : S) :
    ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ UHBd (X := B.Pt) holderExp
      (fun i : B.LapData c k => i.1.2) (fun i x => B.jet2 i.1.1 x) U := by
  have hβ0 := holderExp_pos
  have hβ1 := holderExp_lt_one
  set θ := chartAt (Eu m) p with hθ
  have ho : IsOpen θ.target := θ.open_target
  set c₀ : Eu m := θ p with hc₀
  have hc₀t : c₀ ∈ θ.target := mem_chart_target _ p
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction (𝓡 m) p) := inferInstance
  let ζ : Smth S ℝ := ⟨f, f.contMDiff⟩
  have hf1 : ∀ᶠ y in 𝓝 c₀, ζ (θ.symm y) = 1 := by
    have h1 : ContinuousAt θ.symm c₀ := θ.continuousAt_symm hc₀t
    have h2 : θ.symm c₀ = p := θ.left_inv (mem_chart_source _ p)
    refine h1.eventually (p := fun x => ζ x = 1) ?_
    rw [h2]
    exact f.eventuallyEq_one
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff_ball.1 (hf1.and (ho.mem_nhds hc₀t))
  set R := ε / 3 with hR
  set r := R / 2 with hr
  have hR0 : 0 < R := by positivity
  have hr0 : 0 < r := by positivity
  have hrR : r < R := by linarith
  have h2Rt : closedBall c₀ (2 * R) ⊆ θ.target := fun y hy =>
    (hεt y (by rw [mem_closedBall] at hy; rw [mem_ball]; linarith)).2
  have hζ1 : ∀ y ∈ closedBall c₀ r, ζ (θ.symm y) = 1 := fun y hy =>
    (hεt y (by rw [mem_closedBall] at hy; rw [mem_ball]; linarith)).1
  have hbR : ball c₀ R ⊆ θ.target := fun y hy => h2Rt (by
    rw [mem_ball] at hy; rw [mem_closedBall]; linarith)
  have hrbR : closedBall c₀ r ⊆ ball c₀ R := closedBall_subset_ball hrR
  have h2rt : closedBall c₀ (2 * r) ⊆ θ.target := fun y hy => h2Rt (by
    rw [mem_closedBall] at hy ⊢; linarith)
  let χ : ContDiffBump c₀ := ⟨R, 2 * R, hR0, by linarith⟩
  have hχs : tsupport χ ⊆ θ.target := by rw [χ.tsupport_eq]; exact h2Rt
  have hχ1 : ∀ y ∈ ball c₀ R, χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  -- the coefficients, extended to the whole space
  let A : Eu m → Fin m → Fin m → ℝ := fun y i j =>
    χ y • B.coefA k p y i j + (1 - χ y) * (if i = j then 1 else 0)
  let b : Eu m → Fin m → ℝ := fun y j => χ y • B.coefB c k p y j
  have hA : ContDiff ℝ ∞ A := contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
    (contDiff_smul_cutoff ho χ.contDiff hχs (B.contDiffOn_coefA k p i j)).add
      ((contDiff_const.sub χ.contDiff).mul contDiff_const)
  have hb : ContDiff ℝ ∞ b := contDiff_pi.2 fun j =>
    contDiff_smul_cutoff ho χ.contDiff hχs (B.contDiffOn_coefB c k p j)
  have hAs : ∀ y i j, A y i j = A y j i := by
    intro y i j
    have h1 : B.coefA k p y i j = B.coefA k p y j i := by
      unfold coefA
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hk, hk, B.kco_symm]
      ring
    have h2 : (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by simp only [eq_comm]
    change χ y • _ + _ * _ = χ y • _ + _ * _
    rw [h1, h2]
  have hAe : ∀ (y : Eu m) (ξ : Fin m → ℝ), ξ ≠ 0 → 0 < ∑ i, ∑ j, A y i j * ξ i * ξ j := by
    intro y ξ hξ
    have h1 : ∑ i, ∑ j, A y i j * ξ i * ξ j =
        χ y * ∑ i, ∑ j, B.coefA k p y i j * ξ i * ξ j + (1 - χ y) * ∑ i, ξ i * ξ i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (1 - χ y) * (ξ i * ξ i) =
          ∑ j, (1 - χ y) * (if i = j then 1 else 0) * ξ i * ξ j := by
        simp [mul_assoc]
      rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (χ y • B.coefA k p y i j + (1 - χ y) * (if i = j then 1 else 0)) * ξ i * ξ j = _
      rw [smul_eq_mul]
      ring
    have h3 : 0 < ∑ i, ξ i * ξ i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i,
        mul_self_pos.2 hi⟩
    have h4 : 0 ≤ χ y := χ.nonneg
    have h5 : χ y ≤ 1 := χ.le_one
    rw [h1]
    by_cases hy : y ∈ θ.target
    · have h6 := B.coefA_pos hh hk p hy ξ hξ
      rcases h4.eq_or_lt with h7 | h7
      · rw [← h7]; simpa using h3
      · have h8 : 0 ≤ (1 - χ y) * ∑ i, ξ i * ξ i := mul_nonneg (by linarith) h3.le
        have h9 := mul_pos h7 h6
        linarith
    · have h7 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hχs h)
      rw [h7]; simpa using h3
  obtain ⟨C, hC⟩ := hE m A b hA hb hAs hAe holderExp hβ0 hβ1 c₀ r R hr0 hrR
  -- the parametrization is Lipschitz
  have he : ContDiffOn ℝ ∞ (fun y => B.e.1 (θ.symm y)) θ.target :=
    fun y hy => (contDiffAt_comp_chart_symm S B.e.2.1 p hy).contDiffWithinAt
  obtain ⟨L, hL⟩ := (contDiff_smul_cutoff ho χ.contDiff hχs he).lipschitzWith_of_hasCompactSupport
    χ.hasCompactSupport.smul_right (by simp)
  set M : ℝ := max L 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := by linarith
  have hιL : ∀ y ∈ ball c₀ R, ∀ z ∈ ball c₀ R,
      dist (B.e.1 (θ.symm y)) (B.e.1 (θ.symm z)) ^ holderExp ≤ M * dist y z ^ holderExp := by
    intro y hy z hz
    have h1 := hL.dist_le_mul y z
    change dist (χ y • B.e.1 (θ.symm y)) (χ z • B.e.1 (θ.symm z)) ≤ L * dist y z at h1
    rw [hχ1 y hy, hχ1 z hz, one_smul, one_smul] at h1
    have h2 : dist (B.e.1 (θ.symm y)) (B.e.1 (θ.symm z)) ≤ M * dist y z :=
      h1.trans (by gcongr; exact le_max_left _ _)
    calc _ ≤ (M * dist y z) ^ holderExp := Real.rpow_le_rpow dist_nonneg h2 hβ0.le
      _ = M ^ holderExp * dist y z ^ holderExp := Real.mul_rpow hM0 dist_nonneg
      _ ≤ M * dist y z ^ holderExp := by
        gcongr
        exact Real.rpow_le_self_of_one_le hM1 hβ1.le
  -- the functions in the chart
  let v : B.LapData c k → Eu m → ℝ := fun i y => χ y • i.1.1 (θ.symm y)
  have hvs : ∀ i, ContDiff ℝ ∞ (v i) := fun i =>
    contDiff_smul_cutoff ho χ.contDiff hχs (contDiffOn_chart i.1.1.contMDiff p)
  have hve : ∀ i, ∀ y ∈ ball c₀ R, v i =ᶠ[𝓝 y] fun y => i.1.1 (θ.symm y) := by
    intro i y hy
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    change χ z • _ = _
    rw [hχ1 z hz, one_smul]
  have hlap : ∀ i, ∀ y ∈ ball c₀ R,
      ellipticOperator A b (v i) y = -B.lapS c k i.1.1 (θ.symm y) := by
    intro i y hy
    have h1 : A y = B.coefA k p y := by
      funext i j
      change χ y • _ + (1 - χ y) * _ = _
      rw [hχ1 y hy]; simp
    have h2 : b y = B.coefB c k p y := by
      funext j
      change χ y • _ = _
      rw [hχ1 y hy, one_smul]
    rw [B.lapS_chart c k i.1.1 p (hbR hy) (hvs i) (hve i y hy), neg_neg]
    simp only [ellipticOperator, h1, h2]
  have hest := fun i => hC (v i) (hvs i) (M * i.1.2) (fun y hy => by
    have hΛ := i.nonneg
    have hΛM : i.1.2 ≤ M * i.1.2 := le_mul_of_one_le_left hΛ hM1
    refine ⟨?_, ?_⟩
    · rw [(hve i y hy).eq_of_nhds]
      exact (i.2.2 _).trans hΛM
    · rw [hlap i y hy, abs_neg]
      exact (i.2.1.1 (θ.symm y) (mem_univ _)).trans hΛM) (fun y hy z hz => by
    have hΛ := i.nonneg
    rw [hlap i y hy, hlap i z hz, neg_sub_neg, abs_sub_comm]
    refine (i.2.1.2 (θ.symm y) (mem_univ _) (θ.symm z) (mem_univ _)).trans ?_
    calc i.1.2 * dist (B.e.1 (θ.symm y)) (B.e.1 (θ.symm z)) ^ holderExp
        ≤ i.1.2 * (M * dist y z ^ holderExp) := by gcongr; exact hιL y hy z hz
      _ = _ := by ring)
  set D : ℝ := 1 + max C 0 * M with hD
  have hD0 : 0 ≤ D := by positivity
  have hCD : ∀ i : B.LapData c k, C * (M * i.1.2) ≤ D * i.1.2 := by
    intro i
    have hΛ := i.nonneg
    calc C * (M * i.1.2) ≤ max C 0 * (M * i.1.2) := by gcongr; exact le_max_left _ _
      _ ≤ _ := by rw [hD]; linarith [show (1 + max C 0 * M) * i.1.2 =
          i.1.2 + max C 0 * (M * i.1.2) by ring]
  have hΛ0 : ∀ i : B.LapData c k, 0 ≤ i.1.2 := fun i => i.nonneg
  have e2 : ∀ j l, UHBd holderExp (fun i : B.LapData c k => i.1.2)
      (fun i => partialDeriv l (partialDeriv j (v i))) (closedBall c₀ r) := fun j l =>
    ⟨D, hD0, fun i => ⟨fun y hy => ((hest i).1 y hy l j).2.trans (hCD i), fun y hy z hz =>
      ((hest i).2 y hy z hz l j).trans (mul_le_mul_of_nonneg_right (hCD i)
        (Real.rpow_nonneg dist_nonneg _))⟩⟩
  have e1 : ∀ j, UHBd holderExp (fun i : B.LapData c k => i.1.2)
      (fun i => partialDeriv j (v i)) (closedBall c₀ r) := fun j =>
    uhbd_of_partial hΛ0 (fun i => contDiff_partialDeriv (hvs i) j) hD0
      (fun i y hy => ((hest i).1 y hy j j).1.trans (hCD i))
      (fun i y hy l => ((hest i).1 y hy l j).2.trans (hCD i)) hβ0.le hβ1.le
  have e0 : UHBd holderExp (fun i : B.LapData c k => i.1.2) v (closedBall c₀ r) := by
    refine uhbd_of_partial hΛ0 hvs hD0 (fun i y hy => ?_)
      (fun i y hy l => ((hest i).1 y hy l l).1.trans (hCD i)) hβ0.le hβ1.le
    rw [(hve i y (hrbR hy)).eq_of_nhds]
    refine (i.2.2 _).trans ?_
    have h1 : 0 ≤ max C 0 * M * i.1.2 := mul_nonneg (by positivity) (hΛ0 i)
    rw [hD]; linarith [show (1 + max C 0 * M) * i.1.2 = i.1.2 + max C 0 * M * i.1.2 by ring]
  have hX : ∀ a j, ∃ K : ℝ, HBd holderExp K (fun y => B.chartX p a y j) (closedBall c₀ r) :=
    fun a j => exists_hbd_of_contDiffOn ho hr0 h2rt (B.contDiffOn_chartX_apply p a j) hβ0.le hβ1.le
  have hXX : ∀ a b l j, ∃ K : ℝ, HBd holderExp K
      (fun y => B.chartX p b y l * B.chartX p a y j) (closedBall c₀ r) := fun a b l j =>
    exists_hbd_of_contDiffOn ho hr0 h2rt
      ((B.contDiffOn_chartX_apply p b l).mul (B.contDiffOn_chartX_apply p a j)) hβ0.le hβ1.le
  have hdX : ∀ a b j, ∃ K : ℝ, HBd holderExp K
      (fun y => fderiv ℝ (fun z => B.chartX p a z j) y (B.chartX p b y)) (closedBall c₀ r) :=
    fun a b j => exists_hbd_of_contDiffOn ho hr0 h2rt (B.contDiffOn_fderiv_chartX p a b j)
      hβ0.le hβ1.le
  -- the second jet in the chart
  have hjet : UHBd holderExp (fun i : B.LapData c k => i.1.2)
      (fun i y => B.jet2 i.1.1 (θ.symm y)) (closedBall c₀ r) := by
    have g1 : UHBd holderExp (fun i : B.LapData c k => i.1.2)
        (fun i y (a : Fin B.N) => ∑ j, B.chartX p a y j • partialDeriv j (v i) y)
        (closedBall c₀ r) :=
      uhbd_pi hΛ0 fun a => uhbd_sum _ fun j _ => (e1 j).smul (hX a j).choose_spec
    have g2 : UHBd holderExp (fun i : B.LapData c k => i.1.2)
        (fun i y (b a : Fin B.N) => ∑ j, (∑ l, (B.chartX p b y l * B.chartX p a y j) •
          partialDeriv l (partialDeriv j (v i)) y +
          fderiv ℝ (fun z => B.chartX p a z j) y (B.chartX p b y) • partialDeriv j (v i) y))
        (closedBall c₀ r) :=
      uhbd_pi hΛ0 fun b => uhbd_pi hΛ0 fun a => uhbd_sum _ fun j _ =>
        (uhbd_sum _ fun l _ => (e2 j l).smul (hXX a b l j).choose_spec).add
          ((e1 j).smul (hdX a b j).choose_spec)
    refine (e0.prodMk hΛ0 (g1.prodMk hΛ0 g2)).congr fun i y hy => ?_
    have hyR := hrbR hy
    refine Prod.ext (hve i y hyR).eq_of_nhds.symm (Prod.ext ?_ ?_)
    · funext a
      exact B.D_partial i.1.1 p (hbR hyR) (hve i y hyR) a
    · funext b a
      exact B.DD_partial i.1.1 p (hbR hyR) (hvs i) (hve i y hyR) a b
  -- back to the manifold
  obtain ⟨g, hg⟩ := exists_smth_of_chart p ζ f.tsupport_subset_chartAt_source
    (g := fun y : Eu m => y) contDiffOn_id
  obtain ⟨M', hM', hgL⟩ := B.exists_lipschitz g
  refine ⟨θ.source ∩ θ ⁻¹' ball c₀ r, θ.isOpen_inter_preimage isOpen_ball,
    ⟨mem_chart_source _ p, mem_ball_self hr0⟩, ?_⟩
  have hgU : ∀ x ∈ θ.source ∩ θ ⁻¹' ball c₀ r, g x = θ x := by
    intro x hx
    have h1 := hζ1 (θ x) (ball_subset_closedBall hx.2)
    rw [θ.left_inv hx.1] at h1
    rw [hg, h1, one_smul]
  refine UHBd.transfer (X := Eu m) (Y := B.Pt) (σ := fun x => θ x) (M := M') hβ0.le hΛ0
    (fun x hx => ball_subset_closedBall hx.2) (fun x hx z hz => ?_) (fun i x hx => ?_) hjet
  · have h1 := hgL x z
    rw [hgU x hx, hgU z hz, ← dist_eq_norm] at h1
    exact h1
  · exact congrArg (B.jet2 i.1.1) (θ.left_inv hx.1).symm

/-- The Schauder estimate for real functions on `S`. -/
theorem exists_schauder_real (hE : SchauderEstimate) {h : SymTensor m S} (hh : h ∈ Met m S)
    {c k : Fin B.N → Fin B.N → Smth S ℝ} (hk : ∀ a b x, k a b x = B.kco h a b x) :
    UHBd (X := B.Pt) holderExp (fun i : B.LapData c k => i.1.2) (fun i x => B.jet2 i.1.1 x)
      univ := by
  choose U hU hpU hest using B.exists_chart_estimate hE hh (c := c) hk
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun p => (hU p).mem_nhds (hpU p)
  have hcov : ∀ x : S, ∃ p : t, x ∈ U p := by
    intro x
    have h1 : x ∈ ⋃ p ∈ t, U p := by rw [ht]; exact mem_univ x
    simp only [mem_iUnion] at h1
    obtain ⟨p, hpt, hx⟩ := h1
    exact ⟨⟨p, hpt⟩, hx⟩
  exact uhbd_of_cover (X := B.Pt) (ι := t) (U := fun p => U p) holderExp_pos (fun i => i.nonneg)
    (fun p => hU p) hcov fun p => hest p

section Vector

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W']

/-- A linear map of the values, applied to the second jets. -/
noncomputable def jetMap (K : ℕ) (ℓ : W →L[ℝ] W') : Jet2 K W →L[ℝ] Jet2 K W' :=
  ℓ.prodMap ((ContinuousLinearMap.piMap fun _ => ℓ).prodMap
    (ContinuousLinearMap.piMap fun _ => ContinuousLinearMap.piMap fun _ => ℓ))

theorem jet2_clm (ℓ : W →L[ℝ] W') (φ : Smth S W) (φ' : Smth S W') (h : ∀ x, φ' x = ℓ (φ x))
    (x : S) : B.jet2 φ' x = jetMap B.N ℓ (B.jet2 φ x) := by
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
  exact Prod.ext (h x) (Prod.ext (funext fun a => h1 x a)
    (funext fun b => funext fun a => h2 x b a))

/-- **The Schauder estimate on `S`** for the Laplace operator of a Riemannian metric and smooth
functions with values in `ℝ^N`. The interior Schauder estimate in `ℝ^m` is a hypothesis. -/
theorem exists_schauder (hE : SchauderEstimate) {h : SymTensor m S} (hh : h ∈ Met m S)
    {c k : Fin B.N → Fin B.N → Smth S ℝ} (hk : ∀ a b x, k a b x = B.kco h a b x) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Smth S (Eu N)) (Λ : ℝ),
      HBd holderExp Λ (fun x : B.Pt => B.lapS c k φ x) univ → (∀ x, ‖φ x‖ ≤ Λ) →
        HBd holderExp (C * Λ) (fun x : B.Pt => B.jet2 φ x) univ := by
  obtain ⟨C, hC, h1⟩ := B.exists_schauder_real hE hh (c := c) hk
  let ℓ : Fin N → ℝ →L[ℝ] Eu N := fun n => ContinuousLinearMap.toSpanSingleton ℝ (stdE n)
  refine ⟨∑ n, ‖jetMap B.N (ℓ n)‖ * C, Finset.sum_nonneg fun n _ => by positivity,
    fun φ Λ h2 h3 => ?_⟩
  let pr : Fin N → Eu N →L[ℝ] ℝ := fun n => EuclideanSpace.proj n
  have hpr : ∀ n (w : Eu N), ‖pr n w‖ ≤ ‖w‖ := fun n w => PiLp.norm_apply_le w n
  let φn : Fin N → Smth S ℝ := fun n => ⟨fun x => pr n (φ x), (pr n).contMDiff.comp φ.contMDiff⟩
  have h4 : ∀ n, HBd holderExp Λ (fun x : B.Pt => B.lapS c k (φn n) x) univ := by
    intro n
    have h5 : ∀ x : S, B.lapS c k (φn n) x = pr n (B.lapS c k φ x) := fun x =>
      B.lapS_clm c k (pr n) φ (φn n) (fun _ => rfl) x
    refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
    · exact (congrArg norm (h5 x)).le.trans ((hpr n _).trans (h2.1 x hx))
    · refine (congrArg norm (congrArg₂ (fun s t : ℝ => s - t) (h5 x) (h5 y))).le.trans ?_
      refine (congrArg norm (map_sub (pr n) _ _).symm).le.trans ?_
      exact (hpr n _).trans (h2.2 x hx y hy)
  have h6 : ∀ n, HBd holderExp (C * Λ) (fun x : B.Pt => B.jet2 (φn n) x) univ := fun n =>
    h1 ⟨(φn n, Λ), h4 n, fun x => (hpr n _).trans (h3 x)⟩
  have h7 := HBd.sum Finset.univ fun n (_ : n ∈ Finset.univ) => (h6 n).clm (jetMap B.N (ℓ n))
  have e1 : ∑ n, ‖jetMap B.N (ℓ n)‖ * (C * Λ) = (∑ n, ‖jetMap B.N (ℓ n)‖ * C) * Λ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e1] at h7
  refine h7.congr fun x _ => ?_
  have h8 : ∀ n, B.jet2 (φn n) x = jetMap B.N (pr n) (B.jet2 φ x) := fun n =>
    B.jet2_clm (pr n) φ (φn n) (fun _ => rfl) x
  have h9 : ∀ w : Eu N, w = ∑ n, ℓ n (pr n w) := fun w => eq_sum_stdE w
  calc B.jet2 φ x = ∑ n, jetMap B.N (ℓ n) (jetMap B.N (pr n) (B.jet2 φ x)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [Prod.fst_sum]
          exact h9 _
        · funext a
          rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
          exact h9 _
        · funext b a
          rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_apply, Finset.sum_apply]
          exact h9 _
    _ = _ := Finset.sum_congr rfl fun n _ => congrArg _ (h8 n).symm

/-- **The a priori estimate on the space of jets:** `‖u‖ ≤ C (‖L u‖ + ‖V u‖)` for the Laplace
operator `L` of a Riemannian metric, with a compact operator `V`. The interior Schauder estimate in
`ℝ^m` is a hypothesis. -/
theorem exists_jet_estimate (hE : SchauderEstimate) {h : SymTensor m S} (hh : h ∈ Met m S)
    {c k : Fin B.N → Fin B.N → Smth S ℝ} (hk : ∀ a b x, k a b x = B.kco h a b x) (N : ℕ)
    {L : B.JetSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)}
    (hL : ∀ u (x : B.Pt), B.gradAt (L u) x = lapJ c k x (B.jetAt u x)) :
    ∃ (C : ℝ) (V : B.JetSpace (Eu N) →L[ℝ] B.GradSpace (Eu N)), IsCompactOperator V ∧
      ∀ u, ‖u‖ ≤ C * (‖L u‖ + ‖V u‖) := by
  obtain ⟨V, hV, hVc⟩ := B.exists_jet1Op (W := Eu N)
    (ContinuousLinearMap.fst ℝ (Eu N) (Fin B.N → Eu N))
  obtain ⟨C, hC, h1⟩ := B.exists_schauder hE hh (c := c) hk N
  refine ⟨C, V, hVc, fun u => ?_⟩
  refine (B.denseRange_toJet (W := Eu N)).induction_on
    (p := fun u => ‖u‖ ≤ C * (‖L u‖ + ‖V u‖)) u ?_ fun φ => ?_
  · exact isClosed_le continuous_norm (continuous_const.mul
      (L.continuous.norm.add V.continuous.norm))
  · set u := B.toJet (Eu N) φ with hu
    have h2 : ∀ x : S, B.gradAt (L u) x = B.lapS c k φ x := fun x =>
      (hL u x).trans (congrArg (lapJ c k x) (B.jetAt_toJet φ x))
    have h3 : ∀ x : S, B.gradAt (V u) x = φ x := fun x =>
      (hV u x).trans (congrArg Prod.fst (B.jet1At_toJet φ x))
    have h4 : HBd holderExp (‖L u‖ + ‖V u‖) (fun x : B.Pt => B.lapS c k φ x) univ :=
      ((B.gradAt_hbd (L u)).mono (le_add_of_nonneg_right (norm_nonneg _))).congr
        fun x _ => (h2 x).symm
    have h5 : ∀ x, ‖φ x‖ ≤ ‖L u‖ + ‖V u‖ := fun x =>
      ((congrArg norm (h3 x).symm).le.trans ((B.gradAt_hbd (V u)).1 x (mem_univ _))).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    have h6 := h1 φ _ h4 h5
    exact Holder.norm_le (h := B.jetIncl (Eu N) u) (by positivity)
      (h6.congr fun x _ => B.jetAt_toJet φ x)

end Vector

end Ambient

end DistinctAreas
