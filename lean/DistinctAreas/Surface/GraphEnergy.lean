/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.GraphArea
public import DistinctAreas.Surface.Lagrangian
public import DistinctAreas.Geometry.AreaMeasure
public import DistinctAreas.Main.GradientModel

/-!
# The functional near the base immersion and the area

For metrics near `g₀` and small jets the functional is the area of a map plus a nonnegative
remainder: the penalty, and the part of the density that comes from the normal directions of `M`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m}

/-- A function of three variables is continuous for another order of the variables. -/
private theorem continuous_swap_args {X Y Z R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace R] (F : X → Y → Z → R)
    (h : Continuous fun p : X × Y × Z => F p.1 p.2.1 p.2.2) :
    Continuous fun z : (X × Z) × Y => F z.1.1 z.2 z.1.2 := by
  have h1 : Continuous fun z : (X × Z) × Y => (z.1.1, z.2, z.1.2) := by fun_prop
  exact h.comp h1

theorem continuous_bil {X : Type*} [TopologicalSpace X] {N : ℕ} {b : X → BForm (Eu N)}
    {v w : X → Eu N} (hb : Continuous b) (hv : Continuous v) (hw : Continuous w) :
    Continuous fun x => BForm.bil (b x) (v x) (w x) :=
  (((BForm.bil (V := Eu N)).continuous.comp hb).clm_apply hv).clm_apply hw

/-- The field of a metric is continuous. -/
theorem Ambient.continuous_metric_field (A : Ambient M) (g : SymTensor n M) :
    Continuous (A.metric g) := by
  have h1 := (A.contDiff_tensor (isSmoothPath_line g 0)).continuous.comp
    (continuous_const.prodMk continuous_id : Continuous fun z : Eu A.N => ((0 : ℝ), z))
  have h2 : Continuous (A.tensor g) := h1.congr fun z => by simp
  exact h2.add A.contDiff_normal.continuous

theorem BForm.continuous_mat {N : ℕ} : Continuous (BForm.mat (K := N)) :=
  continuous_matrix fun _ _ => continuous_bil continuous_id continuous_const continuous_const

namespace Ambient

variable (B : Ambient S) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_jet1At_le_norm (u : B.JetSpace W) (x : B.Pt) : ‖B.jet1At u x‖ ≤ ‖u‖ := by
  have h1 : ‖B.jetAt u x‖ ≤ ‖u‖ :=
    ((B.jetIncl W u).1.1.norm_coe_le_norm x).trans (norm_fst_le (B.jetIncl W u).1)
  exact (max_le (norm_fst_le _) ((norm_fst_le _).trans (norm_snd_le _))).trans h1

/-- The first jets are bounded by the norm in the space of jets. -/
theorem norm_jet1_le (u : Smth S W) (x : S) : ‖B.jet1 u x‖ ≤ ‖B.toJet W u‖ := by
  rw [← B.jet1At_toJet]
  exact B.norm_jet1At_le_norm _ x

theorem jet1_add_smul (u v : Smth S W) (c : ℝ) (x : S) :
    B.jet1 (u + c • v : Smth S W) x = B.jet1 u x + c • B.jet1 v x := by
  have h1 : B.DS (W := W) (u + c • v) = B.DS (W := W) u + c • B.DS (W := W) v := by
    rw [map_add, map_smul]
  exact Prod.ext rfl (DFunLike.congr_fun h1 x)

theorem jet1_zero (x : S) : B.jet1 (0 : Smth S W) x = 0 :=
  Prod.ext rfl (DFunLike.congr_fun (map_zero (B.DS (W := W))) x)

theorem continuous_jet1 (u : Smth S W) : Continuous (B.jet1 u) :=
  u.contMDiff.continuous.prodMk (B.contMDiff_D u.contMDiff).continuous

end Ambient

namespace Base

variable (𝓑 : Base M S)

/-! ### The region -/

theorem continuous_position : Continuous fun p : Eu 𝓑.B.N × 𝓑.J1 => 𝓑.position p.1 p.2 :=
  ((𝓑.B.contDiff_ext 𝓑.F₀.contMDiff).continuous.comp continuous_fst).add
    (((𝓑.B.contDiff_ext 𝓑.P.contMDiff).continuous.comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd))

theorem continuous_tangent (a : Fin 𝓑.B.N) :
    Continuous fun p : Eu 𝓑.B.N × 𝓑.J1 => 𝓑.tangent p.1 p.2 a := by
  have h1 := (𝓑.B.contDiff_ext (𝓑.B.contMDiff_D 𝓑.F₀.contMDiff)).continuous
  have h2 := (𝓑.B.contDiff_ext 𝓑.P.contMDiff).continuous
  have h3 := (𝓑.B.contDiff_ext (𝓑.B.contMDiff_D 𝓑.P.contMDiff)).continuous
  refine ((((continuous_apply a).comp h1).comp continuous_fst).add
    ((h2.comp continuous_fst).clm_apply ?_)).add
      ((((continuous_apply a).comp h3).comp continuous_fst).clm_apply ?_)
  · exact (continuous_apply a).comp (continuous_snd.comp continuous_snd)
  · exact continuous_fst.comp continuous_snd

/-- The quotient of the determinants is continuous along smooth paths of metrics. -/
theorem continuous_quot {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) :
    Continuous fun p : ℝ × S × 𝓑.J1 => 𝓑.quot (γ p.1) p.2.1 p.2.2 := by
  have hz : Continuous fun p : ℝ × S × 𝓑.J1 => (𝓑.B.e.1 p.2.1, p.2.2) :=
    (𝓑.B.e.2.1.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  have hpos : Continuous fun p : ℝ × S × 𝓑.J1 => 𝓑.position (𝓑.B.e.1 p.2.1) p.2.2 :=
    𝓑.continuous_position.comp hz
  have hmet : Continuous fun p : ℝ × S × 𝓑.J1 =>
      𝓑.A.metric (γ p.1) (𝓑.position (𝓑.B.e.1 p.2.1) p.2.2) :=
    ((𝓑.A.contDiff_tensor hγ).continuous.comp (continuous_fst.prodMk hpos)).add
      (𝓑.A.contDiff_normal.continuous.comp hpos)
  have htan : ∀ a, Continuous fun p : ℝ × S × 𝓑.J1 => 𝓑.tangent (𝓑.B.e.1 p.2.1) p.2.2 a :=
    fun a => (𝓑.continuous_tangent a).comp hz
  have hnor : Continuous fun p : ℝ × S × 𝓑.J1 => (𝓑.B.normal (𝓑.B.e.1 p.2.1)).mat :=
    BForm.continuous_mat.comp (𝓑.B.contDiff_normal.continuous.comp (continuous_fst.comp hz))
  refine Continuous.div (Continuous.matrix_det (continuous_matrix fun a a' => ?_))
    (Continuous.matrix_det (BForm.continuous_mat.comp
      ((𝓑.B.continuous_metric_field 𝓑.pull).comp (continuous_fst.comp hz)))) fun p =>
        (𝓑.B.posDef_metric 𝓑.pull_mem_Met _).det_pos.ne'
  exact (continuous_bil hmet (htan a) (htan a')).add (hnor.matrix_elem a a')

/-- The graph of the function zero is the base immersion. -/
theorem graph_zero : 𝓑.graph 0 = 𝓑.A.e.1 ∘ 𝓑.f₀ := by
  funext x
  change 𝓑.F₀ x + 𝓑.P x 0 = _
  rw [map_zero, add_zero]
  rfl

/-- For the metric `g₀` and the jet zero the quotient of the determinants is `1`. -/
theorem quot_zero (x : S) : 𝓑.quot 𝓑.g₀ x 0 = 1 := by
  rw [← 𝓑.B.jet1_zero x, 𝓑.quot_embed 𝓑.g₀ 𝓑.smooth 𝓑.graph_zero, ← form_pull]
  exact div_self (posDef_form 𝓑.pull_mem_Met x).det_pos.ne'

/-- For metrics near `g₀` and small jets, the points stay near `M`, and the quotient of the
determinants is at least `1/2`. -/
theorem exists_region : ∃ U ∈ 𝓝 𝓑.g₀, ∃ r > (0 : ℝ), ∀ g ∈ U, ∀ (x : S) (ξ : 𝓑.J1), ‖ξ‖ < r →
    𝓑.position (𝓑.B.e.1 x) ξ ∈ 𝓑.A.O₁ ∧ 1 / 2 < 𝓑.quot g x ξ := by
  have := firstCountable_tensors (M := M)
  obtain ⟨b, hb⟩ := (𝓝 𝓑.g₀).exists_antitone_basis
  by_contra! hcon
  have h1 : ∀ j : ℕ, ∃ g ∈ b j, ∃ (x : S) (ξ : 𝓑.J1), ‖ξ‖ < 1 / ((j : ℝ) + 1) ∧
      (𝓑.position (𝓑.B.e.1 x) ξ ∈ 𝓑.A.O₁ → 𝓑.quot g x ξ ≤ 1 / 2) :=
    fun j => hcon (b j) (hb.mem j) _ (by positivity)
  choose s hs x ξ hξ hn using h1
  obtain ⟨ν, hν⟩ := exists_smoothPath (hb.tendsto hs)
  let φ : ℕ → ℕ := fun j => max (ν j) j
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := hν φ fun j => le_max_left _ _
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_id
  have h2 : ∀ᶠ p : ℝ × 𝓑.J1 in 𝓝 (0, 0), ∀ y ∈ (univ : Set S),
      𝓑.position (𝓑.B.e.1 y) p.2 ∈ 𝓑.A.O₁ ∧ 1 / 2 < 𝓑.quot (γ p.1) y p.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h3 : Continuous fun z : (ℝ × 𝓑.J1) × S => 𝓑.position (𝓑.B.e.1 z.2) z.1.2 :=
      𝓑.continuous_position.comp ((𝓑.B.e.2.1.continuous.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))
    have h4 : Continuous fun z : (ℝ × 𝓑.J1) × S => 𝓑.quot (γ z.1.1) z.2 z.1.2 :=
      continuous_swap_args (fun t y ξ => 𝓑.quot (γ t) y ξ) (𝓑.continuous_quot hγ)
    have h5 : 𝓑.position (𝓑.B.e.1 y) 0 ∈ 𝓑.A.O₁ := by
      rw [← 𝓑.B.jet1_zero y, position_jet1, graph_zero]
      exact 𝓑.A.e_mem_one _
    refine (h3.continuousAt.eventually (𝓑.A.isOpen_one.mem_nhds h5)).and
      (continuousAt_const.eventually_lt h4.continuousAt ?_)
    change 1 / 2 < 𝓑.quot (γ 0) y 0
    rw [hγ0, quot_zero]
    norm_num
  have h3 : Tendsto (fun j => ξ (φ j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => (hξ (φ j)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ)
  have h4 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j, ξ (φ j))) atTop (𝓝 (0, 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).prodMk_nhds h3
  obtain ⟨j, hj⟩ := (h4.eventually h2).exists
  obtain ⟨h5, h6⟩ := hj (x (φ j)) (mem_univ _)
  simp only [hγ1] at h6
  exact absurd (hn (φ j) h5) (not_le.2 h6)

/-! ### The penalty -/

/-- The penalty for a multiple of a function, added to a function without penalty. -/
theorem penalty_add_smul (z : Eu 𝓑.B.N) {ξ : 𝓑.J1} (η : 𝓑.J1) (c : ℝ) (h0 : 𝓑.rest z ξ = 0)
    (h1 : ∀ a, 𝓑.restD z ξ a = 0) : 𝓑.penalty z (ξ + c • η) = c ^ 2 * 𝓑.penalty z η := by
  have h2 : 𝓑.rest z (ξ + c • η) = c • 𝓑.rest z η := by
    have h3 : 𝓑.rest z (ξ + c • η) = 𝓑.rest z ξ + c • 𝓑.rest z η := by
      simp only [rest, Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_sub]
      abel
    rw [h3, h0, zero_add]
  have h4 : ∀ a, 𝓑.restD z (ξ + c • η) a = c • 𝓑.restD z η a := by
    intro a
    have h3 : 𝓑.restD z (ξ + c • η) a = 𝓑.restD z ξ a + c • 𝓑.restD z η a := by
      simp only [restD, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, map_add, map_smul, smul_sub]
      abel
    rw [h3, h1, zero_add]
  simp only [penalty, h2, h4, map_smul, _root_.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', mul_add, Finset.mul_sum]
  congr 2
  · ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => by ring

theorem penalty_eq_zero (z : Eu 𝓑.B.N) {ξ : 𝓑.J1} (h0 : 𝓑.rest z ξ = 0)
    (h1 : ∀ a, 𝓑.restD z ξ a = 0) : 𝓑.penalty z ξ = 0 := by
  have h2 := 𝓑.penalty_add_smul z (0 : 𝓑.J1) 0 h0 h1
  simpa using h2

theorem continuous_penalty (u : Smth S (Eu 𝓑.A.N)) :
    Continuous fun x : S => 𝓑.penalty (𝓑.B.e.1 x) (𝓑.B.jet1 u x) := by
  have he : Continuous 𝓑.B.e.1 := 𝓑.B.e.2.1.continuous
  have hs : Continuous fun x => 𝓑.B.ext 𝓑.scal (𝓑.B.e.1 x) :=
    (𝓑.B.contDiff_ext 𝓑.scal.contMDiff).continuous.comp he
  have hj := 𝓑.B.continuous_jet1 u
  have h2 := (𝓑.B.contDiff_ext 𝓑.P.contMDiff).continuous.comp he
  have h3 := (𝓑.B.contDiff_ext (𝓑.B.contMDiff_D 𝓑.P.contMDiff)).continuous.comp he
  have hr : Continuous fun x => 𝓑.rest (𝓑.B.e.1 x) (𝓑.B.jet1 u x) :=
    hj.fst.sub (h2.clm_apply hj.fst)
  have hrD : ∀ a, Continuous fun x => 𝓑.restD (𝓑.B.e.1 x) (𝓑.B.jet1 u x) a := fun a =>
    (((continuous_apply a).comp hj.snd).sub (h2.clm_apply ((continuous_apply a).comp hj.snd))).sub
      (((continuous_apply a).comp h3).clm_apply hj.fst)
  have hm : Continuous fun x => (𝓑.B.metric 𝓑.pull (𝓑.B.e.1 x)).mat :=
    BForm.continuous_mat.comp ((𝓑.B.continuous_metric_field 𝓑.pull).comp he)
  have hi : Continuous fun x => ((𝓑.B.metric 𝓑.pull (𝓑.B.e.1 x)).mat)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hm.matrix_det.inv₀ fun x => (𝓑.B.posDef_metric 𝓑.pull_mem_Met _).det_pos.ne').smul
      hm.matrix_adjugate
  refine ((continuous_bil hs hr hr).add (continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun a' _ => ?_)).div_const 2
  exact (hi.matrix_elem a a').mul (continuous_bil hs (hrD a) (hrD a'))

/-! ### The density -/

theorem smoothSqrt_eq {s : ℝ} (hs : 1 / 4 ≤ s) : smoothSqrt s = √s :=
  exists_smooth_sqrt.choose_spec.2 s hs

/-- In the region the Lagrangian is the density of the area plus the penalty. -/
theorem lag_jet1 (g : SymTensor n M) (x : S) {ξ : 𝓑.J1} (h : 1 / 2 < 𝓑.quot g x ξ) :
    𝓑.lag g (𝓑.B.e.1 x, ξ) = √(𝓑.quot g x ξ) + 𝓑.penalty (𝓑.B.e.1 x) ξ := by
  rw [← smoothSqrt_eq (by linarith)]
  rfl

/-- The relative density as a quotient of determinants of matrices. -/
theorem relativeDensity_eq (g : SymTensor n M) (h : SymTensor m S) (f : S → M) (x : S) :
    relativeDensity g h f x = √((formMat (pullTensor g f x)).det / (formMat (form h x)).det) := rfl

/-- The density of the projection of the graph is at most the density in the Lagrangian. -/
theorem relativeDensity_le {g : SymTensor n M} (hg : g ∈ Met n M) (u : Smth S (Eu 𝓑.A.N)) {x : S}
    (hx : 𝓑.graph u x ∈ 𝓑.A.O₁) :
    relativeDensity g 𝓑.pull (𝓑.A.ρ ∘ 𝓑.graph u) x ≤ √(𝓑.quot g x (𝓑.B.jet1 u x)) := by
  rw [relativeDensity_eq, quot_jet1]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (posDef_form 𝓑.pull_mem_Met x).det_pos.le)
  let T : Eu m →L[ℝ] Eu 𝓑.A.N := fderiv ℝ 𝓑.A.q (𝓑.graph u x) ∘L dEu (𝓑.graph u) x
  let C : Bil m := (Ambient.euclid 𝓑.A.N).pullBack T
  have h1 : formMat ((𝓑.A.metric g (𝓑.graph u x)).pullBack (dEu (𝓑.graph u) x)) =
      formMat (pullTensor g (𝓑.A.ρ ∘ 𝓑.graph u) x) + formMat C := by
    ext i j
    exact 𝓑.A.bil_metric_map g (𝓑.contMDiff_graph u) hx _ _
  rw [h1]
  refine det_le_det_add (posSemidef_formMat (fun v w => form_symm g _ _ _) fun v => ?_)
    (posSemidef_formMat (fun v w => (real_inner_comm (T w) (T v) : inner ℝ (T v) (T w) = _))
      fun v => (real_inner_self_nonneg : 0 ≤ inner ℝ (T v) (T v)))
  rcases eq_or_ne (dMan (𝓑.A.ρ ∘ 𝓑.graph u) x v) 0 with h2 | h2
  · rw [pullTensor_apply, h2]
    simp
  · exact (hg _ _ h2).le

/-- For a graph that lies in `M` the density in the Lagrangian is the density of the area. -/
theorem relativeDensity_embed (g : SymTensor n M) {u : Smth S (Eu 𝓑.A.N)} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hu : 𝓑.graph u = 𝓑.A.e.1 ∘ f) (x : S) :
    relativeDensity g 𝓑.pull f x = √(𝓑.quot g x (𝓑.B.jet1 u x)) := by
  rw [relativeDensity_eq, 𝓑.quot_embed g hf hu]

end Base

/-! ### Areas as integrals -/

section Area

variable {h : SymTensor m S} {f : S → M} {q : S → ℝ}

theorem isFiniteMeasure_area (h : SymTensor m S) : IsFiniteMeasure (areaMeasure h S id) :=
  ⟨lt_top_iff_ne_top.2 (areaMeasure_univ_ne_top h S contMDiff_id)⟩

theorem integrable_area (h : SymTensor m S) {q : S → ℝ} (hq : Continuous q) :
    Integrable q (areaMeasure h S id) :=
  have := isFiniteMeasure_area h
  hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace q)

/-- The area of a map is the integral of its relative density. -/
theorem areaMeasure_univ_eq (g : SymTensor n M) (hh : h ∈ Met m S)
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) : areaMeasure g S f univ =
      ∫⁻ x, ENNReal.ofReal (relativeDensity g h f x) ∂(areaMeasure h S id) := by
  rw [areaMeasure_eq_withDensity g hh hf, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

/-- The area is at most the integral of a continuous upper bound of the density. -/
theorem area_le_integral (g : SymTensor n M) (hh : h ∈ Met m S) (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hq : Continuous q) (h0 : ∀ x, 0 ≤ q x) (hle : ∀ x, relativeDensity g h f x ≤ q x) :
    (areaMeasure g S f).real univ ≤ ∫ x, q x ∂(areaMeasure h S id) := by
  refine ENNReal.toReal_le_of_le_ofReal (integral_nonneg h0) ?_
  rw [areaMeasure_univ_eq g hh hf, ofReal_integral_eq_lintegral_ofReal (integrable_area h hq)
    (Eventually.of_forall h0)]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)

/-- The area is the integral of the density if the density is continuous. -/
theorem area_eq_integral (g : SymTensor n M) (hh : h ∈ Met m S) (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hq : Continuous q) (h0 : ∀ x, 0 ≤ q x) (heq : ∀ x, relativeDensity g h f x = q x) :
    (areaMeasure g S f).real univ = ∫ x, q x ∂(areaMeasure h S id) := by
  rw [Measure.real, areaMeasure_univ_eq g hh hf]
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_area h hq) (Eventually.of_forall h0),
    ENNReal.toReal_ofReal (integral_nonneg h0)]

end Area

end DistinctAreas
