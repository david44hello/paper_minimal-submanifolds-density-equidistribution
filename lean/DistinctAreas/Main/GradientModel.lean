/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Assembly
public import DistinctAreas.Analysis.C1Lip
public import DistinctAreas.Analysis.Reduction
public import DistinctAreas.Analysis.Proper
public import DistinctAreas.Analysis.FredholmCompact

/-!
# Local models from families of functionals

A family of functionals on a Banach space `U`, one for each tensor, with gradients in a second
Banach space, gives a local model near each point at which the derivative of the gradient is a
Fredholm operator. It is enough to know the regularity along smooth paths of tensors.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric ContinuousLinearMap

namespace DistinctAreas

/-- The space of tensors is first countable. -/
theorem firstCountable_tensors {n : ℕ} {M : ClosedManifold n} :
    FirstCountableTopology (SymTensor n M) :=
  @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ secondCountable_symTensor

/-- The space of tensors is regular. -/
theorem regularSpace_tensors {n : ℕ} {M : ClosedManifold n} : RegularSpace (SymTensor n M) :=
  @IsTopologicalAddGroup.regularSpace _ _ _ isTopologicalAddGroup_symTensor

/-- The Fredholm operators form an open set. -/
theorem eventually_isFredholm {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : U →L[ℝ] F} (hL : L.IsFredholm) :
    ∀ᶠ T in 𝓝 L, T.IsFredholm := by
  obtain ⟨R, hR⟩ := hL.exists_isQuasiInverse
  have h1 : IsCompactOperator (R ∘L L - ContinuousLinearMap.id ℝ U) := by
    refine isCompactOperator_of_finiteRange ?_
    exact Module.Finite.iff_fg.2
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hR.1).fg_range
  have h2 : IsCompactOperator (L ∘L R - ContinuousLinearMap.id ℝ F) := by
    refine isCompactOperator_of_finiteRange ?_
    exact Module.Finite.iff_fg.2
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hR.2).fg_range
  have h3 : ∀ᶠ T in 𝓝 L, IsUnit (ContinuousLinearMap.id ℝ U + R ∘L (T - L)) := by
    have hc : Continuous fun T : U →L[ℝ] F => ContinuousLinearMap.id ℝ U + R ∘L (T - L) :=
      continuous_const.add (continuous_const.clm_comp (continuous_id.sub continuous_const))
    refine hc.continuousAt.eventually (Units.isOpen.mem_nhds ?_)
    change IsUnit (ContinuousLinearMap.id ℝ U + R ∘L (L - L))
    rw [sub_self, comp_zero, add_zero]
    exact isUnit_one
  have h4 : ∀ᶠ T in 𝓝 L, IsUnit (ContinuousLinearMap.id ℝ F + (T - L) ∘L R) := by
    have hc : Continuous fun T : U →L[ℝ] F => ContinuousLinearMap.id ℝ F + (T - L) ∘L R :=
      continuous_const.add ((continuous_id.sub continuous_const).clm_comp continuous_const)
    refine hc.continuousAt.eventually (Units.isOpen.mem_nhds ?_)
    change IsUnit (ContinuousLinearMap.id ℝ F + (L - L) ∘L R)
    rw [sub_self, zero_comp, add_zero]
    exact isUnit_one
  filter_upwards [h3, h4] with T hT1 hT2
  obtain ⟨a, ha⟩ := hT1
  obtain ⟨b, hb⟩ := hT2
  refine isFredholm_of_parametrix (R := R ∘L (↑b⁻¹ : F →L[ℝ] F))
    (S := (↑a⁻¹ : U →L[ℝ] U) ∘L R) ?_ ?_
  · have e : T ∘L (R ∘L (↑b⁻¹ : F →L[ℝ] F)) - ContinuousLinearMap.id ℝ F =
        (L ∘L R - ContinuousLinearMap.id ℝ F) ∘L (↑b⁻¹ : F →L[ℝ] F) := by
      have h5 : (b : F →L[ℝ] F) ∘L (↑b⁻¹ : F →L[ℝ] F) = ContinuousLinearMap.id ℝ F := b.mul_inv
      have h6 : T ∘L R = (b : F →L[ℝ] F) + (L ∘L R - ContinuousLinearMap.id ℝ F) := by
        rw [hb]; ext v; simp; abel
      rw [← comp_assoc, h6, add_comp, h5]
      abel
    rw [e]
    exact h2.comp_clm _
  · have e : ((↑a⁻¹ : U →L[ℝ] U) ∘L R) ∘L T - ContinuousLinearMap.id ℝ U =
        (↑a⁻¹ : U →L[ℝ] U) ∘L (R ∘L L - ContinuousLinearMap.id ℝ U) := by
      have h5 : (↑a⁻¹ : U →L[ℝ] U) ∘L (a : U →L[ℝ] U) = ContinuousLinearMap.id ℝ U := a.inv_mul
      have h6 : R ∘L T = (a : U →L[ℝ] U) + (R ∘L L - ContinuousLinearMap.id ℝ U) := by
        rw [ha]; ext v; simp; abel
      rw [comp_assoc, h6, comp_add, h5]
      abel
    rw [e]
    exact h1.clm_comp _

/-- A family of functionals `energy g` on a Banach space `U`, with gradients `grad g` in a Banach
space `F` and the derivative `deriv g k` in the direction of a tensor `k`, that is regular along
smooth paths of tensors: the functional and the gradient are smooth in the time and in `U` together,
and the gradient is bounded and Lipschitz on bounded sets. -/
structure GradientFamily {n : ℕ} (M : ClosedManifold n) (U F : Type) [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The functional. -/
  energy : SymTensor n M → U → ℝ
  /-- The derivative of the functional in the direction of a tensor. -/
  deriv : SymTensor n M → SymTensor n M → U → ℝ
  /-- The gradient. -/
  grad : SymTensor n M → U → F
  /-- The pairing between gradients and vectors. -/
  pair : F →L[ℝ] U →L[ℝ] ℝ
  contDiff_energy : ∀ γ : ℝ → SymTensor n M, IsSmoothPath γ →
    ContDiff ℝ ∞ fun p : ℝ × U => energy (γ p.1) p.2
  contDiff_grad : ∀ γ : ℝ → SymTensor n M, IsSmoothPath γ →
    ContDiff ℝ ∞ fun p : ℝ × U => grad (γ p.1) p.2
  blip_grad : ∀ γ : ℝ → SymTensor n M, IsSmoothPath γ → ∀ R : ℝ,
    BLip (fun p : ℝ × U => grad (γ p.1) p.2) (closedBall 0 R)
  fderiv_energy : ∀ g u v, fderiv ℝ (energy g) u v = pair (grad g u) v
  hasDerivAt_time : ∀ γ γ' : ℝ → SymTensor n M, HasPathDeriv γ γ' → ∀ t u,
    HasDerivAt (fun s => energy (γ s) u) (deriv (γ t) (γ' t) u) t
  continuous_deriv : ∀ γ κ : ℝ → SymTensor n M, IsSmoothPath γ → IsSmoothPath κ →
    Continuous fun p : ℝ × U => deriv (γ p.1) (κ p.1) p.2

namespace GradientFamily

variable {n : ℕ} {M : ClosedManifold n} {U F : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (𝓖 : GradientFamily M U F)

/-- The energy converges along convergent sequences. -/
theorem tendsto_energy {s : ℕ → SymTensor n M} {g : SymTensor n M} (hs : Tendsto s atTop (𝓝 g))
    {u : ℕ → U} {v : U} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => 𝓖.energy (s j) (u j)) atTop (𝓝 (𝓖.energy g v)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ν, hν⟩ := exists_smoothPath (hs.comp hns)
  let φ : ℕ → ℕ := fun j => max (ν j) j
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := hν φ fun j => le_max_left _ _
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_id
  refine ⟨φ, ?_⟩
  have h3 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j, u (ns (φ j)))) atTop (𝓝 (0, v)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).prodMk_nhds
      ((hu.comp hns).comp hφ)
  have h4 := ((𝓖.contDiff_energy γ hγ).continuous.tendsto (0, v)).comp h3
  simp only [Function.comp_def, hγ1, hγ0] at h4
  exact h4

/-- The derivative of the energy converges along convergent sequences. -/
theorem tendsto_deriv {s k : ℕ → SymTensor n M} {g k₀ : SymTensor n M}
    (hs : Tendsto s atTop (𝓝 g)) (hk : Tendsto k atTop (𝓝 k₀)) {u : ℕ → U} {v : U}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => 𝓖.deriv (s j) (k j) (u j)) atTop (𝓝 (𝓖.deriv g k₀ v)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ν, hν⟩ := exists_smoothPath (hs.comp hns)
  obtain ⟨ν', hν'⟩ := exists_smoothPath (hk.comp hns)
  let φ : ℕ → ℕ := fun j => max (max (ν j) (ν' j)) j
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := hν φ fun j => (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨κ, hκ, hκ1, hκ0⟩ := hν' φ fun j => (le_max_right _ _).trans (le_max_left _ _)
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_id
  refine ⟨φ, ?_⟩
  have h3 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j, u (ns (φ j)))) atTop (𝓝 (0, v)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).prodMk_nhds
      ((hu.comp hns).comp hφ)
  have h4 := ((𝓖.continuous_deriv γ κ hγ hκ).tendsto (0, v)).comp h3
  simp only [Function.comp_def, hγ1, hγ0, hκ1, hκ0] at h4
  exact h4

/-- The gradient is regular near every point, in the sense of `Analysis/Proper`. -/
theorem isRegularNear (u₀ : U) : IsRegularNear 𝓖.grad univ u₀ 1 := by
  intro g _ s hs
  obtain ⟨ν, hν⟩ := exists_smoothPath hs
  let φ : ℕ → ℕ := fun j => (∑ i ∈ Finset.range (j + 1), ν i) + j
  have hφν : ∀ j, ν j ≤ φ j := fun j =>
    (Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ j)).trans
      (Nat.le_add_right _ _)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    change (∑ i ∈ Finset.range (j + 1), ν i) + j < (∑ i ∈ Finset.range (j + 1 + 1), ν i) + (j + 1)
    rw [Finset.sum_range_succ _ (j + 1)]
    omega
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := hν φ hφν
  obtain ⟨C, hC, -, h2⟩ := 𝓖.blip_grad γ hγ (max 1 (‖u₀‖ + 1))
  have hmem : ∀ a ∈ ball (0 : ℝ) 1, ∀ u ∈ ball u₀ 1, ((a, u) : ℝ × U) ∈
      closedBall (0 : ℝ × U) (max 1 (‖u₀‖ + 1)) := by
    intro a ha u hu
    rw [mem_closedBall, dist_zero_right]
    have h3 : ‖a‖ < 1 := by simpa using ha
    have h4 : ‖u‖ ≤ ‖u₀‖ + 1 := by
      have h5 : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using hu
      calc ‖u‖ = ‖u₀ + (u - u₀)‖ := by congr 1; abel
        _ ≤ ‖u₀‖ + ‖u - u₀‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    exact max_le (h3.le.trans (le_max_left _ _)) (h4.trans (le_max_right _ _))
  exact ⟨{
    sub := φ
    sub_strictMono := hφ
    time := fun j => (1 / 2 : ℝ) ^ j
    time_tendsto := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    lift := fun p => 𝓖.grad (γ p.1) p.2
    lift_time := fun j u _ => by simp only [hγ1]
    lift_zero := fun u _ => by simp only [hγ0]
    eps := 1
    eps_pos := one_pos
    contDiffOn := ((𝓖.contDiff_grad γ hγ).of_le (by simp)).contDiffOn
    lip := C
    lipschitz := fun a ha b hb u hu => by
      refine (h2 _ (hmem a ha u hu) _ (hmem b hb u hu)).trans ?_
      have h6 : ‖((a, u) : ℝ × U) - (b, u)‖ = |a - b| := by simp [Prod.norm_def]
      rw [h6] }⟩

/-- The gradient for a fixed tensor is smooth. -/
theorem contDiff_grad_const (g : SymTensor n M) : ContDiff ℝ ∞ (𝓖.grad g) := by
  have h1 := (𝓖.contDiff_grad _ (isSmoothPath_line g 0)).comp
    (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (0 : ℝ))
  simpa [Function.comp_def] using h1

/-- The derivative of the gradient at a fixed time. -/
theorem fderiv_grad_path {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) (t : ℝ) (u : U) :
    fderiv ℝ (fun p : ℝ × U => 𝓖.grad (γ p.1) p.2) (t, u) ∘L inr ℝ ℝ U =
      fderiv ℝ (𝓖.grad (γ t)) u := by
  have h1 : HasFDerivAt (fun w => 𝓖.grad (γ t) w)
      (fderiv ℝ (fun p : ℝ × U => 𝓖.grad (γ p.1) p.2) (t, u) ∘L inr ℝ ℝ U) u :=
    ((𝓖.contDiff_grad γ hγ).differentiable (by simp) (t, u)).hasFDerivAt.comp u
      (hasFDerivAt_prodMk_right t u)
  exact h1.fderiv.symm

variable [CompleteSpace U] [CompleteSpace F]

/-- The derivative of the gradient is a Fredholm operator near a point where it is one. -/
theorem exists_fredholm_nhds {g₀ : SymTensor n M} {u₀ : U}
    (h : (fderiv ℝ (𝓖.grad g₀) u₀).IsFredholm) :
    ∃ B ∈ 𝓝 g₀, ∃ r > 0, ∀ g ∈ B, ∀ u ∈ closedBall u₀ r, (fderiv ℝ (𝓖.grad g) u).IsFredholm := by
  have := firstCountable_tensors (M := M)
  obtain ⟨b, hb⟩ := (𝓝 g₀).exists_antitone_basis
  by_contra! hcon
  have h1 : ∀ j : ℕ, ∃ g ∈ b j, ∃ u ∈ closedBall u₀ (1 / ((j : ℝ) + 1)),
      ¬ (fderiv ℝ (𝓖.grad g) u).IsFredholm := fun j => hcon (b j) (hb.mem j) _ (by positivity)
  choose s hs u hu hn using h1
  obtain ⟨ν, hν⟩ := exists_smoothPath (hb.tendsto hs)
  let φ : ℕ → ℕ := fun j => max (ν j) j
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := hν φ fun j => le_max_left _ _
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_id
  have hu' : Tendsto u atTop (𝓝 u₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => mem_closedBall.1 (hu j))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j, u (φ j))) atTop (𝓝 (0, u₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).prodMk_nhds (hu'.comp hφ)
  have h4 : Continuous fun p : ℝ × U =>
      fderiv ℝ (fun p : ℝ × U => 𝓖.grad (γ p.1) p.2) p ∘L inr ℝ ℝ U :=
    ((𝓖.contDiff_grad γ hγ).continuous_fderiv (by simp)).clm_comp continuous_const
  have h5 := (h4.tendsto (0, u₀)).comp h3
  simp only [Function.comp_def, 𝓖.fderiv_grad_path hγ, hγ1, hγ0] at h5
  obtain ⟨j, hj⟩ := (h5.eventually (eventually_isFredholm h)).exists
  exact hn _ hj

/-- Along a smooth path of tensors the zeros near a zero are given by the critical points of a
smooth function of finitely many parameters. -/
theorem exists_chart {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') {t₀ : ℝ} {u : U}
    (hu : 𝓖.grad (γ t₀) u = 0) (h : (fderiv ℝ (𝓖.grad (γ t₀)) u).IsFredholm) :
    ∃ C : SmoothChart, ∀ᶠ p in 𝓝 (t₀, u), 𝓖.grad (γ p.1) p.2 = 0 →
      C.Represents p.1 (𝓖.energy (γ p.1) p.2) (𝓖.deriv (γ p.1) (γ' p.1) p.2) := by
  let A : ℝ × U → ℝ := fun p => 𝓖.energy (γ p.1) p.2
  let H : ℝ × U → F := fun p => 𝓖.grad (γ p.1) p.2
  have hA : ContDiff ℝ ∞ A := 𝓖.contDiff_energy γ hγ.smooth
  have hH : ContDiff ℝ ∞ H := 𝓖.contDiff_grad γ hγ.smooth
  have hd : ∀ p, HasFDerivAt A (fderiv ℝ A p) p := fun p =>
    (hA.differentiable (by simp) p).hasFDerivAt
  have hgrad : ∀ p ∈ (univ : Set (ℝ × U)), ∀ v : U, fderiv ℝ A p (0, v) = 𝓖.pair (H p) v := by
    intro p _ v
    have h1 : HasFDerivAt (𝓖.energy (γ p.1)) (fderiv ℝ A p ∘L inr ℝ ℝ U) p.2 :=
      HasFDerivAt.comp (g := A) p.2 (hd (p.1, p.2))
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    have h2 := 𝓖.fderiv_energy (γ p.1) p.2 v
    rw [h1.fderiv] at h2
    exact h2
  have htime : ∀ p : ℝ × U, fderiv ℝ A p (1, 0) = 𝓖.deriv (γ p.1) (γ' p.1) p.2 := by
    intro p
    have h1 : HasFDerivAt (fun s : ℝ => A (s, p.2)) (fderiv ℝ A p ∘L inl ℝ ℝ U) p.1 :=
      HasFDerivAt.comp (g := A) p.1 (hd (p.1, p.2))
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    have h2 := h1.hasDerivAt.unique (𝓖.hasDerivAt_time γ γ' hγ p.1 p.2)
    exact h2
  obtain ⟨q, W, L, hW, hL, hrep⟩ := exists_finite_reduction A H 𝓖.pair isOpen_univ hA.contDiffOn
    hH.contDiffOn hgrad (mem_univ (t₀, u)) hu (by
      rw [𝓖.fderiv_grad_path hγ.smooth]
      exact h)
  refine ⟨⟨q, W, L, hW, hL⟩, ?_⟩
  filter_upwards [hrep] with p hp hpz
  obtain ⟨x, h1, h2, h3, h4⟩ := hp hpz
  exact ⟨x, h1, h2, h3, h4.trans (htime p)⟩

/-- The local model of a family of functionals on a closed set of tensors and a closed ball. -/
noncomputable def model (B : Set (SymTensor n M)) (hB : IsClosed B) (u₀ : U) (r : ℝ)
    (hfred : ∀ g ∈ B, ∀ u ∈ closedBall u₀ r, (fderiv ℝ (𝓖.grad g) u).IsFredholm)
    (h : ∀ g ∈ B, ∀ s : ℕ → SymTensor n M, (∀ j, s j ∈ B) → Tendsto s atTop (𝓝 g) →
      ∀ u : ℕ → U, (∀ j, u j ∈ closedBall u₀ r) → (∀ j, 𝓖.grad (s j) (u j) = 0) →
      ∃ (φ : ℕ → ℕ) (v : U), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
        v ∈ closedBall u₀ r ∧ 𝓖.grad g v = 0) : Model M where
  U := U
  domain := B ∩ Met n M
  domain_closed := ⟨B, hB, rfl⟩
  zeros := fun g => {u | u ∈ closedBall u₀ r ∧ 𝓖.grad g u = 0}
  value := fun g u => 𝓖.energy g u
  deriv := fun g k u => 𝓖.deriv g k u
  compact := by
    intro s g hs hsd hg u hu
    obtain ⟨φ, v, hφ, hv, hvb, hvz⟩ := h g hg.1 s (fun j => (hsd j).1) hs u
      (fun j => (hu j).1) fun j => (hu j).2
    exact ⟨φ, v, hφ, hv, ⟨hvb, hvz⟩, 𝓖.tendsto_energy (hs.comp hφ.tendsto_atTop) hv,
      fun k k₀ hk => 𝓖.tendsto_deriv (hs.comp hφ.tendsto_atTop) (hk.comp hφ.tendsto_atTop) hv⟩
  chart := by
    intro γ γ' hγ t₀ ht₀ u hu
    obtain ⟨C, hC⟩ := 𝓖.exists_chart hγ hu.2 (hfred _ ht₀.1 u hu.1)
    exact ⟨C, hC.mono fun p hp _ hpz => hp hpz.2⟩

/-- **Local models.** Near a point `(g₀, u₀)` at which the derivative of the gradient is a Fredholm
operator, all zeros of the gradients are realized by one local model. -/
theorem exists_model {g₀ : SymTensor n M} {u₀ : U}
    (h : (fderiv ℝ (𝓖.grad g₀) u₀).IsFredholm) :
    ∃ B ∈ 𝓝 g₀, ∃ r > 0, ∃ 𝓜 : Model M, ∀ g ∈ B ∩ Met n M, ∀ u ∈ closedBall u₀ r,
      𝓖.grad g u = 0 → 𝓜.Realizes g (𝓖.energy g u) fun k => 𝓖.deriv g k u := by
  have := firstCountable_tensors (M := M)
  have := regularSpace_tensors (M := M)
  obtain ⟨B₁, hB₁, r₁, hr₁, hfred⟩ := 𝓖.exists_fredholm_nhds h
  obtain ⟨B₂, hB₂, r₂, hr₂, -, hproper⟩ := exists_proper_neighbourhood one_pos univ_mem
    (𝓖.isRegularNear u₀) ((𝓖.contDiff_grad_const g₀).differentiable (by simp) u₀).hasFDerivAt h
  obtain ⟨B, hB, hBc, hBB⟩ := exists_mem_nhds_isClosed_subset (inter_mem hB₁ hB₂)
  refine ⟨B, hB, min r₁ r₂, lt_min hr₁ hr₂, 𝓖.model B hBc u₀ (min r₁ r₂)
    (fun g hg u hu => hfred g (hBB hg).1 u (closedBall_subset_closedBall (min_le_left _ _) hu))
    (fun g hg s hs hsg u hu hz => ?_), fun g hg u hu hz => ⟨hg, u, ⟨hu, hz⟩, rfl, fun k => rfl⟩⟩
  obtain ⟨φ, v, hφ, hv, -, hvz⟩ := hproper g (hBB hg).2 s (fun j => (hBB (hs j)).2) hsg u
    (fun j => closedBall_subset_closedBall (min_le_right _ _) (hu j)) hz
  exact ⟨φ, v, hφ, hv, isClosed_closedBall.mem_of_tendsto hv (Eventually.of_forall fun j => hu _),
    hvz⟩

end GradientFamily

end DistinctAreas
