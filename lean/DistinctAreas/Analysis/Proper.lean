/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Compactness of the zero set of a gradient near a Fredholm zero

Let `H g u` depend on a parameter `g` in a topological space and on `u` in a Banach space. Assume
that every convergent sequence of parameters has a subsequence that lies on a path along which `H`
is of class `C¹` in `(t, u)` and Lipschitz in `t`. If the derivative of `H g₀` at `u₀` has closed
range and a finite-dimensional kernel, then the zeros of `H g` near `u₀`, for `g` near `g₀`, have
the compactness property that the paper takes from Lemma 2.2.
-/

@[expose] public section

open scoped Topology ContDiff
open Filter ContinuousLinearMap Metric Set

namespace DistinctAreas

variable {P : Type*} [TopologicalSpace P]
  {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A sequence of parameters with limit `g`, together with a path through a subsequence on which `H`
is regular for `u` in the ball of radius `r₀` around `u₀`. -/
structure RegularPath (H : P → U → F) (u₀ : U) (r₀ : ℝ) (s : ℕ → P) (g : P) where
  /-- The subsequence. -/
  sub : ℕ → ℕ
  sub_strictMono : StrictMono sub
  /-- The times at which the path meets the subsequence. -/
  time : ℕ → ℝ
  time_tendsto : Tendsto time atTop (𝓝 0)
  /-- The function `H` along the path. -/
  lift : ℝ × U → F
  lift_time : ∀ j, ∀ u ∈ ball u₀ r₀, lift (time j, u) = H (s (sub j)) u
  lift_zero : ∀ u ∈ ball u₀ r₀, lift (0, u) = H g u
  /-- The size of the time interval. -/
  eps : ℝ
  eps_pos : 0 < eps
  contDiffOn : ContDiffOn ℝ 1 lift (ball 0 eps ×ˢ ball u₀ r₀)
  /-- The Lipschitz constant in time. -/
  lip : ℝ
  lipschitz : ∀ a ∈ ball (0 : ℝ) eps, ∀ b ∈ ball (0 : ℝ) eps, ∀ u ∈ ball u₀ r₀,
    ‖lift (a, u) - lift (b, u)‖ ≤ lip * |a - b|

/-- `H` is regular near `(g₀, u₀)`: every sequence of parameters that converges to a parameter in
the neighbourhood `N` of `g₀` has a regular path. -/
def IsRegularNear (H : P → U → F) (N : Set P) (u₀ : U) (r₀ : ℝ) : Prop :=
  ∀ g ∈ N, ∀ s : ℕ → P, Tendsto s atTop (𝓝 g) → Nonempty (RegularPath H u₀ r₀ s g)

omit [CompleteSpace U] [CompleteSpace F] in
/-- A linear map with closed range, together with the projection to its finite-dimensional kernel,
controls the norm. -/
theorem exists_estimate_of_isFredholm [CompleteSpace U] [CompleteSpace F] {J : U →L[ℝ] F}
    (hJ : J.IsFredholm) :
    ∃ (Q : U →L[ℝ] J.ker) (c : ℝ), 0 < c ∧ ∀ w, ‖w‖ ≤ c * (‖Q w‖ + ‖J w‖) := by
  obtain ⟨Q, hQ⟩ := hJ.closedComplemented_ker
  have hinj : Function.Injective (Q.prod J) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : Q w = 0 := congrArg Prod.fst hw
    have h2 : J w = 0 := congrArg Prod.snd hw
    have := hQ ⟨w, h2⟩
    rw [h1] at this
    exact (congrArg Subtype.val this).symm
  have hrange : (Q.prod J).range = Submodule.prod ⊤ J.range := by
    ext ⟨k, y⟩
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨trivial, w, congrArg Prod.snd hw⟩
    · rintro ⟨-, w, hw⟩
      refine ⟨w - Q w + k, Prod.ext ?_ ?_⟩
      · simp [hQ]
      · have h1 : J (Q w : U) = 0 := (Q w).2
        have h2 : J (k : U) = 0 := k.2
        have h3 : J w = y := hw
        simp [h1, h2, h3]
  have hcl : IsClosed (Set.range (Q.prod J)) := by
    have h1 : (Set.range (Q.prod J)) = (Set.univ ×ˢ (J.range : Set F)) := by
      change ((Q.prod J).range : Set (J.ker × F)) = _
      rw [hrange]
      ext ⟨a, b⟩
      simp
    rw [h1]
    exact isClosed_univ.prod hJ.isClosed_range
  have := hJ.finite_ker
  have : CompleteSpace J.ker := FiniteDimensional.complete ℝ _
  obtain ⟨K, hK⟩ := (Q.prod J).antilipschitz_of_injective_of_isClosed_range hinj hcl
  refine ⟨Q, K + 1, by positivity, fun w => ?_⟩
  have h1 := hK.le_mul_dist w 0
  simp only [dist_zero_right, map_zero] at h1
  have h2 : ‖(Q.prod J) w‖ ≤ ‖Q w‖ + ‖J w‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc ‖w‖ ≤ K * ‖(Q.prod J) w‖ := h1
    _ ≤ (K + 1) * (‖Q w‖ + ‖J w‖) := by gcongr; linarith

/-- **Uniform estimate** near a Fredholm zero. Let `H` be regular near `(g₀, u₀)`, and let the
derivative `J` of `H g₀` at `u₀` be a Fredholm operator. Then
`‖u - v‖ ≤ c (‖Q (u - v)‖ + ‖H g u - H g v‖)` for all `g` near `g₀` and all `u`, `v` near `u₀`. The
bounded operator `Q` into the kernel of `J` and the constant `c` do not depend on the parameter
`g`. -/
theorem exists_uniform_estimate [FirstCountableTopology P] {H : P → U → F} {N : Set P} {g₀ : P}
    {u₀ : U} {r₀ : ℝ} (hr₀ : 0 < r₀) (hg₀ : g₀ ∈ N) (hreg : IsRegularNear H N u₀ r₀)
    {J : U →L[ℝ] F} (hJ : HasFDerivAt (H g₀) J u₀) (hfred : J.IsFredholm) :
    ∃ (Q : U →L[ℝ] J.ker) (c : ℝ), 0 < c ∧ ∃ B ∈ 𝓝 g₀, ∃ r, 0 < r ∧ r ≤ r₀ ∧
      ∀ g ∈ B, ∀ u ∈ ball u₀ r, ∀ v ∈ ball u₀ r,
        ‖u - v‖ ≤ c * (‖Q (u - v)‖ + ‖H g u - H g v‖) := by
  obtain ⟨Q, c, hc, hQ⟩ := exists_estimate_of_isFredholm hfred
  refine ⟨Q, 2 * c, by positivity, ?_⟩
  obtain ⟨b, hb⟩ := (𝓝 g₀).exists_antitone_basis
  by_contra! hcon
  have h1 : ∀ n : ℕ, ∃ g ∈ b n, ∃ u ∈ ball u₀ (r₀ / (n + 1)), ∃ v ∈ ball u₀ (r₀ / (n + 1)),
      2 * c * (‖Q (u - v)‖ + ‖H g u - H g v‖) < ‖u - v‖ := fun n =>
    hcon (b n) (hb.mem n) (r₀ / (n + 1)) (by positivity)
      (div_le_self hr₀.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  choose s hs u hu v hv hlt using h1
  obtain ⟨p⟩ := hreg g₀ hg₀ s (hb.tendsto hs)
  have hr : ∀ n : ℕ, r₀ / ((n : ℝ) + 1) ≤ r₀ := fun n =>
    div_le_self hr₀.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hopen : IsOpen (ball (0 : ℝ) p.eps ×ˢ ball u₀ r₀) := isOpen_ball.prod isOpen_ball
  have hmem : ((0 : ℝ), u₀) ∈ ball (0 : ℝ) p.eps ×ˢ ball u₀ r₀ :=
    ⟨mem_ball_self p.eps_pos, mem_ball_self hr₀⟩
  have hstrict := (p.contDiffOn.contDiffAt (hopen.mem_nhds hmem)).hasStrictFDerivAt one_ne_zero
  have hJ' : fderiv ℝ p.lift (0, u₀) ∘L .inr ℝ ℝ U = J := by
    have h2 : HasFDerivAt (fun w => p.lift (0, w)) (fderiv ℝ p.lift (0, u₀) ∘L .inr ℝ ℝ U) u₀ :=
      hstrict.hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right (0 : ℝ) u₀)
    refine h2.unique (hJ.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with w hw using p.lift_zero w hw
  have hsmall := hstrict.isLittleO.def (c := (2 * c)⁻¹) (by positivity)
  have hrad : Tendsto (fun j => r₀ / ((p.sub j : ℝ) + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => r₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r₀
    exact h3.comp p.sub_strictMono.tendsto_atTop
  have hconv : ∀ w : ℕ → U, (∀ n : ℕ, w n ∈ ball u₀ (r₀ / ((n : ℝ) + 1))) →
      Tendsto (fun j => w (p.sub j)) atTop (𝓝 u₀) := by
    intro w hw
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (mem_ball.1 (hw (p.sub j))).le) hrad
  have hpair : Tendsto (fun j => ((p.time j, u (p.sub j)), (p.time j, v (p.sub j)))) atTop
      (𝓝 (((0 : ℝ), u₀), ((0 : ℝ), u₀))) :=
    (p.time_tendsto.prodMk_nhds (hconv u hu)).prodMk_nhds
      (p.time_tendsto.prodMk_nhds (hconv v hv))
  obtain ⟨j, hj⟩ := (hpair.eventually hsmall).exists
  have hu' : u (p.sub j) ∈ ball u₀ r₀ := ball_subset_ball (hr _) (hu _)
  have hv' : v (p.sub j) ∈ ball u₀ r₀ := ball_subset_ball (hr _) (hv _)
  set a := u (p.sub j) with ha
  set d := v (p.sub j) with hd
  have hj' : ‖H (s (p.sub j)) a - H (s (p.sub j)) d - J (a - d)‖ ≤ (2 * c)⁻¹ * ‖a - d‖ := by
    have h4 : fderiv ℝ p.lift (0, u₀) ((p.time j, a) - (p.time j, d)) = J (a - d) := by
      rw [← hJ']; simp
    have h5 : ‖((p.time j, a) : ℝ × U) - (p.time j, d)‖ = ‖a - d‖ := by
      simp [Prod.norm_def]
    simp only at hj
    rwa [h4, h5, p.lift_time j a hu', p.lift_time j d hv'] at hj
  have h6 := hQ (a - d)
  have h7 : ‖J (a - d)‖ ≤ ‖H (s (p.sub j)) a - H (s (p.sub j)) d‖ + (2 * c)⁻¹ * ‖a - d‖ := by
    have := norm_sub_norm_le (J (a - d)) (H (s (p.sub j)) a - H (s (p.sub j)) d)
    have e := norm_sub_rev (J (a - d)) (H (s (p.sub j)) a - H (s (p.sub j)) d)
    linarith
  have h8 : c * ((2 * c)⁻¹ * ‖a - d‖) = ‖a - d‖ / 2 := by field_simp
  have h9 := hlt (p.sub j)
  have h10 : ‖a - d‖ ≤ c * (‖Q (a - d)‖ + ‖H (s (p.sub j)) a - H (s (p.sub j)) d‖)
      + ‖a - d‖ / 2 := by
    calc ‖a - d‖ ≤ c * (‖Q (a - d)‖ + ‖J (a - d)‖) := h6
      _ ≤ c * (‖Q (a - d)‖ + (‖H (s (p.sub j)) a - H (s (p.sub j)) d‖
          + (2 * c)⁻¹ * ‖a - d‖)) := by gcongr
      _ = _ := by rw [← h8]; ring
  linarith

/-- **Compactness of the zeros.** Let `H` be regular near `(g₀, u₀)`, and let the derivative of
`H g₀` at `u₀` be a Fredholm operator. For parameters `g` in a neighbourhood `B` of `g₀` the zeros
of `H g` in a small closed ball have this property: if `g_j → g` in `B` and `u_j` is a zero of
`H g_j` in the ball, then a subsequence of `u_j` converges to a zero of `H g`. -/
theorem exists_proper_neighbourhood [FirstCountableTopology P] {H : P → U → F} {N : Set P} {g₀ : P}
    {u₀ : U} {r₀ : ℝ} (hr₀ : 0 < r₀) (hN : N ∈ 𝓝 g₀) (hreg : IsRegularNear H N u₀ r₀)
    {J : U →L[ℝ] F} (hJ : HasFDerivAt (H g₀) J u₀) (hfred : J.IsFredholm) :
    ∃ B ∈ 𝓝 g₀, ∃ r, 0 < r ∧ r < r₀ ∧ ∀ g ∈ B, ∀ s : ℕ → P, (∀ j, s j ∈ B) →
      Tendsto s atTop (𝓝 g) → ∀ u : ℕ → U, (∀ j, u j ∈ closedBall u₀ r) →
      (∀ j, H (s j) (u j) = 0) →
      ∃ (φ : ℕ → ℕ) (v : U), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧ v ∈ closedBall u₀ r ∧
        H g v = 0 := by
  obtain ⟨Q, c, hc, B, hB, r, hr, hrr, hest⟩ :=
    exists_uniform_estimate hr₀ (mem_of_mem_nhds hN) hreg hJ hfred
  refine ⟨B ∩ N, inter_mem hB hN, r / 2, by positivity, by linarith, ?_⟩
  intro g hg s hs hsg u hu hz
  obtain ⟨p⟩ := hreg g hg.2 s hsg
  have hub : ∀ j, u j ∈ ball u₀ r := fun j => closedBall_subset_ball (half_lt_self hr) (hu j)
  have hub₀ : ∀ j, u j ∈ ball u₀ r₀ := fun j => ball_subset_ball hrr (hub j)
  have := hfred.finite_ker
  have : ProperSpace J.ker := FiniteDimensional.proper ℝ _
  have hQb : ∀ j, Q (u (p.sub j)) ∈ closedBall (Q u₀) (‖Q‖ * r) := by
    intro j
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    refine (Q.le_opNorm _).trans ?_
    gcongr
    rw [← dist_eq_norm]; exact (mem_ball.1 (hub _)).le
  obtain ⟨q, -, ψ, hψ, hq⟩ := (isCompact_closedBall (Q u₀) (‖Q‖ * r)).tendsto_subseq hQb
  have hcauchy : CauchySeq fun j => u (p.sub (ψ j)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hq' := Metric.cauchySeq_iff'.1 hq.cauchySeq (ε / (4 * c)) (by positivity)
    obtain ⟨n₁, hn₁⟩ := hq'
    have ht : Tendsto (fun j => p.time (ψ j)) atTop (𝓝 0) := p.time_tendsto.comp hψ.tendsto_atTop
    have hK : 0 < |p.lip| + 1 := by positivity
    have hδ : 0 < min p.eps (ε / (8 * c * (|p.lip| + 1))) := lt_min p.eps_pos (by positivity)
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.1 ht _ hδ
    have key : ∀ i ≥ max n₁ n₂, ∀ j ≥ max n₁ n₂,
        ‖H (s (p.sub (ψ i))) (u (p.sub (ψ i))) - H (s (p.sub (ψ i))) (u (p.sub (ψ j)))‖ ≤
          ε / (4 * c) := by
      intro i hi j hj
      have hti := hn₂ i (le_of_max_le_right hi)
      have htj := hn₂ j (le_of_max_le_right hj)
      rw [hz, zero_sub, norm_neg, ← sub_zero (H _ _), ← hz (p.sub (ψ j)),
        ← p.lift_time (ψ i) _ (hub₀ _), ← p.lift_time (ψ j) _ (hub₀ _)]
      refine (p.lipschitz _ (mem_ball.2 (hti.trans_le (min_le_left _ _))) _
        (mem_ball.2 (htj.trans_le (min_le_left _ _))) _ (hub₀ _)).trans ?_
      have h1 : |p.time (ψ i) - p.time (ψ j)| ≤ 2 * (ε / (8 * c * (|p.lip| + 1))) := by
        rw [Real.dist_eq, sub_zero] at hti htj
        have hti' := hti.trans_le (min_le_right _ _)
        have htj' := htj.trans_le (min_le_right _ _)
        calc |p.time (ψ i) - p.time (ψ j)| ≤ |p.time (ψ i)| + |p.time (ψ j)| := abs_sub _ _
          _ ≤ _ := by linarith
      calc p.lip * |p.time (ψ i) - p.time (ψ j)|
          ≤ (|p.lip| + 1) * (2 * (ε / (8 * c * (|p.lip| + 1)))) := by
            gcongr
            linarith [le_abs_self p.lip]
        _ = ε / (4 * c) := by field_simp; ring
    refine ⟨max n₁ n₂, fun j hj => ?_⟩
    rw [dist_eq_norm]
    have h2 := hest (s (p.sub (ψ j))) (hs _).1 _ (hub (p.sub (ψ j))) _
      (hub (p.sub (ψ (max n₁ n₂))))
    have h3 : ‖Q (u (p.sub (ψ j)) - u (p.sub (ψ (max n₁ n₂))))‖ < 2 * (ε / (4 * c)) := by
      rw [map_sub, ← dist_eq_norm]
      calc dist (Q (u (p.sub (ψ j)))) (Q (u (p.sub (ψ (max n₁ n₂)))))
          ≤ dist (Q (u (p.sub (ψ j)))) (Q (u (p.sub (ψ n₁)))) +
            dist (Q (u (p.sub (ψ (max n₁ n₂))))) (Q (u (p.sub (ψ n₁)))) :=
            dist_triangle_right _ _ _
        _ < _ := by
            have a1 := hn₁ j (le_of_max_le_left hj)
            have a2 := hn₁ (max n₁ n₂) (le_max_left _ _)
            simp only [Function.comp_apply] at a1 a2
            linarith
    have h4 := key j hj (max n₁ n₂) le_rfl
    calc _ ≤ _ := h2
      _ < c * (2 * (ε / (4 * c)) + ε / (4 * c)) :=
          mul_lt_mul_of_pos_left (by linarith) hc
      _ = 3 / 4 * ε := by field_simp; ring
      _ < ε := by linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hvb : v ∈ closedBall u₀ (r / 2) :=
    isClosed_closedBall.mem_of_tendsto hv (Eventually.of_forall fun j => hu _)
  have hvb' : v ∈ ball u₀ r₀ := closedBall_subset_ball (by linarith) hvb
  refine ⟨p.sub ∘ ψ, v, p.sub_strictMono.comp hψ, hv, hvb, ?_⟩
  have hopen : IsOpen (ball (0 : ℝ) p.eps ×ˢ ball u₀ r₀) := isOpen_ball.prod isOpen_ball
  have hcont : ContinuousAt p.lift (0, v) := (p.contDiffOn.contDiffAt
    (hopen.mem_nhds ⟨mem_ball_self p.eps_pos, hvb'⟩)).continuousAt
  have hlim : Tendsto (fun j => p.lift (p.time (ψ j), u (p.sub (ψ j)))) atTop
      (𝓝 (p.lift (0, v))) :=
    hcont.tendsto.comp ((p.time_tendsto.comp hψ.tendsto_atTop).prodMk_nhds hv)
  rw [← p.lift_zero v hvb']
  refine tendsto_nhds_unique hlim ?_
  simp [p.lift_time _ _ (hub₀ _), hz]

end DistinctAreas
