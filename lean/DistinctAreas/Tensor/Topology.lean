/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.Probe
public import DistinctAreas.Defs.All
public import DistinctAreas.Paper.Statements
public import DistinctAreas.Tensor.Objects
public import DistinctAreas.Tensor.Series

/-!
# The `C^∞` topology on tensors and functions

The spaces of smooth symmetric 2-tensors and of smooth functions on a closed manifold are second
countable topological vector spaces, metrics form an open set, every sequence of directions has a
random series, and a convergent sequence has a subsequence that lies on a smooth path.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Bundle

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- A path of functions that is smooth in the time and in the point of `M` together. -/
def IsSmoothFunPath (u : ℝ → SmoothFun n M) : Prop :=
  ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ fun p : ℝ × M => u p.1 p.2

/-- A path of tensors is smooth if and only if its coordinate expressions are smooth. -/
theorem isSmoothPath_iff (γ : ℝ → SymTensor n M) :
    IsSmoothPath γ ↔ IsRepPath SymTensor.coord γ :=
  contMDiff_section_iff (M := M) fun t x => (γ t).1 x

/-- A path of functions is smooth if and only if its coordinate expressions are smooth. -/
theorem isSmoothFunPath_iff (u : ℝ → SmoothFun n M) : IsSmoothFunPath u ↔ IsRepPath funRep u :=
  contMDiff_prod_iff fun z : ℝ × M => u z.1 z.2

/-- The conformal metrics of a smooth path of functions form a smooth path. -/
theorem isSmoothPath_conformal_path {u : ℝ → SmoothFun n M} (hu : IsSmoothFunPath u)
    (g₀ : SymTensor n M) : IsSmoothPath fun t => conformal (u t) g₀ := by
  rw [isSmoothPath_iff]
  intro p
  have h1 := (isSmoothFunPath_iff u).1 hu p
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => SymTensor.coord g₀ p z.2)
      (univ ×ˢ (chartAt (Eu n) p).target) :=
    (isRep_symTensor.smooth g₀ p).comp contDiffOn_snd fun z hz => hz.2
  have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => 2 * funRep (u z.1) p z.2)
      (univ ×ˢ (chartAt (Eu n) p).target) := contDiffOn_const.mul h1
  refine ((Real.contDiff_exp.comp_contDiffOn h4).smul h2).congr fun z _ => ?_
  have h3 : form (conformal (u z.1) g₀) ((chartAt (Eu n) p).symm z.2) =
      Real.exp (2 * funRep (u z.1) p z.2) • form g₀ ((chartAt (Eu n) p).symm z.2) := rfl
  rw [coord_eq, h3, map_smul, ← coord_eq]
  rfl

/-- The inverse chart has an injective and surjective derivative. -/
theorem chartD_bijective (p x : M) (hx : x ∈ (chartAt (Eu n) p).source) :
    Function.Bijective (chartD p (chartAt (Eu n) p x)) := by
  rw [chartD_eq p x hx]
  refine Function.bijective_iff_has_inverse.2 ⟨tangentCoordChange (𝓡 n) x p x, fun v => ?_,
    fun v => ?_⟩
  · rw [tangentCoordChange_comp (I := 𝓡 n) (by simp [hx]),
      tangentCoordChange_self (I := 𝓡 n) (by simp [hx])]
  · rw [tangentCoordChange_comp (I := 𝓡 n) (by simp [hx]),
      tangentCoordChange_self (I := 𝓡 n) (by simp)]

/-- A metric is uniformly positive on a compact subset of a chart. -/
theorem exists_pos_le_coord {g : SymTensor n M} (hg : g ∈ Met n M) (p : M) {K : Set (Eu n)}
    (hK : IsCompact K) (hKp : K ⊆ (chartAt (Eu n) p).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ v : Eu n, δ * ‖v‖ ^ 2 ≤ SymTensor.coord g p y v v := by
  have hcont : ContinuousOn (fun z : Eu n × Eu n => SymTensor.coord g p z.1 z.2 z.2)
      (K ×ˢ Metric.sphere 0 1) := by
    have h1 : ContinuousOn (fun z : Eu n × Eu n => SymTensor.coord g p z.1)
        (K ×ˢ Metric.sphere 0 1) :=
      ((isRep_symTensor.smooth g p).continuousOn.mono hKp).comp continuousOn_fst fun z hz => hz.1
    exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  have hpos : ∀ z ∈ K ×ˢ Metric.sphere (0 : Eu n) 1, 0 < SymTensor.coord g p z.1 z.2 z.2 := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    have hy' := hKp hy
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h1 := chartD_bijective p _ ((chartAt (Eu n) p).map_target hy')
    rw [(chartAt (Eu n) p).right_inv hy'] at h1
    exact hg _ (chartD p y v) fun h0 => hv0 (h1.1 (h0.trans (map_zero _).symm))
  obtain ⟨δ, hδ, hδ'⟩ := (hK.prod (isCompact_sphere 0 1)).exists_forall_le' hcont hpos
  refine ⟨δ, hδ, fun y hy v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := hδ' (y, ‖v‖⁻¹ • v) ⟨hy, by simp [norm_smul, hvn.ne']⟩
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h1
    calc δ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * SymTensor.coord g p y v v) * ‖v‖ ^ 2 := by gcongr
      _ = SymTensor.coord g p y v v := by field_simp

instance isTopologicalAddGroup_symTensor : IsTopologicalAddGroup (SymTensor n M) :=
  isRep_symTensor.isTopologicalAddGroup rfl

instance continuousSMul_symTensor : ContinuousSMul ℝ (SymTensor n M) :=
  isRep_symTensor.continuousSMul rfl

instance secondCountable_symTensor : SecondCountableTopology (SymTensor n M) :=
  isRep_symTensor.secondCountable rfl

instance isTopologicalAddGroup_smoothFun : IsTopologicalAddGroup (SmoothFun n M) :=
  isRep_smoothFun.isTopologicalAddGroup rfl

instance continuousSMul_smoothFun : ContinuousSMul ℝ (SmoothFun n M) :=
  isRep_smoothFun.continuousSMul rfl

instance secondCountable_smoothFun : SecondCountableTopology (SmoothFun n M) :=
  isRep_smoothFun.secondCountable rfl

/-- The metrics form an open set of tensors. -/
theorem isOpen_Met : IsOpen (Met n M) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  obtain ⟨I, K, hK, hI⟩ := exists_cover M
  choose δ hδ hδg using fun p => exists_pos_le_coord hg p (hK p).1 (hK p).2
  have h1 : ∀ p ∈ I, ∀ᶠ k in 𝓝 g, ∀ y ∈ K p, ‖SymTensor.coord (k - g) p y‖ < δ p := by
    intro p _
    have h2 := isRep_symTensor.tendsto_iff.1 (tendsto_id (α := SymTensor n M) (x := 𝓝 g)) p 0
      (K p) (hK p).2 (hK p).1 (δ p) (hδ p)
    simpa only [norm_iteratedFDeriv_zero, id] using h2
  filter_upwards [(Finset.eventually_all I).2 h1] with k hk x v hv
  obtain ⟨p, hpI, hxp, hxK⟩ := hI x
  obtain ⟨w, hw⟩ := (chartD_bijective p x hxp).2 v
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hv (by rw [← hw, h0, map_zero]; rfl)
  have hyK := interior_subset hxK
  have h3 : SymTensor.coord k p (chartAt (Eu n) p x) w w = form k x v v := by
    rw [coord_eq, pull_apply, hw, (chartAt (Eu n) p).left_inv hxp]
  have h4 : SymTensor.coord k p (chartAt (Eu n) p x) w w =
      SymTensor.coord (k - g) p (chartAt (Eu n) p x) w w +
        SymTensor.coord g p (chartAt (Eu n) p x) w w := by
    rw [isRep_symTensor.sub]
    simp
  have h5 := hδg p _ hyK w
  have h6 := (SymTensor.coord (k - g) p (chartAt (Eu n) p x)).le_opNorm₂ w w
  have h7 := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le h6)).1
  have h8 : ‖SymTensor.coord (k - g) p (chartAt (Eu n) p x)‖ * ‖w‖ * ‖w‖ < δ p * ‖w‖ ^ 2 := by
    rw [mul_assoc, ← sq]
    exact mul_lt_mul_of_pos_right (hk p hpI _ hyK) (by positivity)
  change 0 < form k x v v
  rw [← h3, h4]
  linarith

/-- Every sequence of tensors has a random series. -/
theorem hasRandomSeries_symTensor (κ : ℕ → SymTensor n M) : HasRandomSeries κ :=
  isRep_symTensor.hasRandomSeries rfl κ

/-- Every sequence of smooth functions has a random series. -/
theorem hasRandomSeries_smoothFun (κ : ℕ → SmoothFun n M) : HasRandomSeries κ :=
  isRep_smoothFun.hasRandomSeries rfl κ

/-- **Curve lemma for tensors.** Every subsequence of a convergent sequence that runs fast enough
lies on a smooth path, at the times `2^{-j}`, with the limit at the time `0`. -/
theorem exists_smoothPath {s : ℕ → SymTensor n M} {g : SymTensor n M}
    (hs : Tendsto s atTop (𝓝 g)) :
    ∃ ν : ℕ → ℕ, ∀ φ : ℕ → ℕ, (∀ j, ν j ≤ φ j) →
      ∃ γ : ℝ → SymTensor n M, IsSmoothPath γ ∧ (∀ j, γ ((1 / 2) ^ j) = s (φ j)) ∧ γ 0 = g := by
  obtain ⟨ν, hν⟩ := isRep_symTensor.exists_path rfl hs
  refine ⟨ν, fun φ hφ => ?_⟩
  obtain ⟨γ, h1, h2⟩ := hν φ hφ
  exact ⟨γ, (isSmoothPath_iff γ).2 h1, h2⟩

/-- **Curve lemma for functions.** Every subsequence of a convergent sequence of smooth functions
that runs fast enough lies on a smooth path, at the times `2^{-j}`, with the limit at the time
`0`. -/
theorem exists_smoothFunPath {s : ℕ → SmoothFun n M} {u : SmoothFun n M}
    (hs : Tendsto s atTop (𝓝 u)) :
    ∃ ν : ℕ → ℕ, ∀ φ : ℕ → ℕ, (∀ j, ν j ≤ φ j) →
      ∃ γ : ℝ → SmoothFun n M, IsSmoothFunPath γ ∧ (∀ j, γ ((1 / 2) ^ j) = s (φ j)) ∧ γ 0 = u := by
  obtain ⟨ν, hν⟩ := isRep_smoothFun.exists_path rfl hs
  refine ⟨ν, fun φ hφ => ?_⟩
  obtain ⟨γ, h1, h2⟩ := hν φ hφ
  exact ⟨γ, (isSmoothFunPath_iff γ).2 h1, h2⟩

/-- The conformal metric depends continuously on the conformal factor. -/
theorem continuous_conformal (g₀ : SymTensor n M) :
    Continuous fun u : SmoothFun n M => conformal u g₀ := by
  rw [continuous_iff_continuousAt]
  intro u
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨ν, hν⟩ := exists_smoothFunPath hs
  obtain ⟨γ, hγ, hγj, hγ0⟩ := hν ν fun _ => le_rfl
  refine ⟨ν, ?_⟩
  have h1 := isRep_symTensor.continuous_path rfl
    ((isSmoothPath_iff _).1 (isSmoothPath_conformal_path hγ g₀))
  have h2 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := (h1.tendsto 0).comp h2
  simp only [hγ0] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply, hγj]

/-- A line in the space of tensors is a smooth path. -/
theorem isSmoothPath_line (g k : SymTensor n M) : IsSmoothPath fun t : ℝ => g + t • k := by
  rw [isSmoothPath_iff]
  intro p
  have h1 : ∀ s : SymTensor n M, ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => SymTensor.coord s p z.2)
      (univ ×ˢ (chartAt (Eu n) p).target) := fun s =>
    (isRep_symTensor.smooth s p).comp contDiffOn_snd fun z hz => hz.2
  refine ((h1 g).add (contDiffOn_fst.smul (h1 k))).congr fun z _ => ?_
  rw [isRep_symTensor.add, isRep_symTensor.smul]
  rfl

/-- The path `e^{2 (u + t φ)} g₀` of conformal metrics is smooth. -/
theorem isSmoothPath_conformal (u φ : SmoothFun n M) (g₀ : SymTensor n M) :
    IsSmoothPath fun t : ℝ => conformal (u + t • φ) g₀ := by
  refine isSmoothPath_conformal_path ?_ g₀
  have h1 : ∀ v : SmoothFun n M, ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ fun p : ℝ × M => v p.2 :=
    fun v => v.contMDiff.comp contMDiff_snd
  exact (h1 u).add (contMDiff_fst.smul (h1 φ))

end DistinctAreas
