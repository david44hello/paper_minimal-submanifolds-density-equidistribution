/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.ClassCompactness
public import MinimalEquidistribution.Proofs.SupportDensity
public import MinimalEquidistribution.Proofs.InputDerivations
public import MinimalEquidistribution.Proofs.Envelope
public import MinimalEquidistribution.Proofs.Section5Shy

/-!
# Main theorems

The main results of the paper (*Density and equidistribution of minimal
submanifolds in every codimension for almost every metric*) include each main theorem and
corollary, given the explicit external inputs from cited theorems and preprints in
`MinimalEquidistribution.Inputs.Published` and `MinimalEquidistribution.Proofs.InputDerivations`.
The latter derives the vertex bound, no-atom estimate and high-dimensional point removal.

* **`lemma_2_1_C_proved`** & **`lemma_2_1_E_proved`**: compactness and almost-minimizing criteria
  for the admissible varifold classes `\mathcal V_b^m(g)` (`Lemma 2.1 (C),(E)`).
* **`proposition_4_2_proved`**: localized deformation theorem in `b`-admissible form
  (`Proposition 4.2`).
* **`theorem_4_3_proved`**: integrality of stationary varifolds almost minimizing in annuli (Theorem 4.3).
* **`proposition_4_8_proved`**: regularity of stationary hypersurface varifolds almost minimizing in annuli
  for `n ≥ 3` (`Proposition 4.8`).
* **`theorem_1_6_envelope`** & **`theorem_1_6_realization`**: the Envelope Theorem (`Theorem 1.6`)
  and its constant-path width realization corollary `\mathcal S_p^m(g) ≠ ∅` for a
  constant path.
* **`theorem_1_2_optimal_regularity`** reads optimal regularity from membership in our
  admissible set of codimension-one realizers for `n ≥ 3` (Theorem 1.2).
* **`theorem_1_4_local`** gives arbitrarily high indices charging the moving region (Theorem 1.4).
* **`theorem_1_1_equidistribution`** gives averaged equidistribution and density for almost every metric
  simultaneously for **all** `1 ≤ m ≤ n - 1` (`Theorem 1.1`, `Theorem 1.2`, `Corollary 1.3`).
* **`corollary_1_3_density`** gives infinitely many distinct supports with dense union for all
  `1 ≤ m ≤ n - 1` (`Corollary 1.3`).
* **`theorem_1_5_conformal`** gives weight equidistribution and density for almost every conformal factor
  simultaneously for **all** `1 ≤ m ≤ n - 1` (`Theorem 1.5`).
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal Classical
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

/-! ### Helper: Finite unions of shy Borel sets are shy (convolution of compactly supported witnesses) -/

section ShyUnions

/-- The union of two shy Borel sets in a second-countable topological additive group is shy,
witnessed by the convolution `(μ₁.prod μ₂).map (fun p => p.1 + p.2)` of their compactly supported
Borel probability measures. -/
theorem isShy_union {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [SecondCountableTopology E] {S₁ S₂ : Set E} (h₁ : IsShy S₁) (h₂ : IsShy S₂) :
    IsShy (S₁ ∪ S₂) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : OpensMeasurableSpace E := inferInstance
  rcases h₁ with ⟨hS₁_m, μ₁, hμ₁_one, ⟨K₁, hK₁_comp, hK₁_null⟩, hμ₁_zero⟩
  rcases h₂ with ⟨hS₂_m, μ₂, hμ₂_one, ⟨K₂, hK₂_comp, hK₂_null⟩, hμ₂_zero⟩
  have : IsProbabilityMeasure μ₁ := ⟨hμ₁_one⟩
  have : IsProbabilityMeasure μ₂ := ⟨hμ₂_one⟩
  have hadd_cont : Continuous (fun p : E × E => p.1 + p.2) := continuous_add
  have hadd_meas : Measurable (fun p : E × E => p.1 + p.2) := hadd_cont.measurable
  let μ : Measure E := (μ₁.prod μ₂).map (fun p : E × E => p.1 + p.2)
  refine ⟨hS₁_m.union hS₂_m, μ, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hadd_meas MeasurableSet.univ, preimage_univ, measure_univ]
  · let K : Set E := (fun p : E × E => p.1 + p.2) '' (K₁ ×ˢ K₂)
    have hK_comp : IsCompact K := (hK₁_comp.prod hK₂_comp).image hadd_cont
    have : RegularSpace E := IsTopologicalAddGroup.regularSpace E
    refine ⟨closure K, hK_comp.closure, ?_⟩
    have hK_m : MeasurableSet (closure K) := isClosed_closure.measurableSet
    rw [Measure.map_apply hadd_meas hK_m.compl]
    have hsub : (fun p : E × E => p.1 + p.2) ⁻¹' (closure K)ᶜ ⊆ (K₁ᶜ ×ˢ univ) ∪ (univ ×ˢ K₂ᶜ) := by
      intro ⟨x, y⟩ hxy
      by_contra hnot
      simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or, not_not] at hnot
      exact hxy (subset_closure ⟨(x, y), ⟨hnot.1, hnot.2⟩, rfl⟩)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hK₁_null, zero_mul]
    · rw [Measure.prod_prod, hK₂_null, mul_zero]
  · intro g
    have hpre_union : {x : E | x + g ∈ S₁ ∪ S₂} = {x : E | x + g ∈ S₁} ∪ {x : E | x + g ∈ S₂} := by
      ext x; rfl
    rw [hpre_union]
    refine measure_union_null ?_ ?_
    · have hS₁g_m : MeasurableSet {x : E | x + g ∈ S₁} :=
        (continuous_id.add continuous_const).measurable hS₁_m
      rw [Measure.map_apply hadd_meas hS₁g_m,
        Measure.prod_apply_symm (hadd_meas hS₁g_m)]
      have hzero_y : ∀ y : E, μ₁ ((fun x : E => (x, y)) ⁻¹' ((fun p : E × E => p.1 + p.2) ⁻¹' {x : E | x + g ∈ S₁})) = 0 := by
        intro y
        have heq : ((fun x : E => (x, y)) ⁻¹' ((fun p : E × E => p.1 + p.2) ⁻¹' {x : E | x + g ∈ S₁})) =
            {x : E | x + (y + g) ∈ S₁} := by
          ext x; simp [add_assoc]
        rw [heq]; exact hμ₁_zero (y + g)
      exact (lintegral_congr hzero_y).trans (by simp)
    · have hS₂g_m : MeasurableSet {x : E | x + g ∈ S₂} :=
        (continuous_id.add continuous_const).measurable hS₂_m
      rw [Measure.map_apply hadd_meas hS₂g_m,
        Measure.prod_apply (hadd_meas hS₂g_m)]
      have hzero_x : ∀ x : E, μ₂ (Prod.mk x ⁻¹' ((fun p : E × E => p.1 + p.2) ⁻¹' {z : E | z + g ∈ S₂})) = 0 := by
        intro x
        have heq : (Prod.mk x ⁻¹' ((fun p : E × E => p.1 + p.2) ⁻¹' {z : E | z + g ∈ S₂})) =
            {y : E | y + (x + g) ∈ S₂} := by
          ext y; simp only [mem_preimage, mem_ofPred_eq]; rw [add_comm x y, add_assoc]
        rw [heq]; exact hμ₂_zero (x + g)
      exact (lintegral_congr hzero_x).trans (by simp)

/-- The empty set is shy in any topological additive group. -/
theorem isShy_empty {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] :
    IsShy (∅ : Set E) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : RegularSpace E := IsTopologicalAddGroup.regularSpace E
  refine ⟨MeasurableSet.empty, Measure.dirac 0, by simp,
    ⟨closure {0}, isCompact_singleton.closure, ?_⟩, fun _ => by simp⟩
  rw [Measure.dirac_apply' (0 : E) isClosed_closure.measurableSet.compl]
  exact Set.indicator_of_notMem (notMem_compl_iff.mpr (subset_closure (mem_singleton _))) _

/-- Any finite union of shy Borel sets in a second-countable topological additive group is shy. -/
theorem isShy_biUnion_finset {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [SecondCountableTopology E] {ι : Type*} (s : Finset ι) {S : ι → Set E}
    (hS : ∀ i ∈ s, IsShy (S i)) :
    IsShy (⋃ i ∈ s, S i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isShy_empty (E := E)
  | insert a t ha ih =>
    have heq : (⋃ i ∈ insert a t, S i) = S a ∪ ⋃ i ∈ t, S i := by
      ext x; simp only [mem_iUnion, Finset.mem_insert, mem_union, exists_prop]
      constructor
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i, hi, hx⟩
      · rintro (hx | ⟨i, hi, hx⟩)
        · exact ⟨a, Or.inl rfl, hx⟩
        · exact ⟨i, Or.inr hi, hx⟩
    rw [heq]
    exact isShy_union (hS a (Finset.mem_insert_self a t))
      (ih fun i hi => hS i (Finset.mem_insert_of_mem hi))

end ShyUnions

/-! ### Main results with explicit inputs -/

section MainTheorems

variable {n m : ℕ} {M : ClosedManifold n}

/-- **Lemma 2.1 (C) (proved from cited inputs):** -/
theorem lemma_2_1_C_proved
    (hAllard : AllardCompactnessFixed m)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M) :
    Lemma_2_1_C_Stmt (m := m) M := by
  intro hn hm1 hmn hM b _ s g hs hg hs_lim V a Λ ha _ hV
  have : ConnectedSpace M := hM
  obtain ⟨φ, W, hφ, hWm, hWtend, _, _, hWadm⟩ :=
    lemma_2_1_C hn hm1 hmn hAllard hSS hWick.withPointRemoval s g hs hg hs_lim V Λ
      (fun j => (hV j).1) (fun j => (hV j).2.2.2)
  have hmass_lim : Tendsto (fun j => (V (φ j)).real univ) atTop (𝓝 (W.real univ)) := by
    have h1 := hWtend (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
    simpa [Measure.real] using h1
  have hW_ge : a ≤ W.real univ := ge_of_tendsto hmass_lim (Eventually.of_forall fun j => (hV (φ j)).2.2.1)
  have hW_ne0 : W ≠ 0 := by
    intro h0; rw [h0] at hW_ge; simp [Measure.real] at hW_ge; linarith
  exact ⟨φ, W, hφ, hWadm hW_ne0, hWtend, hmass_lim⟩

/-- **Lemma 2.1 (E) (proved from cited inputs):** -/
theorem lemma_2_1_E_proved
    (hAllard : AllardCompactnessFixed m)
    (hRect : AllardRectifiability n m M)
    (hMono : StationaryBallEstimates n m M)
    (hFedC : FedererCycleCompactness n m M)
    (hFedH : FedererHomotopyFormula n m M)
    (hFedS : FedererCoareaSlicing n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M) :
    Lemma_2_1_E_Stmt (m := m) M := by
  intro hn hm1 hmn hM b _ g hg V hV0 hVm hstat hbadm
  have : ConnectedSpace M := hM
  exact lemma_2_1_E hn hm1 hmn hAllard hRect hMono.withoutAtoms hFedC hFedH hFedS hPitts
    hSimonP hSS hWick.withPointRemoval g hg V hV0 hVm hstat hbadm

/-- **Proposition 4.2 (localized deformation in `b`-admissible form):** -/
theorem proposition_4_2_proved
    (hAlm : AlmgrenExtension n m M) (hHom : FlatHomotopyThreshold n m M) :
    Proposition_4_2_Stmt (m := m) M :=
  proposition_4_2 hAlm hHom

/-- Theorem 4.3. Integrality for stationary varifolds almost minimizing in annuli. -/
theorem theorem_4_3_proved
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hAllard : AllardCompactnessFixed m)
    (hRect : AllardRectifiability n m M)
    (hMono : StationaryBallEstimates n m M)
    (hFedC : FedererCycleCompactness n m M)
    (hFedH : FedererHomotopyFormula n m M)
    (hFedS : FedererCoareaSlicing n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (V : Measure (Plane n M))
    (hstat : IsStationary g V)
    (ham : IsAlmostMinimizingInAnnuli m g hg V) :
    IsIntegralVarifold m g V :=
  theorem_4_3_amint hn hm1 hmn hAllard hRect hMono.withoutAtoms hFedC hFedH hFedS hPitts g hg V hstat ham

/-- Proposition 4.8. Optimal regularity for stationary hypersurface varifolds almost minimizing in annuli, `n ≥ 3`. -/
theorem proposition_4_8_proved
    (hn : 3 ≤ n) [ConnectedSpace M]
    (hAllard : AllardCompactnessFixed (n - 1))
    (hRect : AllardRectifiability n (n - 1) M)
    (hMono : StationaryBallEstimates n (n - 1) M)
    (hFedC : FedererCycleCompactness n (n - 1) M)
    (hFedH : FedererHomotopyFormula n (n - 1) M)
    (hFedS : FedererCoareaSlicing n (n - 1) M)
    (hPitts : PittsVarifoldConvergence n (n - 1) M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (V : Measure (Plane n M))
    (hstat : IsStationary g V)
    (ham : IsAlmostMinimizingInAnnuli (n - 1) g hg V) :
    IsIntegralVarifold (n - 1) g V ∧ HasOptimalRegularity g V :=
  proposition_4_8_codimone hn hAllard hRect hMono.withoutAtoms hFedC hFedH hFedS hPitts
    hSimonP hSS hWick.withPointRemoval g hg V hstat ham

/-- **Theorem 1.6 (Envelope Theorem, proved purely from cited inputs):** -/
theorem theorem_1_6_envelope (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (hDom : SweepoutDomainRestriction n m M lam)
    (hDisc : CellInterpolation n m M)
    (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (hTight : PittsTightening n m M)
    (hAllard : AllardCompactnessFixed m)
    (hRect : AllardRectifiability n m M)
    (hMono : StationaryBallEstimates n m M)
    (hFedC : FedererCycleCompactness n m M)
    (hFedH : FedererHomotopyFormula n m M)
    (hFedS : FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M) :
    Theorem_1_6_Stmt M lam :=
  theorem_1_6 lam hDom hDisc.pointwise hAlm hHom hPitts hTight
    (lemma_2_1_C_proved hAllard hSS hWick)
    (lemma_2_1_E_proved hAllard hRect hMono hFedC hFedH hFedS hPitts hSimonP hSS hWick)

/-- **Theorem 1.6 Constant-Path Corollary:**
For every closed connected `M` (`n ≥ 2`), `1 ≤ m ≤ n - 1`, width generator `lam`, `p ≥ 1`, and
`g ∈ Met(M)`, the width-realizer set `\mathcal S_p^m(g)` is nonempty. -/
theorem theorem_1_6_realization (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (hDom : SweepoutDomainRestriction n m M lam)
    (hDisc : CellInterpolation n m M)
    (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (hTight : PittsTightening n m M)
    (hAllard : AllardCompactnessFixed m)
    (hRect : AllardRectifiability n m M)
    (hMono : StationaryBallEstimates n m M)
    (hFedC : FedererCycleCompactness n m M)
    (hFedH : FedererHomotopyFormula n m M)
    (hFedS : FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M) :
    Theorem_1_6_ConstPath_Stmt M lam :=
  theorem_1_6_constPath lam
    (theorem_1_6_envelope lam hDom hDisc hAlm hHom hPitts hTight
      hAllard hRect hMono hFedC hFedH hFedS hSimonP hSS hWick)

/-- **Theorem 1.2 (Optimal Regularity for Codimension-1 Varifolds):**
For `n ≥ 3`, every codimension-1 varifold `V ∈ \mathcal S_p^{n-1}(g)` realizing `\omega_p^{n-1}(g)`
(appearing in Theorems 1.1, 1.4, 1.5, and 1.6) has global optimal hypersurface regularity
(`HasOptimalRegularity g V`: smooth embedded minimal hypersurface away from a closed singular set
that is empty for `n ≤ 7` and has Hausdorff dimension `≤ n - 8` for `n ≥ 8`). -/
theorem theorem_1_2_optimal_regularity {n p : ℕ} {M : ClosedManifold n} (hn : 3 ≤ n)
    {lam : Cocycle (ZeroCycleComp (n - 1) M) (n - (n - 1))}
    {g : SymTensor n M} {hg : g ∈ Met n M}
    {V : Measure (Plane n M)} (hV : V ∈ widthRealizerSet (n - 1) lam p g hg) :
    HasOptimalRegularity g V := by
  have hadm : V ∈ admissibleVarifolds (n - 1) p g := hV.1
  unfold admissibleVarifolds at hadm
  simp only [hn, and_self, ↓reduceIte] at hadm
  exact hadm.2.1

/-- Theorem 1.6 at an interior parameter. The path need agree with a smooth path
only on a neighborhood of that parameter. Both realizers have optimal regularity
in the hypersurface case of Theorem 1.2. -/
theorem theorem_1_6_local (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (hDom : SweepoutDomainRestriction n m M lam)
    (hDisc : CellInterpolation n m M)
    (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (hTight : PittsTightening n m M)
    (hAllard : AllardCompactnessFixed m)
    (hRect : AllardRectifiability n m M)
    (hMono : StationaryBallEstimates n m M)
    (hFedC : FedererCycleCompactness n m M)
    (hFedH : FedererHomotopyFormula n m M)
    (hFedS : FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M)
    (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    (hgen : IsWidthGenerator n m M lam) (p : ℕ) (hp : 1 ≤ p)
    (γ : ℝ → SymTensor n M) (t₀ : ℝ) (k : SymTensor n M)
    (hγ : ∃ η η' : ℝ → SymTensor n M, HasPathDeriv η η' ∧ γ =ᶠ[𝓝 t₀] η ∧ η' t₀ = k)
    (hmet : ∀ᶠ t in 𝓝 t₀, γ t ∈ Met n M)
    (h0 : γ t₀ ∈ Met n M) (b : ℝ)
    (hb : HasDerivAt (fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0) b t₀) :
    ∃ Vminus Vplus : Measure (Plane n M),
      Vminus ∈ widthRealizerSet m lam p (γ t₀) h0 ∧
      Vplus ∈ widthRealizerSet m lam p (γ t₀) h0 ∧
      massDerivative (γ t₀) k Vminus ≤ b ∧ b ≤ massDerivative (γ t₀) k Vplus ∧
      (m = n - 1 → 3 ≤ n →
        HasOptimalRegularity (γ t₀) Vminus ∧ HasOptimalRegularity (γ t₀) Vplus) := by
  obtain ⟨η, η', hη, heq, rfl⟩ := hγ
  obtain ⟨I, hIs, hI, ht⟩ := mem_nhds_iff.mp (inter_mem hmet heq)
  have hm : ∀ t ∈ I, η t ∈ Met n M := fun t h =>
    (show γ t = η t from (hIs h).2) ▸ (show γ t ∈ Met n M from (hIs h).1)
  have hder : HasDerivAt
      (fun t => if h : η t ∈ Met n M then (mWidth m lam (η t) h p).toReal else 0) b t₀ := by
    refine hb.congr_of_eventuallyEq ?_
    filter_upwards [heq] with t he
    rw [he]
  obtain ⟨Vm, Vp, hmV, hpV, hl, hu⟩ :=
    theorem_1_6_envelope lam hDom hDisc hAlm hHom hPitts hTight hAllard hRect hMono
      hFedC hFedH hFedS hSimonP hSS hWick h2 h1 hmn hM hgen p hp η η' t₀ I hI ht hm hη (hm _ ht) b hder
  have reg : m = n - 1 → 3 ≤ n → HasOptimalRegularity (η t₀) Vm ∧ HasOptimalRegularity (η t₀) Vp := by
    rintro rfl hn
    exact ⟨theorem_1_2_optimal_regularity hn hmV, theorem_1_2_optimal_regularity hn hpV⟩
  have hsets : ∀ g₁ g₂ : SymTensor n M, g₁ = g₂ → ∀ h₁ h₂,
      widthRealizerSet m lam p g₁ h₁ = widthRealizerSet m lam p g₂ h₂ := by
    rintro _ _ rfl _ _
    rfl
  have hs := hsets _ _ heq.eq_of_nhds h0 (hm _ ht)
  exact ⟨Vm, Vp, by rw [hs]; exact hmV, by rw [hs]; exact hpV,
    by simpa only [heq.eq_of_nhds] using hl, by simpa only [heq.eq_of_nhds] using hu,
    by simpa only [heq.eq_of_nhds] using reg⟩

/-!
For the simultaneous statements, fix one class in each admissible dimension. In the
paper this is the pullback of the sphere generator under the degree-one ball collapse.
Its identification is external. The generator conditions, Weyl law and domain restriction
are inputs for this same family only.
-/

private theorem ae_on_interval_of_local {I : Set ℝ} (hI : Convex ℝ I) {P : ℝ → Prop}
    (h : ∀ t ∈ interior I, ∃ l r : ℝ, t ∈ Ioo l r ∧ (∀ᵐ s : ℝ, s ∈ Ioo l r → P s)) :
    ∀ᵐ t : ℝ, t ∈ I → P t := by
  choose l r hmem hae using fun t : interior I => h t t.property
  let U := fun t : interior I => Ioo (l t) (r t)
  obtain ⟨T, hT, heq⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_Ioo)
  have : Countable T := hT.to_subtype
  have hall : ∀ᵐ s : ℝ, ∀ t : T, s ∈ U t → P s := ae_all_iff.mpr fun t => hae t
  have hfront : ∀ᵐ s : ℝ, s ∉ frontier I := by
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hI.addHaar_frontier volume
  filter_upwards [hall, hfront] with s hs hf hsI
  have hsint : s ∈ interior I := by
    by_contra hout
    exact hf ⟨subset_closure hsI, hout⟩
  have hmem' : s ∈ ⋃ t ∈ T, U t := by
    rw [heq]
    exact mem_iUnion.mpr ⟨⟨s, hsint⟩, hmem ⟨s, hsint⟩⟩
  obtain ⟨t, ht, hst⟩ := mem_iUnion₂.mp hmem'
  exact hs ⟨t, ht⟩ hst

/-- Theorem 1.4. For a smooth metric path fixed outside an open set, almost every parameter
with nonzero volume derivative has arbitrarily high indices charging that set in each dimension. -/
theorem theorem_1_4_local {n : ℕ} {M : ClosedManifold n}
    (h2 : 2 ≤ n) (hM : ConnectedSpace M)
    (lam : ∀ m, 1 ≤ m → m ≤ n - 1 → Cocycle (ZeroCycleComp m M) (n - m))
    (hGen : ∀ m h1 hmn, IsWidthGenerator n m M (lam m h1 hmn))
    (hW : ∀ m h1 hmn, WeylLawGeneral n m M (lam m h1 hmn))
    (hDom : ∀ m h1 hmn, SweepoutDomainRestriction n m M (lam m h1 hmn))
    (hDisc : ∀ m, CellInterpolation n m M)
    (hAlm : ∀ m, AlmgrenExtension n m M)
    (hHom : ∀ m, FlatHomotopyThreshold n m M)
    (hPitts : ∀ m, PittsVarifoldConvergence n m M)
    (hTight : ∀ m, PittsTightening n m M)
    (hAllard : ∀ m, AllardCompactnessFixed m)
    (hRect : ∀ m, AllardRectifiability n m M)
    (hMono : ∀ m, StationaryBallEstimates n m M)
    (hFedC : ∀ m, FedererCycleCompactness n m M)
    (hFedH : ∀ m, FedererHomotopyFormula n m M)
    (hFedS : ∀ m, FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M)
    {γ : ℝ → SymTensor n M} {I : Set ℝ} (hInterval : Convex ℝ I)
    (hγ : ∀ t ∈ interior I, ∃ η η' : ℝ → SymTensor n M,
      HasPathDeriv η η' ∧ γ =ᶠ[𝓝 t] η)
    (hI_met : ∀ t ∈ I, γ t ∈ Met n M)
    {U : Set M} (hU : IsOpen U)
    (hconst : ∀ s ∈ I, ∀ t ∈ I, ∀ x, x ∉ U → ∀ v w,
      (γ s).1 x v w = (γ t).1 x v w) :
    ∀ᵐ t : ℝ, t ∈ I →
      deriv (fun s => totalVolume (γ s)) t ≠ 0 →
      ∀ m (h1 : 1 ≤ m) (hmn : m ≤ n - 1), ∀ j : ℕ, ∃ p ≥ j, ∃ hmt : γ t ∈ Met n M,
        ∃ V ∈ widthRealizerSet m (lam m h1 hmn) p (γ t) hmt,
          0 < varifoldWeight V U ∧ (m = n - 1 → 3 ≤ n → HasOptimalRegularity (γ t) V) := by
  have hall : ∀ᵐ t : ℝ, ∀ m (h1 : 1 ≤ m) (hmn : m ≤ n - 1), t ∈ I →
      deriv (fun s => totalVolume (γ s)) t ≠ 0 →
      ∀ j : ℕ, ∃ p ≥ j, ∃ hmt : γ t ∈ Met n M,
        ∃ V ∈ widthRealizerSet m (lam m h1 hmn) p (γ t) hmt, 0 < varifoldWeight V U := by
    refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun h1 => ae_all_iff.mpr fun hmn => ?_
    refine ae_on_interval_of_local hInterval ?_
    intro t ht
    obtain ⟨η, η', hη, heq⟩ := hγ t ht
    obtain ⟨l, r, ⟨hlt, htr⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (mem_interior_iff_mem_nhds.mp ht) heq)
    have hI : ∀ s ∈ Ioo l r, η s ∈ Met n M := fun s hs =>
      (show γ s = η s from (hsub hs).2) ▸ hI_met s (hsub hs).1
    have hzero : ∀ s ∈ Ioo l r, ∀ x, x ∉ U → ∀ v w, (η' s).1 x v w = 0 := by
      intro s hs x hx v w
      have hfix : (fun u => (η u).1 x v w) =ᶠ[𝓝 s] fun _ => (γ t).1 x v w := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        rw [← (show γ u = η u from (hsub hu).2)]
        exact hconst u (hsub hu).1 t (interior_subset ht) x hx v w
      exact (hη.hasDerivAt s x v w).unique
        ((hasDerivAt_const s ((γ t).1 x v w)).congr_of_eventuallyEq hfix)
    refine ⟨l, r, ⟨hlt, htr⟩, ?_⟩
    have hloc := theorem_1_4 h2 h1 hmn hM (hGen m h1 hmn)
      (theorem_1_6_envelope (lam m h1 hmn) (hDom m h1 hmn) (hDisc m) (hAlm m) (hHom m)
        (hPitts m) (hTight m) (hAllard m) (hRect m) (hMono m) (hFedC m)
        (hFedH m) (hFedS m) hSimonP hSS hWick)
      (hW m h1 hmn) hη hI hU hzero
    filter_upwards [hloc] with s hs hsr hd
    have hlocal : γ =ᶠ[𝓝 s] η := by
      filter_upwards [isOpen_Ioo.mem_nhds hsr] with u hu using (hsub hu).2
    have hvol : (fun u => totalVolume (γ u)) =ᶠ[𝓝 s] fun u => totalVolume (η u) :=
      hlocal.mono fun _ h => congrArg totalVolume h
    rw [hvol.deriv_eq] at hd
    rw [hlocal.eq_of_nhds]
    exact hs hsr hd
  filter_upwards [hall] with t ht hI hvol m h1 hmn j
  obtain ⟨p, hp, hmt, V, hV, hpos⟩ := ht m h1 hmn hI hvol j
  refine ⟨p, hp, hmt, V, hV, hpos, ?_⟩
  rintro rfl hn
  exact theorem_1_2_optimal_regularity hn hV

/-- **Theorem 1.1 (Equidistribution for Almost Every Metric and Every `1 ≤ m ≤ n - 1`),
together with Theorem 1.2 (optimal regularity for `m = n - 1`, `n ≥ 3`) and Corollary 1.3 (density):**
For every closed connected smooth `n`-manifold `M` (`n ≥ 2`), there exists a single Borel subset
`\mathcal G ⊆ Met(M)` whose complement `Met(M) \ \mathcal G` is shy (`IsShy`), such that for
**every** `g ∈ \mathcal G` and **every** `1 ≤ m ≤ n - 1`, there exist integers `p_i → ∞` and
stationary integral `m`-varifolds `V_i ∈ \mathcal S_{p_i}^m(g) ⊆ \mathcal{IV}_m(g)` realizing
`\omega_{p_i}^m(g)` that satisfy:
1. averaged equidistribution `(1)` (`IsAveragedEquidistributed m g V`);
2. weak weight equidistribution (`IsWeightEquidistributed g V`);
3. dense union of supports (`Dense (⋃ i, varifoldSupport (V i))`);
4. optimal hypersurface regularity (`HasOptimalRegularity g (V i)`) whenever `m = n - 1` and `n ≥ 3`. -/
theorem theorem_1_1_equidistribution {n : ℕ} {M : ClosedManifold n}
    (h2 : 2 ≤ n) (hM : ConnectedSpace M)
    (lam : ∀ m, 1 ≤ m → m ≤ n - 1 → Cocycle (ZeroCycleComp m M) (n - m))
    (hGen : ∀ m h1 hmn, IsWidthGenerator n m M (lam m h1 hmn))
    (hW : ∀ m h1 hmn, WeylLawGeneral n m M (lam m h1 hmn))
    (hDom : ∀ m h1 hmn, SweepoutDomainRestriction n m M (lam m h1 hmn))
    (hDisc : ∀ m, CellInterpolation n m M)
    (hAlm : ∀ m, AlmgrenExtension n m M)
    (hHom : ∀ m, FlatHomotopyThreshold n m M)
    (hPitts : ∀ m, PittsVarifoldConvergence n m M)
    (hTight : ∀ m, PittsTightening n m M)
    (hAllard : ∀ m, AllardCompactnessFixed m)
    (hRect : ∀ m, AllardRectifiability n m M)
    (hMono : ∀ m, StationaryBallEstimates n m M)
    (hFedC : ∀ m, FedererCycleCompactness n m M)
    (hFedH : ∀ m, FedererHomotopyFormula n m M)
    (hFedS : ∀ m, FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M) :
    ∃ G : Set (SymTensor n M),
      G ⊆ Met n M ∧ IsShy (Met n M \ G) ∧
      ∀ (g : SymTensor n M) (hg : g ∈ Met n M), g ∈ G →
        ∀ m (h1 : 1 ≤ m) (hmn : m ≤ n - 1),
          ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
            (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m (lam m h1 hmn) (p i) g hg) ∧
            Tendsto p atTop atTop ∧
            IsAveragedEquidistributed m g V ∧
            IsWeightEquidistributed g V ∧
            Dense (⋃ i : ℕ, varifoldSupport (V i)) ∧
            (m = n - 1 → 3 ≤ n → ∀ i, HasOptimalRegularity g (V i)) := by
  -- For each `m ∈ Finset.Icc 1 (n - 1)`, obtain `G_m ⊆ Met n M` with `IsShy (Met n M \ G_m)`!
  have hex_Gm : ∀ m : ℕ, ∃ G_m : Set (SymTensor n M),
      G_m ⊆ Met n M ∧ IsShy (Met n M \ G_m) ∧
      ∀ (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (g : SymTensor n M) (hg : g ∈ Met n M), g ∈ G_m →
        ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
          (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m (lam m h1 hmn) (p i) g hg) ∧
          Tendsto p atTop atTop ∧
          IsAveragedEquidistributed m g V ∧
          IsWeightEquidistributed g V ∧
          Dense (⋃ i : ℕ, varifoldSupport (V i)) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ n - 1
    · rcases hm with ⟨h1, hmn⟩
      obtain ⟨G_m, hGm_sub, hGm_shy, hGm_eq⟩ :=
        theorem_1_1 h2 h1 hmn hM (hGen m h1 hmn)
          (lemma_2_1_C_proved (hAllard m) hSS hWick)
          (theorem_1_6_envelope (lam m h1 hmn) (hDom m h1 hmn) (hDisc m) (hAlm m) (hHom m) (hPitts m) (hTight m)
            (hAllard m) (hRect m) (hMono m) (hFedC m) (hFedH m) (hFedS m) hSimonP hSS hWick)
          (hW m h1 hmn)
      exact ⟨G_m, hGm_sub, hGm_shy, fun _ _ g hg hmem => hGm_eq g hg hmem⟩
    · exact ⟨Met n M, subset_rfl, by simpa using isShy_empty (E := SymTensor n M),
        fun h1 hmn => (hm ⟨h1, hmn⟩).elim⟩
  choose G_m hGm_sub hGm_shy hGm_prop using hex_Gm
  let G : Set (SymTensor n M) := Met n M ∩ ⋂ m ∈ Finset.Icc 1 (n - 1), G_m m
  have hG_sub : G ⊆ Met n M := inter_subset_left
  have hG_compl : Met n M \ G = ⋃ m ∈ Finset.Icc 1 (n - 1), (Met n M \ G_m m) := by
    ext g; simp only [G, Set.mem_sdiff, mem_inter_iff, mem_iInter, mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨hg, hnot⟩
      push Not at hnot
      obtain ⟨m, hm, hnotm⟩ := hnot hg
      exact ⟨m, hm, hg, hnotm⟩
    · rintro ⟨m, hm, hg, hnotm⟩
      exact ⟨hg, fun ⟨_, hall⟩ => hnotm (hall m hm)⟩
  have hG_shy : IsShy (Met n M \ G) := by
    rw [hG_compl]
    exact isShy_biUnion_finset (Finset.Icc 1 (n - 1)) fun m _ => hGm_shy m
  refine ⟨G, hG_sub, hG_shy, fun g hg hgG m h1 hmn => ?_⟩
  have hmem_m : g ∈ G_m m := mem_iInter₂.mp hgG.2 m (Finset.mem_Icc.mpr ⟨h1, hmn⟩)
  obtain ⟨p, V, hpV, hp_inf, havg, hwt, hdense⟩ := hGm_prop m h1 hmn g hg hmem_m
  refine ⟨p, V, hpV, hp_inf, havg, hwt, hdense, fun hm_eq hn3 i => ?_⟩
  subst hm_eq
  exact theorem_1_2_optimal_regularity hn3 (hpV i).2

/-- Corollary 1.3. Given the inputs of Theorem 1.1, almost every metric has infinitely many distinct supports with dense union in each dimension. -/
theorem corollary_1_3_density {n : ℕ} {M : ClosedManifold n}
    (h2 : 2 ≤ n) (hM : ConnectedSpace M)
    (lam : ∀ m, 1 ≤ m → m ≤ n - 1 → Cocycle (ZeroCycleComp m M) (n - m))
    (hGen : ∀ m h1 hmn, IsWidthGenerator n m M (lam m h1 hmn))
    (hW : ∀ m h1 hmn, WeylLawGeneral n m M (lam m h1 hmn))
    (hDom : ∀ m h1 hmn, SweepoutDomainRestriction n m M (lam m h1 hmn))
    (hDisc : ∀ m, CellInterpolation n m M)
    (hAlm : ∀ m, AlmgrenExtension n m M)
    (hHom : ∀ m, FlatHomotopyThreshold n m M)
    (hPitts : ∀ m, PittsVarifoldConvergence n m M)
    (hTight : ∀ m, PittsTightening n m M)
    (hAllard : ∀ m, AllardCompactnessFixed m)
    (hRect : ∀ m, AllardRectifiability n m M)
    (hMono : ∀ m, StationaryBallEstimates n m M)
    (hFedC : ∀ m, FedererCycleCompactness n m M)
    (hFedH : ∀ m, FedererHomotopyFormula n m M)
    (hFedS : ∀ m, FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M) :
    ∃ G : Set (SymTensor n M), G ⊆ Met n M ∧ IsShy (Met n M \ G) ∧
      ∀ (g : SymTensor n M), g ∈ G →
        ∀ m, 1 ≤ m → m ≤ n - 1 →
          ∃ V : ℕ → Measure (Plane n M),
            (∀ i, V i ∈ IV m g ∧ (m = n - 1 → 3 ≤ n → HasOptimalRegularity g (V i))) ∧
            Dense (⋃ i : ℕ, varifoldSupport (V i)) ∧
            (Set.range fun i => varifoldSupport (V i)).Infinite := by
  have : ConnectedSpace M := hM
  obtain ⟨G, hG_sub, hG_shy, hG_eq⟩ :=
    theorem_1_1_equidistribution h2 hM lam hGen hW hDom hDisc hAlm hHom hPitts hTight
      hAllard hRect hMono hFedC hFedH hFedS hSimonP hSS hWick
  refine ⟨G, hG_sub, hG_shy, fun g hgG m h1 hmn => ?_⟩
  obtain ⟨p, V, hpV, _, _, _, hdense, hreg⟩ := hG_eq g (hG_sub hgG) hgG m h1 hmn
  have hIV : ∀ i, V i ∈ IV m g := fun i => admissibleVarifolds_subset_IV (hpV i).2.1
  exact ⟨V, fun i => ⟨hIV i, fun hm hn3 => hreg hm hn3 i⟩, hdense,
    infinite_range_varifoldSupport h2 h1 hmn (hMono m).withoutAtoms (hG_sub hgG) hIV hdense⟩

/-- **Theorem 1.5 (Conformal-Class Equidistribution and Density for Every `1 ≤ m ≤ n - 1`):**
For any fixed Riemannian metric `g₀ ∈ Met(M)`, there exists a single Borel subset
`U_good ⊆ SmoothFun n M` whose complement `U_goodᶜ` is shy (`IsShy`), such that for **every**
`u ∈ U_good` and **every** `1 ≤ m ≤ n - 1`, the conformal metric `g = conformal u g₀ = e^{2u} g₀`
admits integers `p_i → ∞` and varifolds `V_i ∈ \mathcal S_{p_i}^m(g) ⊆ \mathcal{IV}_m(g)` with
weak weight equidistribution, infinitely many distinct supports with dense union, and optimal regularity when `m = n - 1` and
`n ≥ 3`. -/
theorem theorem_1_5_conformal {n : ℕ} {M : ClosedManifold n}
    (h2 : 2 ≤ n) (hM : ConnectedSpace M)
    (lam : ∀ m, 1 ≤ m → m ≤ n - 1 → Cocycle (ZeroCycleComp m M) (n - m))
    (hGen : ∀ m h1 hmn, IsWidthGenerator n m M (lam m h1 hmn))
    (hW : ∀ m h1 hmn, WeylLawGeneral n m M (lam m h1 hmn))
    (hDom : ∀ m h1 hmn, SweepoutDomainRestriction n m M (lam m h1 hmn))
    (hDisc : ∀ m, CellInterpolation n m M)
    (hAlm : ∀ m, AlmgrenExtension n m M)
    (hHom : ∀ m, FlatHomotopyThreshold n m M)
    (hPitts : ∀ m, PittsVarifoldConvergence n m M)
    (hTight : ∀ m, PittsTightening n m M)
    (hAllard : ∀ m, AllardCompactnessFixed m)
    (hRect : ∀ m, AllardRectifiability n m M)
    (hMono : ∀ m, StationaryBallEstimates n m M)
    (hFedC : ∀ m, FedererCycleCompactness n m M)
    (hFedH : ∀ m, FedererHomotopyFormula n m M)
    (hFedS : ∀ m, FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : StableHypersurfaceRegularity n M)
    (g₀ : SymTensor n M) (hg₀ : g₀ ∈ Met n M) :
    ∃ U_good : Set (SmoothFun n M),
      IsShy U_goodᶜ ∧
      ∀ u ∈ U_good, ∀ m (h1 : 1 ≤ m) (hmn : m ≤ n - 1),
        ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
          (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m (lam m h1 hmn) (p i) (conformal u g₀) (conformal_mem_Met u hg₀)) ∧
          Tendsto p atTop atTop ∧
          IsWeightEquidistributed (conformal u g₀) V ∧
          Dense (⋃ i : ℕ, varifoldSupport (V i)) ∧
          (Set.range fun i => varifoldSupport (V i)).Infinite ∧
          (m = n - 1 → 3 ≤ n → ∀ i, HasOptimalRegularity (conformal u g₀) (V i)) := by
  have : ConnectedSpace M := hM
  have hex_Um : ∀ m : ℕ, ∃ U_m : Set (SmoothFun n M), IsShy U_mᶜ ∧
      ∀ (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (u : SmoothFun n M), u ∈ U_m →
        ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
          (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m (lam m h1 hmn) (p i) (conformal u g₀) (conformal_mem_Met u hg₀)) ∧
          Tendsto p atTop atTop ∧
          IsWeightEquidistributed (conformal u g₀) V ∧
          Dense (⋃ i : ℕ, varifoldSupport (V i)) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ n - 1
    · rcases hm with ⟨h1, hmn⟩
      obtain ⟨U_m, hUm_shy, hUm_eq⟩ :=
        theorem_1_5 h2 h1 hmn hM (hGen m h1 hmn)
          (lemma_2_1_C_proved (hAllard m) hSS hWick)
          (theorem_1_6_envelope (lam m h1 hmn) (hDom m h1 hmn) (hDisc m) (hAlm m) (hHom m) (hPitts m) (hTight m)
            (hAllard m) (hRect m) (hMono m) (hFedC m) (hFedH m) (hFedS m) hSimonP hSS hWick)
          (hW m h1 hmn) g₀ hg₀
      exact ⟨U_m, hUm_shy, fun _ _ u hu => hUm_eq u hu⟩
    · exact ⟨univ, by simpa using isShy_empty (E := SmoothFun n M), fun h1 hmn => (hm ⟨h1, hmn⟩).elim⟩
  choose U_m hUm_shy hUm_prop using hex_Um
  let U_good : Set (SmoothFun n M) := ⋂ m ∈ Finset.Icc 1 (n - 1), U_m m
  have hU_compl : U_goodᶜ = ⋃ m ∈ Finset.Icc 1 (n - 1), (U_m m)ᶜ := by
    ext u; simp [U_good]
  have hU_shy : IsShy U_goodᶜ := by
    rw [hU_compl]
    exact isShy_biUnion_finset (Finset.Icc 1 (n - 1)) fun m _ => hUm_shy m
  refine ⟨U_good, hU_shy, fun u hu m h1 hmn => ?_⟩
  have hmem_m : u ∈ U_m m := mem_iInter₂.mp hu m (Finset.mem_Icc.mpr ⟨h1, hmn⟩)
  obtain ⟨p, V, hpV, hp_inf, hwt, hdense⟩ := hUm_prop m h1 hmn u hmem_m
  have hIV : ∀ i, V i ∈ IV m (conformal u g₀) := fun i =>
    admissibleVarifolds_subset_IV (hpV i).2.1
  refine ⟨p, V, hpV, hp_inf, hwt, hdense,
    infinite_range_varifoldSupport h2 h1 hmn (hMono m).withoutAtoms (conformal_mem_Met u hg₀) hIV hdense,
    fun hm_eq hn3 i => ?_⟩
  subst hm_eq
  exact theorem_1_2_optimal_regularity hn3 (hpV i).2

end MainTheorems

end MinimalEquidistribution
