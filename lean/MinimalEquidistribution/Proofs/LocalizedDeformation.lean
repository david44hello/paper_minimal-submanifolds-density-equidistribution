/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Paper.Thm16Lock
public import MinimalEquidistribution.Proofs.Mod2CycleAdd
public import MinimalEquidistribution.Proofs.CubicalSubdivision

/-!
# Proposition 4.2 (Localized deformation in `b`-admissible form)

We prove Proposition 4.2:
1. **Step 1 (Compactness & annulus separation, eq. `(7)`):** from sequential compactness of `K`
   in Pitts' metric `pittsDist`, extract uniform `r, κ > 0` so that every `W ∈ K` admits a
   `b`-admissible family of `3^{N_b}` nonempty concentric annuli in none of which any `T` within
   `2 r` of `W` belongs to `\mathfrak A(A_i; 2κ, δ)`.
2. **Step 2 (Greedy `3^{N_b}` annulus selection):** `greedy_disjoint_selection` assigns one annulus
   `α(v)` to each active vertex `v ∈ S` of a fine subdivision `Y` of `X` so that active neighbours
   have pairwise disjoint annuli.
3. **Step 3 (Disjoint deformation & eq. `(9)` mass estimate):** deform each active vertex `v`
   along its `(δ, 2κ)`-lowering sequence modulated by `θ_v(x)` supported in the star of `v`, and
   bound the mass via `Mod2Cycle.mass_add_sum_disjoint`.
4. **Step 4 (Subdivision on `Y × [0, 1]`, `(T2)`, and `(T3)`):** extend the vertex map on a fine
   subdivision of `Y × [0, 1]` via `AlmgrenExtension` `(T2)` to a mass-continuous homotopy `H`,
   and connect `H(·, 0)` to `Φ` via `FlatHomotopyThreshold` `(T3)`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Step 2: Abstract greedy `3^N` annulus selection (Li Lemma 3.1 / Prop 4.2 Step 2) -/

/-- **Greedy disjoint-annulus selection (`3^N` colourings):**
Let `X` be a cubical subcomplex of `[0, 1]^N`, `S ⊆ X.vertices` a finite set of active vertices,
and for each `v ∈ S` let `F v : Fin (3^N) → Set M` be a family of `3^N` sets with finite real
diameters `diam : Set M → ℝ` satisfying the separation property: for every `v ∈ S`, any distinct
`i ≠ j` in `Fin (3^N)`, and any set `E` with `diam E ≤ diam (F v i)` and `diam E ≤ diam (F v j)`,
`E` cannot meet both `F v i` and `F v j`.
Then there exists `α : (Fin N → Fin (2 * L + 1)) → Fin (3^N)` such that for all `v, w ∈ S` that
are neighbours in `X`, `Disjoint (F v (α v)) (F w (α w))`. -/
theorem greedy_disjoint_selection {N L : ℕ} (X : CubicalComplex N L)
    (S : Finset (Fin N → Fin (2 * L + 1))) (hS : ∀ v ∈ S, CubicalComplex.isVertex v)
    (F : (Fin N → Fin (2 * L + 1)) → Fin (3 ^ N) → Set M)
    (diam : Set M → ℝ)
    (hsep : ∀ v ∈ S, ∀ (i j : Fin (3 ^ N)), i ≠ j → ∀ E : Set M,
      diam E ≤ diam (F v i) → diam E ≤ diam (F v j) →
      ¬ ((E ∩ F v i).Nonempty ∧ (E ∩ F v j).Nonempty)) :
    ∃ α : (Fin N → Fin (2 * L + 1)) → Fin (3 ^ N),
      ∀ v ∈ S, ∀ w ∈ S, X.AreNeighbours v w → Disjoint (F v (α v)) (F w (α w)) := by
  classical
  suffices hstrong : ∀ (k : ℕ) (T : Finset (Fin N → Fin (2 * L + 1)))
      (avail : (Fin N → Fin (2 * L + 1)) → Finset (Fin (3 ^ N))),
      T.card = k → T ⊆ S →
      (∀ v ∈ T, (T.filter (X.AreNeighbours v)).card < (avail v).card) →
      ∃ α : (Fin N → Fin (2 * L + 1)) → Fin (3 ^ N),
        (∀ v ∈ T, α v ∈ avail v) ∧
        ∀ v ∈ T, ∀ w ∈ T, X.AreNeighbours v w → Disjoint (F v (α v)) (F w (α w)) by
    have hinit : ∀ v ∈ S, (S.filter (X.AreNeighbours v)).card < (Finset.univ : Finset (Fin (3 ^ N))).card := by
      intro v hv
      rw [Finset.card_univ, Fintype.card_fin]
      exact X.card_neighbours_lt (hS v hv) (S.filter (X.AreNeighbours v))
        (fun w hw => by
          rw [Finset.mem_filter] at hw
          exact ⟨hS w hw.1, hw.2⟩)
    obtain ⟨α, _, hdisj⟩ := hstrong S.card S (fun _ => Finset.univ) rfl Subset.rfl hinit
    exact ⟨α, hdisj⟩
  intro k
  induction k with
  | zero =>
    intro T avail hcard _ _
    have hT : T = ∅ := Finset.card_eq_zero.1 hcard
    subst hT
    exact ⟨fun _ => ⟨0, pow_pos (by norm_num) N⟩, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ k ih =>
    intro T avail hcard hTS hdeg
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    let pairs : Finset ((Fin N → Fin (2 * L + 1)) × Fin (3 ^ N)) :=
      T.sigma avail |>.map ⟨fun p => (p.1, p.2), fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    have hpairs_ne : pairs.Nonempty := by
      obtain ⟨v, hv⟩ := hTne
      have hav : (avail v).Nonempty := Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) (hdeg v hv))
      obtain ⟨i, hi⟩ := hav
      exact ⟨(v, i), Finset.mem_map.2 ⟨⟨v, i⟩, Finset.mem_sigma.2 ⟨hv, hi⟩, rfl⟩⟩
    obtain ⟨⟨v₀, i₀⟩, hmin_mem, hmin_le⟩ :=
      Finset.exists_min_image pairs (fun p => diam (F p.1 p.2)) hpairs_ne
    have hv₀T : v₀ ∈ T := by
      rcases Finset.mem_map.1 hmin_mem with ⟨⟨v, i⟩, hsig, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact (Finset.mem_sigma.1 hsig).1
    have hi₀ : i₀ ∈ avail v₀ := by
      rcases Finset.mem_map.1 hmin_mem with ⟨⟨v, i⟩, hsig, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact (Finset.mem_sigma.1 hsig).2
    have hmin_diam : ∀ w ∈ T, ∀ j ∈ avail w, diam (F v₀ i₀) ≤ diam (F w j) := by
      intro w hw j hj
      exact hmin_le (w, j) (Finset.mem_map.2 ⟨⟨w, j⟩, Finset.mem_sigma.2 ⟨hw, hj⟩, rfl⟩)
    let T' := T.erase v₀
    let avail' : (Fin N → Fin (2 * L + 1)) → Finset (Fin (3 ^ N)) :=
      fun w => if X.AreNeighbours v₀ w then
        (avail w).filter fun j => Disjoint (F v₀ i₀) (F w j)
      else avail w
    have hT'_card : T'.card = k := by
      rw [Finset.card_erase_of_mem hv₀T, hcard]; simp
    have hT'_sub : T' ⊆ S := (Finset.erase_subset v₀ T).trans hTS
    have hdeg' : ∀ w ∈ T', (T'.filter (X.AreNeighbours w)).card < (avail' w).card := by
      intro w hw
      have hwT : w ∈ T := Finset.mem_of_mem_erase hw
      have hne_wv : w ≠ v₀ := Finset.ne_of_mem_erase hw
      have hsymm : X.AreNeighbours v₀ w ↔ X.AreNeighbours w v₀ := by
        constructor <;> rintro ⟨hne, α, hα, h1, h2⟩ <;> exact ⟨hne.symm, α, hα, h2, h1⟩
      by_cases hnbr : X.AreNeighbours v₀ w
      · simp only [avail', hnbr, ↓reduceIte]
        have hnbr_wv : X.AreNeighbours w v₀ := hsymm.1 hnbr
        let bad := (avail w).filter fun j => ¬ Disjoint (F v₀ i₀) (F w j)
        have hbad_le : bad.card ≤ 1 := by
          refine Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ => ?_
          by_contra hne
          rw [Finset.mem_filter] at hj₁ hj₂
          have h1 : (F v₀ i₀ ∩ F w j₁).Nonempty := Set.not_disjoint_iff_nonempty_inter.1 hj₁.2
          have h2 : (F v₀ i₀ ∩ F w j₂).Nonempty := Set.not_disjoint_iff_nonempty_inter.1 hj₂.2
          exact hsep w (hTS hwT) j₁ j₂ hne (F v₀ i₀) (hmin_diam w hwT j₁ hj₁.1)
            (hmin_diam w hwT j₂ hj₂.1) ⟨h1, h2⟩
        have hsplit_av : ((avail w).filter fun j => Disjoint (F v₀ i₀) (F w j)).card + bad.card =
            (avail w).card :=
          Finset.card_filter_add_card_filter_not _
        have hnbr_drop : (T'.filter (X.AreNeighbours w)).card + 1 =
            (T.filter (X.AreNeighbours w)).card := by
          have hv₀_mem : v₀ ∈ T.filter (X.AreNeighbours w) :=
            Finset.mem_filter.2 ⟨hv₀T, hnbr_wv⟩
          have hEq : T'.filter (X.AreNeighbours w) = (T.filter (X.AreNeighbours w)).erase v₀ := by
            ext u; simp [T', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hEq, Finset.card_erase_of_mem hv₀_mem]
          have hpos : 0 < (T.filter (X.AreNeighbours w)).card := Finset.card_pos.2 ⟨v₀, hv₀_mem⟩
          omega
        have hdw := hdeg w hwT
        omega
      · simp only [avail', hnbr, ↓reduceIte]
        have hle : (T'.filter (X.AreNeighbours w)).card ≤ (T.filter (X.AreNeighbours w)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v₀ T))
        exact lt_of_le_of_lt hle (hdeg w hwT)
    obtain ⟨α', hα'_av, hα'_disj⟩ := ih T' avail' hT'_card hT'_sub hdeg'
    let α : (Fin N → Fin (2 * L + 1)) → Fin (3 ^ N) :=
      fun w => if w = v₀ then i₀ else α' w
    refine ⟨α, fun w hw => ?_, fun v hv w hw hnbr => ?_⟩
    · by_cases hw0 : w = v₀
      · subst hw0; simpa [α] using hi₀
      · have hw' : w ∈ T' := Finset.mem_erase.2 ⟨hw0, hw⟩
        have hmem := hα'_av w hw'
        simp only [α, hw0, ↓reduceIte]
        by_cases hnb : X.AreNeighbours v₀ w
        · simp only [avail', hnb, ↓reduceIte, Finset.mem_filter] at hmem
          exact hmem.1
        · simpa [avail', hnb] using hmem
    · by_cases hv0 : v = v₀
      · rw [hv0] at hnbr ⊢
        have hw0 : w ≠ v₀ := hnbr.1.symm
        have hw' : w ∈ T' := Finset.mem_erase.2 ⟨hw0, hw⟩
        have hmem := hα'_av w hw'
        simp only [avail', hnbr, ↓reduceIte, Finset.mem_filter] at hmem
        simpa [α, hw0] using hmem.2
      · by_cases hw0 : w = v₀
        · rw [hw0] at hnbr ⊢
          have hv' : v ∈ T' := Finset.mem_erase.2 ⟨hv0, hv⟩
          have hnbr_sym : X.AreNeighbours v₀ v := by
            rcases hnbr with ⟨hne, c, hc, h1, h2⟩
            exact ⟨hne.symm, c, hc, h2, h1⟩
          have hmem := hα'_av v hv'
          simp only [avail', hnbr_sym, ↓reduceIte, Finset.mem_filter] at hmem
          simpa [α, hv0] using hmem.2.symm
        · simp only [α, hv0, hw0, ↓reduceIte]
          exact hα'_disj v (Finset.mem_erase.2 ⟨hv0, hv⟩) w (Finset.mem_erase.2 ⟨hw0, hw⟩) hnbr

/-! ### Helper: Every cycle is almost minimizing in `∅` (so failing AM in `A i` forces `(A i).Nonempty`) -/

theorem inAlmostMinClass_empty {g : SymTensor n M} {hg : g ∈ Met n M}
    {ε δ : ℝ} (hε : 0 ≤ ε) (T : Mod2Cycle m M) :
    InAlmostMinClass g hg ∅ ε δ T := by
  intro q seq h0 hsupp _ _
  have hsub : (seq ⟨q, Nat.lt_succ_self q⟩).1 - T.1 = 0 := by
    have hres := RectChain.restrict_compl_eq_zero_of_support_subset hg isOpen_empty
      (hsupp ⟨q, Nat.lt_succ_self q⟩)
    refine RectChain.eq_zero_of_mass_eq_zero hg ?_
    have hm := congrArg (fun S => S.mass g hg) hres
    have h1 : (((seq ⟨q, Nat.lt_succ_self q⟩).1 - T.1).restrict ∅ᶜ isOpen_empty.measurableSet.compl).mass g hg =
        ((seq ⟨q, Nat.lt_succ_self q⟩).1 - T.1).mass g hg := by
      rw [RectChain.mass_restrict_eq_varifold, compl_empty, preimage_univ]; rfl
    rw [h1, RectChain.mass_zero] at hm
    exact hm
  have hEq : (seq ⟨q, Nat.lt_succ_self q⟩).1 = T.1 := by
    have h1 := congrArg (· + T.1) hsub
    change ((seq ⟨q, Nat.lt_succ_self q⟩).1 + T.1) + T.1 = 0 + T.1 at h1
    rwa [add_assoc, RectChain.add_self, add_zero, zero_add] at h1
  change (T.1.mass g hg).toReal - ε ≤ ((seq ⟨q, Nat.lt_succ_self q⟩).1.mass g hg).toReal
  rw [hEq]; linarith

/-! ### Helper: `mass` triangle inequality for `Mod2Cycle` in `ℝ` -/

theorem mod2Cycle_mass_sub_le_mass_add {g : SymTensor n M} {hg : g ∈ Met n M}
    (S T : Mod2Cycle m M) :
    ((S + T).mass g hg).toReal ≤ (S.mass g hg).toReal + (T.mass g hg).toReal := by
  have hle := RectChain.mass_add_le g hg S.1 T.1
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨RectChain.mass_ne_top g hg S.1, RectChain.mass_ne_top g hg T.1⟩) hle
  rwa [ENNReal.toReal_add (RectChain.mass_ne_top g hg S.1) (RectChain.mass_ne_top g hg T.1)] at hto

theorem mod2Cycle_mass_le_add_diff {g : SymTensor n M} {hg : g ∈ Met n M}
    (S T : Mod2Cycle m M) :
    (S.mass g hg).toReal ≤ (T.mass g hg).toReal + ((S - T).mass g hg).toReal := by
  have hEq : S = T + (S - T) := by
    apply Subtype.ext
    change S.1 = T.1 + (S.1 + T.1)
    rw [add_comm T.1, add_assoc, RectChain.add_self, add_zero]
  conv_lhs => rw [hEq]
  exact mod2Cycle_mass_sub_le_mass_add T (S - T)

theorem mod2Cycle_mass_finsetSum_le {ι : Type*} (s : Finset ι)
    {g : SymTensor n M} {hg : g ∈ Met n M} (f : ι → Mod2Cycle m M) :
    ((∑ i ∈ s, f i).mass g hg).toReal ≤ ∑ i ∈ s, ((f i).mass g hg).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change ((0 : RectChain m M).mass g hg).toReal ≤ 0
    rw [RectChain.mass_zero, ENNReal.toReal_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mod2Cycle_mass_sub_le_mass_add (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

/-! ### Helper: Continuity of `riemDist g z`, openness of geodesic balls and annuli -/

/-- Locally near any point `x₀ : M`, `riemDist g x₀ x → 0` as `x → x₀`. -/
theorem tendsto_riemDist_self (g : SymTensor n M) (x₀ : M) :
    Tendsto (fun x : M => riemDist g x₀ x) (𝓝 x₀) (𝓝 0) := by
  let φ := chartAt (Eu n) x₀
  have hx₀ : x₀ ∈ φ.source := mem_chart_source (Eu n) x₀
  let y₀ : Eu n := φ x₀
  have hy₀ : y₀ ∈ φ.target := φ.map_source hx₀
  obtain ⟨ρ₀, hρ₀, hbr₀⟩ := Metric.isOpen_iff.1 φ.open_target y₀ hy₀
  let ρ : ℝ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hcb_sub : Metric.closedBall y₀ ρ ⊆ φ.target :=
    (Metric.closedBall_subset_ball (half_lt_self hρ₀)).trans hbr₀
  let A := canonicalAmbient M
  have hφ_cd : ContDiffOn ℝ 1 (A.e.1 ∘ φ.symm) φ.target := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 A.N) 1 (A.e.1 ∘ φ.symm) φ.target :=
      (A.e.2.1.of_le (by simp)).comp_contMDiffOn
        (contMDiffOn_chart_symm (I := 𝓡 n) (n := 1))
    exact (contMDiffOn_iff_contDiffOn (f := A.e.1 ∘ φ.symm)).1 h1
  have hfd_cont : ContinuousOn (fderiv ℝ (A.e.1 ∘ φ.symm)) φ.target :=
    (hφ_cd.continuousOn_fderivWithin φ.open_target.uniqueDiffOn (by decide)).congr fun y hy =>
      (fderivWithin_of_isOpen φ.open_target hy).symm
  -- Uniform bound `C ≥ 0` on `‖A.tensor g (A.e.1 (φ.symm y))‖ * ‖fderiv (A.e.1 ∘ φ.symm) y‖²` over compact `closedBall y₀ ρ`.
  have hC_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall y₀ ρ, ∀ v : Eu n,
      g.1 (φ.symm y) (mfderiv (𝓡 n) (𝓡 n) φ.symm y v) (mfderiv (𝓡 n) (𝓡 n) φ.symm y v) ≤
        C ^ 2 * ‖v‖ ^ 2 := by
    have hcomp_B : IsCompact (Metric.closedBall y₀ ρ) := isCompact_closedBall y₀ ρ
    have hB_cont : ContinuousOn (fun y => ‖BForm.bil (A.tensor g (A.e.1 (φ.symm y)))‖)
        (Metric.closedBall y₀ ρ) :=
      ((BForm.bil.continuous.comp (A.continuous_tensor g)).comp_continuousOn
        (hφ_cd.continuousOn.mono hcb_sub)).norm
    have hL_cont : ContinuousOn (fun y => ‖fderiv ℝ (A.e.1 ∘ φ.symm) y‖)
        (Metric.closedBall y₀ ρ) :=
      (hfd_cont.mono hcb_sub).norm
    obtain ⟨C₁, hC₁⟩ := hcomp_B.exists_bound_of_continuousOn hB_cont
    obtain ⟨C₂, hC₂⟩ := hcomp_B.exists_bound_of_continuousOn hL_cont
    let M₁ : ℝ := max C₁ 0
    let M₂ : ℝ := max C₂ 0
    refine ⟨√(M₁ * M₂ ^ 2), Real.sqrt_nonneg _, fun y hy v => ?_⟩
    have hyT : y ∈ φ.target := hcb_sub hy
    have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (φ.symm y) := A.e.2.1.mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 n) φ.symm y :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞)).contMDiffAt (φ.open_target.mem_nhds hyT)).mdifferentiableAt (by simp)
    have hdiff : DifferentiableAt ℝ (A.e.1 ∘ φ.symm) y :=
      (hφ_cd.contDiffAt (φ.open_target.mem_nhds hyT)).differentiableAt (by simp)
    have hcomp_v : fderiv ℝ (A.e.1 ∘ φ.symm) y v = A.de (φ.symm y) (mfderiv (𝓡 n) (𝓡 n) φ.symm y v) := by
      rw [← mfderiv_eu hdiff, mfderiv_comp y hmd1 hmd2]; rfl
    have hbil_eq : g.1 (φ.symm y) (mfderiv (𝓡 n) (𝓡 n) φ.symm y v) (mfderiv (𝓡 n) (𝓡 n) φ.symm y v) =
        BForm.bil (A.tensor g (A.e.1 (φ.symm y))) (fderiv ℝ (A.e.1 ∘ φ.symm) y v)
          (fderiv ℝ (A.e.1 ∘ φ.symm) y v) := by
      have hdρ : A.dρ (A.e.1 (φ.symm y)) (fderiv ℝ (A.e.1 ∘ φ.symm) y v) =
          mfderiv (𝓡 n) (𝓡 n) φ.symm y v := by
        rw [hcomp_v]
        have hcomp : A.ρ ∘ A.e.1 = id := funext A.retract
        have hm1 : MDifferentiableAt (𝓡 A.N) (𝓡 n) A.ρ (A.e.1 (φ.symm y)) :=
          (A.smooth.contMDiffAt (A.isOpen.mem_nhds (A.subset_O (A.range_subset ⟨φ.symm y, rfl⟩)))).mdifferentiableAt (by simp)
        have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 n) (φ.symm y) hm1 hmd1
        rw [hcomp, mfderiv_id] at h1
        exact congrArg (fun L => L (mfderiv (𝓡 n) (𝓡 n) φ.symm y v)) h1.symm
      rw [A.bil_tensor_of_mem g (A.range_subset ⟨φ.symm y, rfl⟩), A.retract, hdρ]
    rw [hbil_eq, Real.sq_sqrt (by positivity)]
    have h1 : ‖BForm.bil (A.tensor g (A.e.1 (φ.symm y)))‖ ≤ M₁ := by
      have := hC₁ y hy; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    have h2 : ‖fderiv ℝ (A.e.1 ∘ φ.symm) y‖ ≤ M₂ := by
      have := hC₂ y hy; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    have hle := (BForm.bil (A.tensor g (A.e.1 (φ.symm y)))).le_opNorm₂
      (fderiv ℝ (A.e.1 ∘ φ.symm) y v) (fderiv ℝ (A.e.1 ∘ φ.symm) y v)
    have h3 : ‖fderiv ℝ (A.e.1 ∘ φ.symm) y v‖ ≤ M₂ * ‖v‖ :=
      ((fderiv ℝ (A.e.1 ∘ φ.symm) y).le_opNorm v).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    calc BForm.bil (A.tensor g (A.e.1 (φ.symm y))) (fderiv ℝ (A.e.1 ∘ φ.symm) y v)
          (fderiv ℝ (A.e.1 ∘ φ.symm) y v)
        ≤ |BForm.bil (A.tensor g (A.e.1 (φ.symm y))) (fderiv ℝ (A.e.1 ∘ φ.symm) y v)
            (fderiv ℝ (A.e.1 ∘ φ.symm) y v)| := le_abs_self _
      _ ≤ ‖BForm.bil (A.tensor g (A.e.1 (φ.symm y)))‖ * ‖fderiv ℝ (A.e.1 ∘ φ.symm) y v‖ *
            ‖fderiv ℝ (A.e.1 ∘ φ.symm) y v‖ := by simpa [Real.norm_eq_abs] using hle
      _ ≤ M₁ * (M₂ * ‖v‖) * (M₂ * ‖v‖) := by
          refine mul_le_mul (mul_le_mul h1 h3 (norm_nonneg _) (le_max_right _ _)) h3
            (norm_nonneg _) (by positivity)
      _ = M₁ * M₂ ^ 2 * ‖v‖ ^ 2 := by ring
  obtain ⟨C, hC0, hC⟩ := hC_ex
  -- For `x` in the open neighbourhood `φ.source ∩ φ ⁻¹' Metric.ball y₀ ρ`, bound `riemDist g x₀ x ≤ ofReal (C * ‖φ x - y₀‖)`.
  have hle_ball : ∀ᶠ x in 𝓝 x₀, riemDist g x₀ x ≤ ENNReal.ofReal (C * ‖φ x - y₀‖) := by
    have hnhds : φ.source ∩ φ ⁻¹' Metric.ball y₀ ρ ∈ 𝓝 x₀ :=
      Filter.inter_mem (φ.open_source.mem_nhds hx₀)
        ((φ.continuousAt hx₀) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)))
    filter_upwards [hnhds] with x ⟨hxS, hxB⟩
    let α : ℝ → Eu n := fun t => y₀ + flatRamp t • (φ x - y₀)
    have hα_cb : ∀ t : ℝ, α t ∈ Metric.closedBall y₀ ρ := fun t => by
      have h0 : 0 ≤ flatRamp t := hermiteRamp_nonneg (3 * t - 1)
      have h1 : flatRamp t ≤ 1 := hermiteRamp_le_one (3 * t - 1)
      have hconv : α t = (1 - flatRamp t) • y₀ + flatRamp t • φ x := by
        simp only [α, sub_smul, one_smul, smul_sub]; abel
      rw [hconv]
      exact (convex_closedBall y₀ ρ) (Metric.mem_closedBall_self hρ.le)
        (Metric.ball_subset_closedBall hxB) (sub_nonneg.2 h1) h0 (by ring)
    have hα_cd : ContDiff ℝ 1 α := contDiff_const.add (contDiff_flatRamp.smul contDiff_const)
    have hγ_c1 : ContMDiff 𝓘(ℝ) (𝓡 n) 1 (φ.symm ∘ α) :=
      (contMDiffOn_chart_symm (I := 𝓡 n) (n := 1)).comp_contMDiff hα_cd.contMDiff
        fun t => hcb_sub (hα_cb t)
    have hγ0 : (φ.symm ∘ α) 0 = x₀ := by
      simp [α, flatRamp_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 3), y₀, φ.left_inv hx₀]
    have hγ1 : (φ.symm ∘ α) 1 = x := by
      simp [α, flatRamp_eq_one (by norm_num : (2 / 3 : ℝ) ≤ 1), φ.left_inv hxS]
    unfold riemDist
    refine (iInf₂_le (φ.symm ∘ α) ⟨hγ_c1, hγ0, hγ1⟩).trans ?_
    unfold pathLength
    have hspeed_le : ∀ t ∈ Icc (0 : ℝ) 1,
        ENNReal.ofReal √(g.1 ((φ.symm ∘ α) t) (mfderiv 𝓘(ℝ) (𝓡 n) (φ.symm ∘ α) t 1)
          (mfderiv 𝓘(ℝ) (𝓡 n) (φ.symm ∘ α) t 1)) ≤
        ENNReal.ofReal (3 * hermiteRampDeriv (3 * t - 1)) * ENNReal.ofReal (C * ‖φ x - y₀‖) := by
      intro t _
      have hα_d : HasDerivAt α ((3 * hermiteRampDeriv (3 * t - 1)) • (φ x - y₀)) t :=
        ((hasDerivAt_flatRamp t).smul_const (φ x - y₀)).const_add y₀
      have hφ_d : MDifferentiableAt (𝓡 n) (𝓡 n) φ.symm (α t) :=
        ((contMDiffOn_chart_symm (I := 𝓡 n) (n := 1)).contMDiffAt
          (φ.open_target.mem_nhds (hcb_sub (hα_cb t)))).mdifferentiableAt one_ne_zero
      have hcomp : mfderiv 𝓘(ℝ) (𝓡 n) (φ.symm ∘ α) t 1 =
          (3 * hermiteRampDeriv (3 * t - 1)) • mfderiv (𝓡 n) (𝓡 n) φ.symm (α t) (φ x - y₀) := by
        have h1 := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 n) (I'' := 𝓡 n) t hφ_d
          hα_d.differentiableAt.mdifferentiableAt
        rw [h1]
        have h2 : (mfderiv 𝓘(ℝ) (𝓡 n) α t : ℝ →L[ℝ] Eu n) (1 : ℝ) =
            (3 * hermiteRampDeriv (3 * t - 1)) • (φ x - y₀) := by
          have h3 : (mfderiv 𝓘(ℝ) (𝓡 n) α t : ℝ →L[ℝ] Eu n) = fderiv ℝ α t := mfderiv_eq_fderiv
          have h4 : (mfderiv 𝓘(ℝ) (𝓡 n) α t : ℝ →L[ℝ] Eu n) =
              ContinuousLinearMap.toSpanSingleton ℝ ((3 * hermiteRampDeriv (3 * t - 1)) • (φ x - y₀)) :=
            h3.trans hα_d.hasFDerivAt.fderiv
          have h5 := congrFun (congrArg DFunLike.coe h4) (1 : ℝ)
          have h6 : (ContinuousLinearMap.toSpanSingleton ℝ ((3 * hermiteRampDeriv (3 * t - 1)) • (φ x - y₀)) :
              ℝ →L[ℝ] Eu n) (1 : ℝ) = (3 * hermiteRampDeriv (3 * t - 1)) • (φ x - y₀) := by simp
          exact h5.trans h6
        change (mfderiv (𝓡 n) (𝓡 n) φ.symm (α t)) ((mfderiv 𝓘(ℝ) (𝓡 n) α t : ℝ →L[ℝ] Eu n) (1 : ℝ)) = _
        rw [h2]
        exact ContinuousLinearMap.map_smul (mfderiv (𝓡 n) (𝓡 n) φ.symm (α t)) _ _
      rw [hcomp]
      have hbil : g.1 (φ.symm (α t))
          ((3 * hermiteRampDeriv (3 * t - 1)) • mfderiv (𝓡 n) (𝓡 n) φ.symm (α t) (φ x - y₀))
          ((3 * hermiteRampDeriv (3 * t - 1)) • mfderiv (𝓡 n) (𝓡 n) φ.symm (α t) (φ x - y₀)) =
          (3 * hermiteRampDeriv (3 * t - 1)) ^ 2 *
            g.1 (φ.symm (α t)) (mfderiv (𝓡 n) (𝓡 n) φ.symm (α t) (φ x - y₀))
              (mfderiv (𝓡 n) (𝓡 n) φ.symm (α t) (φ x - y₀)) := by
        rw [map_smul, map_smul]; simp only [smul_apply, smul_eq_mul]; ring
      rw [Function.comp_apply, hbil]
      have hder_nn : 0 ≤ 3 * hermiteRampDeriv (3 * t - 1) := by
        have h1 : 0 ≤ hermiteRampDeriv (3 * t - 1) := by
          unfold hermiteRampDeriv; split_ifs <;> nlinarith
        linarith
      rw [← ENNReal.ofReal_mul hder_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbd := hC (α t) (hα_cb t) (φ x - y₀)
      calc √((3 * hermiteRampDeriv (3 * t - 1)) ^ 2 *
            g.1 (φ.symm (α t)) (mfderiv (𝓡 n) (𝓡 n) φ.symm (α t) (φ x - y₀))
              (mfderiv (𝓡 n) (𝓡 n) φ.symm (α t) (φ x - y₀)))
          ≤ √((3 * hermiteRampDeriv (3 * t - 1)) ^ 2 * (C ^ 2 * ‖φ x - y₀‖ ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbd (sq_nonneg _))
        _ = (3 * hermiteRampDeriv (3 * t - 1)) * (C * ‖φ x - y₀‖) := by
            rw [show (3 * hermiteRampDeriv (3 * t - 1)) ^ 2 * (C ^ 2 * ‖φ x - y₀‖ ^ 2) =
              ((3 * hermiteRampDeriv (3 * t - 1)) * (C * ‖φ x - y₀‖)) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hspeed_le)).trans ?_
    have hc : Continuous (fun t : ℝ => 3 * hermiteRampDeriv (3 * t - 1)) :=
      continuous_const.mul (continuous_hermiteRampDeriv.comp
        ((continuous_const.mul continuous_id).sub continuous_const))
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (3 * hermiteRampDeriv (3 * t - 1))) :=
      (ENNReal.continuous_ofReal.comp hc).measurable
    rw [lintegral_mul_const _ hm]
    have hint_ramp : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (3 * hermiteRampDeriv (3 * t - 1)) = 1 := by
      have hftc : ∫ t in (0 : ℝ)..1, 3 * hermiteRampDeriv (3 * t - 1) = 1 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_flatRamp t)
          (hc.intervalIntegrable 0 1), flatRamp_eq_one (by norm_num : (2 / 3 : ℝ) ≤ 1),
          flatRamp_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 3), sub_zero]
      have hnn : ∀ t : ℝ, 0 ≤ 3 * hermiteRampDeriv (3 * t - 1) := fun t => by
        have h1 : 0 ≤ hermiteRampDeriv (3 * t - 1) := by
          unfold hermiteRampDeriv; split_ifs <;> nlinarith
        linarith
      rw [setLIntegral_congr Ioc_ae_eq_Icc.symm,
        ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc) (Eventually.of_forall hnn),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hftc, ENNReal.ofReal_one]
    rw [hint_ramp, one_mul]
  have hlim_rhs : Tendsto (fun x : M => ENNReal.ofReal (C * ‖φ x - y₀‖)) (𝓝 x₀) (𝓝 0) := by
    have h1 : Tendsto (fun x : M => C * ‖φ x - y₀‖) (𝓝 x₀) (𝓝 0) := by
      have hc : ContinuousAt (fun x : M => C * ‖φ x - y₀‖) x₀ :=
        continuousAt_const.mul ((φ.continuousAt hx₀).sub continuousAt_const).norm
      simpa [y₀] using hc.tendsto
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    rw [← h0]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ => bot_le) hle_ball

theorem continuous_riemDist_left (g : SymTensor n M) (z : M) :
    Continuous (fun x : M => riemDist g z x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hself := tendsto_riemDist_self g x₀
  by_cases htop : riemDist g z x₀ = ⊤
  · have hev : ∀ᶠ x in 𝓝 x₀, riemDist g z x = ⊤ := by
      filter_upwards [hself (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with x hx
      by_contra hne
      have hlt : riemDist g z x < ⊤ := lt_top_iff_ne_top.2 hne
      have htri := (riemDist_triangle g z x x₀).trans_lt
        (ENNReal.add_lt_top.2 ⟨hlt, by rw [riemDist_symm]; exact hx.trans ENNReal.one_lt_top⟩)
      exact htri.ne htop
    change Tendsto (fun x => riemDist g z x) (𝓝 x₀) (𝓝 (riemDist g z x₀))
    rw [htop]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · change Tendsto (fun x => riemDist g z x) (𝓝 x₀) (𝓝 (riemDist g z x₀))
    rw [ENNReal.tendsto_nhds htop]
    intro ε hε
    filter_upwards [hself (Iio_mem_nhds hε)] with x hx
    refine ⟨?_, ?_⟩
    · have htri : riemDist g z x₀ ≤ riemDist g z x + riemDist g x x₀ := riemDist_triangle g z x x₀
      rw [riemDist_symm g x x₀] at htri
      exact tsub_le_iff_right.2 (htri.trans (add_le_add_right hx.le _))
    · exact (riemDist_triangle g z x₀ x).trans (add_le_add_right hx.le _)

theorem isOpen_geodesicBall (g : SymTensor n M) (z : M) (r : ℝ) :
    IsOpen (geodesicBall g z r) :=
  isOpen_Iio.preimage (continuous_riemDist_left g z)

theorem isOpen_geodesicAnnulus (g : SymTensor n M) (z : M) (s r : ℝ) :
    IsOpen (geodesicAnnulus g z s r) :=
  (isOpen_Ioi.preimage (continuous_riemDist_left g z)).inter
    (isOpen_Iio.preimage (continuous_riemDist_left g z))

/-! ### Proposition 4.2 (Localized deformation, `b`-admissible form) -/

set_option maxHeartbeats 600000 in
/-- **Proposition 4.2 (`localdef`):**
Localized deformation in `b`-admissible form, proved from `AlmgrenExtension` `(T2)`,
`FlatHomotopyThreshold` `(T3)`, annulus separation `(7)`, greedy `3^{N_b}` annulus selection,
and disjoint-perturbation mass additivity `(9)`. -/
theorem proposition_4_2 (hAlmgren : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M) : Proposition_4_2_Stmt (m := m) M := by
  classical
  intro h2 h1 hmn hM b hb g hg K hK_m hK_comp hK_notAM
  let N : ℕ := admissibleDim n m b
  -- Handle `K = ∅` vacuously with `r = 1, κ = 1, Ψ = Φ`.
  by_cases hK_ne : K.Nonempty
  swap
  · refine ⟨1, 1, one_pos, one_pos, fun ϱ hϱ L X Φ hΦ => ?_⟩
    refine ⟨Φ, hΦ, IsFlatHomotopic.refl hΦ.continuous, fun x => by linarith, fun x ⟨W, hWK, _⟩ => ?_⟩
    exact absurd ⟨W, hWK⟩ hK_ne
  -- **Step 1: Compactness of `K` gives uniform `eps_bar > 0` (`r = eps_bar / 4`, `κ = eps_bar / 2`).**
  have hstep1 : ∃ eps_bar : ℝ, 0 < eps_bar ∧
      ∀ W ∈ K, ∃ A : Fin (admissibleCount n m b) → Set M,
        IsAdmissibleFamily g m b A ∧
        ∀ (i : Fin (admissibleCount n m b)) (δ : ℝ), 0 < δ →
          ∀ T : Mod2Cycle m M, pittsDist (T.varifold g hg) W ≤ eps_bar / 2 →
            ¬ InAlmostMinClass g hg (A i) eps_bar δ T := by
    by_contra hno
    push Not at hno
    have hbad : ∀ j : ℕ, ∃ W ∈ K, ∀ A : Fin (admissibleCount n m b) → Set M,
        IsAdmissibleFamily g m b A →
        ∃ (i : Fin (admissibleCount n m b)) (δ : ℝ), 0 < δ ∧
          ∃ T : Mod2Cycle m M,
            pittsDist (T.varifold g hg) W ≤ (1 / ((j : ℝ) + 1)) / 2 ∧
            InAlmostMinClass g hg (A i) (1 / ((j : ℝ) + 1)) δ T :=
      fun j => hno (1 / ((j : ℝ) + 1)) (by positivity)
    choose Wseq hW_K hW_bad using hbad
    obtain ⟨φ, W₀, hφ, hW₀_K, hW_lim⟩ := hK_comp Wseq hW_K
    obtain ⟨A₀, hA₀_adm, hA₀_notAM⟩ := hK_notAM W₀ hW₀_K
    have hε_i : ∀ i : Fin (admissibleCount n m b), ∃ ε > 0, ∀ δ > 0, ∀ T : Mod2Cycle m M,
        pittsDist (T.varifold g hg) W₀ < ε → ¬ InAlmostMinClass g hg (A₀ i) ε δ T := by
      intro i
      have hnot := hA₀_notAM i
      unfold IsAlmostMinimizingIn at hnot
      push Not at hnot
      obtain ⟨ε, hε, hrest⟩ := hnot (hK_m W₀ hW₀_K)
      exact ⟨ε, hε, fun δ hδ T hF hAM => not_le.2 hF (hrest δ hδ T hAM)⟩
    choose ε_i hε_pos hε_bad using hε_i
    have hcnt_pos : 0 < admissibleCount n m b := pow_pos (by norm_num) _
    have huniv_ne : (Finset.univ : Finset (Fin (admissibleCount n m b))).Nonempty :=
      ⟨⟨0, hcnt_pos⟩, Finset.mem_univ _⟩
    let ε₀ : ℝ := Finset.univ.inf' huniv_ne ε_i
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff huniv_ne).2 fun i _ => hε_pos i
    obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.1 hW_lim (ε₀ / 2) (half_pos hε₀_pos)
    obtain ⟨J₂, hJ₂⟩ := exists_nat_one_div_lt hε₀_pos
    let k : ℕ := max J₁ J₂
    have hdist_W : pittsDist (Wseq (φ k)) W₀ < ε₀ / 2 := by
      have h1 := hJ₁ k (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pittsDist_nonneg (hK_m _ (hW_K _)).1 (hK_m W₀ hW₀_K).1)] at h1
      exact h1
    have hstep_lt : 1 / ((φ k : ℝ) + 1) < ε₀ := by
      have hge : J₂ ≤ φ k := le_trans (le_max_right J₁ J₂) (hφ.id_le k)
      have hle : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((J₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hge 1)
      exact hle.trans_lt hJ₂
    obtain ⟨i, δ, hδ, T, hTF, hTAM⟩ := hW_bad (φ k) A₀ hA₀_adm
    have hT_W₀ : pittsDist (T.varifold g hg) W₀ < ε_i i := by
      have htri : pittsDist (T.varifold g hg) W₀ ≤
          pittsDist (T.varifold g hg) (Wseq (φ k)) + pittsDist (Wseq (φ k)) W₀ :=
        pittsDist_triangle (T.1.varifold_univ_ne_top g hg)
          (hK_m _ (hW_K (φ k))).1 (hK_m W₀ hW₀_K).1
      have hε_le : ε₀ ≤ ε_i i := Finset.inf'_le ε_i (Finset.mem_univ i)
      have hTF' : pittsDist (T.varifold g hg) (Wseq (φ k)) < ε₀ / 2 := by linarith [hTF, hstep_lt]
      linarith
    have hTAM' : InAlmostMinClass g hg (A₀ i) (ε_i i) δ T := by
      intro q seq h0 hsupp hstep hbd
      have h1 := hTAM q seq h0 hsupp hstep hbd
      have hε_le : ε₀ ≤ ε_i i := Finset.inf'_le ε_i (Finset.mem_univ i)
      linarith [h1, hstep_lt, hε_le]
    exact hε_bad i δ hδ T hT_W₀ hTAM'
  obtain ⟨eps_bar, heps_pos, hstep1_prop⟩ := hstep1
  let r : ℝ := eps_bar / 4
  let κ : ℝ := eps_bar / 2
  refine ⟨r, κ, by positivity, by positivity, fun ϱ hϱ L X Φ hΦ => ?_⟩
  -- Obtain `(C₀, ν₀)` from `(T2)` in dimension `N + 1` and `η₀` from `(T3)` in dimension `N`.
  obtain ⟨C₀, ν₀, hC₀, hν₀, hExt⟩ := hAlmgren h2 h1 hmn hM g hg (N + 1)
  obtain ⟨η₀, hη₀, hHomN⟩ := hHom h2 h1 hmn hM g hg N
  -- Choose `η = δ > 0` small enough for all thresholds simultaneously.
  let M_fac : ℝ := (1 + C₀) * ((2 : ℝ) ^ (N + 1) + 1) + (2 : ℝ) ^ N * 3 + 2
  have hM_fac_pos : 0 < M_fac := by positivity
  let η : ℝ := min (r / 4) (min (ν₀ / (2 * M_fac)) (min (η₀ / (2 * M_fac))
    (min (ϱ / (2 * M_fac)) (eps_bar / (4 * M_fac)))))
  have hη_pos : 0 < η := by positivity
  let δ : ℝ := η
  have hδ_pos : 0 < δ := hη_pos
  let ν : ℝ := η + (2 : ℝ) ^ (N + 1) * δ
  let ϱ' : ℝ := η + C₀ * ν + (2 : ℝ) ^ N * (δ + 2 * η)
  have hη_lt_r : η < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [show 0 < r by positivity])
  have hM_ge_nu : 1 + (2 : ℝ) ^ (N + 1) ≤ M_fac := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
    have hpowN : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    dsimp only [M_fac]; nlinarith [hC₀]
  have hM_ge_hom : C₀ * (1 + (2 : ℝ) ^ (N + 1)) + 1 ≤ M_fac := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
    have hpowN : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    dsimp only [M_fac]; nlinarith [hC₀]
  have hM_ge_rho : 1 + C₀ * (1 + (2 : ℝ) ^ (N + 1)) + (2 : ℝ) ^ N * 3 ≤ M_fac := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
    have hpowN : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    dsimp only [M_fac]; nlinarith [hC₀]
  have hη_M_nu : η * M_fac ≤ ν₀ / 2 := by
    have h1 : η ≤ ν₀ / (2 * M_fac) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hM_fac_pos.le
    rwa [show ν₀ / (2 * M_fac) * M_fac = ν₀ / 2 by field_simp [hM_fac_pos.ne']] at h2
  have hη_M_hom : η * M_fac ≤ η₀ / 2 := by
    have h1 : η ≤ η₀ / (2 * M_fac) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 hM_fac_pos.le
    rwa [show η₀ / (2 * M_fac) * M_fac = η₀ / 2 by field_simp [hM_fac_pos.ne']] at h2
  have hη_M_rho : η * M_fac ≤ ϱ / 2 := by
    have h1 : η ≤ ϱ / (2 * M_fac) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_right h1 hM_fac_pos.le
    rwa [show ϱ / (2 * M_fac) * M_fac = ϱ / 2 by field_simp [hM_fac_pos.ne']] at h2
  have hη_M_eps : η * M_fac ≤ eps_bar / 4 := by
    have h1 : η ≤ eps_bar / (4 * M_fac) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_right h1 hM_fac_pos.le
    rwa [show eps_bar / (4 * M_fac) * M_fac = eps_bar / 4 by field_simp [hM_fac_pos.ne']] at h2
  have hν_le : ν ≤ ν₀ := by
    have h1 : ν = η * (1 + (2 : ℝ) ^ (N + 1)) := by dsimp only [ν, δ]; ring
    rw [h1]; nlinarith
  have hhom_lt : C₀ * ν + η < η₀ := by
    have h1 : C₀ * ν + η = η * (C₀ * (1 + (2 : ℝ) ^ (N + 1)) + 1) := by dsimp only [ν, δ]; ring
    rw [h1]; nlinarith
  have hϱ'_le_ϱ : ϱ' ≤ ϱ := by
    have h1 : ϱ' = η * (1 + C₀ * (1 + (2 : ℝ) ^ (N + 1)) + (2 : ℝ) ^ N * 3) := by
      dsimp only [ϱ', ν, δ]; ring
    rw [h1]; nlinarith
  have hϱ'_le_κ : ϱ' ≤ eps_bar / 2 := by
    have h1 : ϱ' = η * (1 + C₀ * (1 + (2 : ℝ) ^ (N + 1)) + (2 : ℝ) ^ N * 3) := by
      dsimp only [ϱ', ν, δ]; ring
    rw [h1]; nlinarith
  -- **Step 2: Subdivide `X` to `Y` with cell mass oscillation `≤ η`, pick active vertices `S` and disjoint annuli.**
  obtain ⟨k₁, hk₁, hY_osc⟩ := hΦ.exists_subdivide_osc_le hη_pos
  let Y : CubicalComplex N (k₁ * L) := X.subdivide k₁ hk₁
  let L_Y : ℕ := k₁ * L
  have hLY_pos : (0 : ℝ) < (L_Y : ℝ) := by exact_mod_cast Y.pos
  have hY_car : Y.carrier = X.carrier := X.carrier_subdivide k₁ hk₁
  have hv_mem_X : ∀ v ∈ Y.vertices, CubicalComplex.vertexPoint L_Y v ∈ X.carrier := fun v hv => by
    rw [← hY_car]
    have hv_cell : v ∈ Y.cells := (Finset.mem_filter.1 hv).1
    have hv_v : CubicalComplex.isVertex v := (Finset.mem_filter.1 hv).2
    exact mem_iUnion₂.2 ⟨v, hv_cell, CubicalComplex.vertexPoint_mem_cubeCell hv_v⟩
  let S : Finset (Fin N → Fin (2 * L_Y + 1)) :=
    Y.vertices.filter fun v => ∃ hv : v ∈ Y.vertices,
      ∃ W ∈ K, pittsDist ((Φ ⟨CubicalComplex.vertexPoint L_Y v, hv_mem_X v hv⟩).varifold g hg) W < 2 * r
  have hS_vert : ∀ v ∈ S, CubicalComplex.isVertex v := fun v hv =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2
  have hS_in_Y : ∀ v ∈ S, v ∈ Y.vertices := fun v hv => (Finset.mem_filter.1 hv).1
  -- Attach an admissible family `A_v` to each active vertex `v ∈ S`.
  have hA_ex : ∀ (v : Fin N → Fin (2 * L_Y + 1)) (hv : v ∈ S), ∃ A : Fin (admissibleCount n m b) → Set M,
      IsAdmissibleFamily g m b A ∧
      (∀ i, (A i).Nonempty) ∧
      ∀ (i : Fin (admissibleCount n m b)),
        ¬ InAlmostMinClass g hg (A i) eps_bar δ
          (Φ ⟨CubicalComplex.vertexPoint L_Y v, hv_mem_X v (hS_in_Y v hv)⟩) := by
    intro v hv
    rcases (Finset.mem_filter.1 hv).2 with ⟨hvY, W, hWK, hdist⟩
    obtain ⟨A, hA_adm, hA_not⟩ := hstep1_prop W hWK
    have hle : pittsDist ((Φ ⟨CubicalComplex.vertexPoint L_Y v, hv_mem_X v hvY⟩).varifold g hg) W ≤
        eps_bar / 2 := by dsimp only [r] at hdist; linarith
    refine ⟨A, hA_adm, fun i => ?_, fun i => hA_not i δ hδ_pos _ hle⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hAM := inAlmostMinClass_empty (g := g) (hg := hg) (δ := δ) heps_pos.le
      (Φ ⟨CubicalComplex.vertexPoint L_Y v, hv_mem_X v hvY⟩)
    rw [← hemp] at hAM
    exact hA_not i δ hδ_pos _ hle hAM
  let F_ann : (Fin N → Fin (2 * L_Y + 1)) → Fin (admissibleCount n m b) → Set M := fun v =>
    if hv : v ∈ S then (hA_ex v hv).choose else fun _ => ∅
  have hF_adm : ∀ v (hv : v ∈ S), IsAdmissibleFamily g m b (F_ann v) := fun v hv => by
    simp only [F_ann, hv, ↓reduceDIte]; exact (hA_ex v hv).choose_spec.1
  have hF_ne : ∀ v (hv : v ∈ S), ∀ i, (F_ann v i).Nonempty := fun v hv => by
    simp only [F_ann, hv, ↓reduceDIte]; exact (hA_ex v hv).choose_spec.2.1
  have hF_notAM : ∀ v (hv : v ∈ S), ∀ i,
      ¬ InAlmostMinClass g hg (F_ann v i) eps_bar δ
        (Φ ⟨CubicalComplex.vertexPoint L_Y v, hv_mem_X v (hS_in_Y v hv)⟩) := fun v hv => by
    simp only [F_ann, hv, ↓reduceDIte]; exact (hA_ex v hv).choose_spec.2.2
  -- Greedy `3^N` disjoint annulus selection via `admissible_annulus_separation` (eq. `(7)`):
  let M_diam : ℝ := (∑ v ∈ S, ∑ i : Fin (admissibleCount n m b), (setDiam (riemDist g) (F_ann v i)).toReal) + 1
  let diam : Set M → ℝ := fun E =>
    if setDiam (riemDist g) E = ⊤ then M_diam else (setDiam (riemDist g) E).toReal
  have hdiam_F : ∀ v ∈ S, ∀ i : Fin (admissibleCount n m b),
      diam (F_ann v i) = (setDiam (riemDist g) (F_ann v i)).toReal ∧ diam (F_ann v i) < M_diam := by
    intro v hv i
    have hfin := setDiam_admissible_ne_top (hF_adm v hv) i
    have hEq : diam (F_ann v i) = (setDiam (riemDist g) (F_ann v i)).toReal := by simp [diam, hfin]
    refine ⟨hEq, ?_⟩
    rw [hEq]
    have h1 : (setDiam (riemDist g) (F_ann v i)).toReal ≤
        ∑ j : Fin (admissibleCount n m b), (setDiam (riemDist g) (F_ann v j)).toReal :=
      Finset.single_le_sum (f := fun j => (setDiam (riemDist g) (F_ann v j)).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have h2 : (∑ j : Fin (admissibleCount n m b), (setDiam (riemDist g) (F_ann v j)).toReal) ≤
        ∑ w ∈ S, ∑ j : Fin (admissibleCount n m b), (setDiam (riemDist g) (F_ann w j)).toReal :=
      Finset.single_le_sum
        (f := fun w => ∑ j : Fin (admissibleCount n m b), (setDiam (riemDist g) (F_ann w j)).toReal)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hv
    linarith
  have hsep : ∀ v ∈ S, ∀ (i j : Fin (admissibleCount n m b)), i ≠ j → ∀ E : Set M,
      diam E ≤ diam (F_ann v i) → diam E ≤ diam (F_ann v j) →
      ¬ ((E ∩ F_ann v i).Nonempty ∧ (E ∩ F_ann v j).Nonempty) := by
    intro v hv i j hij E hEi hEj ⟨⟨x₁, hx₁E, hx₁i⟩, ⟨x₂, hx₂E, hx₂j⟩⟩
    have hfin_i : setDiam (riemDist g) (F_ann v i) ≠ ⊤ := setDiam_admissible_ne_top (hF_adm v hv) i
    have hfin_j : setDiam (riemDist g) (F_ann v j) ≠ ⊤ := setDiam_admissible_ne_top (hF_adm v hv) j
    have hE_top : setDiam (riemDist g) E ≠ ⊤ := by
      intro htop
      have h1 : diam E = M_diam := by simp [diam, htop]
      linarith [(hdiam_F v hv i).2]
    have hEi' : (setDiam (riemDist g) E).toReal ≤ (setDiam (riemDist g) (F_ann v i)).toReal := by
      simpa [diam, hE_top, (hdiam_F v hv i).1] using hEi
    have hEj' : (setDiam (riemDist g) E).toReal ≤ (setDiam (riemDist g) (F_ann v j)).toReal := by
      simpa [diam, hE_top, (hdiam_F v hv j).1] using hEj
    exact admissible_annulus_separation (hF_adm v hv) hij hE_top hEi' hEj'
      ⟨⟨x₁, hx₁E, hx₁i⟩, ⟨x₂, hx₂E, hx₂j⟩⟩
  obtain ⟨α_sel, hα_disj⟩ := greedy_disjoint_selection Y S hS_vert F_ann diam hsep
  let U_ann : (Fin N → Fin (2 * L_Y + 1)) → Set M := fun v => F_ann v (α_sel v)
  have hU_open : ∀ v ∈ S, IsOpen (U_ann v) := fun v hv => by
    rcases hF_adm v hv with ⟨z, s, r', hsr, _⟩
    rw [show U_ann v = geodesicAnnulus g z (s (α_sel v)) (r' (α_sel v)) from (hsr (α_sel v)).2.2]
    exact isOpen_geodesicAnnulus g z _ _
  -- **Step 3: Lowering sequences for active vertices, cutoff `θ_v`, raw deformation `Ψ_raw`, and eq. `(9)`.**
  have hseq_ex : ∀ v : S, ∃ (q : ℕ) (seq : Fin (q + 1) → Mod2Cycle m M),
      seq 0 = Φ ⟨CubicalComplex.vertexPoint L_Y v.1, hv_mem_X v.1 (hS_in_Y v.1 v.2)⟩ ∧
      (∀ l, ((seq l).1 - (Φ ⟨CubicalComplex.vertexPoint L_Y v.1, hv_mem_X v.1 (hS_in_Y v.1 v.2)⟩).1).support ⊆
        U_ann v.1) ∧
      (∀ l : Fin q, (((seq l.succ).1 - (seq l.castSucc).1).mass g hg).toReal ≤ δ) ∧
      (∀ l, ((seq l).mass g hg).toReal ≤
        ((Φ ⟨CubicalComplex.vertexPoint L_Y v.1, hv_mem_X v.1 (hS_in_Y v.1 v.2)⟩).mass g hg).toReal + δ) ∧
      ((seq ⟨q, Nat.lt_succ_self q⟩).mass g hg).toReal <
        ((Φ ⟨CubicalComplex.vertexPoint L_Y v.1, hv_mem_X v.1 (hS_in_Y v.1 v.2)⟩).mass g hg).toReal - eps_bar := by
    intro v
    have hnot := hF_notAM v.1 v.2 (α_sel v.1)
    unfold InAlmostMinClass at hnot
    push Not at hnot
    exact hnot
  choose q_v seq_v hseq_0 hseq_supp hseq_step hseq_bd hseq_end using hseq_ex
  let Φv : S → Mod2Cycle m M := fun v =>
    Φ ⟨CubicalComplex.vertexPoint L_Y v.1, hv_mem_X v.1 (hS_in_Y v.1 v.2)⟩
  let θ_v : (Fin N → Fin (2 * L_Y + 1)) → (Fin N → ℝ) → ℝ := fun v x =>
    max 0 (min 1 (3 - 4 * (L_Y : ℝ) * dist x (CubicalComplex.vertexPoint L_Y v)))
  have hθ_01 : ∀ v x, 0 ≤ θ_v v x ∧ θ_v v x ≤ 1 := fun v x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hθ_one : ∀ v x, dist x (CubicalComplex.vertexPoint L_Y v) ≤ 1 / (2 * (L_Y : ℝ)) → θ_v v x = 1 := by
    intro v x hd
    have h1 : 1 ≤ 3 - 4 * (L_Y : ℝ) * dist x (CubicalComplex.vertexPoint L_Y v) := by
      have hm := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 4 * (L_Y : ℝ))
      have heq : 4 * (L_Y : ℝ) * (1 / (2 * (L_Y : ℝ))) = 2 := by field_simp [hLY_pos.ne']; ring
      linarith
    simp [θ_v, min_eq_left h1]
  have hθ_pos_dist : ∀ v x, 0 < θ_v v x → dist x (CubicalComplex.vertexPoint L_Y v) < 1 / (L_Y : ℝ) := by
    intro v x hpos
    have h1 : 0 < 3 - 4 * (L_Y : ℝ) * dist x (CubicalComplex.vertexPoint L_Y v) := by
      by_contra hle
      push Not at hle
      have : min 1 (3 - 4 * (L_Y : ℝ) * dist x (CubicalComplex.vertexPoint L_Y v)) ≤ 0 :=
        (min_le_right _ _).trans hle
      have : θ_v v x = 0 := max_eq_left this
      linarith
    rw [lt_div_iff₀ hLY_pos]; linarith
  have hθ_lip : ∀ v x y, |θ_v v x - θ_v v y| ≤ 4 * (L_Y : ℝ) * dist x y := by
    intro v x y
    have h1 : |(3 - 4 * (L_Y : ℝ) * dist x (CubicalComplex.vertexPoint L_Y v)) -
        (3 - 4 * (L_Y : ℝ) * dist y (CubicalComplex.vertexPoint L_Y v))| ≤ 4 * (L_Y : ℝ) * dist x y := by
      have hsub : (3 - 4 * (L_Y : ℝ) * dist x (CubicalComplex.vertexPoint L_Y v)) -
          (3 - 4 * (L_Y : ℝ) * dist y (CubicalComplex.vertexPoint L_Y v)) =
          4 * (L_Y : ℝ) * (dist y (CubicalComplex.vertexPoint L_Y v) -
            dist x (CubicalComplex.vertexPoint L_Y v)) := by ring
      rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (L_Y : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_sub_comm]
      exact abs_dist_sub_le x y (CubicalComplex.vertexPoint L_Y v)
    have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b => by
      simp only [min_def, max_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    exact (hclamp _ _).trans h1
  let idx_v : ∀ v : S, unitInterval → (Fin N → ℝ) → Fin (q_v v + 1) := fun v τ x =>
    ⟨min (q_v v) ⌊(τ : ℝ) * θ_v v.1 x * (q_v v : ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hidx_zero_of_tau0 : ∀ v x, idx_v v 0 x = 0 := fun v x => by
    apply Fin.ext; simp [idx_v]
  have hidx_zero_of_theta0 : ∀ v τ x, θ_v v.1 x = 0 → idx_v v τ x = 0 := fun v τ x h0 => by
    apply Fin.ext; simp [idx_v, h0]
  have hidx_end_of_one : ∀ v x, θ_v v.1 x = 1 → idx_v v 1 x = ⟨q_v v, Nat.lt_succ_self _⟩ := fun v x h1 => by
    apply Fin.ext
    change min (q_v v) ⌊(1 : ℝ) * θ_v v.1 x * (q_v v : ℝ)⌋₊ = q_v v
    rw [h1, one_mul, one_mul, Nat.floor_natCast, min_self]
  let Ψ_raw : unitInterval → X.carrier → Mod2Cycle m M := fun τ x =>
    Φ x + ∑ v ∈ S.attach, (seq_v v (idx_v v τ x.1) - Φv v)
  have hΨ_raw_zero : ∀ x : X.carrier, Ψ_raw 0 x = Φ x := fun x => by
    change Φ x + ∑ v ∈ S.attach, (seq_v v (idx_v v 0 x.1) - Φv v) = Φ x
    have h0 : ∑ v ∈ S.attach, (seq_v v (idx_v v 0 x.1) - Φv v) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hidx_zero_of_tau0, hseq_0, sub_self]
    rw [h0, add_zero]
  -- Core eq. `(9)` mass estimate for `Ψ_raw τ x`:
  have hΨ_raw_mass : ∀ (τ : unitInterval) (x : X.carrier),
      ((Ψ_raw τ x).mass g hg).toReal ≤
        ((Φ x).mass g hg).toReal + (2 : ℝ) ^ N * (δ + 2 * η) -
          ∑ v ∈ S.attach.filter (fun v => 0 < θ_v v.1 x.1),
            if idx_v v τ x.1 = ⟨q_v v, Nat.lt_succ_self _⟩ then eps_bar else 0 := by
    intro τ x
    -- Pick a cell `β ∈ Y.cells` containing `x.1`.
    have hxY : x.1 ∈ Y.carrier := hY_car.symm ▸ x.2
    rcases mem_iUnion₂.1 hxY with ⟨β, hβ_cells, hxβ⟩
    let Sx : Finset S := S.attach.filter fun v => 0 < θ_v v.1 x.1
    have hSx_face : ∀ v ∈ Sx, IsCubeFace v.1 β := fun v hv =>
      CubicalComplex.isCubeFace_of_dist_lt Y.pos hxβ (hS_vert v.1 v.2)
        (hθ_pos_dist v.1 x.1 (Finset.mem_filter.1 hv).2)
    have hSx_card : Sx.card ≤ 2 ^ N := by
      have hinj : Set.InjOn Subtype.val (Sx : Set S) := fun _ _ _ _ h => Subtype.ext h
      have hmaps : ∀ v ∈ Sx, v.1 ∈ Y.vertices.filter (fun w => IsCubeFace w β) := fun v hv =>
        Finset.mem_filter.2 ⟨hS_in_Y v.1 v.2, hSx_face v hv⟩
      exact (Finset.card_le_card_of_injOn Subtype.val hmaps hinj).trans
        (CubicalComplex.card_vertices_of_cell_le Y β)
    have hSx_disj : (Sx : Set S).PairwiseDisjoint (fun v => U_ann v.1) := by
      intro v hv w hw hne
      have hne1 : v.1 ≠ w.1 := fun h => hne (Subtype.ext h)
      have hnbr : Y.AreNeighbours v.1 w.1 := ⟨hne1, β, hβ_cells, hSx_face v hv, hSx_face w hw⟩
      exact hα_disj v.1 v.2 w.1 w.2 hnbr
    have hsum_restrict : ∑ v ∈ S.attach, (seq_v v (idx_v v τ x.1) - Φv v) =
        ∑ v ∈ Sx, (seq_v v (idx_v v τ x.1) - Φv v) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
      have hθ0 : θ_v v.1 x.1 = 0 := by
        have hle : ¬ 0 < θ_v v.1 x.1 := fun hpos => hnot (Finset.mem_filter.2 ⟨hv, hpos⟩)
        exact le_antisymm (not_lt.1 hle) (hθ_01 v.1 x.1).1
      rw [hidx_zero_of_theta0 v τ x.1 hθ0, hseq_0 v, sub_self]
    have hEq9 := Mod2Cycle.mass_add_sum_disjoint g hg (Φ x) Sx (fun v => U_ann v.1)
      (fun v _ => hU_open v.1 v.2) hSx_disj (fun v => seq_v v (idx_v v τ x.1) - Φv v)
      (fun v _ => hseq_supp v _)
    rw [show Ψ_raw τ x = Φ x + ∑ v ∈ Sx, (seq_v v (idx_v v τ x.1) - Φv v) by rw [← hsum_restrict]]
    -- Split `Φ x`'s mass over `(⋃ v ∈ Sx, U_ann v)ᶜ` and each `U_ann v`:
    let U_all : Set M := ⋃ v ∈ Sx, U_ann v.1
    have hUall_meas : MeasurableSet[borel M] U_all :=
      MeasurableSet.biUnion Sx.countable_toSet fun v _ => (hU_open v.1 v.2).measurableSet
    have hΦx_split : (Φ x).mass g hg =
        ((Φ x).1.restrict U_allᶜ hUall_meas.compl).mass g hg +
        ∑ v ∈ Sx.attach, ((Φ x).1.restrict (U_ann v.1.1) (hU_open v.1.1 v.1.2).measurableSet).mass g hg := by
      have h1 := Mod2Cycle.mass_add_sum_disjoint g hg (Φ x) Sx (fun v => U_ann v.1)
        (fun v _ => hU_open v.1 v.2) hSx_disj (fun _ => 0)
        (fun v _ => by
          have : (0 : RectChain m M).support = ∅ := by
            ext z; simp only [RectChain.support, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
            refine ⟨univ, isOpen_univ, mem_univ z, g, hg, ?_⟩
            rw [RectChain.mass_restrict_eq_varifold, preimage_univ, RectChain.varifold_zero]; simp
          change (0 : RectChain m M).support ⊆ U_ann v.1
          rw [this]; exact empty_subset _)
      simpa [U_all] using h1
    -- Convert `hEq9` and `hΦx_split` to `ℝ`:
    have hEq9_r : ((Φ x + ∑ v ∈ Sx, (seq_v v (idx_v v τ x.1) - Φv v)).mass g hg).toReal =
        (((Φ x).1.restrict U_allᶜ hUall_meas.compl).mass g hg).toReal +
        ∑ v ∈ Sx.attach,
          (((Φ x + (seq_v v.1 (idx_v v.1 τ x.1) - Φv v.1)).1.restrict (U_ann v.1.1)
            (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal := by
      rw [hEq9, ENNReal.toReal_add (RectChain.mass_ne_top g hg _)
        (ENNReal.sum_ne_top.2 fun _ _ => RectChain.mass_ne_top g hg _),
        ENNReal.toReal_sum fun _ _ => RectChain.mass_ne_top g hg _]
    have hΦx_r : ((Φ x).mass g hg).toReal =
        (((Φ x).1.restrict U_allᶜ hUall_meas.compl).mass g hg).toReal +
        ∑ v ∈ Sx.attach,
          (((Φ x).1.restrict (U_ann v.1.1) (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal := by
      rw [hΦx_split, ENNReal.toReal_add (RectChain.mass_ne_top g hg _)
        (ENNReal.sum_ne_top.2 fun _ _ => RectChain.mass_ne_top g hg _),
        ENNReal.toReal_sum fun _ _ => RectChain.mass_ne_top g hg _]
    -- Per-annulus estimate for each `v ∈ Sx`:
    have hann_le : ∀ v : Sx,
        (((Φ x + (seq_v v.1 (idx_v v.1 τ x.1) - Φv v.1)).1.restrict (U_ann v.1.1)
          (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal ≤
        (((Φ x).1.restrict (U_ann v.1.1) (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal +
          (δ + 2 * η) -
          (if idx_v v.1 τ x.1 = ⟨q_v v.1, Nat.lt_succ_self _⟩ then eps_bar else 0) := by
      intro v
      let U := U_ann v.1.1
      have hUm : MeasurableSet[borel M] U := (hU_open v.1.1 v.1.2).measurableSet
      -- `Φ x` and `Φv v.1` lie in common cell `β` of `Y`, so `M(Φ x - Φv v.1) ≤ η`!
      have hv_in_β : CubicalComplex.vertexPoint L_Y v.1.1 ∈ cubeCell β :=
        CubicalComplex.cubeCell_subset_of_isCubeFace Y.pos (hSx_face v.1 v.2)
          (CubicalComplex.vertexPoint_mem_cubeCell (hS_vert v.1.1 v.1.2))
      have hosc_v : (((Φ x).1 - (Φv v.1).1).mass g hg).toReal ≤ η :=
        hY_osc β hβ_cells x ⟨CubicalComplex.vertexPoint L_Y v.1.1, hv_mem_X v.1.1 (hS_in_Y v.1.1 v.1.2)⟩
          hxβ hv_in_β
      -- Step A: `M((Φ x + seq_v - Φv) ⌞ U) ≤ M(seq_v ⌞ U) + M((Φ x - Φv) ⌞ U)`.
      have hA : (((Φ x + (seq_v v.1 (idx_v v.1 τ x.1) - Φv v.1)).1.restrict U hUm).mass g hg).toReal ≤
          (((seq_v v.1 (idx_v v.1 τ x.1)).1.restrict U hUm).mass g hg).toReal +
          ((((Φ x).1 - (Φv v.1).1).restrict U hUm).mass g hg).toReal := by
        have hdecomp : (Φ x + (seq_v v.1 (idx_v v.1 τ x.1) - Φv v.1)).1 =
            (seq_v v.1 (idx_v v.1 τ x.1)).1 + ((Φ x).1 - (Φv v.1).1) := by
          change (Φ x).1 + ((seq_v v.1 (idx_v v.1 τ x.1)).1 + (Φv v.1).1) =
            (seq_v v.1 (idx_v v.1 τ x.1)).1 + ((Φ x).1 + (Φv v.1).1)
          abel
        rw [hdecomp, RectChain.restrict_add]
        have hle := RectChain.mass_add_le g hg ((seq_v v.1 (idx_v v.1 τ x.1)).1.restrict U hUm)
          (((Φ x).1 - (Φv v.1).1).restrict U hUm)
        have hto := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hle
        rwa [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto
      -- Step B: Since `(seq_v - Φv).support ⊆ U`, `seq_v ⌞ Uᶜ = Φv ⌞ Uᶜ`, so
      -- `M(seq_v ⌞ U) - M(Φv ⌞ U) = M(seq_v) - M(Φv)`.
      have hB : (((seq_v v.1 (idx_v v.1 τ x.1)).1.restrict U hUm).mass g hg).toReal -
          (((Φv v.1).1.restrict U hUm).mass g hg).toReal =
          ((seq_v v.1 (idx_v v.1 τ x.1)).mass g hg).toReal - ((Φv v.1).mass g hg).toReal := by
        have hcompl_eq : (seq_v v.1 (idx_v v.1 τ x.1)).1.restrict Uᶜ hUm.compl =
            (Φv v.1).1.restrict Uᶜ hUm.compl := by
          have h0 := RectChain.restrict_compl_eq_zero_of_support_subset hg
            (hU_open v.1.1 v.1.2) (hseq_supp v.1 (idx_v v.1 τ x.1))
          change ((seq_v v.1 (idx_v v.1 τ x.1)).1 + (Φv v.1).1).restrict Uᶜ hUm.compl = 0 at h0
          rw [RectChain.restrict_add] at h0
          have h1 := congrArg (· + (Φv v.1).1.restrict Uᶜ hUm.compl) h0
          rwa [add_assoc, RectChain.add_self, add_zero, zero_add] at h1
        have hs1 := RectChain.mass_split g hg (seq_v v.1 (idx_v v.1 τ x.1)).1 hUm
        have hs2 := RectChain.mass_split g hg (Φv v.1).1 hUm
        have hr1 : ((seq_v v.1 (idx_v v.1 τ x.1)).mass g hg).toReal =
            (((seq_v v.1 (idx_v v.1 τ x.1)).1.restrict U hUm).mass g hg).toReal +
            (((seq_v v.1 (idx_v v.1 τ x.1)).1.restrict Uᶜ hUm.compl).mass g hg).toReal := by
          change ((seq_v v.1 (idx_v v.1 τ x.1)).1.mass g hg).toReal = _
          rw [hs1, ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)]
        have hr2 : ((Φv v.1).mass g hg).toReal =
            (((Φv v.1).1.restrict U hUm).mass g hg).toReal +
            (((Φv v.1).1.restrict Uᶜ hUm.compl).mass g hg).toReal := by
          change ((Φv v.1).1.mass g hg).toReal = _
          rw [hs2, ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)]
        rw [hcompl_eq] at hr1
        linarith
      -- Step C: `M(Φv ⌞ U) ≤ M(Φ x ⌞ U) + M((Φ x - Φv) ⌞ U)` and `M((Φ x - Φv) ⌞ U) ≤ η`.
      have hC_res : ((((Φ x).1 - (Φv v.1).1).restrict U hUm).mass g hg).toReal ≤ η := by
        have hle : (((Φ x).1 - (Φv v.1).1).restrict U hUm).mass g hg ≤ ((Φ x).1 - (Φv v.1).1).mass g hg := by
          rw [RectChain.mass_restrict_eq_varifold]
          exact measure_mono (subset_univ _)
        exact (ENNReal.toReal_mono (RectChain.mass_ne_top g hg _) hle).trans hosc_v
      have hC : (((Φv v.1).1.restrict U hUm).mass g hg).toReal ≤
          (((Φ x).1.restrict U hUm).mass g hg).toReal +
          ((((Φ x).1 - (Φv v.1).1).restrict U hUm).mass g hg).toReal := by
        have hEq : (Φv v.1).1 = (Φ x).1 + ((Φ x).1 - (Φv v.1).1) := by
          change (Φv v.1).1 = (Φ x).1 + ((Φ x).1 + (Φv v.1).1)
          rw [← add_assoc, RectChain.add_self, zero_add]
        conv_lhs => rw [hEq, RectChain.restrict_add]
        have hle := RectChain.mass_add_le g hg ((Φ x).1.restrict U hUm) (((Φ x).1 - (Φv v.1).1).restrict U hUm)
        have hto := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hle
        rwa [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto
      -- Step D: combine with `hseq_bd` (or `hseq_end` if `idx_v = q_v`)!
      have hD : ((seq_v v.1 (idx_v v.1 τ x.1)).mass g hg).toReal - ((Φv v.1).mass g hg).toReal ≤
          δ - (if idx_v v.1 τ x.1 = ⟨q_v v.1, Nat.lt_succ_self _⟩ then eps_bar else 0) := by
        split_ifs with hlast
        · rw [hlast]; linarith [hseq_end v.1, hδ_pos]
        · linarith [hseq_bd v.1 (idx_v v.1 τ x.1)]
      linarith
    -- Sum `hann_le` over `v ∈ Sx.attach`!
    have hsum_le : ∑ v ∈ Sx.attach,
          (((Φ x + (seq_v v.1 (idx_v v.1 τ x.1) - Φv v.1)).1.restrict (U_ann v.1.1)
            (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal ≤
        (∑ v ∈ Sx.attach,
          (((Φ x).1.restrict (U_ann v.1.1) (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal) +
        (Sx.card : ℝ) * (δ + 2 * η) -
        ∑ v ∈ Sx, if idx_v v τ x.1 = ⟨q_v v, Nat.lt_succ_self _⟩ then eps_bar else 0 := by
      calc ∑ v ∈ Sx.attach,
            (((Φ x + (seq_v v.1 (idx_v v.1 τ x.1) - Φv v.1)).1.restrict (U_ann v.1.1)
              (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal
          ≤ ∑ v ∈ Sx.attach,
            ((((Φ x).1.restrict (U_ann v.1.1) (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal +
              (δ + 2 * η) -
              (if idx_v v.1 τ x.1 = ⟨q_v v.1, Nat.lt_succ_self _⟩ then eps_bar else 0)) :=
            Finset.sum_le_sum fun v _ => hann_le v
        _ = (∑ v ∈ Sx.attach,
              (((Φ x).1.restrict (U_ann v.1.1) (hU_open v.1.1 v.1.2).measurableSet).mass g hg).toReal) +
            (Sx.card : ℝ) * (δ + 2 * η) -
            ∑ v ∈ Sx, if idx_v v τ x.1 = ⟨q_v v, Nat.lt_succ_self _⟩ then eps_bar else 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
              nsmul_eq_mul, Finset.sum_attach Sx
                (fun v => if idx_v v τ x.1 = ⟨q_v v, Nat.lt_succ_self _⟩ then eps_bar else 0)]
    have hcard_r : (Sx.card : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hSx_card
    have hmul_le : (Sx.card : ℝ) * (δ + 2 * η) ≤ (2 : ℝ) ^ N * (δ + 2 * η) :=
      mul_le_mul_of_nonneg_right hcard_r (by positivity)
    linarith
  -- **Step 4: Subdivide `Y` to `Z` so every `τ * θ_v(x) * q_v` varies by `< 1` on each cell of `Z × [0, 1]`,**
  -- then extend via `AlmgrenExtension` `(T2)` and connect to `Φ` via `FlatHomotopyThreshold` `(T3)`!
  let Q_max : ℕ := S.attach.sup q_v + 1
  obtain ⟨k₂, hk₂_gt⟩ := exists_nat_gt ((4 * (L_Y : ℝ) + 1) * (Q_max : ℝ) / (L_Y : ℝ))
  let k₂' : ℕ := max k₂ 1
  have hk₂' : 1 ≤ k₂' := le_max_right _ _
  let Z : CubicalComplex N (k₂' * L_Y) := Y.subdivide k₂' hk₂'
  let L_Z : ℕ := k₂' * L_Y
  have hLZ_pos : (0 : ℝ) < (L_Z : ℝ) := by exact_mod_cast Z.pos
  have hZ_car : Z.carrier = X.carrier := (Y.carrier_subdivide k₂' hk₂').trans hY_car
  let P := Z.prodInterval
  -- Every vertex `w` of `P = Z.prodInterval` maps to `(τ_w, x_w) ∈ unitInterval × X.carrier`.
  let wToX : P.vertices → X.carrier := fun w =>
    let pt := CubicalComplex.vertexPoint L_Z w.1
    ⟨fun i => pt i.castSucc, by
      have hmem : pt ∈ P.carrier :=
        mem_iUnion₂.2 ⟨w.1, (Finset.mem_filter.1 w.2).1,
          CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 w.2).2⟩
      exact hZ_car ▸ ((Z.mem_carrier_prodInterval_iff pt).1 hmem).1⟩
  let wToT : P.vertices → unitInterval := fun w =>
    let pt := CubicalComplex.vertexPoint L_Z w.1
    ⟨pt (Fin.last N), by
      have hmem : pt ∈ P.carrier :=
        mem_iUnion₂.2 ⟨w.1, (Finset.mem_filter.1 w.2).1,
          CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 w.2).2⟩
      exact ((Z.mem_carrier_prodInterval_iff pt).1 hmem).2⟩
  let φ_vert : P.vertices → Mod2Cycle m M := fun w => Ψ_raw (wToT w) (wToX w)
  -- Check the adjacent-vertex mass jump bound `≤ ν` on `P = Z.prodInterval`:
  have hjump : ∀ w₁ w₂ : P.vertices, P.AreNeighbours w₁.1 w₂.1 →
      (((φ_vert w₁).1 - (φ_vert w₂).1).mass g hg).toReal ≤ ν := by
    intro w₁ w₂ ⟨_, γ, hγP, hw₁γ, hw₂γ⟩
    let p₁ := CubicalComplex.vertexPoint L_Z w₁.1
    let p₂ := CubicalComplex.vertexPoint L_Z w₂.1
    have hp₁γ : p₁ ∈ cubeCell γ := CubicalComplex.cubeCell_subset_of_isCubeFace Z.pos hw₁γ
      (CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 w₁.2).2)
    have hp₂γ : p₂ ∈ cubeCell γ := CubicalComplex.cubeCell_subset_of_isCubeFace Z.pos hw₂γ
      (CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 w₂.2).2)
    have hdist_p : dist p₁ p₂ ≤ 1 / (L_Z : ℝ) := CubicalComplex.dist_le_inv_of_mem_cubeCell Z.pos hp₁γ hp₂γ
    have hdist_x : dist (wToX w₁).1 (wToX w₂).1 ≤ 1 / (L_Z : ℝ) := by
      rw [dist_pi_le_iff (by positivity)]
      intro i
      exact (dist_le_pi_dist p₁ p₂ i.castSucc).trans hdist_p
    have hdist_t : |(wToT w₁ : ℝ) - (wToT w₂ : ℝ)| ≤ 1 / (L_Z : ℝ) := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist p₁ p₂ (Fin.last N)).trans hdist_p
    -- `wToX w₁` and `wToX w₂` lie in a common cell of `Z`, hence a common cell of `Y`, so `M(Φ x₁ - Φ x₂) ≤ η`!
    let γ_Z : Fin N → Fin (2 * L_Z + 1) := fun i => γ i.castSucc
    have hγZ : γ_Z ∈ Z.cells := (Finset.mem_filter.1 hγP).2
    obtain ⟨β, hβY, hγZ_sub⟩ := Y.subdivide_cell_subset hk₂' hγZ
    have hx₁β : (wToX w₁).1 ∈ cubeCell β := hγZ_sub fun i => hp₁γ i.castSucc
    have hx₂β : (wToX w₂).1 ∈ cubeCell β := hγZ_sub fun i => hp₂γ i.castSucc
    have hΦ_diff : (((Φ (wToX w₁)).1 - (Φ (wToX w₂)).1).mass g hg).toReal ≤ η :=
      hY_osc β hβY (wToX w₁) (wToX w₂) hx₁β hx₂β
    -- For every `v ∈ S`, `|idx_v v τ₁ x₁ - idx_v v τ₂ x₂| ≤ 1`, hence `M(seq_v(l₁) - seq_v(l₂)) ≤ δ`!
    have hstep_v : ∀ v : S,
        (((seq_v v (idx_v v (wToT w₁) (wToX w₁).1)).1 -
          (seq_v v (idx_v v (wToT w₂) (wToX w₂).1)).1).mass g hg).toReal ≤ δ := by
      intro v
      let a₁ : ℝ := (wToT w₁ : ℝ) * θ_v v.1 (wToX w₁).1 * (q_v v : ℝ)
      let a₂ : ℝ := (wToT w₂ : ℝ) * θ_v v.1 (wToX w₂).1 * (q_v v : ℝ)
      have ha_diff : |a₁ - a₂| < 1 := by
        have hq_le : (q_v v : ℝ) < (Q_max : ℝ) := by
          have : q_v v ≤ S.attach.sup q_v := Finset.le_sup (Finset.mem_attach S v)
          exact_mod_cast Nat.lt_succ_of_le this
        have h1 : |a₁ - a₂| = |((wToT w₁ : ℝ) - (wToT w₂ : ℝ)) * θ_v v.1 (wToX w₁).1 +
            (wToT w₂ : ℝ) * (θ_v v.1 (wToX w₁).1 - θ_v v.1 (wToX w₂).1)| * (q_v v : ℝ) := by
          have hqnn : (0 : ℝ) ≤ (q_v v : ℝ) := Nat.cast_nonneg (q_v v)
          rw [← abs_of_nonneg hqnn, ← abs_mul]
          congr 1; dsimp only [a₁, a₂]; ring
        rw [h1]
        have htri : |((wToT w₁ : ℝ) - (wToT w₂ : ℝ)) * θ_v v.1 (wToX w₁).1 +
            (wToT w₂ : ℝ) * (θ_v v.1 (wToX w₁).1 - θ_v v.1 (wToX w₂).1)| ≤
            (4 * (L_Y : ℝ) + 1) / (L_Z : ℝ) := by
          calc _ ≤ |((wToT w₁ : ℝ) - (wToT w₂ : ℝ)) * θ_v v.1 (wToX w₁).1| +
                |(wToT w₂ : ℝ) * (θ_v v.1 (wToX w₁).1 - θ_v v.1 (wToX w₂).1)| := abs_add_le _ _
            _ = |(wToT w₁ : ℝ) - (wToT w₂ : ℝ)| * θ_v v.1 (wToX w₁).1 +
                (wToT w₂ : ℝ) * |θ_v v.1 (wToX w₁).1 - θ_v v.1 (wToX w₂).1| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hθ_01 _ _).1, abs_of_nonneg (wToT w₂).2.1]
            _ ≤ (1 / (L_Z : ℝ)) * 1 + 1 * (4 * (L_Y : ℝ) * (1 / (L_Z : ℝ))) := by
                refine add_le_add (mul_le_mul hdist_t (hθ_01 _ _).2 (hθ_01 _ _).1 (by positivity))
                  (mul_le_mul (wToT w₂).2.2 ((hθ_lip _ _ _).trans
                    (mul_le_mul_of_nonneg_left hdist_x (by positivity))) (abs_nonneg _) zero_le_one)
            _ = (4 * (L_Y : ℝ) + 1) / (L_Z : ℝ) := by ring
        have hLZ_gt : (4 * (L_Y : ℝ) + 1) * (Q_max : ℝ) < (L_Z : ℝ) := by
          have hk_le : (k₂ : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast le_max_left k₂ 1
          have hmul : (4 * (L_Y : ℝ) + 1) * (Q_max : ℝ) < (k₂ : ℝ) * (L_Y : ℝ) :=
            (div_lt_iff₀ hLY_pos).1 hk₂_gt
          have hLZ_eq : (L_Z : ℝ) = (k₂' : ℝ) * (L_Y : ℝ) := by dsimp only [L_Z]; push_cast; rfl
          rw [hLZ_eq]
          exact hmul.trans_le (mul_le_mul_of_nonneg_right hk_le hLY_pos.le)
        calc |((wToT w₁ : ℝ) - (wToT w₂ : ℝ)) * θ_v v.1 (wToX w₁).1 +
              (wToT w₂ : ℝ) * (θ_v v.1 (wToX w₁).1 - θ_v v.1 (wToX w₂).1)| * (q_v v : ℝ)
            ≤ ((4 * (L_Y : ℝ) + 1) / (L_Z : ℝ)) * (Q_max : ℝ) :=
              mul_le_mul htri hq_le.le (Nat.cast_nonneg _) (by positivity)
          _ = ((4 * (L_Y : ℝ) + 1) * (Q_max : ℝ)) / (L_Z : ℝ) := by ring
          _ < 1 := (div_lt_one hLZ_pos).2 hLZ_gt
      -- Since `|a₁ - a₂| < 1` and `0 ≤ a₁, a₂`, `|⌊a₁⌋₊ - ⌊a₂⌋₊| ≤ 1`, hence `|idx₁ - idx₂| ≤ 1`!
      have ha1_nn : 0 ≤ a₁ := mul_nonneg (mul_nonneg (wToT w₁).2.1 (hθ_01 _ _).1) (Nat.cast_nonneg _)
      have ha2_nn : 0 ≤ a₂ := mul_nonneg (mul_nonneg (wToT w₂).2.1 (hθ_01 _ _).1) (Nat.cast_nonneg _)
      have hfl_diff : ⌊a₁⌋₊ ≤ ⌊a₂⌋₊ + 1 ∧ ⌊a₂⌋₊ ≤ ⌊a₁⌋₊ + 1 := by
        rw [abs_lt] at ha_diff
        constructor
        · have h1 : (⌊a₁⌋₊ : ℝ) < ((⌊a₂⌋₊ + 2 : ℕ) : ℝ) := by
            push_cast; linarith [Nat.floor_le ha1_nn, Nat.lt_floor_add_one a₂]
          have h2 : ⌊a₁⌋₊ < ⌊a₂⌋₊ + 2 := by exact_mod_cast h1
          omega
        · have h1 : (⌊a₂⌋₊ : ℝ) < ((⌊a₁⌋₊ + 2 : ℕ) : ℝ) := by
            push_cast; linarith [Nat.floor_le ha2_nn, Nat.lt_floor_add_one a₁]
          have h2 : ⌊a₂⌋₊ < ⌊a₁⌋₊ + 2 := by exact_mod_cast h1
          omega
      let i₁ := idx_v v (wToT w₁) (wToX w₁).1
      let i₂ := idx_v v (wToT w₂) (wToX w₂).1
      have hi_diff : i₁.1 ≤ i₂.1 + 1 ∧ i₂.1 ≤ i₁.1 + 1 := by
        change min (q_v v) ⌊a₁⌋₊ ≤ min (q_v v) ⌊a₂⌋₊ + 1 ∧ min (q_v v) ⌊a₂⌋₊ ≤ min (q_v v) ⌊a₁⌋₊ + 1
        omega
      change (((seq_v v i₁).1 - (seq_v v i₂).1).mass g hg).toReal ≤ δ
      by_cases hEq : i₁ = i₂
      · rw [hEq]
        change (((seq_v v i₂).1 + (seq_v v i₂).1).mass g hg).toReal ≤ δ
        rw [RectChain.add_self, RectChain.mass_zero, ENNReal.toReal_zero]; exact hδ_pos.le
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hEq) with hlt | hgt
        · let k : Fin (q_v v) := ⟨i₁.1, by omega⟩
          have hsucc : i₂ = k.succ := Fin.ext (by simp [k]; omega)
          have hcast : i₁ = k.castSucc := Fin.ext rfl
          have hcomm : (seq_v v i₁).1 - (seq_v v i₂).1 = (seq_v v i₂).1 - (seq_v v i₁).1 :=
            add_comm (seq_v v i₁).1 (seq_v v i₂).1
          rw [hcomm, hsucc, hcast]
          exact hseq_step v k
        · let k : Fin (q_v v) := ⟨i₂.1, by omega⟩
          have hsucc : i₁ = k.succ := Fin.ext (by simp [k]; omega)
          have hcast : i₂ = k.castSucc := Fin.ext rfl
          rw [hsucc, hcast]
          exact hseq_step v k
    -- At most `2^N + 2^N = 2^(N+1)` vertices in `S` have `θ_v x₁ > 0 ∨ θ_v x₂ > 0`:
    let S_both : Finset S := S.attach.filter fun v => 0 < θ_v v.1 (wToX w₁).1 ∨ 0 < θ_v v.1 (wToX w₂).1
    have hSboth_card : S_both.card ≤ 2 ^ (N + 1) := by
      have hsub : S_both ⊆ (S.attach.filter fun v => 0 < θ_v v.1 (wToX w₁).1) ∪
          (S.attach.filter fun v => 0 < θ_v v.1 (wToX w₂).1) := by
        intro v hv
        rcases (Finset.mem_filter.1 hv).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, h2⟩)
      have hc1 : (S.attach.filter fun v => 0 < θ_v v.1 (wToX w₁).1).card ≤ 2 ^ N := by
        have hmaps : ∀ v ∈ S.attach.filter (fun v => 0 < θ_v v.1 (wToX w₁).1),
            v.1 ∈ Y.vertices.filter (fun w => IsCubeFace w β) := fun v hv =>
          Finset.mem_filter.2 ⟨hS_in_Y v.1 v.2,
            CubicalComplex.isCubeFace_of_dist_lt Y.pos hx₁β (hS_vert v.1 v.2)
              (hθ_pos_dist v.1 _ (Finset.mem_filter.1 hv).2)⟩
        exact (Finset.card_le_card_of_injOn Subtype.val hmaps (fun _ _ _ _ h => Subtype.ext h)).trans
          (CubicalComplex.card_vertices_of_cell_le Y β)
      have hc2 : (S.attach.filter fun v => 0 < θ_v v.1 (wToX w₂).1).card ≤ 2 ^ N := by
        have hmaps : ∀ v ∈ S.attach.filter (fun v => 0 < θ_v v.1 (wToX w₂).1),
            v.1 ∈ Y.vertices.filter (fun w => IsCubeFace w β) := fun v hv =>
          Finset.mem_filter.2 ⟨hS_in_Y v.1 v.2,
            CubicalComplex.isCubeFace_of_dist_lt Y.pos hx₂β (hS_vert v.1 v.2)
              (hθ_pos_dist v.1 _ (Finset.mem_filter.1 hv).2)⟩
        exact (Finset.card_le_card_of_injOn Subtype.val hmaps (fun _ _ _ _ h => Subtype.ext h)).trans
          (CubicalComplex.card_vertices_of_cell_le Y β)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [pow_succ]; omega
    -- Compute `φ_vert w₁ - φ_vert w₂`:
    have hdiff_eq : φ_vert w₁ - φ_vert w₂ = (Φ (wToX w₁) - Φ (wToX w₂)) +
        ∑ v ∈ S_both, (seq_v v (idx_v v (wToT w₁) (wToX w₁).1) - seq_v v (idx_v v (wToT w₂) (wToX w₂).1)) := by
      have h1 : φ_vert w₁ - φ_vert w₂ = (Φ (wToX w₁) - Φ (wToX w₂)) +
          ∑ v ∈ S.attach, (seq_v v (idx_v v (wToT w₁) (wToX w₁).1) - seq_v v (idx_v v (wToT w₂) (wToX w₂).1)) := by
        simp only [φ_vert, Ψ_raw]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        abel
      rw [h1]; congr 1; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
      have h01 : θ_v v.1 (wToX w₁).1 = 0 := by
        have : ¬ 0 < θ_v v.1 (wToX w₁).1 := fun h => hnot (Finset.mem_filter.2 ⟨hv, Or.inl h⟩)
        exact le_antisymm (not_lt.1 this) (hθ_01 _ _).1
      have h02 : θ_v v.1 (wToX w₂).1 = 0 := by
        have : ¬ 0 < θ_v v.1 (wToX w₂).1 := fun h => hnot (Finset.mem_filter.2 ⟨hv, Or.inr h⟩)
        exact le_antisymm (not_lt.1 this) (hθ_01 _ _).1
      rw [hidx_zero_of_theta0 v _ _ h01, hidx_zero_of_theta0 v _ _ h02, sub_self]
    change ((φ_vert w₁ - φ_vert w₂).mass g hg).toReal ≤ ν
    rw [hdiff_eq]
    have htri := (mod2Cycle_mass_sub_le_mass_add (g := g) (hg := hg) (Φ (wToX w₁) - Φ (wToX w₂))
      (∑ v ∈ S_both, (seq_v v (idx_v v (wToT w₁) (wToX w₁).1) - seq_v v (idx_v v (wToT w₂) (wToX w₂).1)))).trans
      (add_le_add le_rfl (mod2Cycle_mass_finsetSum_le S_both (g := g) (hg := hg)
        (fun v => seq_v v (idx_v v (wToT w₁) (wToX w₁).1) - seq_v v (idx_v v (wToT w₂) (wToX w₂).1))))
    have hsum_bd : ∑ v ∈ S_both,
        ((seq_v v (idx_v v (wToT w₁) (wToX w₁).1) - seq_v v (idx_v v (wToT w₂) (wToX w₂).1)).mass g hg).toReal ≤
        (2 : ℝ) ^ (N + 1) * δ := by
      calc _ ≤ ∑ _v ∈ S_both, δ := Finset.sum_le_sum fun v _ => hstep_v v
        _ = (S_both.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (N + 1) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hSboth_card) hδ_pos.le
    have hΦ_diff' : ((Φ (wToX w₁) - Φ (wToX w₂)).mass g hg).toReal ≤ η := hΦ_diff
    dsimp only [ν]; linarith
  -- Apply `AlmgrenExtension` `(T2)` to `P = Z.prodInterval` and `φ_vert`!
  obtain ⟨H, hH_mc, hH_vert, hH_osc⟩ := hExt L_Z P φ_vert ν (by positivity) hν_le hjump
  -- Transport `H` back to `unitInterval × X.carrier` via `Z.prodIntervalFromProd` and `hZ_car`!
  let toZ : X.carrier → Z.carrier := fun x => ⟨x.1, hZ_car.symm ▸ x.2⟩
  have htoZ_cont : Continuous toZ := Continuous.subtype_mk continuous_subtype_val _
  let H_hom : unitInterval × X.carrier → Mod2Cycle m M :=
    fun p => H (Z.prodIntervalFromProd (p.1, toZ p.2))
  have hHhom_cont : Continuous H_hom :=
    hH_mc.continuous.comp (Z.prodIntervalFromProd.continuous.comp (continuous_fst.prodMk (htoZ_cont.comp continuous_snd)))
  let Ψ₀ : X.carrier → Mod2Cycle m M := fun x => H_hom (0, x)
  let Ψ : X.carrier → Mod2Cycle m M := fun x => H_hom (1, x)
  have hΨ₀_cont : Continuous Ψ₀ := hHhom_cont.comp (continuous_const.prodMk continuous_id)
  have hΨ_mc : IsMassContinuous g hg Ψ := fun x₀ =>
    (hH_mc (Z.prodIntervalFromProd (1, toZ x₀))).comp
      ((Z.prodIntervalFromProd.continuous.comp (continuous_const.prodMk htoZ_cont)).continuousAt)
  -- Homotopy `Ψ₀ ~ Ψ` via `H_hom`:
  have hhom_01 : IsFlatHomotopic Ψ₀ Ψ := ⟨⟨H_hom, hHhom_cont⟩, fun _ => rfl, fun _ => rfl⟩
  -- Homotopy `Φ ~ Ψ₀` via `(T3)` (`FlatHomotopyThreshold`) on `X`:
  have hhom_Φ0 : IsFlatHomotopic Φ Ψ₀ := by
    have hclose : ∀ x : X.carrier, (Mod2Cycle.flatDist g hg (Φ x) (Ψ₀ x)).toReal < η₀ := by
      intro x
      -- Pick a cell `α ∈ Z.cells` containing `x.1` and a vertex `v_Z` of `α`!
      have hxZ : x.1 ∈ Z.carrier := hZ_car.symm ▸ x.2
      rcases mem_iUnion₂.1 hxZ with ⟨α, hαZ, hxα⟩
      obtain ⟨v_Z, hvZ_vert, hvZ_face, _⟩ := Z.exists_vertex_near hαZ hxα
      -- Form the cell `γ = Fin.snoc α ⟨0, _⟩` of `P = Z.prodInterval` (slice `τ = 0`) and vertex `w = Fin.snoc v_Z ⟨0, _⟩`!
      let c0 : Fin (2 * L_Z + 1) := ⟨0, by omega⟩
      let γ : Fin (N + 1) → Fin (2 * L_Z + 1) := Fin.snoc α c0
      let w : Fin (N + 1) → Fin (2 * L_Z + 1) := Fin.snoc v_Z c0
      have hγP : γ ∈ P.cells := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have : (fun i : Fin N => γ i.castSucc) = α := funext fun i => by simp [γ]
        rwa [this]⟩
      have hw_face : IsCubeFace w γ := fun j => Fin.lastCases (Or.inl (by simp [w, γ]))
        (fun i => by
          have hw_i : w i.castSucc = v_Z i := by simp [w]
          have hγ_i : γ i.castSucc = α i := by simp [γ]
          rw [hw_i, hγ_i]; exact hvZ_face i) j
      have hw_vert : w ∈ P.vertices := Finset.mem_filter.2 ⟨P.face_closed hγP hw_face,
        fun j => Fin.lastCases (by simp [w, c0])
          (fun i => by simpa [w] using (Finset.mem_filter.1 hvZ_vert).2 i) j⟩
      have h0x_mem : (Z.prodIntervalFromProd (0, toZ x)).1 ∈ cubeCell γ := fun j =>
        Fin.lastCases (by simp [CubicalComplex.prodIntervalFromProd, γ, c0, coordCell])
          (fun i => by simpa [CubicalComplex.prodIntervalFromProd, γ, toZ] using hxα i) j
      have hw_mem : CubicalComplex.vertexPoint L_Z w ∈ cubeCell γ :=
        CubicalComplex.cubeCell_subset_of_isCubeFace Z.pos hw_face
          (CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 hw_vert).2)
      have hw_car : CubicalComplex.vertexPoint L_Z w ∈ P.carrier := mem_iUnion₂.2 ⟨γ, hγP, hw_mem⟩
      have hH_w : H ⟨CubicalComplex.vertexPoint L_Z w, hw_car⟩ = φ_vert ⟨w, hw_vert⟩ :=
        hH_vert ⟨w, hw_vert⟩ hw_car
      have hosc_H : (((Ψ₀ x).1 - (φ_vert ⟨w, hw_vert⟩).1).mass g hg).toReal ≤ C₀ * ν := by
        rw [← hH_w]
        exact hH_osc γ hγP (Z.prodIntervalFromProd (0, toZ x)) ⟨CubicalComplex.vertexPoint L_Z w, hw_car⟩
          h0x_mem hw_mem
      have hT0 : wToT ⟨w, hw_vert⟩ = 0 := Subtype.ext (by
        change (((w (Fin.last N)).1 / 2 : ℕ) : ℝ) / (L_Z : ℝ) = ((0 : unitInterval) : ℝ)
        simp [w, c0])
      have hφw_eq : φ_vert ⟨w, hw_vert⟩ = Φ (wToX ⟨w, hw_vert⟩) := by
        dsimp only [φ_vert]; rw [hT0, hΨ_raw_zero]
      -- `x` and `wToX ⟨w, hw_vert⟩` lie in common cell `α` of `Z`, hence a common cell of `Y`!
      obtain ⟨β, hβY, hα_sub⟩ := Y.subdivide_cell_subset hk₂' hαZ
      have hx_in_β : x.1 ∈ cubeCell β := hα_sub hxα
      have hwx_in_β : (wToX ⟨w, hw_vert⟩).1 ∈ cubeCell β := hα_sub fun i => by
        simpa [wToX, γ, CubicalComplex.vertexPoint] using hw_mem i.castSucc
      have hosc_Φ : (((Φ x).1 - (Φ (wToX ⟨w, hw_vert⟩)).1).mass g hg).toReal ≤ η :=
        hY_osc β hβY x (wToX ⟨w, hw_vert⟩) hx_in_β hwx_in_β
      have hmass_diff : (((Φ x).1 - (Ψ₀ x).1).mass g hg).toReal ≤ C₀ * ν + η := by
        have hEq : (Φ x).1 - (Ψ₀ x).1 = ((Φ x).1 - (Φ (wToX ⟨w, hw_vert⟩)).1) +
            ((Ψ₀ x).1 - (φ_vert ⟨w, hw_vert⟩).1) := by
          rw [hφw_eq]
          change (Φ x).1 + (Ψ₀ x).1 = ((Φ x).1 + (Φ (wToX ⟨w, hw_vert⟩)).1) + ((Ψ₀ x).1 + (Φ (wToX ⟨w, hw_vert⟩)).1)
          calc (Φ x).1 + (Ψ₀ x).1
              = ((Φ x).1 + (Ψ₀ x).1) + ((Φ (wToX ⟨w, hw_vert⟩)).1 + (Φ (wToX ⟨w, hw_vert⟩)).1) := by
                rw [RectChain.add_self, add_zero]
            _ = ((Φ x).1 + (Φ (wToX ⟨w, hw_vert⟩)).1) + ((Ψ₀ x).1 + (Φ (wToX ⟨w, hw_vert⟩)).1) := by abel
        have htri : (((Φ x).1 - (Ψ₀ x).1).mass g hg).toReal ≤
            (((Φ x).1 - (Φ (wToX ⟨w, hw_vert⟩)).1).mass g hg).toReal +
            (((Ψ₀ x).1 - (φ_vert ⟨w, hw_vert⟩).1).mass g hg).toReal := by
          rw [hEq]
          have hle := RectChain.mass_add_le g hg
            ((Φ x).1 - (Φ (wToX ⟨w, hw_vert⟩)).1)
            ((Ψ₀ x).1 - (φ_vert ⟨w, hw_vert⟩).1)
          have hto := ENNReal.toReal_mono
            (ENNReal.add_ne_top.2 ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hle
          rwa [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto
        linarith
      have hflat := ENNReal.toReal_mono (RectChain.mass_ne_top g hg _)
        (Mod2Cycle.flatDist_le_mass_sub g hg (Φ x) (Ψ₀ x))
      linarith
    exact hHomN L X ⟨Φ, hΦ.continuous⟩ ⟨Ψ₀, hΨ₀_cont⟩ hclose
  -- **Final mass bounds for `Ψ`:**
  refine ⟨Ψ, hΨ_mc, hhom_Φ0.trans hhom_01, fun x => ?_, fun x ⟨W, hWK, hFxW⟩ => ?_⟩
  · -- Pick cell `α ∈ Z.cells` containing `x.1` and vertex `v_Z` of `α`; compare `Ψ x` to `Ψ_raw 1 x'`!
    have hxZ : x.1 ∈ Z.carrier := hZ_car.symm ▸ x.2
    rcases mem_iUnion₂.1 hxZ with ⟨α, hαZ, hxα⟩
    obtain ⟨v_Z, hvZ_vert, hvZ_face, _⟩ := Z.exists_vertex_near hαZ hxα
    let c1 : Fin (2 * L_Z + 1) := ⟨2 * L_Z, by omega⟩
    let γ : Fin (N + 1) → Fin (2 * L_Z + 1) := Fin.snoc α c1
    let w : Fin (N + 1) → Fin (2 * L_Z + 1) := Fin.snoc v_Z c1
    have hγP : γ ∈ P.cells := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have : (fun i : Fin N => γ i.castSucc) = α := funext fun i => by simp [γ]
      rwa [this]⟩
    have hw_face : IsCubeFace w γ := fun j => Fin.lastCases (Or.inl (by simp [w, γ]))
      (fun i => by
        have hw_i : w i.castSucc = v_Z i := by simp [w]
        have hγ_i : γ i.castSucc = α i := by simp [γ]
        rw [hw_i, hγ_i]; exact hvZ_face i) j
    have hw_vert : w ∈ P.vertices := Finset.mem_filter.2 ⟨P.face_closed hγP hw_face,
      fun j => Fin.lastCases (by simp [w, c1])
        (fun i => by simpa [w] using (Finset.mem_filter.1 hvZ_vert).2 i) j⟩
    have h1x_mem : (Z.prodIntervalFromProd (1, toZ x)).1 ∈ cubeCell γ := fun j =>
      Fin.lastCases (by
        simp only [CubicalComplex.prodIntervalFromProd, ContinuousMap.coe_mk, Fin.snoc_last, γ, c1,
          coordCell, Nat.mul_mod_right, ↓reduceIte, mem_singleton_iff]
        change (1 : ℝ) = ((2 * L_Z / 2 : ℕ) : ℝ) / (L_Z : ℝ)
        have hdiv : 2 * L_Z / 2 = L_Z := by omega
        rw [hdiv, div_self hLZ_pos.ne'])
        (fun i => by simpa [CubicalComplex.prodIntervalFromProd, γ, toZ] using hxα i) j
    have hw_mem : CubicalComplex.vertexPoint L_Z w ∈ cubeCell γ :=
      CubicalComplex.cubeCell_subset_of_isCubeFace Z.pos hw_face
        (CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 hw_vert).2)
    have hw_car : CubicalComplex.vertexPoint L_Z w ∈ P.carrier := mem_iUnion₂.2 ⟨γ, hγP, hw_mem⟩
    have hH_w : H ⟨CubicalComplex.vertexPoint L_Z w, hw_car⟩ = φ_vert ⟨w, hw_vert⟩ :=
      hH_vert ⟨w, hw_vert⟩ hw_car
    have hosc_H : (((Ψ x).1 - (φ_vert ⟨w, hw_vert⟩).1).mass g hg).toReal ≤ C₀ * ν := by
      rw [← hH_w]
      exact hH_osc γ hγP (Z.prodIntervalFromProd (1, toZ x)) ⟨CubicalComplex.vertexPoint L_Z w, hw_car⟩
        h1x_mem hw_mem
    obtain ⟨β, hβY, hα_sub⟩ := Y.subdivide_cell_subset hk₂' hαZ
    have hosc_Φ : (((Φ (wToX ⟨w, hw_vert⟩)).1 - (Φ x).1).mass g hg).toReal ≤ η :=
      hY_osc β hβY (wToX ⟨w, hw_vert⟩) x
        (hα_sub fun i => by simpa [wToX, γ, CubicalComplex.vertexPoint] using hw_mem i.castSucc) (hα_sub hxα)
    have h1 := mod2Cycle_mass_le_add_diff (g := g) (hg := hg) (Ψ x) (φ_vert ⟨w, hw_vert⟩)
    have h2 := mod2Cycle_mass_le_add_diff (g := g) (hg := hg) (Φ (wToX ⟨w, hw_vert⟩)) (Φ x)
    have hosc_H' : ((Ψ x - φ_vert ⟨w, hw_vert⟩).mass g hg).toReal ≤ C₀ * ν := hosc_H
    have hosc_Φ' : ((Φ (wToX ⟨w, hw_vert⟩) - Φ x).mass g hg).toReal ≤ η := hosc_Φ
    have h3 := hΨ_raw_mass (wToT ⟨w, hw_vert⟩) (wToX ⟨w, hw_vert⟩)
    have hsum_nn : 0 ≤ ∑ v ∈ S.attach.filter (fun v => 0 < θ_v v.1 (wToX ⟨w, hw_vert⟩).1),
        if idx_v v (wToT ⟨w, hw_vert⟩) (wToX ⟨w, hw_vert⟩).1 = ⟨q_v v, Nat.lt_succ_self _⟩ then eps_bar else 0 :=
      Finset.sum_nonneg fun v _ => by split_ifs; exact heps_pos.le; exact le_rfl
    dsimp only [φ_vert, ϱ'] at h1 h3 hosc_H' hϱ'_le_ϱ
    linarith
  · -- When `∃ W ∈ K, pittsDist (|Φ x|) W ≤ r`: the nearest vertex `v₀` of `β` containing `x'` is active with `θ_{v₀}(x') = 1`!
    have hxZ : x.1 ∈ Z.carrier := hZ_car.symm ▸ x.2
    rcases mem_iUnion₂.1 hxZ with ⟨α, hαZ, hxα⟩
    obtain ⟨v_Z, hvZ_vert, hvZ_face, _⟩ := Z.exists_vertex_near hαZ hxα
    let c1 : Fin (2 * L_Z + 1) := ⟨2 * L_Z, by omega⟩
    let γ : Fin (N + 1) → Fin (2 * L_Z + 1) := Fin.snoc α c1
    let w : Fin (N + 1) → Fin (2 * L_Z + 1) := Fin.snoc v_Z c1
    have hγP : γ ∈ P.cells := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have : (fun i : Fin N => γ i.castSucc) = α := funext fun i => by simp [γ]
      rwa [this]⟩
    have hw_face : IsCubeFace w γ := fun j => Fin.lastCases (Or.inl (by simp [w, γ]))
      (fun i => by
        have hw_i : w i.castSucc = v_Z i := by simp [w]
        have hγ_i : γ i.castSucc = α i := by simp [γ]
        rw [hw_i, hγ_i]; exact hvZ_face i) j
    have hw_vert : w ∈ P.vertices := Finset.mem_filter.2 ⟨P.face_closed hγP hw_face,
      fun j => Fin.lastCases (by simp [w, c1])
        (fun i => by simpa [w] using (Finset.mem_filter.1 hvZ_vert).2 i) j⟩
    have h1x_mem : (Z.prodIntervalFromProd (1, toZ x)).1 ∈ cubeCell γ := fun j =>
      Fin.lastCases (by
        simp only [CubicalComplex.prodIntervalFromProd, ContinuousMap.coe_mk, Fin.snoc_last, γ, c1,
          coordCell, Nat.mul_mod_right, ↓reduceIte, mem_singleton_iff]
        change (1 : ℝ) = ((2 * L_Z / 2 : ℕ) : ℝ) / (L_Z : ℝ)
        have hdiv : 2 * L_Z / 2 = L_Z := by omega
        rw [hdiv, div_self hLZ_pos.ne'])
        (fun i => by simpa [CubicalComplex.prodIntervalFromProd, γ, toZ] using hxα i) j
    have hw_mem : CubicalComplex.vertexPoint L_Z w ∈ cubeCell γ :=
      CubicalComplex.cubeCell_subset_of_isCubeFace Z.pos hw_face
        (CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 hw_vert).2)
    have hw_car : CubicalComplex.vertexPoint L_Z w ∈ P.carrier := mem_iUnion₂.2 ⟨γ, hγP, hw_mem⟩
    have hH_w : H ⟨CubicalComplex.vertexPoint L_Z w, hw_car⟩ = φ_vert ⟨w, hw_vert⟩ :=
      hH_vert ⟨w, hw_vert⟩ hw_car
    have hosc_H : (((Ψ x).1 - (φ_vert ⟨w, hw_vert⟩).1).mass g hg).toReal ≤ C₀ * ν := by
      rw [← hH_w]
      exact hH_osc γ hγP (Z.prodIntervalFromProd (1, toZ x)) ⟨CubicalComplex.vertexPoint L_Z w, hw_car⟩
        h1x_mem hw_mem
    have hT1 : wToT ⟨w, hw_vert⟩ = 1 := Subtype.ext (by
      change (((w (Fin.last N)).1 / 2 : ℕ) : ℝ) / (L_Z : ℝ) = (1 : ℝ)
      simp only [w, c1, Fin.snoc_last]
      have hdiv : 2 * L_Z / 2 = L_Z := by omega
      rw [hdiv, div_self hLZ_pos.ne'])
    let x' : X.carrier := wToX ⟨w, hw_vert⟩
    obtain ⟨β, hβY, hα_sub⟩ := Y.subdivide_cell_subset hk₂' hαZ
    have hx'β : x'.1 ∈ cubeCell β := hα_sub fun i => by
      simpa [x', wToX, γ, CubicalComplex.vertexPoint] using hw_mem i.castSucc
    have hxβ : x.1 ∈ cubeCell β := hα_sub hxα
    have hosc_Φ : (((Φ x').1 - (Φ x).1).mass g hg).toReal ≤ η := hY_osc β hβY x' x hx'β hxβ
    -- Pick nearest vertex `v₀ ∈ Y.vertices` of `β` to `x'`: `dist x' v₀ ≤ 1 / (2 L_Y)` so `θ_{v₀} x' = 1`!
    obtain ⟨v₀, hv₀_Y, hv₀_face, hv₀_dist⟩ := Y.exists_vertex_near hβY hx'β
    have hv₀_β : CubicalComplex.vertexPoint L_Y v₀ ∈ cubeCell β :=
      CubicalComplex.cubeCell_subset_of_isCubeFace Y.pos hv₀_face
        (CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 hv₀_Y).2)
    have hosc_v₀ : (((Φ ⟨CubicalComplex.vertexPoint L_Y v₀, hv_mem_X v₀ hv₀_Y⟩).1 - (Φ x).1).mass g hg).toReal ≤ η :=
      hY_osc β hβY ⟨CubicalComplex.vertexPoint L_Y v₀, hv_mem_X v₀ hv₀_Y⟩ x hv₀_β hxβ
    have hv₀_S : v₀ ∈ S := by
      refine Finset.mem_filter.2 ⟨hv₀_Y, hv₀_Y, W, hWK, ?_⟩
      have htri : pittsDist ((Φ ⟨CubicalComplex.vertexPoint L_Y v₀, hv_mem_X v₀ hv₀_Y⟩).varifold g hg) W ≤
          pittsDist ((Φ ⟨CubicalComplex.vertexPoint L_Y v₀, hv_mem_X v₀ hv₀_Y⟩).varifold g hg) ((Φ x).varifold g hg) +
          pittsDist ((Φ x).varifold g hg) W :=
        pittsDist_triangle
          ((Φ ⟨CubicalComplex.vertexPoint L_Y v₀, hv_mem_X v₀ hv₀_Y⟩).1.varifold_univ_ne_top g hg)
          ((Φ x).1.varifold_univ_ne_top g hg) (hK_m W hWK).1
      have h5 := Mod2Cycle.pittsDist_varifold_le_mass_sub g hg
        (Φ ⟨CubicalComplex.vertexPoint L_Y v₀, hv_mem_X v₀ hv₀_Y⟩) (Φ x)
      linarith
    have hθ_v₀ : θ_v v₀ x'.1 = 1 := hθ_one v₀ x'.1 hv₀_dist
    have hv₀_filt : (⟨v₀, hv₀_S⟩ : S) ∈ S.attach.filter (fun v => 0 < θ_v v.1 x'.1) :=
      Finset.mem_filter.2 ⟨Finset.mem_attach S ⟨v₀, hv₀_S⟩, by rw [hθ_v₀]; exact one_pos⟩
    have hsum_ge : eps_bar ≤ ∑ v ∈ S.attach.filter (fun v => 0 < θ_v v.1 x'.1),
        if idx_v v 1 x'.1 = ⟨q_v v, Nat.lt_succ_self _⟩ then eps_bar else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun v : S => if idx_v v 1 x'.1 = ⟨q_v v, Nat.lt_succ_self _⟩ then eps_bar else 0)
        (fun v _ => by split_ifs; exact heps_pos.le; exact le_rfl) hv₀_filt
      rwa [hidx_end_of_one ⟨v₀, hv₀_S⟩ x'.1 hθ_v₀, if_pos rfl] at hsingle
    have h1 := mod2Cycle_mass_le_add_diff (g := g) (hg := hg) (Ψ x) (φ_vert ⟨w, hw_vert⟩)
    have h2 := mod2Cycle_mass_le_add_diff (g := g) (hg := hg) (Φ x') (Φ x)
    have hosc_H' : ((Ψ x - φ_vert ⟨w, hw_vert⟩).mass g hg).toReal ≤ C₀ * ν := hosc_H
    have hosc_Φ' : ((Φ x' - Φ x).mass g hg).toReal ≤ η := hosc_Φ
    have h3 := hΨ_raw_mass 1 x'
    have hφ_eq : φ_vert ⟨w, hw_vert⟩ = Ψ_raw 1 x' := by
      dsimp only [φ_vert, x']; rw [hT1]
    rw [hφ_eq] at h1 hosc_H'
    dsimp only [ϱ', κ] at hϱ'_le_κ ⊢
    linarith

end MinimalEquidistribution
