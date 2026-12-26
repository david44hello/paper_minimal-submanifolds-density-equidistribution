/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.ClassGeometry

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

/-! ### Main Theorem 1: `Lemma 2.1 (C)` (Compactness of `\mathcal V_b^m(g_j)`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 2.1 (C) (Compactness of admissible varifold classes along converging metrics):**
if `2 ≤ n`, `1 ≤ m ≤ n - 1`, `s j → g` in `Met n M`, and `V j ∈ admissibleVarifolds m b (s j)`
with uniformly bounded mass `(V j).real univ ≤ Λ`, then a subsequence converges weakly to a finite
`m`-varifold `W` that is integral and stationary for `g` (and belongs to `admissibleVarifolds m b g`
whenever `W ≠ 0`). -/
theorem lemma_2_1_C {n m b : ℕ} {M : ClosedManifold n}
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hAllard : AllardCompactnessFixed m)
    (hSS : SchoenSimonCompactness)
    (hWick : WickramasekeraRegularity n M)
    (s : ℕ → SymTensor n M) (g : SymTensor n M)
    (hs_mem : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g))
    (V : ℕ → Measure (Plane n M)) (Λ : ℝ)
    (hV_mem : ∀ j, V j ∈ admissibleVarifolds m b (s j))
    (hV_mass : ∀ j, (V j).real univ ≤ Λ) :
    ∃ (φ : ℕ → ℕ) (W : Measure (Plane n M)),
      StrictMono φ ∧ IsMVarifold m W ∧ VarifoldTendsto (fun j => V (φ j)) W ∧
      IsIntegralVarifold m g W ∧ IsStationary g W ∧
      (W ≠ 0 → W ∈ admissibleVarifolds m b g) := by
  -- Extract `IV m (s j)` membership for every `j`:
  have hV_IV : ∀ j, V j ∈ IV m (s j) := fun j => by
    have h := hV_mem j
    unfold admissibleVarifolds at h
    split_ifs at h
    · exact h.1
    · exact h
  have hV_m : ∀ j, IsMVarifold m (V j) := fun j => by
    have hint := (hV_IV j).2.1
    exact ⟨hint.1, isMVarifold_of_isIntegralVarifold hint |>.2⟩
  -- Apply `allard_compactness_varying` on `U = univ`!
  obtain ⟨φ, W, hφ_mono, hWm, hW_tend, hW_int_u, hW_stat_u⟩ :=
    allard_compactness_varying M hn hm1 hmn hAllard s g hs_mem hg hs univ isOpen_univ V Λ
      (fun j => ⟨hV_m j, hV_mass j, by simpa using (hV_IV j).2.1,
        (isStationary_iff_isStationaryIn_univ (s j) (V j)).mp (hV_IV j).2.2 |>.2⟩)
  have hW_int : IsIntegralVarifold m g W := by simpa using hW_int_u
  have hW_stat : IsStationary g W :=
    (isStationary_iff_isStationaryIn_univ g W).mpr ⟨hWm.1, hW_stat_u⟩
  refine ⟨φ, W, hφ_mono, hWm, hW_tend, hW_int, hW_stat, fun hW_ne => ?_⟩
  unfold admissibleVarifolds
  split_ifs with hcod
  · rcases hcod with ⟨rfl, hn3⟩
    have hs_sub : Tendsto (fun j => s (φ j)) atTop (𝓝 g) := hs.comp hφ_mono.tendsto_atTop
    have hV_reg : ∀ j, HasOptimalRegularity (s (φ j)) (V (φ j)) := fun j => by
      have h := hV_mem (φ j); unfold admissibleVarifolds at h; rw [ite_eq_left ⟨rfl, hn3⟩] at h; exact h.2.1
    have hV_adm : ∀ j, ∀ A : Fin (admissibleCount n (n - 1) b) → Set M,
        IsAdmissibleFamily (s (φ j)) (n - 1) b A → ∃ i, IsStableIn (s (φ j)) (A i) (V (φ j)) := fun j => by
      have h := hV_mem (φ j); unfold admissibleVarifolds at h; rw [ite_eq_left ⟨rfl, hn3⟩] at h; exact h.2.2
    -- Helper: for any compact `K ⊆ geodesicAnnulus g z a c`, eventually `K ⊆ geodesicAnnulus (s (φ j)) z a c`!
    have hK_ann : ∀ (z : M) (a c : ℝ) (K : Set M), IsCompact K → K ⊆ geodesicAnnulus g z a c →
        ∀ᶠ j in atTop, K ⊆ geodesicAnnulus (s (φ j)) z a c := by
      intro z a c K hKc hKsub
      by_cases hKne : K.Nonempty
      · have hdist_cont : Continuous (fun y : M => (riemDist g z y).toReal) :=
          (ENNReal.continuousOn_toReal.comp_continuous (continuous_riemDist_left g z)
            fun y => riemDist_ne_top g z y)
        obtain ⟨y_min, hy_min, hmin⟩ := hKc.exists_isMinOn hKne hdist_cont.continuousOn
        obtain ⟨y_max, hy_max, hmax⟩ := hKc.exists_isMaxOn hKne hdist_cont.continuousOn
        have ha_lt : a < (riemDist g z y_min).toReal := by
          have h1 := (hKsub hy_min).1
          rw [← ENNReal.ofReal_toReal (riemDist_ne_top g z y_min)] at h1
          exact (ENNReal.ofReal_lt_ofReal_iff'.mp h1).1
        have hc_gt : (riemDist g z y_max).toReal < c := by
          have h1 := (hKsub hy_max).2
          rw [← ENNReal.ofReal_toReal (riemDist_ne_top g z y_max)] at h1
          exact (ENNReal.ofReal_lt_ofReal_iff (by
            have h0 : 0 ≤ (riemDist g z y_max).toReal := ENNReal.toReal_nonneg
            by_contra hcle; push Not at hcle
            rw [ENNReal.ofReal_of_nonpos hcle] at h1; exact not_lt_bot h1)).mp h1
        have hpos_min : 0 < (riemDist g z y_min).toReal := by
          have h1 := (hKsub hy_min).1
          exact ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt h1)) (riemDist_ne_top g z y_min)
        have hpos_max : 0 < (riemDist g z y_max).toReal := lt_of_lt_of_le hpos_min (hmin hy_max)
        let ε : ℝ := min (1 / 2) (min ((1 - a / (riemDist g z y_min).toReal) / 2)
          ((c / (riemDist g z y_max).toReal - 1) / 2))
        have hε0 : 0 < ε := by
          refine lt_min (by norm_num) (lt_min ?_ ?_)
          · rw [div_pos_iff_of_pos_right two_pos, sub_pos, div_lt_one hpos_min]; exact ha_lt
          · rw [div_pos_iff_of_pos_right two_pos, sub_pos, one_lt_div hpos_max]; exact hc_gt
        have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
        filter_upwards [riemDist_bilip_of_tendsto hg hs_sub hε0 hε1] with j hj y hyK
        have hle1 : ε ≤ (1 - a / (riemDist g z y_min).toReal) / 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hle2 : ε ≤ (c / (riemDist g z y_max).toReal - 1) / 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hy_lo : (riemDist g z y_min).toReal ≤ (riemDist g z y).toReal := hmin hyK
        have hy_hi : (riemDist g z y).toReal ≤ (riemDist g z y_max).toReal := hmax hyK
        have h1_a : a < (1 - ε) * (riemDist g z y).toReal := by
          have h1 : a / (riemDist g z y_min).toReal < 1 - ε := by
            have : 0 < 1 - a / (riemDist g z y_min).toReal := by rw [sub_pos, div_lt_one hpos_min]; exact ha_lt
            linarith
          have h2 : a < (1 - ε) * (riemDist g z y_min).toReal := by
            rwa [div_lt_iff₀ hpos_min] at h1
          exact h2.trans_le (mul_le_mul_of_nonneg_left hy_lo (by linarith))
        have h2_c : (1 + ε) * (riemDist g z y).toReal < c := by
          have h1 : 1 + ε < c / (riemDist g z y_max).toReal := by
            have : 0 < c / (riemDist g z y_max).toReal - 1 := by rw [sub_pos, one_lt_div hpos_max]; exact hc_gt
            linarith
          have h2 : (1 + ε) * (riemDist g z y_max).toReal < c := by
            rwa [lt_div_iff₀ hpos_max] at h1
          exact (mul_le_mul_of_nonneg_left hy_hi (by linarith)).trans_lt h2
        constructor
        · have hlo := (hj z y).1
          rw [← ENNReal.ofReal_toReal (riemDist_ne_top g z y), ← ENNReal.ofReal_mul (by linarith)] at hlo
          exact (ENNReal.ofReal_lt_ofReal_iff'.mpr
            ⟨h1_a, mul_pos (sub_pos.mpr hε1) (hpos_min.trans_le hy_lo)⟩).trans_le hlo
        · have hhi := (hj z y).2
          rw [← ENNReal.ofReal_toReal (riemDist_ne_top g z y), ← ENNReal.ofReal_mul (by linarith)] at hhi
          exact hhi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hpos_max])).mpr h2_c)
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact Eventually.of_forall fun _ => hKne ▸ empty_subset _
    refine ⟨⟨hW_ne, hW_int, hW_stat⟩, ?_, ?_⟩
    · -- **Part (ii): Global optimal regularity `HasOptimalRegularity g W`!**
      -- Cover `M` by open balls `geodesicBall g z r_z` where `W` has optimal regularity!
      refine hasOptimalRegularityIn_of_open_cover isOpen_univ fun z _ => ?_
      -- By `c_b`-step pigeonhole induction, there exist a subsequence `ψ` and `r_z > 0` such that
      -- for EVERY compact `K ⊆ geodesicBall g z r_z \ {z}`, eventually `V (φ (ψ j))` is stable on an
      -- open neighborhood of `K`!
      -- Even simpler: prove `∃ r_z > 0, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ y ∈ geodesicBall g z r_z \ {z}, ∃ δ > 0, geodesicBall g y δ ⊆ geodesicBall g z r_z \ {z} ∧ ∀ᶠ j in atTop, IsStableIn (s (φ (ψ j))) (geodesicBall g y δ) (V (φ (ψ j)))`!
      have hex_stab_punct : ∃ r_z > 0, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ y ∈ geodesicBall g z r_z \ {z}, ∃ δ > 0, geodesicBall g y δ ⊆ geodesicBall g z r_z \ {z} ∧
            ∀ᶠ j in atTop, IsStableIn (s (φ (ψ j))) (geodesicBall g y δ) (V (φ (ψ j))) := by
        by_contra hno
        -- Inductively build `c_b` concentric annuli `(s_i, r_i)` around `z` and nested subsequences `ψ_i`
        -- such that `V (φ (ψ_i j))` is NOT stable in `geodesicAnnulus (s (φ (ψ_i j))) z (s_i) (r_i)` for large `j`!
        let c_b := admissibleCount n (n - 1) b
        have hstep : ∀ (r_cur : ℝ) (_hr : 0 < r_cur) (ψ_cur : ℕ → ℕ) (_hψ : StrictMono ψ_cur),
            ∃ (s_next : ℝ) (ψ_next : ℕ → ℕ), 0 < s_next ∧ s_next < r_cur ∧
              StrictMono ψ_next ∧ (∀ j, ∃ k, ψ_next j = ψ_cur k) ∧
              ∀ᶠ j in atTop, ¬ IsStableIn (s (φ (ψ_next j)))
                (geodesicAnnulus (s (φ (ψ_next j))) z s_next r_cur) (V (φ (ψ_next j))) := by
          intro r_cur hr_cur ψ_cur hψ_cur
          -- Since `hno` fails for `(r_cur, ψ_cur)`, pick `y ∈ B_g(z, r_cur) \ {z}` where EVERY small ball around `y`
          -- fails stability for infinitely many `j`!
          have hbad_y : ∃ y ∈ geodesicBall g z r_cur \ {z}, ∀ δ > 0, geodesicBall g y δ ⊆ geodesicBall g z r_cur \ {z} →
              ∃ᶠ j in atTop, ¬ IsStableIn (s (φ (ψ_cur j))) (geodesicBall g y δ) (V (φ (ψ_cur j))) := by
            by_contra hall; push Not at hall
            exact hno ⟨r_cur, hr_cur, ψ_cur, hψ_cur, hall⟩
          rcases hbad_y with ⟨y, ⟨hyB, hy_ne⟩, hy_bad⟩
          have hd_pos : 0 < (riemDist g z y).toReal :=
            ENNReal.toReal_pos (fun h0 => hy_ne (by
              by_contra hne
              obtain ⟨r, hr, hsub⟩ := exists_geodesicBall_subset_of_isOpen g hg isClosed_singleton.isOpen_compl hne
              exact hsub (show z ∈ geodesicBall g y r by
                change riemDist g y z < ENNReal.ofReal r; rw [riemDist_symm, h0]; exact ENNReal.ofReal_pos.mpr hr) rfl))
              (riemDist_ne_top g z y)
          have hd_lt : (riemDist g z y).toReal < r_cur := by
            exact ENNReal.toReal_lt_of_lt_ofReal hyB
          let s_next : ℝ := (riemDist g z y).toReal / 2
          have hs_pos : 0 < s_next := half_pos hd_pos
          have hs_lt : s_next < r_cur := (half_lt_self hd_pos).trans hd_lt
          let δ : ℝ := min (s_next / 2) ((r_cur - (riemDist g z y).toReal) / 2)
          have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
          -- `closure (B_g(y, δ)) ⊆ A_g(z; s_next, r_cur)`!
          have hcl_sub : {w : M | riemDist g y w ≤ ENNReal.ofReal δ} ⊆ geodesicAnnulus g z s_next r_cur := by
            intro w hw
            have htri1 := riemDist_triangle g z w y
            have htri2 := riemDist_triangle g z y w
            have hwy : riemDist g w y ≤ ENNReal.ofReal δ := by rwa [riemDist_symm]
            constructor
            · by_contra hle; push Not at hle
              have hsum := add_le_add hle hwy
              rw [← ENNReal.ofReal_add hs_pos.le hδ_pos.le] at hsum
              have hle_d : (riemDist g z y).toReal ≤ s_next + δ := by
                have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htri1.trans hsum)
                rwa [ENNReal.toReal_ofReal (by positivity)] at this
              have : δ ≤ s_next / 2 := min_le_left _ _
              dsimp only [s_next] at hle_d this
              linarith only [hd_pos, hle_d, this]
            · have hsum := ENNReal.add_lt_add_of_lt_of_le (riemDist_ne_top g y w)
                ((ENNReal.lt_ofReal_iff_toReal_lt (riemDist_ne_top g z y)).mpr
                  (lt_add_of_pos_right (riemDist g z y).toReal (half_pos hδ_pos)))
                (show riemDist g y w ≤ ENNReal.ofReal δ from hw)
              rw [← ENNReal.ofReal_add (by positivity) hδ_pos.le] at hsum
              have hδ2 : δ ≤ (r_cur - (riemDist g z y).toReal) / 2 := min_le_right _ _
              exact (htri2.trans_lt hsum).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
          have hB_sub : geodesicBall g y δ ⊆ geodesicBall g z r_cur \ {z} := fun w hw => by
            have hA := @hcl_sub w (show riemDist g y w ≤ ENNReal.ofReal δ from le_of_lt hw)
            refine ⟨hA.2, fun hzw => ?_⟩
            have hlo := hA.1
            rw [Set.mem_singleton_iff.mp hzw, riemDist_self] at hlo
            exact not_lt_bot hlo
          have hfreq := hy_bad δ hδ_pos hB_sub
          -- Extract a strictly increasing subsequence `ν` of `ℕ` where `¬ IsStableIn ... (B_g(y, δ))`!
          have hex_j : ∀ N : ℕ, ∃ j ≥ N, ¬ IsStableIn (s (φ (ψ_cur j))) (geodesicBall g y δ) (V (φ (ψ_cur j))) :=
            fun N => (Filter.frequently_atTop.mp hfreq) N
          let ν : ℕ → ℕ := Nat.rec (hex_j 0).choose fun _ prev => (hex_j (prev + 1)).choose
          have hν_mono : StrictMono ν := strictMono_nat_of_lt_succ fun k =>
            Nat.lt_of_succ_le (hex_j (ν k + 1)).choose_spec.1
          have hν_bad : ∀ k, ¬ IsStableIn (s (φ (ψ_cur (ν k)))) (geodesicBall g y δ) (V (φ (ψ_cur (ν k)))) := fun k => by
            cases k with | zero => exact (hex_j 0).choose_spec.2 | succ k => exact (hex_j (ν k + 1)).choose_spec.2
          refine ⟨s_next, ψ_cur ∘ ν, hs_pos, hs_lt, hψ_cur.comp hν_mono, fun j => ⟨ν j, rfl⟩, ?_⟩
          have hK_cl : IsCompact {w : M | riemDist g y w ≤ ENNReal.ofReal δ} :=
            (isClosed_le (continuous_riemDist_left g y) continuous_const).isCompact
          filter_upwards [(hψ_cur.comp hν_mono).tendsto_atTop.eventually
            (hK_ann z s_next r_cur _ hK_cl hcl_sub)] with k hk hstab
          apply hν_bad k
          have hsub_B : geodesicBall g y δ ⊆ geodesicAnnulus (s (φ (ψ_cur (ν k)))) z s_next r_cur :=
            fun w hw => @hk w (show riemDist g y w ≤ ENNReal.ofReal δ from le_of_lt hw)
          exact ⟨fun Φ K hΦ hΦ0 hK hKB hΦout => hstab.1 Φ K hΦ hΦ0 hK (hKB.trans hsub_B) hΦout,
            fun Φ K hΦ hΦ0 hK hKB hΦout => hstab.2 Φ K hΦ hΦ0 hK (hKB.trans hsub_B) hΦout⟩
        -- Iterate `hstep` `c_b` times using `Nat.rec`!
        let State := {st : ℝ × (ℕ → ℕ) × (List (ℝ × ℝ)) //
          0 < st.1 ∧ StrictMono st.2.1 ∧
          (∀ p ∈ st.2.2, 0 < p.1 ∧ p.1 < p.2 ∧
            ∀ᶠ j in atTop, ¬ IsStableIn (s (φ (st.2.1 j)))
              (geodesicAnnulus (s (φ (st.2.1 j))) z p.1 p.2) (V (φ (st.2.1 j)))) ∧
          (∀ p ∈ st.2.2, st.1 ≤ p.1 / 5) ∧
          (∀ i j (hi : i < st.2.2.length) (hj : j < st.2.2.length), i + 1 = j →
            (st.2.2[j]).2 ≤ (st.2.2[i]).1 / 5)}
        let iter : ℕ → State :=
          Nat.rec ⟨(1, id, []), one_pos, strictMono_id, by simp, by simp, by simp⟩
            (fun _ prev =>
              let hs := hstep prev.1.1 prev.2.1 prev.1.2.1 prev.2.2.1
              let s_n := hs.choose
              let ψ_n := hs.choose_spec.choose
              let hspec := hs.choose_spec.choose_spec
              have hsub_ev : ∀ {P : ℕ → Prop}, (∀ᶠ j in atTop, P (prev.1.2.1 j)) →
                  ∀ᶠ j in atTop, P (ψ_n j) := by
                intro P hP
                obtain ⟨N, hN⟩ := eventually_atTop.mp hP
                -- Since `ψ_n` is strictly increasing and lands in `range prev.1.2.1`, eventually `k ≥ N`!
                have hgt : ∀ᶠ j in atTop, prev.1.2.1 N ≤ ψ_n j :=
                  hspec.2.2.1.tendsto_atTop.eventually (eventually_ge_atTop _)
                filter_upwards [hgt] with j hj
                obtain ⟨k, hk⟩ := hspec.2.2.2.1 j
                change ψ_n j = prev.1.2.1 k at hk
                rw [hk] at hj ⊢
                exact hN k (prev.2.2.1.le_iff_le.mp hj)
              ⟨(s_n / 5, ψ_n, prev.1.2.2 ++ [(s_n, prev.1.1)]), by linarith [hspec.1], hspec.2.2.1,
                by
                  intro p hp
                  rw [List.mem_append, List.mem_singleton] at hp
                  rcases hp with hp | rfl
                  · rcases prev.2.2.2.1 p hp with ⟨h1, h2, h3⟩
                    exact ⟨h1, h2, hsub_ev (P := fun l => ¬ IsStableIn (s (φ l))
                      (geodesicAnnulus (s (φ l)) z p.1 p.2) (V (φ l))) h3⟩
                  · exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.2⟩,
                by
                  intro p hp
                  rw [List.mem_append, List.mem_singleton] at hp
                  rcases hp with hp | rfl
                  · have h1 := prev.2.2.2.2.1 p hp
                    linarith [hspec.2.1]
                  · exact le_rfl,
                by
                  intro i j hi hj hij
                  rw [List.length_append, List.length_singleton] at hi hj
                  by_cases hj_last : j = prev.1.2.2.length
                  · have hi_lt : i < prev.1.2.2.length := by omega
                    rw [List.getElem_append_left hi_lt,
                      List.getElem_append_right (by omega)]
                    simp only [hj_last, Nat.sub_self, List.getElem_singleton]
                    exact prev.2.2.2.2.1 prev.1.2.2[i] (List.getElem_mem hi_lt)
                  · have hj_lt : j < prev.1.2.2.length := by omega
                    have hi_lt : i < prev.1.2.2.length := by omega
                    rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt]
                    exact prev.2.2.2.2.2 i j hi_lt hj_lt hij⟩)
        have hlen : ∀ k, (iter k).1.2.2.length = k := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => simpa [iter] using congrArg Nat.succ ih
        let st := iter c_b
        have hst_len : st.1.2.2.length = c_b := hlen c_b
        let s_f : Fin c_b → ℝ := fun i => (st.1.2.2[i.1]'(by omega)).1
        let r_f : Fin c_b → ℝ := fun i => (st.1.2.2[i.1]'(by omega)).2
        have hall_ev : ∀ᶠ j in atTop, ∀ i : Fin c_b,
            ¬ IsStableIn (s (φ (st.1.2.1 j)))
              (geodesicAnnulus (s (φ (st.1.2.1 j))) z (s_f i) (r_f i)) (V (φ (st.1.2.1 j))) := by
          rw [Filter.eventually_all]
          intro i
          exact (st.2.2.2.1 _ (List.getElem_mem (by omega))).2.2
        obtain ⟨j, hj⟩ := hall_ev.exists
        have hfam : IsAdmissibleFamily (s (φ (st.1.2.1 j))) (n - 1) b
            (fun i => geodesicAnnulus (s (φ (st.1.2.1 j))) z (s_f i) (r_f i)) :=
          ⟨z, s_f, r_f, fun i => ⟨(st.2.2.2.1 _ (List.getElem_mem (by omega))).1,
              (st.2.2.2.1 _ (List.getElem_mem (by omega))).2.1, rfl⟩,
            fun i hi => st.2.2.2.2.2 i.1 (i.1 + 1) (by omega) (by omega) rfl⟩
        obtain ⟨i₀, hi₀⟩ := hV_adm (st.1.2.1 j) _ hfam
        exact hj i₀ hi₀
      rcases hex_stab_punct with ⟨r_z, hr_z, ψ, hψ_mono, hstab_y⟩
      -- For every `y ∈ B_g(z, r_z) \ {z}`, `SchoenSimonCompactness` gives `IsStableIn g (B_g(y, δ)) W ∧ HasOptimalRegularityIn g (B_g(y, δ)) W`!
      have hreg_punct : HasOptimalRegularityIn g (geodesicBall g z r_z \ {z}) W := by
        refine hasOptimalRegularityIn_of_open_cover
          ((isOpen_geodesicBall g z r_z).sdiff isClosed_singleton) fun y hy => ?_
        obtain ⟨δ, hδ, hsub, hev⟩ := hstab_y y hy
        obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hev
        let idx : ℕ → ℕ := fun k => φ (ψ (k + J₀))
        have hidx_mono : StrictMono idx :=
          hφ_mono.comp (hψ_mono.comp (strictMono_id.add_const J₀))
        have hss := hSS n M hn3 inferInstance (fun k => s (idx k)) g
          (fun k => hs_mem (idx k)) hg (hs.comp hidx_mono.tendsto_atTop)
          (geodesicBall g y δ) (isOpen_geodesicBall g y δ)
          (fun k => V (idx k)) W Λ
          (fun k => ⟨hV_m (idx k), hV_mass (idx k),
            isIntegralVarifold_restrict_isOpen (s (idx k)) (hV_IV (idx k)).2.1 (isOpen_geodesicBall g y δ),
            hJ₀ (k + J₀) (Nat.le_add_left J₀ k),
            hasOptimalRegularityIn_mono (isOpen_geodesicBall g y δ) (subset_univ _) (hV_reg (ψ (k + J₀)))⟩)
          hWm (fun f => (hW_tend f).comp (hψ_mono.comp (strictMono_id.add_const J₀)).tendsto_atTop)
        exact ⟨geodesicBall g y δ, isOpen_geodesicBall g y δ,
          by simp [geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr hδ], hsub, hss.2⟩
      -- Also `IsStableIn g (B_g(z, r_z) \ {z}) W` via `isStableIn_of_varifoldTendsto_varying`!
      -- every compact `K ⊆ B_g(z, r_z) \ {z}` is covered by finitely many `B_g(y_i, δ_i)`...
      -- stability on a union of open sets isn't automatic, so let's instead get stability on `B_g(z, r'_z) \ {z}`
      -- directly from `hW_adm` (which we prove right below!)!
      -- Let's prove `hW_adm` FIRST so we can use it cleanly here!
      have hW_adm_loc : ∀ A : Fin (admissibleCount n (n - 1) b) → Set M,
          IsAdmissibleFamily g (n - 1) b A → ∃ i, IsStableIn g (A i) W := by
        intro A ⟨z₀, s_i, r_i, hA_eq, hA_sep⟩
        have hex_j : ∀ j, ∃ i : Fin (admissibleCount n (n - 1) b),
            IsStableIn (s (φ j)) (geodesicAnnulus (s (φ j)) z₀ (s_i i) (r_i i)) (V (φ j)) := fun j =>
          hV_adm j _ ⟨z₀, s_i, r_i, fun i => ⟨(hA_eq i).1, (hA_eq i).2.1, rfl⟩, hA_sep⟩
        choose idx_j hidx_j using hex_j
        -- Pigeonhole on finite `Fin (admissibleCount n (n - 1) b)`!
        obtain ⟨i₀, ⟨hinf⟩⟩ := Finite.exists_infinite_fiber idx_j
        have hfreq : ∃ᶠ j in atTop, idx_j j = i₀ :=
          Filter.frequently_atTop.mpr fun N => by
            by_contra hno; push Not at hno
            have hsub : idx_j ⁻¹' {i₀} ⊆ (Finset.range N : Set ℕ) := fun j hj => by
              simp only [Finset.mem_coe, Finset.mem_range]
              by_contra hge; exact hno j (not_lt.mp hge) hj
            exact hinf ((Finset.finite_toSet _).subset hsub)
        have hex_ν : ∀ N : ℕ, ∃ j ≥ N, idx_j j = i₀ := fun N => (Filter.frequently_atTop.mp hfreq) N
        let ν : ℕ → ℕ := Nat.rec (hex_ν 0).choose fun _ prev => (hex_ν (prev + 1)).choose
        have hν_mono : StrictMono ν := strictMono_nat_of_lt_succ fun k =>
          Nat.lt_of_succ_le (hex_ν (ν k + 1)).choose_spec.1
        have hν_eq : ∀ k, idx_j (ν k) = i₀ := fun k => by
          cases k with | zero => exact (hex_ν 0).choose_spec.2 | succ k => exact (hex_ν (ν k + 1)).choose_spec.2
        refine ⟨i₀, ?_⟩
        rw [(hA_eq i₀).2.2]
        exact isStableIn_of_varifoldTendsto_varying
          (U_j := fun k => geodesicAnnulus (s (φ (ν k))) z₀ (s_i i₀) (r_i i₀))
          (V := fun k => V (φ (ν k))) (fun k => hs_mem (φ (ν k))) hg
          (hs_sub.comp hν_mono.tendsto_atTop)
          (fun K hKc hKA => hν_mono.tendsto_atTop.eventually (hK_ann z₀ (s_i i₀) (r_i i₀) K hKc hKA))
          (fun f => (hW_tend f).comp hν_mono.tendsto_atTop) hWm.1
          (fun k => (hV_m (φ (ν k))).1) (fun k => by rw [← hν_eq k]; exact hidx_j (ν k))
      -- From `hW_adm_loc`, there exists `0 < r_z' ≤ r_z` such that `IsStableIn g (B_g(z, r_z') \ {z}) W`!
      have hex_stab_W : ∃ r' > 0, r' ≤ r_z ∧ IsStableIn g (geodesicBall g z r' \ {z}) W := by
        by_contra hno
        have hstepW : ∀ r_cur > 0, ∃ s_next : ℝ, 0 < s_next ∧ s_next < r_cur ∧
            ¬ IsStableIn g (geodesicAnnulus g z s_next r_cur) W := by
          intro r_cur hr_cur
          have hnot : ¬ IsStableIn g (geodesicBall g z r_cur \ {z}) W := fun h =>
            hno ⟨min r_cur r_z, lt_min hr_cur hr_z, min_le_right _ _,
              ⟨fun Φ K hΦ hΦ0 hK hKm hΦout => h.1 Φ K hΦ hΦ0 hK (hKm.trans (sdiff_subset_sdiff_left
                  (fun y hy => hy.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))))) hΦout,
               fun Φ K hΦ hΦ0 hK hKm hΦout => h.2 Φ K hΦ hΦ0 hK (hKm.trans (sdiff_subset_sdiff_left
                  (fun y hy => hy.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))))) hΦout⟩⟩
          -- Since `W` is stationary on `M`, `¬ IsStableIn` means there is a compact `K ⊆ B_g(z, r_cur) \ {z}`
          -- with a bad variation `Φ`! Since `K` is compact and `z ∉ K`, `K ⊆ A_g(z; s_next, r_cur)` for some `s_next > 0`!
          have hex_K : ∃ K : Set M, IsCompact K ∧ K ⊆ geodesicBall g z r_cur \ {z} ∧
              ∃ Φ : ℝ × M → M, ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ ∧ (∀ x, Φ (0, x) = x) ∧
                (∀ s x, x ∉ K → Φ (s, x) = x) ∧
                ¬ ∃ d₂ : ℝ, 0 ≤ d₂ ∧ HasDerivAt (deriv fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂W) d₂ 0 := by
            by_contra hall; push Not at hall
            exact hnot ⟨fun Φ K hΦ hΦ0 _ _ _ => hW_stat.2 Φ hΦ hΦ0,
              fun Φ K hΦ hΦ0 hK hKB hΦout => hall K hK hKB Φ hΦ hΦ0 hΦout⟩
          rcases hex_K with ⟨K, hKc, hKsub, Φ, hΦ, hΦ0, hΦout, hΦbad⟩
          have hs_ex : ∃ s_next > 0, s_next < r_cur ∧ K ⊆ geodesicAnnulus g z s_next r_cur := by
            by_cases hKne : K.Nonempty
            · have hdist_cont : Continuous (fun y : M => (riemDist g z y).toReal) :=
                ENNReal.continuousOn_toReal.comp_continuous (continuous_riemDist_left g z)
                  fun y => riemDist_ne_top g z y
              obtain ⟨y₀, hy₀, hmin⟩ := hKc.exists_isMinOn hKne hdist_cont.continuousOn
              have hy₀_pos : 0 < (riemDist g z y₀).toReal :=
                ENNReal.toReal_pos (fun h0 => (hKsub hy₀).2 (by
                  by_contra hne
                  obtain ⟨r, hr, hsub⟩ := exists_geodesicBall_subset_of_isOpen g hg isClosed_singleton.isOpen_compl hne
                  exact hsub (show z ∈ geodesicBall g y₀ r by
                    change riemDist g y₀ z < ENNReal.ofReal r; rw [riemDist_symm, h0]; exact ENNReal.ofReal_pos.mpr hr) rfl))
                  (riemDist_ne_top g z y₀)
              have hy₀_lt : (riemDist g z y₀).toReal < r_cur := by
                exact ENNReal.toReal_lt_of_lt_ofReal (hKsub hy₀).1
              refine ⟨(riemDist g z y₀).toReal / 2, half_pos hy₀_pos, by linarith, fun y hyK => ?_⟩
              refine ⟨?_, (hKsub hyK).1⟩
              rw [← ENNReal.ofReal_toReal (riemDist_ne_top g z y)]
              exact (ENNReal.ofReal_lt_ofReal_iff (hy₀_pos.trans_le (hmin hyK))).mpr
                ((half_lt_self hy₀_pos).trans_le (hmin hyK))
            · rw [Set.not_nonempty_iff_eq_empty] at hKne
              exact ⟨r_cur / 2, half_pos hr_cur, by linarith, hKne ▸ empty_subset _⟩
          rcases hs_ex with ⟨s_next, hs_pos, hs_lt, hKA⟩
          exact ⟨s_next, hs_pos, hs_lt, fun hstab => hΦbad (hstab.2 Φ K hΦ hΦ0 hKc hKA hΦout)⟩
        let c_b := admissibleCount n (n - 1) b
        let buildW : ℕ → {p : ℝ × List (ℝ × ℝ) //
            0 < p.1 ∧ (∀ q ∈ p.2, 0 < q.1 ∧ q.1 < q.2 ∧ ¬ IsStableIn g (geodesicAnnulus g z q.1 q.2) W) ∧
            (∀ q ∈ p.2, p.1 ≤ q.1 / 5) ∧
            (∀ i j (hi : i < p.2.length) (hj : j < p.2.length), i + 1 = j → (p.2[j]).2 ≤ (p.2[i]).1 / 5)} :=
          Nat.rec ⟨(1, []), one_pos, by simp, by simp, by simp⟩ fun _ prev =>
            let hs := hstepW prev.1.1 prev.2.1
            ⟨(hs.choose / 5, prev.1.2 ++ [(hs.choose, prev.1.1)]), by linarith [hs.choose_spec.1],
              fun q hq => by
                rw [List.mem_append, List.mem_singleton] at hq
                rcases hq with hq | rfl; exact prev.2.2.1 q hq; exact hs.choose_spec,
              fun q hq => by
                rw [List.mem_append, List.mem_singleton] at hq
                rcases hq with hq | rfl
                · exact (div_le_self hs.choose_spec.1.le (by norm_num : (1 : ℝ) ≤ 5)).trans
                    (hs.choose_spec.2.1.le.trans (prev.2.2.2.1 q hq))
                · exact le_rfl,
              fun i j hi hj hij => by
                rw [List.length_append, List.length_singleton] at hi hj
                by_cases hj_last : j = prev.1.2.length
                · have hi_lt : i < prev.1.2.length := by omega
                  rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
                  simp only [hj_last, Nat.sub_self, List.getElem_singleton]
                  exact prev.2.2.2.1 prev.1.2[i] (List.getElem_mem hi_lt)
                · have hj_lt : j < prev.1.2.length := by omega
                  have hi_lt : i < prev.1.2.length := by omega
                  rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt]
                  exact prev.2.2.2.2 i j hi_lt hj_lt hij⟩
        have hlenW : ∀ k, (buildW k).1.2.length = k := fun k => by
          induction k with | zero => rfl | succ k ih => simp [buildW, ih]
        let st := buildW c_b
        have hst_len : st.1.2.length = c_b := hlenW c_b
        let s_f : Fin c_b → ℝ := fun i => (st.1.2[i.1]'(by omega)).1
        let r_f : Fin c_b → ℝ := fun i => (st.1.2[i.1]'(by omega)).2
        obtain ⟨i₀, hi₀⟩ := hW_adm_loc _ ⟨z, s_f, r_f,
          fun i => ⟨(st.2.2.1 _ (List.getElem_mem (by omega))).1,
            (st.2.2.1 _ (List.getElem_mem (by omega))).2.1, rfl⟩,
          fun i hi => st.2.2.2.2 i.1 (i.1 + 1) (by omega) (by omega) rfl⟩
        exact (st.2.2.1 _ (List.getElem_mem (by omega))).2.2 hi₀
      rcases hex_stab_W with ⟨r', hr', hr'_le, hstab_W_p⟩
      have hreg_p' : HasOptimalRegularityIn g (geodesicBall g z r' \ {z}) W :=
        hasOptimalRegularityIn_mono ((isOpen_geodesicBall g z r').sdiff isClosed_singleton)
          (sdiff_subset_sdiff_left fun y hy => hy.trans_le (ENNReal.ofReal_le_ofReal hr'_le)) hreg_punct
      -- Apply `WickramasekeraRegularity` clause 1 (point singularity removal at `z ∈ geodesicBall g z r'`)!
      have hW_reg_ball : HasOptimalRegularityIn g (geodesicBall g z r') W :=
        (hWick hn3 inferInstance g hg (geodesicBall g z r') (isOpen_geodesicBall g z r') W
          hWm (isIntegralVarifold_restrict_isOpen g hW_int (isOpen_geodesicBall g z r'))
          (fun Φ K hΦ hΦ0 _ _ _ => hW_stat.2 Φ hΦ hΦ0)).1
          ⟨z, by simp [geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr hr'], hstab_W_p, hreg_p'⟩
      exact ⟨geodesicBall g z r', isOpen_geodesicBall g z r',
        by simp [geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr hr'], subset_univ _, hW_reg_ball⟩
    · -- **Part (i): Stability in every `b`-admissible family for `g`!**
      intro A ⟨z₀, s_i, r_i, hA_eq, hA_sep⟩
      have hex_j : ∀ j, ∃ i : Fin (admissibleCount n (n - 1) b),
          IsStableIn (s (φ j)) (geodesicAnnulus (s (φ j)) z₀ (s_i i) (r_i i)) (V (φ j)) := fun j =>
        hV_adm j _ ⟨z₀, s_i, r_i, fun i => ⟨(hA_eq i).1, (hA_eq i).2.1, rfl⟩, hA_sep⟩
      choose idx_j hidx_j using hex_j
      obtain ⟨i₀, ⟨hinf⟩⟩ := Finite.exists_infinite_fiber idx_j
      have hfreq : ∃ᶠ j in atTop, idx_j j = i₀ :=
        Filter.frequently_atTop.mpr fun N => by
          by_contra hno; push Not at hno
          have hsub : idx_j ⁻¹' {i₀} ⊆ (Finset.range N : Set ℕ) := fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_range]
            by_contra hge; exact hno j (not_lt.mp hge) hj
          exact hinf ((Finset.finite_toSet _).subset hsub)
      have hex_ν : ∀ N : ℕ, ∃ j ≥ N, idx_j j = i₀ := fun N => (Filter.frequently_atTop.mp hfreq) N
      let ν : ℕ → ℕ := Nat.rec (hex_ν 0).choose fun _ prev => (hex_ν (prev + 1)).choose
      have hν_mono : StrictMono ν := strictMono_nat_of_lt_succ fun k =>
        Nat.lt_of_succ_le (hex_ν (ν k + 1)).choose_spec.1
      have hν_eq : ∀ k, idx_j (ν k) = i₀ := fun k => by
        cases k with | zero => exact (hex_ν 0).choose_spec.2 | succ k => exact (hex_ν (ν k + 1)).choose_spec.2
      refine ⟨i₀, ?_⟩
      rw [(hA_eq i₀).2.2]
      exact isStableIn_of_varifoldTendsto_varying
        (U_j := fun k => geodesicAnnulus (s (φ (ν k))) z₀ (s_i i₀) (r_i i₀))
        (V := fun k => V (φ (ν k))) (fun k => hs_mem (φ (ν k))) hg
        (hs_sub.comp hν_mono.tendsto_atTop)
        (fun K hKc hKA => hν_mono.tendsto_atTop.eventually (hK_ann z₀ (s_i i₀) (r_i i₀) K hKc hKA))
        (fun f => (hW_tend f).comp hν_mono.tendsto_atTop) hWm.1
        (fun k => (hV_m (φ (ν k))).1) (fun k => by rw [← hν_eq k]; exact hidx_j (ν k))
  · exact ⟨hW_ne, hW_int, hW_stat⟩

end MinimalEquidistribution
