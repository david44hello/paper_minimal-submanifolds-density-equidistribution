/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.Probe
public import DistinctAreas.Tensor.Estimates

/-!
# Spaces of smooth objects with coordinate expressions

Tensors and functions on a closed manifold are treated at the same time: an object `s` has a smooth
coordinate expression `rep s p` in the chart at every point `p`, linear in `s`, with a linear
change-of-chart law. We show that the `C^∞` topology comes from an increasing sequence of seminorms,
that it is second countable, that random series exist, and that a fast subsequence of a convergent
sequence lies on a smooth path.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n} {S F : Type} [AddCommGroup S] [Module ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The set of points of the chart at `p` that lie in the chart at `q`, in coordinates. -/
def overlap (p q : M) : Set (Eu n) :=
  (chartAt (Eu n) p).target ∩ (chartAt (Eu n) p).symm ⁻¹' (chartAt (Eu n) q).source

/-- The transition map from the chart at `p` to the chart at `q`. -/
noncomputable def transition (p q : M) (y : Eu n) : Eu n :=
  chartAt (Eu n) q ((chartAt (Eu n) p).symm y)

/-- `rep s p` is the coordinate expression of the object `s` in the chart at `p`. It is linear in
`s`, it determines `s`, it is smooth, it obeys a linear change-of-chart law, and a series of objects
with smooth sums in all charts has a sum. -/
structure IsRep (rep : S → M → Eu n → F) : Prop where
  add : ∀ s t p y, rep (s + t) p y = rep s p y + rep t p y
  smul : ∀ (c : ℝ) s p y, rep (c • s) p y = c • rep s p y
  ext : ∀ s t, (∀ p, ∀ y ∈ (chartAt (Eu n) p).target, rep s p y = rep t p y) → s = t
  smooth : ∀ s p, ContDiffOn ℝ ∞ (rep s p) (chartAt (Eu n) p).target
  change : ∀ p q, ∃ Θ : Eu n → F →L[ℝ] F, ContDiffOn ℝ ∞ Θ (overlap p q) ∧
    ∀ s, ∀ y ∈ overlap p q, rep s p y = Θ y (rep s q (transition p q y))
  sum : ∀ (a : ℕ → ℝ → ℝ) (κ : ℕ → S),
    (∀ t p, ∀ y ∈ (chartAt (Eu n) p).target, Summable fun j => a j t • rep (κ j) p y) →
    (∀ p, ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => ∑' j, a j z.1 • rep (κ j) p z.2)
      (univ ×ˢ (chartAt (Eu n) p).target)) →
    ∃ γ : ℝ → S, ∀ t p, ∀ y ∈ (chartAt (Eu n) p).target,
      rep (γ t) p y = ∑' j, a j t • rep (κ j) p y

/-- A path of objects whose coordinate expressions are smooth in the time and in the point. -/
def IsRepPath (rep : S → M → Eu n → F) (γ : ℝ → S) : Prop :=
  ∀ p, ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => rep (γ z.1) p z.2) (univ ×ˢ (chartAt (Eu n) p).target)

theorem isOpen_overlap (p q : M) : IsOpen (overlap p q) :=
  (chartAt (Eu n) p).isOpen_inter_preimage_symm (chartAt (Eu n) q).open_source

/-- Transition maps are smooth. -/
theorem contDiffOn_transition (p q : M) : ContDiffOn ℝ ∞ (transition p q) (overlap p q) := by
  have h1 := contDiffOn_ext_coord_change (I := 𝓡 n) (n := ∞) (𝕜 := ℝ) q p
  refine (h1.congr fun y _ => ?_).mono fun y hy => ?_
  · simp [transition, mfld_simps]
  · simpa [overlap, mfld_simps] using hy

/-- Finitely many compact coordinate balls cover `M` with their interiors. -/
theorem exists_cover (M : ClosedManifold n) : ∃ (I : Finset M) (K : M → Set (Eu n)),
    (∀ p, IsCompact (K p) ∧ K p ⊆ (chartAt (Eu n) p).target) ∧
    ∀ x : M, ∃ p ∈ I, x ∈ (chartAt (Eu n) p).source ∧ chartAt (Eu n) p x ∈ interior (K p) := by
  have h1 : ∀ p : M, ∃ r > 0, Metric.closedBall (chartAt (Eu n) p p) r ⊆
      (chartAt (Eu n) p).target := fun p =>
    Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt (Eu n) p).open_target.mem_nhds (mem_chart_target (Eu n) p))
  choose r hr hrt using h1
  let O : M → Set M := fun p => (chartAt (Eu n) p).source ∩
    chartAt (Eu n) p ⁻¹' interior (Metric.closedBall (chartAt (Eu n) p p) (r p))
  have hO : ∀ p, IsOpen (O p) := fun p =>
    (chartAt (Eu n) p).isOpen_inter_preimage isOpen_interior
  have hpO : ∀ p, p ∈ O p := fun p => ⟨mem_chart_source _ p,
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (hr p))⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover O hO
    fun p _ => mem_iUnion.2 ⟨p, hpO p⟩
  refine ⟨I, fun p => Metric.closedBall (chartAt (Eu n) p p) (r p),
    fun p => ⟨isCompact_closedBall _ _, hrt p⟩, fun x => ?_⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (hI (mem_univ x))
  exact ⟨p, hp, hx.1, hx.2⟩

/-- Convergence of continuous functions on a compact space in terms of the norm. -/
theorem tendsto_continuousMap_iff {X E α : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] {l : Filter α} {f : α → C(X, E)} {g : C(X, E)} :
    Tendsto f l (𝓝 g) ↔ ∀ ε > 0, ∀ᶠ a in l, ‖f a - g‖ < ε := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with a ha
    refine ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun x => ?_).trans_lt (half_lt_self hε)
    rw [ContinuousMap.sub_apply, ← dist_eq_norm, dist_comm]
    exact (ha x).le
  · intro h ε hε
    filter_upwards [h ε hε] with a ha x
    rw [dist_comm, dist_eq_norm, ← ContinuousMap.sub_apply]
    exact (ContinuousMap.norm_coe_le_norm _ x).trans_lt ha

namespace IsRep

variable {rep : S → M → Eu n → F} (h : IsRep rep)

include h

theorem zero (p : M) (y : Eu n) : rep 0 p y = 0 := by
  have h1 := h.smul 0 0 p y
  simpa using h1

theorem sub (s t : S) (p : M) (y : Eu n) : rep (s - t) p y = rep s p y - rep t p y := by
  have h1 := h.add (s - t) t p y
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

theorem contDiffAt (s : S) {p : M} {y : Eu n} (hy : y ∈ (chartAt (Eu n) p).target) :
    ContDiffAt ℝ ∞ (rep s p) y :=
  (h.smooth s p).contDiffAt ((chartAt (Eu n) p).open_target.mem_nhds hy)

theorem iteratedFDeriv_add (s t : S) {p : M} {y : Eu n} (hy : y ∈ (chartAt (Eu n) p).target)
    (l : ℕ) : iteratedFDeriv ℝ l (rep (s + t) p) y =
      iteratedFDeriv ℝ l (rep s p) y + iteratedFDeriv ℝ l (rep t p) y := by
  have h1 : rep (s + t) p = rep s p + rep t p := funext fun y => h.add s t p y
  rw [h1, iteratedFDeriv_add_apply ((h.contDiffAt s hy).of_le (natCast_le_infty _))
    ((h.contDiffAt t hy).of_le (natCast_le_infty _))]

theorem iteratedFDeriv_smul (c : ℝ) (s : S) {p : M} {y : Eu n}
    (hy : y ∈ (chartAt (Eu n) p).target) (l : ℕ) : iteratedFDeriv ℝ l (rep (c • s) p) y =
      c • iteratedFDeriv ℝ l (rep s p) y := by
  have h1 : rep (c • s) p = c • rep s p := funext fun y => h.smul c s p y
  rw [h1, iteratedFDeriv_const_smul_apply ((h.contDiffAt s hy).of_le (natCast_le_infty _))]

theorem iteratedFDeriv_sub (s t : S) {p : M} {y : Eu n} (hy : y ∈ (chartAt (Eu n) p).target)
    (l : ℕ) : iteratedFDeriv ℝ l (rep (s - t) p) y =
      iteratedFDeriv ℝ l (rep s p) y - iteratedFDeriv ℝ l (rep t p) y := by
  have h1 := h.iteratedFDeriv_add (s - t) t hy l
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

/-- The derivatives of order `l` of the coordinate expression on a compact set, as a linear map
into the continuous functions. -/
noncomputable def jet {K : M → Set (Eu n)} (hK : ∀ p, K p ⊆ (chartAt (Eu n) p).target)
    (i : M × ℕ) : S →ₗ[ℝ] C(K i.1, Eu n [×i.2]→L[ℝ] F) where
  toFun s := ⟨fun y => iteratedFDeriv ℝ i.2 (rep s i.1) y,
    ((ContinuousOn.continuousOn_iteratedFDeriv (h.smooth s i.1) (chartAt (Eu n) i.1).open_target
      (natCast_le_infty _)).mono (hK i.1)).domRestrict⟩
  map_add' s t := by
    ext1 y
    exact h.iteratedFDeriv_add s t (hK _ y.2) _
  map_smul' c s := by
    ext1 y
    exact h.iteratedFDeriv_smul c s (hK _ y.2) _

/-- **Finitely many charts suffice.** On a compact set in any chart the derivatives are bounded by
the derivatives of at most the same order on the compact sets of a finite cover. -/
theorem exists_bound {I : Finset M} {K : M → Set (Eu n)}
    (hI : ∀ x : M, ∃ p ∈ I, x ∈ (chartAt (Eu n) p).source ∧
      chartAt (Eu n) p x ∈ interior (K p))
    (p : M) {L : Set (Eu n)} (hL : IsCompact L) (hLp : L ⊆ (chartAt (Eu n) p).target) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : S) (B : ℝ),
      (∀ q ∈ I, ∀ i ≤ l, ∀ y ∈ K q, ‖iteratedFDeriv ℝ i (rep s q) y‖ ≤ B) →
      ∀ y ∈ L, ‖iteratedFDeriv ℝ l (rep s p) y‖ ≤ C * B := by
  have hloc : ∀ y₀ ∈ L, ∃ N ∈ 𝓝[L] y₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : S) (B : ℝ),
      (∀ q ∈ I, ∀ i ≤ l, ∀ y ∈ K q, ‖iteratedFDeriv ℝ i (rep s q) y‖ ≤ B) →
      ∀ y ∈ N, ‖iteratedFDeriv ℝ l (rep s p) y‖ ≤ C * B := by
    intro y₀ hy₀
    obtain ⟨q, hqI, hq1, hq2⟩ := hI ((chartAt (Eu n) p).symm y₀)
    obtain ⟨Θ, hΘ, hΘs⟩ := h.change p q
    have hyo : y₀ ∈ overlap p q := ⟨hLp hy₀, hq1⟩
    have hmaps : MapsTo (transition p q) (overlap p q) (chartAt (Eu n) q).target :=
      fun y hy => (chartAt (Eu n) q).map_source hy.2
    obtain ⟨C, hC, hCb⟩ := exists_bound_change (isOpen_overlap p q) (chartAt (Eu n) q).open_target
      hΘ (contDiffOn_transition p q) hmaps hyo l
    have hcont : ContinuousAt (transition p q) y₀ :=
      (contDiffOn_transition p q).continuousOn.continuousAt ((isOpen_overlap p q).mem_nhds hyo)
    have hint : ∀ᶠ y in 𝓝 y₀, transition p q y ∈ interior (K q) :=
      hcont.eventually (isOpen_interior.mem_nhds hq2)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hCb.and hint), C, hC, fun s B hB y hy => ?_⟩
    exact hy.1 (rep s p) (rep s q) B (h.smooth s q) (hΘs s)
      fun i hi => hB q hqI i hi _ (interior_subset hy.2)
  choose! N hN C hC hCb using hloc
  obtain ⟨T, hTL, hT⟩ := hL.elim_nhdsWithin_subcover N hN
  refine ⟨∑ y ∈ T, C y, Finset.sum_nonneg fun y hy => hC y (hTL y hy), fun s B hB y hy => ?_⟩
  obtain ⟨y₀, hy₀, hyN⟩ := mem_iUnion₂.1 (hT hy)
  have h1 := hCb y₀ (hTL y₀ hy₀) s B hB y hyN
  rcases le_or_gt 0 B with hB0 | hB0
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ hB0)
    exact Finset.single_le_sum (f := C) (fun y hy => hC y (hTL y hy)) hy₀
  · exfalso
    obtain ⟨q, hqI, hq1, hq2⟩ := hI ((chartAt (Eu n) p).symm y₀)
    exact absurd ((norm_nonneg _).trans (hB q hqI 0 (Nat.zero_le _) _ (interior_subset hq2)))
      (not_le.2 hB0)

/-- Convergence in the `C^∞` topology is uniform convergence of all derivatives of the coordinate
expressions on compact sets. -/
theorem tendsto_iff {α : Type*} {f : α → S} {l : Filter α} {s : S} :
    @Tendsto α S f l (@nhds S (smoothTopology rep) s) ↔
      ∀ (p : M) (j : ℕ), ∀ L ⊆ (chartAt (Eu n) p).target, IsCompact L → ∀ ε > 0,
        ∀ᶠ a in l, ∀ y ∈ L, ‖iteratedFDeriv ℝ j (rep (f a - s) p) y‖ < ε := by
  rw [smoothTopology, nhds_iInf, tendsto_iInf]
  refine forall_congr' fun p => ?_
  rw [nhds_iInf, tendsto_iInf]
  refine forall_congr' fun j => ?_
  rw [nhds_induced, tendsto_comap_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  constructor
  · intro h1 L hL hLc ε hε
    have hc : IsCompact ((↑) ⁻¹' L : Set (chartAt (Eu n) p).target) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hLc (by simpa using hL)
    have h2 := Metric.tendstoUniformlyOn_iff.1 (h1 _ hc) ε hε
    filter_upwards [h2] with a ha y hy
    have h3 := ha ⟨y, hL hy⟩ hy
    rw [dist_comm, dist_eq_norm] at h3
    rw [h.iteratedFDeriv_sub _ _ (hL hy)]
    exact h3
  · intro h1 K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hc : IsCompact ((↑) '' K : Set (Eu n)) := IsCompact.image hK continuous_subtype_val
    have h2 := h1 ((↑) '' K) (by rintro _ ⟨y, -, rfl⟩; exact y.2) hc ε hε
    filter_upwards [h2] with a ha y hy
    have h3 := ha y (mem_image_of_mem _ hy)
    rw [h.iteratedFDeriv_sub _ _ y.2] at h3
    rw [dist_comm, dist_eq_norm]
    exact h3

/-- **The seminorms of the `C^∞` topology.** There is an increasing sequence of seminorms that
defines the topology and bounds all derivatives on all compact subsets of charts, and the space
embeds into a countable product of spaces of continuous functions. -/
theorem exists_seminorms [FiniteDimensional ℝ F] : ∃ Q : ℕ → Seminorm ℝ S, Monotone Q ∧
    (∀ (p : M) (l : ℕ), ∀ L ⊆ (chartAt (Eu n) p).target, IsCompact L →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ∀ y ∈ L, ∀ m, l ≤ m → ‖iteratedFDeriv ℝ l (rep s p) y‖ ≤ C * Q m s) ∧
    @WithSeminorms ℝ S ℕ _ _ _ Q (smoothTopology rep) ∧
    @SecondCountableTopology S (smoothTopology rep) := by
  obtain ⟨I, K, hK, hI⟩ := exists_cover M
  have hcomp : ∀ p, CompactSpace (K p) := fun p => isCompact_iff_compactSpace.1 (hK p).1
  let J := h.jet fun p => (hK p).2
  let q : M × ℕ → Seminorm ℝ S := fun i =>
    (normSeminorm ℝ C(K i.1, Eu n [×i.2]→L[ℝ] F)).comp (J i)
  let T : ℕ → Finset (M × ℕ) := fun m => I ×ˢ Finset.range (m + 1)
  let Q : ℕ → Seminorm ℝ S := fun m => (T m).sup q
  have hq : ∀ (i : M × ℕ) (s : S), ∀ y ∈ K i.1, ‖iteratedFDeriv ℝ i.2 (rep s i.1) y‖ ≤ q i s :=
    fun i s y hy => ContinuousMap.norm_coe_le_norm (J i s) ⟨y, hy⟩
  have hqQ : ∀ m, ∀ i ∈ T m, ∀ s, q i s ≤ Q m s := fun m i hi s => Seminorm.le_def.1
    (Finset.le_sup (f := q) hi) s
  have hmono : Monotone Q := fun m m' hm => Finset.sup_mono
    (Finset.product_subset_product_right (Finset.range_mono (by omega)))
  have hbound : ∀ (p : M) (l : ℕ), ∀ L ⊆ (chartAt (Eu n) p).target, IsCompact L →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ∀ y ∈ L, ∀ m, l ≤ m →
        ‖iteratedFDeriv ℝ l (rep s p) y‖ ≤ C * Q m s := by
    intro p l L hL hLc
    obtain ⟨C, hC, hCb⟩ := h.exists_bound hI p hLc hL l
    refine ⟨C, hC, fun s y hy m hm => hCb s (Q m s) (fun r hr i hi z hz => ?_) y hy⟩
    exact (hq (r, i) s z hz).trans
      (hqQ m (r, i) (Finset.mem_product.2 ⟨hr, Finset.mem_range.2 (by omega)⟩) s)
  have htends : ∀ (l : Filter S) (s : S), Tendsto id l (@nhds S (smoothTopology rep) s) ↔
      ∀ m, ∀ ε > 0, ∀ᶠ a in l, Q m (a - s) < ε := by
    intro l s
    rw [h.tendsto_iff]
    constructor
    · intro h1 m ε hε
      have h2 : ∀ i ∈ T m, ∀ᶠ a in l, q i (a - s) < ε := by
        intro i _
        filter_upwards [h1 i.1 i.2 (K i.1) (hK i.1).2 (hK i.1).1 (ε / 2) (by positivity)] with a ha
        refine lt_of_le_of_lt ?_ (half_lt_self hε)
        exact (ContinuousMap.norm_le _ (by positivity)).2 fun y => (ha y y.2).le
      filter_upwards [(Finset.eventually_all (T m)).2 h2] with a ha
      exact Seminorm.finset_sup_apply_lt hε ha
    · intro h1 p j L hL hLc ε hε
      obtain ⟨C, hC, hCb⟩ := hbound p j L hL hLc
      filter_upwards [h1 j (ε / (C + 1)) (by positivity)] with a ha y hy
      have h2 := hCb (a - s) y hy j le_rfl
      have h3 : (C + 1) * Q j (a - s) < ε := by
        rw [lt_div_iff₀ (by positivity)] at ha
        linarith
      have h4 : 0 ≤ Q j (a - s) := apply_nonneg _ _
      change ‖iteratedFDeriv ℝ j (rep (a - s) p) y‖ < ε
      nlinarith
  refine ⟨Q, hmono, hbound, ?_, ?_⟩
  · let t' : TopologicalSpace S := (SeminormFamily.moduleFilterBasis (𝕜 := ℝ) Q).topology
    have hw : WithSeminorms (𝕜 := ℝ) (E := S) Q := ⟨rfl⟩
    refine @WithSeminorms.mk ℝ S ℕ _ _ _ Q (smoothTopology rep) ?_
    refine TopologicalSpace.ext_nhds fun s => ?_
    refine le_antisymm ?_ ?_
    · have h1 := (htends (@nhds S (smoothTopology rep) s) s).1 tendsto_id
      exact (hw.tendsto_nhds id s).2 h1
    · exact (htends (@nhds S t' s) s).2 ((hw.tendsto_nhds id s).1 tendsto_id)
  · have hfin : ∀ i : ℕ, FiniteDimensional ℝ (Eu n [×i]→L[ℝ] F) := fun i =>
      Module.Finite.of_injective
        (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ)
          (M₁ := fun _ : Fin i => Eu n) (M₂ := F))
        ContinuousMultilinearMap.toMultilinearMap_injective
    have hsc : ∀ i : ℕ, SecondCountableTopology (Eu n [×i]→L[ℝ] F) := fun i =>
      have := FiniteDimensional.proper_real (Eu n [×i]→L[ℝ] F)
      inferInstance
    let Φ : S → ∀ i : I × ℕ, C(K i.1, Eu n [×i.2]→L[ℝ] F) := fun s i => J (i.1, i.2) s
    let := smoothTopology rep
    have hind : Topology.IsInducing Φ := by
      rw [Topology.isInducing_iff_nhds]
      intro s
      refine le_antisymm ?_ ?_
      · rw [← tendsto_iff_comap, tendsto_pi_nhds]
        intro i
        refine tendsto_continuousMap_iff.2 fun ε hε => ?_
        filter_upwards [(htends (𝓝 s) s).1 tendsto_id i.2 ε hε] with a ha
        change ‖J (i.1, i.2) a - J (i.1, i.2) s‖ < ε
        rw [← map_sub]
        exact (hqQ i.2 (i.1, i.2) (Finset.mem_product.2 ⟨i.1.2, Finset.mem_range.2 (by simp)⟩)
          (a - s)).trans_lt ha
      · refine tendsto_id'.1 ((htends _ s).2 fun m ε hε => ?_)
        have h1 : Tendsto Φ (comap Φ (𝓝 (Φ s))) (𝓝 (Φ s)) := tendsto_comap
        rw [tendsto_pi_nhds] at h1
        have h2 : ∀ i ∈ T m, ∀ᶠ a in comap Φ (𝓝 (Φ s)), q i (a - s) < ε := by
          intro i hi
          have h3 := tendsto_continuousMap_iff.1
            (h1 (⟨i.1, (Finset.mem_product.1 hi).1⟩, i.2))
          filter_upwards [h3 ε hε] with a ha
          change ‖J i (a - s)‖ < ε
          rw [map_sub]
          exact ha
        filter_upwards [(Finset.eventually_all (T m)).2 h2] with a ha
        exact Seminorm.finset_sup_apply_lt hε ha
    exact hind.secondCountableTopology

end IsRep

end DistinctAreas
