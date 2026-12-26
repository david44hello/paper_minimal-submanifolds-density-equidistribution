/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Tensor.Topology
public import DistinctAreas.Analysis.Sard

/-!
# Local models for the critical points of area, and the exceptional sets

A local model describes minimal objects for the metrics in a set of metrics by the zeros of a
gradient in a metric space. It has a compactness property, and along smooth paths of metrics the
zeros are described by critical points of smooth functions of finitely many parameters (Lemma 2.3
of the paper). From countably many local models we form the exceptional sets of Section 3. They are
relatively closed, and they have measure zero on lines by Sard's theorem.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

/-! ### Smooth functions of finitely many parameters -/

/-- A smooth function `L (t, x)` on an open subset of `ℝ × ℝ^q`. -/
structure SmoothChart where
  /-- The number of parameters. -/
  q : ℕ
  /-- The domain. -/
  W : Set (ℝ × EuclideanSpace ℝ (Fin q))
  /-- The function. -/
  L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ
  isOpen : IsOpen W
  smooth : ContDiffOn ℝ ∞ L W

/-- The chart has a critical point `x` at the time `t` with the value `v` and the time derivative
`d`. This is (3) in the paper. -/
def SmoothChart.Represents (C : SmoothChart) (t v d : ℝ) : Prop :=
  ∃ x, (t, x) ∈ C.W ∧ C.L (t, x) = v ∧ (∀ y, fderiv ℝ C.L (t, x) (0, y) = 0) ∧
    fderiv ℝ C.L (t, x) (1, 0) = d

/-- **Sard's theorem for a linear combination of charts.** For almost every `t`, critical points of
finitely many charts whose values satisfy a linear relation have time derivatives that satisfy the
same relation. -/
theorem volume_relation_eq_zero {N : ℕ} (C : Fin N → SmoothChart) (c : Fin N → ℝ) :
    volume {t : ℝ | ∃ v d : Fin N → ℝ, (∀ a, (C a).Represents t (v a) (d a)) ∧
      ∑ a, c a * v a = 0 ∧ ∑ a, c a * d a ≠ 0} = 0 := by
  classical
  let X := ∀ a, EuclideanSpace ℝ (Fin (C a).q)
  let e := toEuclidean (E := X)
  let pr : ∀ a, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin (C a).q) := fun a =>
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun a => EuclideanSpace ℝ (Fin (C a).q)) a) ∘L
        (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) →L[ℝ] X) ∘L
        ContinuousLinearMap.snd ℝ ℝ _)
  let W : Set (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ X))) := ⋂ a, pr a ⁻¹' (C a).W
  have hW : IsOpen W := isOpen_iInter_of_finite fun a => (C a).isOpen.preimage (pr a).continuous
  let L : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) → ℝ :=
    fun p => ∑ a, c a * (C a).L (pr a p)
  have hL : ContDiffOn ℝ ∞ L W := by
    refine ContDiffOn.sum fun a _ => contDiffOn_const.mul ?_
    exact (C a).smooth.comp (pr a).contDiff.contDiffOn fun p hp => mem_iInter.1 hp a
  refine measure_mono_null ?_ (volume_sard_rough _ W hW L hL (fun _ => 0))
  rintro t ⟨v, d, hrep, hv, hd⟩
  choose x hxW hxv hxc hxd using hrep
  refine ⟨differentiableAt_const _, e x, ?_, ?_, ?_, ?_⟩
  · exact mem_iInter.2 fun a => by simpa [pr] using hxW a
  all_goals
    have hpr : ∀ a, pr a (t, e x) = (t, x a) := fun a => by simp [pr]
  all_goals
    have hder : ∀ w, fderiv ℝ L (t, e x) w = ∑ a, c a * fderiv ℝ (C a).L (t, x a) (pr a w) := by
      intro w
      have h1 : ∀ a, HasFDerivAt (fun p => c a * (C a).L (pr a p))
          (c a • (fderiv ℝ (C a).L (t, x a) ∘L pr a)) (t, e x) := by
        intro a
        have h2 : HasFDerivAt (C a).L (fderiv ℝ (C a).L (t, x a)) (pr a (t, e x)) := by
          rw [hpr]
          exact (((C a).smooth.contDiffAt ((C a).isOpen.mem_nhds (hxW a))).differentiableAt
            (by simp)).hasFDerivAt
        exact (h2.comp _ (pr a).hasFDerivAt).const_mul (c a)
      have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => h1 a
      rw [show L = fun p => ∑ a, c a * (C a).L (pr a p) from rfl, h3.fderiv]
      simp
  · intro y
    rw [hder]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : pr a (0, y) = (0, (e.symm y) a) := by simp [pr]
    rw [this, hxc a, mul_zero]
  · change ∑ a, c a * (C a).L (pr a (t, e x)) = 0
    simp_rw [hpr, hxv]
    exact hv
  · rw [hder, deriv_const]
    have : ∀ a, pr a (1, 0) = (1, 0) := fun a => by
      change ((1 : ℝ), (e.symm 0) a) = _
      rw [map_zero]
      rfl
    simp_rw [this, hxd]
    exact hd

/-! ### Local models -/

variable {n : ℕ} {M : ClosedManifold n}

/-- A **local model** for minimal objects: for each metric in `domain` a set of zeros in a metric
space `U`, with the mass `value g u` and the derivative `deriv g k u` of the mass in the direction
of a tensor `k`. The set `domain` is closed in the set of all metrics. The condition `compact` says
that zeros for a convergent sequence of metrics have a subsequence that converges to a zero for the
limit, together with the masses and the derivatives. The condition `chart` says that along a smooth
path of metrics the zeros near a given zero belong to critical points of one smooth function of the
time and of finitely many parameters. -/
structure Model (M : ClosedManifold n) where
  /-- The space of unknowns. -/
  U : Type
  [metric : MetricSpace U]
  /-- The metrics for which the model is used. -/
  domain : Set (SymTensor n M)
  domain_closed : ∃ C, IsClosed C ∧ domain = C ∩ Met n M
  /-- The minimal objects for a metric. -/
  zeros : SymTensor n M → Set U
  /-- The mass. -/
  value : SymTensor n M → U → ℝ
  /-- The derivative of the mass in the direction of a tensor. -/
  deriv : SymTensor n M → SymTensor n M → U → ℝ
  compact : ∀ (s : ℕ → SymTensor n M) (g : SymTensor n M), Tendsto s atTop (𝓝 g) →
    (∀ j, s j ∈ domain) → g ∈ domain → ∀ u : ℕ → U, (∀ j, u j ∈ zeros (s j)) →
    ∃ (φ : ℕ → ℕ) (v : U), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧ v ∈ zeros g ∧
      Tendsto (fun j => value (s (φ j)) (u (φ j))) atTop (𝓝 (value g v)) ∧
      ∀ (k : ℕ → SymTensor n M) (k₀ : SymTensor n M), Tendsto k atTop (𝓝 k₀) →
        Tendsto (fun j => deriv (s (φ j)) (k (φ j)) (u (φ j))) atTop (𝓝 (deriv g k₀ v))
  chart : ∀ γ γ' : ℝ → SymTensor n M, HasPathDeriv γ γ' → ∀ t₀, γ t₀ ∈ domain →
    ∀ u ∈ zeros (γ t₀), ∃ C : SmoothChart, ∀ᶠ p in 𝓝 (t₀, u), γ p.1 ∈ domain →
      p.2 ∈ zeros (γ p.1) → C.Represents p.1 (value (γ p.1) p.2) (deriv (γ p.1) (γ' p.1) p.2)

attribute [instance] Model.metric

/-- Along a continuous smooth path the zeros of a model are described by countably many charts. -/
theorem Model.exists_countable_charts (A : Model M) {γ γ' : ℝ → SymTensor n M}
    (hγ : HasPathDeriv γ γ') (hc : Continuous γ) :
    ∃ C : ℕ → SmoothChart, ∀ t, γ t ∈ A.domain → γ t ∈ Met n M → ∀ u ∈ A.zeros (γ t),
      ∃ l, (C l).Represents t (A.value (γ t) u) (A.deriv (γ t) (γ' t) u) := by
  obtain ⟨D, hD, hDM⟩ := A.domain_closed
  have hσ : ∃ K : ℕ → Set ℝ, (∀ l, IsCompact (K l)) ∧ {t | γ t ∈ A.domain} = ⋃ l, K l := by
    have h1 : IsClosed (γ ⁻¹' D) := hD.preimage hc
    have h2 : IsOpen (γ ⁻¹' Met n M) := isOpen_Met.preimage hc
    obtain ⟨F, hF1, -, hF3, -⟩ := h2.exists_iUnion_isClosed
    refine ⟨fun l => Icc (-(l.unpair.1 : ℝ)) l.unpair.1 ∩ (F l.unpair.2 ∩ γ ⁻¹' D),
      fun l => isCompact_Icc.inter_right ((hF1 _).inter h1), ?_⟩
    ext t
    have h4 : γ t ∈ A.domain ↔ t ∈ γ ⁻¹' D ∧ t ∈ ⋃ l, F l := by rw [hF3, hDM]; rfl
    simp only [mem_ofPred_eq, h4, mem_iUnion]
    constructor
    · rintro ⟨h5, b, hb⟩
      obtain ⟨a, ha⟩ := exists_nat_ge |t|
      exact ⟨Nat.pair a b, by simpa using abs_le.1 ha, by simpa using hb, h5⟩
    · rintro ⟨l, -, hb, h5⟩
      exact ⟨h5, _, hb⟩
  obtain ⟨K, hK, hKU⟩ := hσ
  let Q : ℕ → Set (ℝ × A.U) := fun l => {p | p.1 ∈ K l ∧ p.2 ∈ A.zeros (γ p.1)}
  have hdom : ∀ l, ∀ t ∈ K l, γ t ∈ A.domain := fun l t ht => by
    have : t ∈ {t | γ t ∈ A.domain} := by rw [hKU]; exact mem_iUnion.2 ⟨l, ht⟩
    exact this
  have hQ : ∀ l, IsCompact (Q l) := by
    intro l
    rw [isCompact_iff_isSeqCompact]
    intro p hp
    obtain ⟨t, ht, φ, hφ, hlim⟩ := (hK l).tendsto_subseq fun j => (hp j).1
    obtain ⟨ψ, v, hψ, hv, hvz, -, -⟩ := A.compact (fun j => γ (p (φ j)).1) (γ t)
      ((hc.tendsto t).comp hlim) (fun j => hdom l _ (hp _).1) (hdom l t ht)
      (fun j => (p (φ j)).2) fun j => (hp _).2
    exact ⟨(t, v), ⟨ht, hvz⟩, φ ∘ ψ, hφ.comp hψ,
      (hlim.comp hψ.tendsto_atTop).prodMk_nhds hv⟩
  have hcover : ∀ l, ∃ s : Set SmoothChart, s.Countable ∧ ∀ p ∈ Q l, ∃ C ∈ s,
      C.Represents p.1 (A.value (γ p.1) p.2) (A.deriv (γ p.1) (γ' p.1) p.2) := by
    intro l
    have h1 : ∀ p : Q l, ∃ C : SmoothChart, ∀ᶠ z in 𝓝 (p : ℝ × A.U), γ z.1 ∈ A.domain →
        z.2 ∈ A.zeros (γ z.1) →
        C.Represents z.1 (A.value (γ z.1) z.2) (A.deriv (γ z.1) (γ' z.1) z.2) := fun p =>
      A.chart γ γ' hγ p.1.1 (hdom l _ p.2.1) p.1.2 p.2.2
    choose C hC using h1
    obtain ⟨T, hT⟩ := (hQ l).elim_nhds_subcover' (fun p hp => {z | γ z.1 ∈ A.domain →
      z.2 ∈ A.zeros (γ z.1) → (C ⟨p, hp⟩).Represents z.1 (A.value (γ z.1) z.2)
        (A.deriv (γ z.1) (γ' z.1) z.2)}) fun p hp => hC ⟨p, hp⟩
    refine ⟨C '' (T : Set (Q l)), (T.countable_toSet).image C, fun p hp => ?_⟩
    obtain ⟨q, hq, hqp⟩ := mem_iUnion₂.1 (hT hp)
    exact ⟨C q, mem_image_of_mem C hq, hqp (hdom l _ hp.1) hp.2⟩
  choose s hs hsQ using hcover
  have hne : (insert (⟨0, ∅, 0, isOpen_empty, contDiffOn_const⟩ : SmoothChart)
    (⋃ l, s l)).Nonempty := insert_nonempty _ _
  obtain ⟨C, hC⟩ := ((countable_iUnion hs).insert _).exists_eq_range hne
  refine ⟨C, fun t ht _ u hu => ?_⟩
  have : t ∈ ⋃ l, K l := by rw [← hKU]; exact ht
  obtain ⟨l, hl⟩ := mem_iUnion.1 this
  obtain ⟨C', hC', hrep⟩ := hsQ l (t, u) ⟨hl, hu⟩
  have h2 : C' ∈ range C := hC ▸ mem_insert_of_mem _ (mem_iUnion.2 ⟨l, hC'⟩)
  obtain ⟨j, rfl⟩ := h2
  exact ⟨j, hrep⟩

/-! ### Families of metrics and exceptional sets -/

/-- A family of metrics with parameters in a topological vector space `Par`: the space of all
metrics, or a conformal class. The directions `dir i` move the metric with the velocity `field
i`. -/
structure MetricFamily (M : ClosedManifold n) (Par : Type) [AddCommGroup Par] [Module ℝ Par]
    [TopologicalSpace Par] where
  /-- The parameters that give metrics. -/
  dom : Set Par
  dom_open : IsOpen dom
  /-- The metric of a parameter. -/
  met : Par → SymTensor n M
  met_continuous : Continuous met
  met_mem : ∀ p ∈ dom, met p ∈ Met n M
  /-- The directions. -/
  dir : ℕ → Par
  /-- The velocity of the metric in the direction `dir i`. -/
  field : ℕ → Par → SymTensor n M
  field_continuous : ∀ i, Continuous (field i)
  path : ∀ i p, HasPathDeriv (fun t : ℝ => met (p + t • dir i)) fun t => field i (p + t • dir i)

variable {Par : Type} [AddCommGroup Par] [Module ℝ Par] [TopologicalSpace Par]

/-- The **exceptional set** `R` of Section 3: the parameters for which there are zeros of the models
`j a` with a relation between their masses that does not hold for the derivatives in the direction
`i`, by the amount `1 / (I + 1)`. -/
def exceptionalSet (Fam : MetricFamily M Par) (A : ℕ → Model M) {N : ℕ} (j : Fin N → ℕ)
    (c : Fin N → ℚ) (i I : ℕ) : Set Par :=
  {p | p ∈ Fam.dom ∧ (∀ a, Fam.met p ∈ (A (j a)).domain) ∧ ∃ u : ∀ a, (A (j a)).U,
    (∀ a, u a ∈ (A (j a)).zeros (Fam.met p)) ∧
    ∑ a, (c a : ℝ) * (A (j a)).value (Fam.met p) (u a) = 0 ∧
    1 / ((I : ℝ) + 1) ≤ |∑ a, (c a : ℝ) * (A (j a)).deriv (Fam.met p) (Fam.field i p) (u a)|}

/-- A property of subsequences that holds after passing to a further subsequence, and that is kept
by further subsequences, holds for finitely many indices at once. -/
theorem exists_common_subseq {N : ℕ} (Q : Fin N → (ℕ → ℕ) → Prop)
    (hsub : ∀ a (φ ψ : ℕ → ℕ), StrictMono ψ → Q a φ → Q a (φ ∘ ψ))
    (hex : ∀ a (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Q a (φ ∘ ψ)) :
    ∃ φ, StrictMono φ ∧ ∀ a, Q a φ := by
  suffices h : ∀ s : Finset (Fin N), ∃ φ, StrictMono φ ∧ ∀ a ∈ s, Q a φ by
    obtain ⟨φ, h1, h2⟩ := h Finset.univ
    exact ⟨φ, h1, fun a => h2 a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert b s _ ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    obtain ⟨ψ, h3, h4⟩ := hex b φ h1
    refine ⟨φ ∘ ψ, h1.comp h3, fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact h4
    · exact hsub a φ ψ h3 (h2 a ha)

/-- The exceptional sets are closed in the set of all parameters that give metrics. -/
theorem exceptionalSet_closed [FirstCountableTopology Par] (Fam : MetricFamily M Par)
    (A : ℕ → Model M) {N : ℕ} (j : Fin N → ℕ) (c : Fin N → ℚ) (i I : ℕ) :
    ∃ C, IsClosed C ∧ exceptionalSet Fam A j c i I = C ∩ Fam.dom := by
  refine ⟨closure (exceptionalSet Fam A j c i I), isClosed_closure,
    Subset.antisymm (fun p hp => ⟨subset_closure hp, hp.1⟩) ?_⟩
  rintro p ⟨hp, hpd⟩
  obtain ⟨s, hs, hsp⟩ := mem_closure_iff_seq_limit.1 hp
  have hmet : Tendsto (fun l => Fam.met (s l)) atTop (𝓝 (Fam.met p)) :=
    (Fam.met_continuous.tendsto p).comp hsp
  have hdom : ∀ a, Fam.met p ∈ (A (j a)).domain := by
    intro a
    obtain ⟨D, hD, hDM⟩ := (A (j a)).domain_closed
    rw [hDM]
    refine ⟨hD.mem_of_tendsto hmet (Eventually.of_forall fun l => ?_), Fam.met_mem p hpd⟩
    have := (hs l).2.1 a
    rw [hDM] at this
    exact this.1
  choose u hu using fun l => (hs l).2.2
  obtain ⟨φ, hφ, hQ⟩ := exists_common_subseq
    (fun a φ => ∃ v ∈ (A (j a)).zeros (Fam.met p),
      Tendsto (fun l => (A (j a)).value (Fam.met (s (φ l))) (u (φ l) a)) atTop
        (𝓝 ((A (j a)).value (Fam.met p) v)) ∧
      Tendsto (fun l => (A (j a)).deriv (Fam.met (s (φ l))) (Fam.field i (s (φ l))) (u (φ l) a))
        atTop (𝓝 ((A (j a)).deriv (Fam.met p) (Fam.field i p) v)))
    (fun a φ ψ hψ ⟨v, h1, h2, h3⟩ =>
      ⟨v, h1, h2.comp hψ.tendsto_atTop, h3.comp hψ.tendsto_atTop⟩)
    (fun a φ hφ => by
      obtain ⟨ψ, v, h1, -, h3, h4, h5⟩ := (A (j a)).compact (fun l => Fam.met (s (φ l))) (Fam.met p)
        (hmet.comp hφ.tendsto_atTop) (fun l => (hs _).2.1 a) (hdom a) (fun l => u (φ l) a)
        (fun l => (hu _).1 a)
      refine ⟨ψ, h1, v, h3, h4, h5 (fun l => Fam.field i (s (φ l))) _ ?_⟩
      exact ((Fam.field_continuous i).tendsto p).comp (hsp.comp hφ.tendsto_atTop))
  choose v hv hval hder using hQ
  refine ⟨hpd, hdom, v, hv, ?_, ?_⟩
  · have h1 := tendsto_finsetSum Finset.univ fun a _ => (hval a).const_mul (c a : ℝ)
    refine tendsto_nhds_unique h1 ?_
    simp_rw [(hu _).2.1]
    exact tendsto_const_nhds
  · have h1 := (tendsto_finsetSum Finset.univ fun a _ => (hder a).const_mul (c a : ℝ)).abs
    exact ge_of_tendsto h1 (Eventually.of_forall fun l => (hu (φ l)).2.2)

/-- The exceptional sets have measure zero on every line in the direction `dir i`. -/
theorem exceptionalSet_null [IsTopologicalAddGroup Par] [ContinuousSMul ℝ Par]
    (Fam : MetricFamily M Par) (A : ℕ → Model M) {N : ℕ} (j : Fin N → ℕ)
    (c : Fin N → ℚ) (i I : ℕ) (p : Par) :
    volume {t : ℝ | p + t • Fam.dir i ∈ exceptionalSet Fam A j c i I} = 0 := by
  have hc : Continuous fun t : ℝ => Fam.met (p + t • Fam.dir i) :=
    Fam.met_continuous.comp (by fun_prop)
  choose C hC using fun a => (A (j a)).exists_countable_charts (Fam.path i p) hc
  refine measure_mono_null ?_ (measure_iUnion_null (ι := Fin N → ℕ) fun l =>
    volume_relation_eq_zero (fun a => C a (l a)) fun a => (c a : ℝ))
  rintro t ⟨htd, htA, u, hu, hsum, hne⟩
  choose l hl using fun a => hC a t (htA a) (Fam.met_mem _ htd) (u a) (hu a)
  refine mem_iUnion.2 ⟨l, _, _, hl, hsum, fun h0 => ?_⟩
  rw [h0, abs_zero] at hne
  have : (0 : ℝ) < 1 / ((I : ℝ) + 1) := by positivity
  linarith

end DistinctAreas
