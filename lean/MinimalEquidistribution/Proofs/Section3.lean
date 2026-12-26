/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.Widths
public import MinimalEquidistribution.Paper.Thm16Lock
public import DistinctAreas.Equidistribution.Derivatives
public import DistinctAreas.Equidistribution.Volume
public import DistinctAreas.Equidistribution.Linear

/-!
# Section 3: Gradient separation (Lemma 3.1) and the Local Path Theorem (Theorem 1.4)

Assuming `Theorem 1.6` (Envelope Theorem) and `Lemma 2.1 (C)` (compactness of `\mathcal S_p^m`),
we prove:
* **Lemma 3.1 (`lemma_3_1`):** For a smooth `N`-parameter family of metrics `g_s`, if
  `s ↦ \omega_p^m(g_s)` is differentiable at `s₀`, its gradient lies in the convex hull of
  `{(D_{k_i}(V))_{i < N} : V ∈ \mathcal S_p^m(g_{s₀})}` (finite-dimensional Hahn--Banach
  separation + `Theorem 1.6`).
* **Theorem 1.4 (`theorem_1_4`):** Along any smooth path of metrics `(g_t)_{t ∈ I}` that is
  constant outside an open set `U ⊆ M`, for almost every `t ∈ I` with `d/dt \vol_{g_t}(M) ≠ 0`,
  there are infinitely many `p` for which `\omega_p^m(g_t)` is realized by some
  `V ∈ \mathcal S_p^m(g_t) ⊆ \mathcal{IV}_m(g_t)` with `\|V\|(U) > 0`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Helper: `D_k(V) = 0` when `k` vanishes outside `U` and `\|V\|(U) = 0` -/

/-- If a smooth symmetric `2`-tensor `k` vanishes outside an open set `U ⊆ M`, and a finite-mass
varifold `V` has zero weight on `U` (`\|V\|(U) = 0`), then `D_k(V) = 0`. -/
theorem massDerivative_eq_zero_of_weight_zero {g k : SymTensor n M} {U : Set M} (hU : IsOpen U)
    (hk : ∀ (x : M), x ∉ U → ∀ v w, k.1 x v w = 0)
    {V : Measure (Plane n M)} (hVU : varifoldWeight V U = 0) :
    massDerivative g k V = 0 := by
  have hpt_cont : Continuous (Plane.pt : Plane n M → M) := by
    let A := canonicalAmbient M
    have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
      continuous_fst.comp (continuous_planeEmbed A)
    have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
      A.smooth.continuousOn.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
    simpa [A.retract] using h3
  have hpre_zero : V (Plane.pt ⁻¹' U) = 0 := by
    rwa [varifoldWeight, Measure.map_apply hpt_cont.measurable hU.measurableSet] at hVU
  have hae : ∀ᵐ P ∂V, planeTrace g k P / 2 = 0 := by
    have h1 : ∀ᵐ P ∂V, P ∉ Plane.pt ⁻¹' U := by
      rw [ae_iff]; simpa [Set.preimage] using hpre_zero
    filter_upwards [h1] with P hP
    have hnot : P.pt ∉ U := hP
    have hgram0 : (gram k P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) = 0 := by
      ext i j
      exact hk P.pt hnot _ _
    simp [planeTrace, hgram0]
  unfold massDerivative
  exact integral_eq_zero_of_ae hae

/-! ### Lemma 3.1: Gradient lies in the convex hull of `{(D_{k_i}(V))_i : V ∈ \mathcal S_p(g_s)}` -/

/-- Every admissible varifold lies in `\mathcal{IV}_m(g)`. -/
theorem admissibleVarifolds_subset_IV {b : ℕ} {g : SymTensor n M} :
    admissibleVarifolds m b g ⊆ IV m g := by
  unfold admissibleVarifolds
  split_ifs
  · exact fun _ h => h.1
  · exact Subset.rfl

/-- **Carathéodory's theorem in `Eu N`:** for any nonempty `K ⊆ Eu N`, every point of
`convexHull ℝ K` is a convex combination of `N + 1` points of `K`. -/
theorem caratheodory_eu {N : ℕ} {K : Set (Eu N)} (hKne : K.Nonempty) {x : Eu N}
    (hx : x ∈ convexHull ℝ K) :
    ∃ (w : Fin (N + 1) → ℝ) (y : Fin (N + 1) → Eu N),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, y i ∈ K) ∧ ∑ i, w i • y i = x := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion] at hx
  rcases hx with ⟨t, hts, hind, hxt⟩
  have hcard : t.card ≤ N + 1 := by
    have h1 := AffineIndependent.card_le_finrank_succ hind
    rw [Fintype.card_coe] at h1
    exact h1.trans (Nat.add_le_add_right
      ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin) 1)
  rw [Finset.convexHull_eq] at hxt
  rcases hxt with ⟨w₀, hw₀_nonneg, hw₀_sum, hcomb⟩
  obtain ⟨y₀, hy₀⟩ := hKne
  -- Enumerate `t` via an equivalence `e : Fin t.card ≃ t`.
  let e : Fin t.card ≃ t := t.equivFin.symm
  let w : Fin (N + 1) → ℝ := fun i =>
    if hi : i.1 < t.card then w₀ (e ⟨i.1, hi⟩) else 0
  let y : Fin (N + 1) → Eu N := fun i =>
    if hi : i.1 < t.card then (e ⟨i.1, hi⟩ : Eu N) else y₀
  refine ⟨w, y, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · dsimp only [w]
    split_ifs with hi
    · exact hw₀_nonneg _ (e ⟨i.1, hi⟩).2
    · exact le_rfl
  · rw [← hw₀_sum]
    have hfilt : ∑ i : Fin (N + 1), w i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.1 < t.card), w i := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (N + 1) => i.1 < t.card)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => ¬ i.1 < t.card), w i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_filter] at hi; simp [w, hi.2]
      rw [h0, add_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun i => if hi : i.1 < t.card then (e ⟨i.1, hi⟩ : Eu N) else y₀)
      (fun p => if hp : p ∈ t then ⟨(e.symm ⟨p, hp⟩).1, lt_of_lt_of_le (e.symm ⟨p, hp⟩).2 hcard⟩
        else ⟨0, Nat.zero_lt_succ N⟩) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [hi.2, ↓reduceDIte]
      exact (e ⟨i.1, hi.2⟩).2
    · intro p hp
      rw [Finset.mem_filter]
      simp only [hp, ↓reduceDIte, Finset.mem_univ, true_and]
      exact (e.symm ⟨p, hp⟩).2
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [hi.2, ↓reduceDIte, (e ⟨i.1, hi.2⟩).2]
      ext; simp
    · intro p hp
      have hlt : (e.symm ⟨p, hp⟩).1 < t.card := (e.symm ⟨p, hp⟩).2
      simp only [hp, ↓reduceDIte, hlt]
      simp
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [w, hi.2, ↓reduceDIte]
  · dsimp only [y]
    split_ifs with hi
    · exact hts (e ⟨i.1, hi⟩).2
    · exact hy₀
  · rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw₀_sum]
    have hfilt : ∑ i : Fin (N + 1), w i • y i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.1 < t.card), w i • y i := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (N + 1) => i.1 < t.card)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => ¬ i.1 < t.card), w i • y i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_filter] at hi; simp [w, hi.2]
      rw [h0, add_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun i => if hi : i.1 < t.card then (e ⟨i.1, hi⟩ : Eu N) else y₀)
      (fun p => if hp : p ∈ t then ⟨(e.symm ⟨p, hp⟩).1, lt_of_lt_of_le (e.symm ⟨p, hp⟩).2 hcard⟩
        else ⟨0, Nat.zero_lt_succ N⟩) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [hi.2, ↓reduceDIte]
      exact (e ⟨i.1, hi.2⟩).2
    · intro p hp
      rw [Finset.mem_filter]
      simp only [hp, ↓reduceDIte, Finset.mem_univ, true_and]
      exact (e.symm ⟨p, hp⟩).2
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [hi.2, ↓reduceDIte, (e ⟨i.1, hi.2⟩).2]
      ext; simp
    · intro p hp
      have hlt : (e.symm ⟨p, hp⟩).1 < t.card := (e.symm ⟨p, hp⟩).2
      simp only [hp, ↓reduceDIte, hlt]
      simp
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [w, y, hi.2, ↓reduceDIte, id_eq]

/-- The convex hull of a compact subset of `Eu N` is compact (hence closed). -/
theorem isCompact_convexHull_eu {N : ℕ} {K : Set (Eu N)} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · let S : Set (Fin (N + 1) → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    have hS_closed : IsClosed S := by
      have hSEq : S = (⋂ i : Fin (N + 1), {w : Fin (N + 1) → ℝ | (0 : ℝ) ≤ w i}) ∩
          {w : Fin (N + 1) → ℝ | ∑ i : Fin (N + 1), w i = 1} := by
        ext w; simp [S]
      rw [hSEq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    have hS_sub : S ⊆ Set.pi univ fun _ => Icc (0 : ℝ) 1 := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin (N + 1), w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2]
    have hS_compact : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
    let P : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → Eu N)) := S ×ˢ (Set.pi univ fun _ => K)
    have hP_compact : IsCompact P := hS_compact.prod (isCompact_univ_pi fun _ => hK)
    let f : (Fin (N + 1) → ℝ) × (Fin (N + 1) → Eu N) → Eu N := fun p => ∑ i, p.1 i • p.2 i
    have hf_cont : Continuous f :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hEq : convexHull ℝ K = f '' P := by
      ext x
      constructor
      · intro hx
        obtain ⟨w, y, hw0, hw1, hyK, hsum⟩ := caratheodory_eu hKne hx
        exact ⟨(w, y), ⟨⟨hw0, hw1⟩, fun i _ => hyK i⟩, hsum⟩
      · rintro ⟨⟨w, y⟩, ⟨⟨hw0, hw1⟩, hyK⟩, rfl⟩
        exact convex_convexHull ℝ K |>.sum_mem (fun i _ => hw0 i) hw1
          fun i _ => subset_convexHull ℝ K (hyK i (mem_univ i))
    rw [hEq]
    exact hP_compact.image hf_cont

open scoped Classical in
/-- **Lemma 3.1 (`grad`):**
Let `g : Eu N → SymTensor n M` be a smooth `N`-parameter family of metrics near `s₀ ∈ Ω` with
partial derivatives `k i` at `s₀`, such that for every direction `v : Eu N` the line
`t ↦ g (s₀ + t • v)` has smooth path derivative `∑ i, v i • k i` at `t = 0` and the width
`t ↦ \omega_p^m(g (s₀ + t • v))` has derivative `∑ i, v i * grad_ω i` at `t = 0`.
Then `grad_ω` belongs to the convex hull of `{(D_{k_i}(V))_i : V ∈ \mathcal S_p^m(g s₀)}`. -/
theorem lemma_3_1 (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hEnv : Theorem_1_6_Stmt M lam)
    {p : ℕ} (hp : 1 ≤ p) {N : ℕ} (g : Eu N → SymTensor n M) (s₀ : Eu N)
    (h0 : g s₀ ∈ Met n M) (k : Fin N → SymTensor n M) (grad_ω : Eu N)
    (hdir : ∀ v : Eu N, ∃ (γ' : ℝ → SymTensor n M) (I : Set ℝ),
      IsOpen I ∧ (0 : ℝ) ∈ I ∧ (∀ t ∈ I, g (s₀ + t • v) ∈ Met n M) ∧
      HasPathDeriv (fun t => g (s₀ + t • v)) γ' ∧
      γ' 0 = ∑ i : Fin N, v i • k i ∧
      HasDerivAt (fun t : ℝ => if h : g (s₀ + t • v) ∈ Met n M then
        (mWidth m lam (g (s₀ + t • v)) h p).toReal else 0) (∑ i : Fin N, v i * grad_ω i) (0 : ℝ)) :
    grad_ω ∈ convexHull ℝ
      {y : Eu N | ∃ V ∈ widthRealizerSet m lam p (g s₀) h0,
        ∀ i : Fin N, y i = massDerivative (g s₀) (k i) V} := by
  let K : Set (Eu N) := {y : Eu N | ∃ V ∈ widthRealizerSet m lam p (g s₀) h0,
    ∀ i : Fin N, y i = massDerivative (g s₀) (k i) V}
  -- Step 1: `K` is compact (by sequential compactness of `widthRealizerSet` from `Lemma 2.1 (C)`).
  have hK_compact : IsCompact K := by
    rw [isCompact_iff_isSeqCompact]
    intro y hy
    choose V hV hyV using hy
    have hpos_w : 0 < mWidth m lam (g s₀) h0 p :=
      lt_of_lt_of_le (hgen.2 (g s₀) h0).1 (mWidth_one_le (g s₀) h0 hp)
    have hfin_w : mWidth m lam (g s₀) h0 p ≠ ⊤ := (hgen.2 (g s₀) h0).2 p hp
    have hw_real_pos : 0 < (mWidth m lam (g s₀) h0 p).toReal :=
      ENNReal.toReal_pos hpos_w.ne' hfin_w
    obtain ⟨φ, W, hφ, hW_adm, hW_lim, hW_mass⟩ := hC h2 h1 hmn hM p hp
      (fun _ => g s₀) (g s₀) (fun _ => h0) h0 tendsto_const_nhds
      V (mWidth m lam (g s₀) h0 p).toReal (mWidth m lam (g s₀) h0 p).toReal
      hw_real_pos le_rfl (fun j => by
        have hVm : V j univ = mWidth m lam (g s₀) h0 p := (hV j).2
        have hVfin : V j univ ≠ ⊤ := hVm ▸ hfin_w
        have hVreal : (V j).real univ = (mWidth m lam (g s₀) h0 p).toReal := by
          rw [measureReal_def, hVm]
        exact ⟨(hV j).1, hVfin, hVreal.ge, hVreal.le⟩)
    have hW_fin : W univ ≠ ⊤ := (admissibleVarifolds_subset_IV hW_adm).2.1.1
    have hW_mass_eq : W.real univ = (mWidth m lam (g s₀) h0 p).toReal := by
      have hconst : Tendsto (fun j => (V (φ j)).real univ) atTop
          (𝓝 (mWidth m lam (g s₀) h0 p).toReal) := by
        have hEq : (fun j => (V (φ j)).real univ) = fun _ => (mWidth m lam (g s₀) h0 p).toReal := by
          funext j; rw [measureReal_def, (hV (φ j)).2]
        rw [hEq]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hW_mass hconst
    have hW_univ : W univ = mWidth m lam (g s₀) h0 p := by
      rwa [measureReal_def, ENNReal.toReal_eq_toReal_iff' hW_fin hfin_w] at hW_mass_eq
    have hW_mem : W ∈ widthRealizerSet m lam p (g s₀) h0 := ⟨hW_adm, hW_univ⟩
    let y₀ : Eu N := WithLp.toLp 2 fun i : Fin N => massDerivative (g s₀) (k i) W
    refine ⟨y₀, ⟨W, hW_mem, fun _ => rfl⟩, φ, hφ, ?_⟩
    have hcoord : Tendsto (fun j => (y (φ j)).ofLp) atTop (𝓝 y₀.ofLp) := by
      rw [tendsto_pi_nhds]
      intro i
      have hEq : (fun j => (y (φ j)) i) = fun j => massDerivative (g s₀) (k i) (V (φ j)) := by
        funext j; exact hyV (φ j) i
      change Tendsto (fun j => (y (φ j)) i) atTop (𝓝 (massDerivative (g s₀) (k i) W))
      rw [hEq]
      exact hW_lim.tendsto_massDerivative (fun j => by rw [(hV (φ j)).2]; exact hfin_w) hW_fin
        (fun _ => h0) h0 tendsto_const_nhds (tendsto_const_nhds (x := k i))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).tendsto y₀.ofLp |>.comp hcoord
  -- Step 2: `convexHull ℝ K` is closed and convex.
  have hconv_closed : IsClosed (convexHull ℝ K) := (isCompact_convexHull_eu hK_compact).isClosed
  have hconv : Convex ℝ (convexHull ℝ K) := convex_convexHull ℝ K
  -- Step 3: Suppose `grad_ω ∉ convexHull ℝ K`, apply Hahn--Banach separation and contradict `Theorem 1.6`.
  by_contra hnot
  obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed hconv hconv_closed hnot
  let v : Eu N := WithLp.toLp 2 fun i : Fin N => f (EuclideanSpace.single i (1 : ℝ))
  have hf_eq : ∀ z : Eu N, f z = ∑ i : Fin N, v i * z i := by
    intro z
    have hz : z = ∑ i : Fin N, z i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨γ', I, hI_open, h0I, hI_met, hγ', hγ'0, hderiv⟩ := hdir v
  have hg0 : g (s₀ + (0 : ℝ) • v) = g s₀ := by simp
  obtain ⟨Vminus, _, hVminus_mem, _, hle, _⟩ :=
    hEnv h2 h1 hmn hM hgen p hp (fun t => g (s₀ + t • v)) γ' 0 I hI_open h0I hI_met hγ'
      (hg0.symm ▸ h0) (∑ i : Fin N, v i * grad_ω i) hderiv
  rw [hg0, hγ'0] at hle
  have hVminus_mem' : Vminus ∈ widthRealizerSet m lam p (g s₀) h0 := by
    rcases hVminus_mem with ⟨hV1, hV2⟩
    refine ⟨?_, ?_⟩
    · rwa [hg0] at hV1
    · simpa [hg0] using hV2
  have hfin_V : Vminus univ ≠ ⊤ := by
    rw [hVminus_mem'.2]; exact (hgen.2 (g s₀) h0).2 p hp
  have hD_sum : massDerivative (g s₀) (∑ i : Fin N, v i • k i) Vminus =
      ∑ i : Fin N, v i * massDerivative (g s₀) (k i) Vminus :=
    massDerivative_sum h0 hfin_V v k
  rw [hD_sum] at hle
  let yV : Eu N := WithLp.toLp 2 fun i : Fin N => massDerivative (g s₀) (k i) Vminus
  have hyV_mem : yV ∈ convexHull ℝ K := subset_convexHull ℝ K ⟨Vminus, hVminus_mem', fun _ => rfl⟩
  have hgt : u < f yV := hfK yV hyV_mem
  rw [hf_eq yV] at hgt
  rw [hf_eq grad_ω] at hfu
  linarith

/-! ### Theorem 1.4: Local path theorem -/

/-- **Theorem 1.4 (`local`):**
Let `(g_t)_{t ∈ I}` be a smooth path of metrics over an open interval `I` that does not depend on
`t` outside an open set `U ⊆ M`. For almost every `t ∈ I` with `d/dt \vol_{g_t}(M) ≠ 0` and every
`1 ≤ m ≤ n - 1`, there are infinitely many `p` (i.e., for every `j`, some `p ≥ j`) such that
`\omega_p^m(g_t)` is realized by some `V ∈ \mathcal S_p^m(g_t) ⊆ \mathcal{IV}_m(g_t)` with
`\|V\|(U) > 0`. -/
theorem theorem_1_4 (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hEnv : Theorem_1_6_Stmt M lam)
    (hW : WeylLawGeneral n m M lam)
    {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ')
    {a b : ℝ} (hI_met : ∀ t ∈ Ioo a b, γ t ∈ Met n M)
    {U : Set M} (hU : IsOpen U)
    (hconst : ∀ t ∈ Ioo a b, ∀ x, x ∉ U → ∀ v w, (γ' t).1 x v w = 0) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b →
      deriv (fun s => totalVolume (γ s)) t ≠ 0 →
      ∀ j : ℕ, ∃ p ≥ j, ∃ hmt : γ t ∈ Met n M, ∃ V ∈ widthRealizerSet m lam p (γ t) hmt,
        0 < varifoldWeight V U := by
  classical
  obtain ⟨cW, hcW, hWeyl⟩ := hW h2 h1 hmn hM hgen
  -- Show the bad set `E ⊆ Ioo a b` has measure `0` locally around every `t₀ ∈ Ioo a b`.
  let Bad : Set ℝ := {t : ℝ | t ∈ Ioo a b ∧ deriv (fun s => totalVolume (γ s)) t ≠ 0 ∧
    ∃ j : ℕ, ∀ p ≥ j, ∀ (hmt : γ t ∈ Met n M), ∀ V ∈ widthRealizerSet m lam p (γ t) hmt,
      varifoldWeight V U = 0}
  suffices hBad_null : volume Bad = 0 by
    have hae_not_bad : ∀ᵐ t : ℝ, t ∉ Bad := by
      rw [ae_iff]
      have hEq : {t : ℝ | ¬ t ∉ Bad} = Bad := by ext t; exact not_not
      rwa [hEq]
    filter_upwards [hae_not_bad] with t ht htI hvol j
    by_contra hnone
    push Not at hnone
    apply ht
    refine ⟨htI, hvol, j, fun p hp hmt V hV => ?_⟩
    exact le_antisymm (hnone p hp hmt V hV) bot_le
  refine measure_null_of_locally_null _ fun t₀ ht₀ => ?_
  have ht₀I : t₀ ∈ Ioo a b := ht₀.1
  have h₀ : γ t₀ ∈ Met n M := hI_met t₀ ht₀I
  obtain ⟨ε₁, hε₁, L, hL0, hmet₁, hLip₁⟩ := exists_lipschitz_mWidth (lam := lam) hγ h₀
  let ε : ℝ := min ε₁ (min (t₀ - a) (b - t₀))
  have hε : 0 < ε := lt_min hε₁ (lt_min (sub_pos.2 ht₀I.1) (sub_pos.2 ht₀I.2))
  let J : Set ℝ := Ioo (t₀ - ε) (t₀ + ε)
  have hJ₀ : t₀ ∈ J := ⟨by linarith, by linarith⟩
  have hJ_sub_I : J ⊆ Ioo a b := fun t ht =>
    ⟨by linarith [ht.1, min_le_right ε₁ (min (t₀ - a) (b - t₀)), min_le_left (t₀ - a) (b - t₀)],
     by linarith [ht.2, min_le_right ε₁ (min (t₀ - a) (b - t₀)), min_le_right (t₀ - a) (b - t₀)]⟩
  have hJ_abs : ∀ t ∈ J, |t - t₀| < ε₁ := fun t ht =>
    (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_le (min_le_left _ _)
  -- Rescaled widths `h q t = ((q+1)^{-(n-m)/n}) * ω_{q+1}^m(γ t)` converging to `f t = cW * vol(γ t)^{m/n}`.
  let w : ℕ → ℝ → ℝ := fun q t =>
    if h : γ t ∈ Met n M then (mWidth m lam (γ t) h (q + 1)).toReal else 0
  let r : ℕ → ℝ := fun q => ((q + 1 : ℕ) : ℝ) ^ (-(((n - m : ℕ) : ℝ) / (n : ℝ)))
  let h : ℕ → ℝ → ℝ := fun q t => w q t * r q
  let f : ℝ → ℝ := fun t => cW * totalVolume (γ t) ^ ((m : ℝ) / (n : ℝ))
  let f' : ℝ → ℝ := fun t =>
    cW * ((m : ℝ) / (n : ℝ)) * totalVolume (γ t) ^ (((m : ℝ) / (n : ℝ)) - 1) *
      ((1 / 2 : ℝ) * ∫ x, planeTrace (γ t) (γ' t) ⟨x, ⊤⟩ ∂(areaMeasure (γ t) M id))
  have hr_pos : ∀ q, 0 < r q := fun q => Real.rpow_pos_of_pos (by positivity) _
  have hlim : ∀ t ∈ J, Tendsto (fun q => h q t) atTop (𝓝 (f t)) := by
    intro t ht
    have hmt : γ t ∈ Met n M := hI_met t (hJ_sub_I ht)
    have h1 := (hWeyl (γ t) hmt).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun q => ?_
    dsimp only [h, w, r, Function.comp_apply]
    rw [dite_eq_left hmt]
  obtain ⟨C, hC⟩ := (hlim t₀ hJ₀).bddAbove_range
  have hC' : ∀ q, h q t₀ ≤ C := fun q => hC ⟨q, rfl⟩
  have hC0 : 0 ≤ C := by
    have hw0 : 0 ≤ w 0 t₀ := by
      dsimp only [w]; rw [dite_eq_left h₀]; exact ENNReal.toReal_nonneg
    exact (mul_nonneg hw0 (hr_pos 0).le).trans (hC' 0)
  have hLipK : ∀ q, LipschitzOnWith (L * C).toNNReal (h q) J := by
    intro q
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hL0 hC0)]
    have hfin₀ : mWidth m lam (γ t₀) h₀ (q + 1) ≠ ⊤ := (hgen.2 (γ t₀) h₀).2 (q + 1) (by omega)
    have h5 := (hLip₁ (q + 1) hfin₀).2 y x (hJ_abs y hy) (hJ_abs x hx)
    have hx_eq : w q x = (mWidth m lam (γ x) (hmet₁ x (hJ_abs x hx)) (q + 1)).toReal := by
      dsimp only [w]; rw [dite_eq_left (hmet₁ x (hJ_abs x hx))]
    have hy_eq : w q y = (mWidth m lam (γ y) (hmet₁ y (hJ_abs y hy)) (q + 1)).toReal := by
      dsimp only [w]; rw [dite_eq_left (hmet₁ y (hJ_abs y hy))]
    have h0_eq : w q t₀ = (mWidth m lam (γ t₀) h₀ (q + 1)).toReal := by
      dsimp only [w]; rw [dite_eq_left h₀]
    calc |h q x - h q y| = |w q x - w q y| * r q := by
          change |w q x * r q - w q y * r q| = _; rw [← sub_mul, abs_mul, abs_of_pos (hr_pos q)]
      _ ≤ L * w q t₀ * |x - y| * r q := by
          rw [hx_eq, hy_eq, h0_eq]; exact mul_le_mul_of_nonneg_right h5 (hr_pos q).le
      _ = L * h q t₀ * |x - y| := by ring
      _ ≤ L * C * |x - y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC' q) hL0) (abs_nonneg _)
  have hf_deriv : ∀ t ∈ J, HasDerivAt f (f' t) t := by
    intro t ht
    have hmt : γ t ∈ Met n M := hI_met t (hJ_sub_I ht)
    have hv := totalVolume_pos hmt
    have h1 := ((hasDerivAt_totalVolume hγ hmt).rpow_const (p := (m : ℝ) / (n : ℝ))
      (Or.inl hv.ne')).const_mul cW
    convert h1 using 1
    simp only [f']
    ring
  -- Apply `ae_exists_deriv_lt` to both `h` and `-h` on `J`!
  have hf'_cont : ContinuousOn f' J := by
    have hvol_cont : ContinuousOn (fun t => totalVolume (γ t)) J := by
      refine continuousOn_iff_continuous_domRestrict.2 (SeqContinuous.continuous fun x b hx => ?_)
      exact (tendsto_integral_trace (fun l => hI_met _ (hJ_sub_I (x l).2))
        (hI_met _ (hJ_sub_I b.2))
        (((hγ.continuous.comp continuous_subtype_val).tendsto b).comp hx)
        (((hγ.continuous_deriv.comp continuous_subtype_val).tendsto b).comp hx)).1
    have htr_cont : ContinuousOn (fun t => ∫ x, planeTrace (γ t) (γ' t) ⟨x, ⊤⟩ ∂(areaMeasure (γ t) M id)) J := by
      refine continuousOn_iff_continuous_domRestrict.2 (SeqContinuous.continuous fun x b hx => ?_)
      exact (tendsto_integral_trace (fun l => hI_met _ (hJ_sub_I (x l).2))
        (hI_met _ (hJ_sub_I b.2))
        (((hγ.continuous.comp continuous_subtype_val).tendsto b).comp hx)
        (((hγ.continuous_deriv.comp continuous_subtype_val).tendsto b).comp hx)).2
    exact ((continuousOn_const.mul (hvol_cont.rpow_const fun t ht =>
      Or.inl (totalVolume_pos (hI_met t (hJ_sub_I ht))).ne')).mul (continuousOn_const.mul htr_cont))
  have hderiv_pos := ae_exists_deriv_lt hLipK hlim hf_deriv hf'_cont
  have hLipK_neg : ∀ q, LipschitzOnWith (L * C).toNNReal (fun t => -h q t) J := fun q =>
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      have h1 := (hLipK q).dist_le_mul x hx y hy
      rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
      exact h1
  have hderiv_neg := ae_exists_deriv_lt hLipK_neg (fun t ht => (hlim t ht).neg)
    (fun t ht => (hf_deriv t ht).neg) hf'_cont.neg
  have hae : ∀ᵐ t : ℝ, t ∈ J → t ∉ Bad := by
    filter_upwards [hderiv_pos, hderiv_neg] with t hpos_t hneg_t htJ hbad
    rcases hbad with ⟨htI, hvol_ne, j, hzero⟩
    have hmt : γ t ∈ Met n M := hI_met t htI
    -- Show `f' t ≠ 0` from `deriv (totalVolume ∘ γ) t ≠ 0`.
    have hvol_deriv : deriv (fun s => totalVolume (γ s)) t =
        (1 / 2 : ℝ) * ∫ x, planeTrace (γ t) (γ' t) ⟨x, ⊤⟩ ∂(areaMeasure (γ t) M id) := by
      rw [(hasDerivAt_totalVolume hγ hmt).deriv]; ring
    have hf'_ne : f' t ≠ 0 := by
      simp only [f']
      rw [← hvol_deriv]
      have hm_pos : (0 : ℝ) < (m : ℝ) / (n : ℝ) := by
        have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact div_pos hm0 hn0
      have hv_pos : 0 < totalVolume (γ t) ^ (((m : ℝ) / (n : ℝ)) - 1) :=
        Real.rpow_pos_of_pos (totalVolume_pos hmt) _
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hcW.ne' hm_pos.ne') hv_pos.ne') hvol_ne
    -- Whenever `h q` is differentiable at `t` with `q + 1 ≥ j`, `Theorem 1.6` gives `deriv (h q) t = 0`!
    have hderiv_zero : ∀ q, j ≤ q + 1 → DifferentiableAt ℝ (h q) t → deriv (h q) t = 0 := by
      intro q hqj hdiff
      have hdw : DifferentiableAt ℝ (w q) t := by
        refine (hdiff.mul_const (r q)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        exact (mul_inv_cancel_right₀ (hr_pos q).ne' (w q s)).symm
      obtain ⟨Vminus, Vplus, hVm, hVp, hle, hge⟩ :=
        hEnv h2 h1 hmn hM hgen (q + 1) (by omega) γ γ' t (Ioo a b) isOpen_Ioo htI hI_met hγ hmt
          (deriv (w q) t) hdw.hasDerivAt
      have hDminus : massDerivative (γ t) (γ' t) Vminus = 0 :=
        massDerivative_eq_zero_of_weight_zero hU (hconst t htI) (hzero (q + 1) hqj hmt Vminus hVm)
      have hDplus : massDerivative (γ t) (γ' t) Vplus = 0 :=
        massDerivative_eq_zero_of_weight_zero hU (hconst t htI) (hzero (q + 1) hqj hmt Vplus hVp)
      rw [hDminus] at hle
      rw [hDplus] at hge
      have hdw0 : deriv (w q) t = 0 := le_antisymm hge hle
      change deriv (fun s => w q s * r q) t = 0
      rw [deriv_mul_const_field, hdw0, zero_mul]
    rcases lt_or_gt_of_ne hf'_ne with hlt | hgt
    · obtain ⟨q, hqj, hdiff, hlt'⟩ := hpos_t htJ (-f' t / 2) (by linarith) j
      have h0 := hderiv_zero q (by omega) hdiff
      linarith
    · obtain ⟨q, hqj, hdiff_neg, hlt'⟩ := hneg_t htJ (f' t / 2) (by linarith) j
      have hdiff : DifferentiableAt ℝ (h q) t := by
        have hEq : h q = fun s => -(-h q s) := by funext s; ring
        rw [hEq]; exact hdiff_neg.neg
      have h0 := hderiv_zero q (by omega) hdiff
      have hdn : deriv (fun s => -h q s) t = -deriv (h q) t := deriv.neg
      rw [hdn, h0, neg_zero] at hlt'
      linarith
  refine ⟨Bad ∩ J, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hJ₀)),
    measure_mono_null (t := {t : ℝ | ¬ (t ∈ J → t ∉ Bad)}) (fun t ht => by
      simp only [mem_ofPred_eq, not_imp, not_not]
      exact ⟨ht.2, ht.1⟩) (ae_iff.1 hae)⟩

end MinimalEquidistribution
