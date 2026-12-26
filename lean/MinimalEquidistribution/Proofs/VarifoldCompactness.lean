/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.Section5Shy
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of `Plane n M`, Weak-* Sequential Compactness of Varifolds, and Pitts Metric Convergence

We prove:
* **`planeEmbed_injective`, `isInducing_planeEmbed`, `isCompact_range_planeEmbed`:** for any ambient embedding `A : Ambient M`, `planeEmbed A` is a
  closed topological embedding of `Plane n M` onto a compact subset of
  `Eu A.N × (Eu A.N →L[ℝ] Eu A.N)`, yielding `CompactSpace (Plane n M)`, `T2Space (Plane n M)`,
  and `SecondCountableTopology (Plane n M)`.
* **`varifold_seqCompact_of_mass_le`:** Banach--Alaoglu sequential compactness for bounded-mass
  Borel measures on `Plane n M` (via diagonal extraction on a dense sequence in `C(Plane n M, ℝ)`
  and Mathlib's `RealRMK.rieszMeasure`).
* **`tendsto_pittsDist_of_varifoldTendsto`:** on bounded-mass sequences, `VarifoldTendsto V W`
  implies `pittsDist (V j) W → 0` (via `BoundedContinuousFunction.arzela_ascoli`).
In `AlmostMinCore`, `varifoldTendsto_of_pittsDist_tendsto` proves the converse.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction CompactlySupported
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Part 1: `Plane n M` is compact Hausdorff and second countable -/

/-- `planeEmbed A` is injective on `Plane n M`. -/
theorem planeEmbed_injective (A : Ambient M) : Function.Injective (planeEmbed A) := by
  intro P Q h
  have hpt_eq : P.pt = Q.pt := A.e.2.2.1 (congrArg Prod.fst h)
  cases P with
  | mk px pdir =>
    cases Q with
    | mk qx qdir =>
      dsimp only at hpt_eq
      subst hpt_eq
      congr 1
      have hproj : (A.e.image ⟨px, pdir⟩).starProjection = (A.e.image ⟨px, qdir⟩).starProjection :=
        congrArg Prod.snd h
      have himg : A.e.image ⟨px, pdir⟩ = A.e.image ⟨px, qdir⟩ := by
        ext v
        rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff, hproj]
      ext v
      have hinj := A.e.2.2.2 px
      constructor
      · intro hv
        have hmem : (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 px) v ∈ A.e.image ⟨px, qdir⟩ := by
          rw [← himg]; exact ⟨v, hv, rfl⟩
        rcases hmem with ⟨w, hw, hwv⟩
        rwa [← hinj hwv]
      · intro hv
        have hmem : (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 px) v ∈ A.e.image ⟨px, pdir⟩ := by
          rw [himg]; exact ⟨v, hv, rfl⟩
        rcases hmem with ⟨w, hw, hwv⟩
        rwa [← hinj hwv]

set_option synthInstance.maxHeartbeats 400000 in
/-- Helper: `starProjection` onto the range of an injective linear map `B : Eu d →L[ℝ] Eu N'`
depends continuously on `B`. -/
private theorem continuousAt_starProjection_clm {d N' : ℕ}
    {B₀ : Eu d →L[ℝ] Eu N'} (hi : Function.Injective B₀) :
    ContinuousAt (fun B : Eu d →L[ℝ] Eu N' => B.range.starProjection) B₀ := by
  have hgram_unit : IsUnit (B₀.adjoint.comp B₀) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
    change (B₀.adjoint.comp B₀).ker = ⊥
    rw [ContinuousLinearMap.ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.2 hi
  obtain ⟨u, hu⟩ := hgram_unit
  have hadj : Continuous (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Eu d) (F := Eu N')) :=
    ContinuousLinearMap.adjoint.continuous
  have hgram_cont : Continuous (fun B : Eu d →L[ℝ] Eu N' => B.adjoint.comp B) :=
    hadj.clm_comp continuous_id
  have hinv_at : ContinuousAt (Ring.inverse : (Eu d →L[ℝ] Eu d) → (Eu d →L[ℝ] Eu d))
      (B₀.adjoint.comp B₀) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hinv_cont : ContinuousAt (fun B : Eu d →L[ℝ] Eu N' => Ring.inverse (B.adjoint.comp B)) B₀ :=
    hinv_at.comp (f := fun B : Eu d →L[ℝ] Eu N' => B.adjoint.comp B) hgram_cont.continuousAt
  have hopen : ∀ᶠ B in 𝓝 B₀, IsUnit (B.adjoint.comp B) :=
    hgram_cont.continuousAt (Units.isOpen.mem_nhds ⟨u, hu⟩)
  have hcont : ContinuousAt
      (fun B : Eu d →L[ℝ] Eu N' => (B.comp (Ring.inverse (B.adjoint.comp B))).comp B.adjoint) B₀ :=
    (continuousAt_id.clm_comp hinv_cont).clm_comp hadj.continuousAt
  refine hcont.congr ?_
  filter_upwards [hopen] with B ⟨v, hv⟩
  apply ContinuousLinearMap.ext
  intro x
  have hright : B.adjoint.comp (B.comp (Ring.inverse (B.adjoint.comp B))) =
      ContinuousLinearMap.id ℝ (Eu d) := by
    change (B.adjoint.comp B) * Ring.inverse (B.adjoint.comp B) = 1
    rw [← hv, Ring.inverse_unit]
    exact congrArg (fun w : (Eu d →L[ℝ] Eu d)ˣ => (w : Eu d →L[ℝ] Eu d)) (mul_inv_cancel v)
  have hmem : B (Ring.inverse (B.adjoint.comp B) (B.adjoint x)) ∈ B.range := ⟨_, rfl⟩
  have horth : x - B (Ring.inverse (B.adjoint.comp B) (B.adjoint x)) ∈ B.rangeᗮ := by
    rw [ContinuousLinearMap.orthogonal_range]
    change B.adjoint (x - B (Ring.inverse (B.adjoint.comp B) (B.adjoint x))) = 0
    have h1 := congrArg (fun L : Eu d →L[ℝ] Eu d => L (B.adjoint x)) hright
    rw [map_sub]
    change B.adjoint x - (B.adjoint.comp (B.comp (Ring.inverse (B.adjoint.comp B)))) (B.adjoint x) = 0
    rw [h1]; simp
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem horth).symm

/-- Helper: the trace of a continuous linear endomorphism of `Eu N'` is continuous. -/
private theorem continuous_trace_clm (N' : ℕ) :
    Continuous (fun Q : Eu N' →L[ℝ] Eu N' => LinearMap.trace ℝ (Eu N') Q.toLinearMap) :=
  LinearMap.continuous_of_finiteDimensional
    ((LinearMap.trace ℝ (Eu N')).comp (ContinuousLinearMap.coeLM ℝ))

/-- Helper: the trace of the orthogonal projection onto a subspace `W ≤ Eu N'` is `finrank ℝ W`. -/
private theorem trace_starProjection_eq_finrank {N' : ℕ} (W : Submodule ℝ (Eu N')) :
    LinearMap.trace ℝ (Eu N') W.starProjection.toLinearMap = (Module.finrank ℝ W : ℝ) := by
  let bW := stdOrthonormalBasis ℝ W
  let bO := stdOrthonormalBasis ℝ Wᗮ
  let e : (W × Wᗮ) ≃ₗ[ℝ] Eu N' := W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal
  let b : Module.Basis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ (Eu N') :=
    (bW.toBasis.prod bO.toBasis).map e
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fintype.sum_sum_type]
  have h1 : ∀ i, (LinearMap.toMatrix b b W.starProjection.toLinearMap) (Sum.inl i) (Sum.inl i) = 1 := fun i => by
    have hbi : b (Sum.inl i) = (bW i : Eu N') := by
      simp only [b, e, Module.Basis.map_apply, Module.Basis.prod_apply, OrthonormalBasis.coe_toBasis]
      change (W.subtype.coprod Wᗮ.subtype) (bW i, 0) = ↑(bW i)
      simp
    have hproj : W.starProjection (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]; exact Submodule.starProjection_eq_self_iff.2 (bW i).2
    rw [LinearMap.toMatrix_apply]
    change (b.repr (W.starProjection (b (Sum.inl i)))) (Sum.inl i) = 1
    rw [hproj, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, (LinearMap.toMatrix b b W.starProjection.toLinearMap) (Sum.inr j) (Sum.inr j) = 0 := fun j => by
    have hbj : b (Sum.inr j) = (bO j : Eu N') := by
      simp only [b, e, Module.Basis.map_apply, Module.Basis.prod_apply, OrthonormalBasis.coe_toBasis]
      change (W.subtype.coprod Wᗮ.subtype) (0, bO j) = ↑(bO j)
      simp
    have hproj : W.starProjection (b (Sum.inr j)) = 0 := by
      rw [hbj]; exact (Submodule.starProjection_apply_eq_zero_iff W).2 (bO j).2
    rw [LinearMap.toMatrix_apply]
    change (b.repr (W.starProjection (b (Sum.inr j)))) (Sum.inr j) = 0
    rw [hproj, map_zero, Finsupp.zero_apply]
  simp [h1, h2]

/-- Auxiliary wrapper of `Plane n M` equipped solely with the topology induced by `planeEmbed A`,
avoiding any clash with the ambient `TopologicalSpace (Plane n M)` instance. -/
private structure PlaneWith (A : Ambient M) : Type where
  val : Plane n M

private noncomputable local instance instTopPlaneWith (A : Ambient M) :
    TopologicalSpace (PlaneWith A) :=
  TopologicalSpace.induced (fun P : PlaneWith A => planeEmbed A P.val) inferInstance

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 600000 in
/-- `planeEmbed A` induces the topology of `Plane n M`. -/
theorem isInducing_planeEmbed (A : Ambient M) : Topology.IsInducing (planeEmbed A) := by
  rw [Topology.isInducing_iff]
  refine le_antisymm (continuous_iff_le_induced.1 (continuous_planeEmbed A)) ?_
  refine le_iInf fun N' => le_iInf fun e' => ?_
  rw [← continuous_iff_le_induced]
  suffices hW : Continuous (fun P : PlaneWith A => (e'.1 P.val.pt, (e'.image P.val).starProjection)) by
    rw [continuous_def] at hW ⊢
    intro U hU
    have h1 := hW U hU
    rw [isOpen_induced_iff] at h1 ⊢
    rcases h1 with ⟨V, hV, hEq⟩
    exact ⟨V, hV, by ext P; exact (congrArg (fun S => PlaneWith.mk P ∈ S) hEq).to_iff⟩
  have hcont_A : Continuous (fun P : PlaneWith A => planeEmbed A P.val) :=
    continuous_induced_dom
  have hcont_pt : Continuous (fun P : PlaneWith A => P.val.pt) := by
    have h1 : Continuous (fun P : PlaneWith A => A.ρ (A.e.1 P.val.pt)) :=
      A.smooth.continuousOn.comp_continuous (continuous_fst.comp hcont_A)
        fun P => A.subset_O (A.range_subset ⟨P.val.pt, rfl⟩)
    simpa [A.retract] using h1
  refine (e'.2.1.continuous.comp hcont_pt).prodMk ?_
  rw [continuous_iff_continuousAt]
  intro P₀
  let d := Module.finrank ℝ (A.e.image P₀.val)
  let b₀ := stdOrthonormalBasis ℝ (A.e.image P₀.val)
  let v_frame : PlaneWith A → (Eu d →L[ℝ] Eu A.N) := fun P =>
    LinearMap.toContinuousLinearMap <|
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ fun i => (A.e.image P.val).starProjection (b₀ i : Eu A.N)
  have hv_cont : Continuous v_frame := by
    have hlin_cont : Continuous (fun Q : Eu A.N →L[ℝ] Eu A.N =>
        LinearMap.toContinuousLinearMap <|
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ fun i => Q (b₀ i : Eu A.N)) := by
      let L : (Eu A.N →L[ℝ] Eu A.N) →ₗ[ℝ] (Eu d →L[ℝ] Eu A.N) :=
        { toFun := fun Q => LinearMap.toContinuousLinearMap <|
            (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ fun i => Q (b₀ i : Eu A.N)
          map_add' := fun Q₁ Q₂ => by
            apply ContinuousLinearMap.ext; intro x
            rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
            simp [map_sum, map_smul, Finset.sum_add_distrib, smul_add]
          map_smul' := fun r Q => by
            apply ContinuousLinearMap.ext; intro x
            rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
            simp only [smul_apply, map_sum, map_smul, LinearMap.coe_toContinuousLinearMap']
            refine Finset.sum_congr rfl fun i _ => ?_
            have hb : (EuclideanSpace.basisFun (Fin d) ℝ) i =
                (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i := rfl
            rw [hb, Module.Basis.constr_basis, Module.Basis.constr_basis]
            rfl }
      exact L.continuous_of_finiteDimensional
    exact hlin_cont.comp (continuous_snd.comp hcont_A)
  have hcomp_cd : ContDiffOn ℝ ∞ (e'.1 ∘ A.ρ) A.O :=
    (contMDiffOn_iff_contDiffOn (f := e'.1 ∘ A.ρ)).1 (e'.2.1.comp_contMDiffOn A.smooth)
  let T : PlaneWith A → (Eu A.N →L[ℝ] Eu N') := fun P => fderiv ℝ (e'.1 ∘ A.ρ) (A.e.1 P.val.pt)
  have hT_cont : Continuous T := by
    have hfd_cont : ContinuousOn (fderiv ℝ (e'.1 ∘ A.ρ)) A.O := by
      have h1 := hcomp_cd.continuousOn_fderivWithin A.isOpen.uniqueDiffOn (by simp)
      exact h1.congr fun z hz => (fderivWithin_of_isOpen A.isOpen hz).symm
    exact hfd_cont.comp_continuous (continuous_fst.comp hcont_A)
      fun P => A.subset_O (A.range_subset ⟨P.val.pt, rfl⟩)
  let B : PlaneWith A → (Eu d →L[ℝ] Eu N') := fun P => (T P).comp (v_frame P)
  have hB_cont : Continuous B := hT_cont.clm_comp hv_cont
  have hT_eq : ∀ (P : PlaneWith A) (w : TangentSpace (𝓡 n) P.val.pt),
      T P (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.val.pt w) = mfderiv (𝓡 n) (𝓡 N') e'.1 P.val.pt w := by
    intro P w
    have heρ : (e'.1 ∘ A.ρ) ∘ A.e.1 = e'.1 := by funext x; simp [A.retract]
    have hdiff : DifferentiableAt ℝ (e'.1 ∘ A.ρ) (A.e.1 P.val.pt) :=
      (hcomp_cd.contDiffAt (A.isOpen.mem_nhds (A.subset_O (A.range_subset ⟨P.val.pt, rfl⟩)))).differentiableAt (by simp)
    have hmd1 : MDifferentiableAt (𝓡 A.N) (𝓡 N') (e'.1 ∘ A.ρ) (A.e.1 P.val.pt) := hdiff.mdifferentiableAt
    have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 P.val.pt := A.e.2.1.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 N') P.val.pt hmd1 hmd2
    rw [heρ] at hcomp
    have h1 := congrArg (fun L => L w) hcomp
    have hmfe : mfderiv (𝓡 A.N) (𝓡 N') (e'.1 ∘ A.ρ) (A.e.1 P.val.pt) = T P := mfderiv_eu hdiff
    rw [hmfe] at h1
    exact h1.symm
  have hv₀_val : ∀ z : Eu d, v_frame P₀ z = ∑ i : Fin d, z i • (b₀ i : Eu A.N) := fun z => by
    have hz : z = ∑ i : Fin d, z i • EuclideanSpace.basisFun (Fin d) ℝ i := by
      simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z).symm
    conv_lhs => rw [hz, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    have hv_i : v_frame P₀ (EuclideanSpace.basisFun (Fin d) ℝ i) =
        (A.e.image P₀.val).starProjection (b₀ i : Eu A.N) := by
      simp [v_frame]
    rw [hv_i]
    exact Submodule.starProjection_eq_self_iff.2 (b₀ i).2
  have hv₀_inj : Function.Injective (v_frame P₀) := by
    intro x y hxy
    rw [hv₀_val x, hv₀_val y] at hxy
    have hsub : ∑ i : Fin d, (x i - y i) • (b₀ i : Eu A.N) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hxy, sub_self]
    have hsub' : ∑ i : Fin d, (x i - y i) • b₀ i = (0 : A.e.image P₀.val) :=
      Subtype.ext (by simpa using hsub)
    have hlin := Fintype.linearIndependent_iff.1 b₀.toBasis.linearIndependent (fun i => x i - y i) hsub'
    ext i; linarith [hlin i]
  have hB₀_inj : Function.Injective (B P₀) := by
    intro x y hxy
    apply hv₀_inj
    have hmem : ∀ z : Eu d, v_frame P₀ z ∈ A.e.image P₀.val := fun z => by
      rw [hv₀_val z]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b₀ i).2
    rcases hmem x with ⟨wx, _, hwx⟩
    rcases hmem y with ⟨wy, _, hwy⟩
    change (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P₀.val.pt) wx = v_frame P₀ x at hwx
    change (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P₀.val.pt) wy = v_frame P₀ y at hwy
    have h1 : T P₀ (v_frame P₀ x) = T P₀ (v_frame P₀ y) := hxy
    rw [← hwx, ← hwy, hT_eq P₀ wx, hT_eq P₀ wy] at h1
    have hw_eq : wx = wy := e'.2.2.2 P₀.val.pt h1
    rw [← hwx, ← hwy, hw_eq]
  have hnear_dim : ∀ᶠ P : PlaneWith A in 𝓝 P₀, Module.finrank ℝ (A.e.image P.val) = d := by
    let f_tr : PlaneWith A → ℝ := fun P =>
      LinearMap.trace ℝ (Eu A.N) (planeEmbed A P.val).2.toLinearMap
    have htr : Continuous f_tr :=
      (continuous_trace_clm A.N).comp (continuous_snd.comp hcont_A)
    have htr_eq : ∀ P : PlaneWith A, f_tr P = (Module.finrank ℝ (A.e.image P.val) : ℝ) := fun P =>
      trace_starProjection_eq_finrank (A.e.image P.val)
    have hnhds : f_tr ⁻¹' Metric.ball (f_tr P₀) (1 / 2) ∈ 𝓝 P₀ :=
      htr.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f_tr P₀) (by norm_num))
    filter_upwards [hnhds] with P hP
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, htr_eq P, htr_eq P₀] at hP
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |(Module.finrank ℝ (A.e.image P.val) : ℝ) - (d : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : (Module.finrank ℝ (A.e.image P.val) : ℝ) < d := Nat.cast_lt.2 hlt
        rw [abs_of_neg (sub_neg.2 hlt')]
        have : Module.finrank ℝ (A.e.image P.val) + 1 ≤ d := hlt
        have : (Module.finrank ℝ (A.e.image P.val) : ℝ) + 1 ≤ d := by exact_mod_cast this
        linarith
      · have hgt' : (d : ℝ) < Module.finrank ℝ (A.e.image P.val) := Nat.cast_lt.2 hgt
        rw [abs_of_pos (sub_pos.2 hgt')]
        have : d + 1 ≤ Module.finrank ℝ (A.e.image P.val) := hgt
        have : (d : ℝ) + 1 ≤ Module.finrank ℝ (A.e.image P.val) := by exact_mod_cast this
        linarith
    linarith
  have hnear_inj : ∀ᶠ P : PlaneWith A in 𝓝 P₀, Function.Injective (v_frame P) := by
    have hunit : IsUnit ((v_frame P₀).adjoint.comp (v_frame P₀)) := by
      rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
      change ((v_frame P₀).adjoint.comp (v_frame P₀)).ker = ⊥
      rw [ContinuousLinearMap.ker_adjoint_comp_self]
      exact LinearMap.ker_eq_bot.2 hv₀_inj
    have hgram_clm : Continuous (fun L : Eu d →L[ℝ] Eu A.N => L.adjoint.comp L) :=
      ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id
    have hgram_cont : Continuous (fun P : PlaneWith A => (v_frame P).adjoint.comp (v_frame P)) :=
      hgram_clm.comp hv_cont
    filter_upwards [hgram_cont.continuousAt (Units.isOpen.mem_nhds hunit)] with P hP
    change IsUnit ((v_frame P).adjoint.comp (v_frame P)) at hP
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot] at hP
    change ((v_frame P).adjoint.comp (v_frame P)).ker = ⊥ at hP
    rw [ContinuousLinearMap.ker_adjoint_comp_self] at hP
    exact LinearMap.ker_eq_bot.1 hP
  have hcont_B : ContinuousAt (fun P : PlaneWith A => (B P).range.starProjection) P₀ :=
    (continuousAt_starProjection_clm hB₀_inj).comp hB_cont.continuousAt
  refine hcont_B.congr ?_
  filter_upwards [hnear_dim, hnear_inj] with P hdim hinj
  congr 1
  have hv_range : (v_frame P).range = A.e.image P.val := by
    have hle : (v_frame P).range ≤ A.e.image P.val := by
      rintro _ ⟨z, rfl⟩
      have hz : z = ∑ i : Fin d, z i • EuclideanSpace.basisFun (Fin d) ℝ i := by
        simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z).symm
      rw [hz, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hv_i : v_frame P (EuclideanSpace.basisFun (Fin d) ℝ i) =
          (A.e.image P.val).starProjection (b₀ i : Eu A.N) := by
        simp [v_frame]
      change (v_frame P) ((EuclideanSpace.basisFun (Fin d) ℝ) i) ∈ A.e.image P.val
      rw [hv_i]
      exact Submodule.starProjection_apply_mem _ _
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin, hdim]
  ext v
  simp only [LinearMap.mem_range, B]
  constructor
  · rintro ⟨z, rfl⟩
    have hvz : v_frame P z ∈ A.e.image P.val := hv_range ▸ ⟨z, rfl⟩
    rcases hvz with ⟨w, hw, hweq⟩
    change (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.val.pt) w = v_frame P z at hweq
    change T P (v_frame P z) ∈ e'.image P.val
    rw [← hweq, hT_eq P w]
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hmem : (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.val.pt) w ∈ (v_frame P).range :=
      hv_range.symm ▸ ⟨w, hw, rfl⟩
    rcases hmem with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change T P (v_frame P z) = mfderiv (𝓡 n) (𝓡 N') e'.1 P.val.pt w
    have hz' : v_frame P z = mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.val.pt w := hz
    rw [hz', hT_eq P w]

/-- The image `range (planeEmbed A)` is compact in `Eu A.N × (Eu A.N →L[ℝ] Eu A.N)`. -/
theorem isCompact_range_planeEmbed (A : Ambient M) : IsCompact (range (planeEmbed A)) := by
  -- Closed subset of the compact product `(A.e.1 '' univ) × closedBall 0 1`!
  have hprod_comp : IsCompact ((A.e.1 '' univ) ×ˢ Metric.closedBall (0 : Eu A.N →L[ℝ] Eu A.N) 1) :=
    (isCompact_univ.image A.e.2.1.continuous).prod (isCompact_closedBall 0 1)
  refine hprod_comp.of_isClosed_subset ?_ ?_
  · -- Show `range (planeEmbed A)` is closed: `(z, Q) ∈ range (planeEmbed A)` iff
    -- `z ∈ A.e.1 '' univ ∧ Q.adjoint = Q ∧ Q.comp Q = Q ∧ P_TM(A.ρ z).comp Q = Q`!
    let P_TM : Eu A.N → (Eu A.N →L[ℝ] Eu A.N) := fun z =>
      (A.e.image ⟨A.ρ z, ⊤⟩).starProjection
    have hPTM_cont : ContinuousOn P_TM (A.e.1 '' univ) := by
      have h1 : Continuous (fun x : M => (A.e.image ⟨x, ⊤⟩).starProjection) :=
        (continuous_snd.comp (continuous_planeEmbed A)).comp continuous_topPlane
      have h2 : ContinuousOn (fun z => (A.e.image ⟨A.ρ z, ⊤⟩).starProjection) A.O :=
        h1.comp_continuousOn A.smooth.continuousOn
      exact h2.mono (by rw [image_univ]; exact A.range_subset.trans A.subset_O)
    have hPTM_eq : ∀ x : M, P_TM (A.e.1 x) = (A.e.image ⟨x, ⊤⟩).starProjection := fun x =>
      congrArg (fun y : M => (A.e.image ⟨y, ⊤⟩).starProjection) (A.retract x)
    have hEq : range (planeEmbed A) =
        {p : Eu A.N × (Eu A.N →L[ℝ] Eu A.N) |
          p.1 ∈ A.e.1 '' univ ∧ p.2.adjoint = p.2 ∧ p.2.comp p.2 = p.2 ∧
          (P_TM p.1).comp p.2 = p.2} := by
      ext ⟨z, Q⟩
      simp only [mem_range, mem_ofPred_eq]
      constructor
      · rintro ⟨P, hP⟩
        have hz : A.e.1 P.pt = z := congrArg Prod.fst hP
        have hQ : (A.e.image P).starProjection = Q := congrArg Prod.snd hP
        refine ⟨⟨P.pt, mem_univ _, hz⟩, ?_, ?_, ?_⟩
        · rw [← hQ]
          refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
          rw [ContinuousLinearMap.adjoint_inner_left, Submodule.inner_starProjection_left_eq_right]
        · rw [← hQ]; exact ContinuousLinearMap.ext fun v => by
            simp [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
        · rw [← hz, ← hQ, hPTM_eq P.pt]
          apply ContinuousLinearMap.ext; intro v
          simp only [ContinuousLinearMap.comp_apply]
          have hv : (A.e.image P).starProjection v ∈ A.e.image ⟨P.pt, ⊤⟩ := by
            rcases Submodule.starProjection_apply_mem (A.e.image P) v with ⟨w, _, hw⟩
            exact ⟨w, trivial, hw⟩
          exact Submodule.starProjection_eq_self_iff.2 hv
      · rintro ⟨⟨x, _, rfl⟩, hadj, hidem, hTM⟩
        -- Since `Q` is self-adjoint idempotent, `Q = Q.range.starProjection`, and `Q.range ≤ A.e.image ⟨x, ⊤⟩`!
        have hQ_sub : Q.range ≤ A.e.image ⟨x, ⊤⟩ := by
          rintro _ ⟨v, rfl⟩
          have h1 : P_TM (A.e.1 x) (Q v) = Q v := congrArg (fun L => L v) hTM
          rw [hPTM_eq x] at h1
          exact Submodule.starProjection_eq_self_iff.1 h1
        let dP : Submodule ℝ (TangentSpace (𝓡 n) x) :=
          Q.range.comap (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x).toLinearMap
        refine ⟨⟨x, dP⟩, Prod.ext rfl ?_⟩
        have himg_eq : A.e.image ⟨x, dP⟩ = Q.range := by
          ext w
          simp only [EuclideanEmbedding.image, dP]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hw
            rcases hQ_sub hw with ⟨u, _, rfl⟩
            exact ⟨u, hw, rfl⟩
        change (A.e.image ⟨x, dP⟩).starProjection = Q
        rw [himg_eq]
        apply ContinuousLinearMap.ext; intro v
        have hmem : Q v ∈ Q.range := ⟨v, rfl⟩
        have horth : v - Q v ∈ Q.rangeᗮ := by
          rw [ContinuousLinearMap.orthogonal_range]
          change Q.adjoint (v - Q v) = 0
          rw [hadj, map_sub]
          have h2 : Q (Q v) = Q v := congrArg (fun L => L v) hidem
          rw [h2, sub_self]
        exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
    rw [hEq]
    have hclosed_img : IsClosed (A.e.1 '' univ) := (isCompact_univ.image A.e.2.1.continuous).isClosed
    have hclosed_base : IsClosed {p : Eu A.N × (Eu A.N →L[ℝ] Eu A.N) |
        p.1 ∈ A.e.1 '' univ ∧ p.2.adjoint = p.2 ∧ p.2.comp p.2 = p.2} :=
      (hclosed_img.preimage continuous_fst).inter
        ((isClosed_eq (ContinuousLinearMap.adjoint.continuous.comp continuous_snd) continuous_snd).inter
          (isClosed_eq (continuous_snd.clm_comp continuous_snd) continuous_snd))
    -- Express the final condition as a closed subset of `hclosed_base` using `ContinuousOn P_TM`!
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu hp
    have hp_base : p.1 ∈ A.e.1 '' univ ∧ p.2.adjoint = p.2 ∧ p.2.comp p.2 = p.2 :=
      hclosed_base.isSeqClosed (fun j => ⟨(hu j).1, (hu j).2.1, (hu j).2.2.1⟩) hp
    refine ⟨hp_base.1, hp_base.2.1, hp_base.2.2, ?_⟩
    have hP_lim : Tendsto (fun j => P_TM (u j).1) atTop (𝓝 (P_TM p.1)) :=
      (hPTM_cont p.1 hp_base.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (continuous_fst.tendsto p |>.comp hp)
          (Eventually.of_forall fun j => (hu j).1))
    have hcomp_cont : Continuous (fun q : (Eu A.N →L[ℝ] Eu A.N) × (Eu A.N →L[ℝ] Eu A.N) => q.1.comp q.2) :=
      continuous_fst.clm_comp continuous_snd
    have hcomp_lim : Tendsto (fun j => (P_TM (u j).1).comp (u j).2) atTop (𝓝 ((P_TM p.1).comp p.2)) :=
      (hcomp_cont.continuousAt.tendsto).comp (hP_lim.prodMk_nhds (continuous_snd.tendsto p |>.comp hp))
    have h2_lim : Tendsto (fun j => (u j).2) atTop (𝓝 p.2) := continuous_snd.tendsto p |>.comp hp
    exact tendsto_nhds_unique (hcomp_lim.congr fun j => (hu j).2.2.2) h2_lim
  · rintro _ ⟨P, rfl⟩
    refine ⟨⟨P.pt, mem_univ _, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
      (Submodule.norm_starProjection_apply_le (A.e.image P) v).trans (by rw [one_mul])

/-- `Plane n M` is a compact topological space. -/
instance compactSpace_plane : CompactSpace (Plane n M) := by
  let A := canonicalAmbient M
  refine ⟨?_⟩
  rw [(isInducing_planeEmbed A).isCompact_iff, image_univ]
  exact isCompact_range_planeEmbed A

/-- `Plane n M` is Hausdorff (`T2Space`). -/
instance t2Space_plane : T2Space (Plane n M) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_planeEmbed (canonicalAmbient M),
    planeEmbed_injective (canonicalAmbient M)⟩

/-- `Plane n M` is second countable. -/
instance secondCountable_plane : SecondCountableTopology (Plane n M) :=
  (isInducing_planeEmbed (canonicalAmbient M)).secondCountableTopology

/-! ### Part 2: Weak-* sequential compactness of bounded-mass varifolds (`RealRMK.rieszMeasure`) -/

/-- Diagonal subsequence extraction: given `u : ℕ → ℕ → ℝ` bounded in each row `k` by `C k`,
there exists a strictly increasing `φ : ℕ → ℕ` such that `j ↦ u k (φ j)` converges for every `k`. -/
theorem exists_subseq_forall_tendsto {u : ℕ → ℕ → ℝ} {C : ℕ → ℝ}
    (hbdd : ∀ k j, |u k j| ≤ C k) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧ ∀ k, Tendsto (fun j => u k (φ j)) atTop (𝓝 (L k)) := by
  -- Build nested subsequences `ψ : ℕ → ℕ → ℕ` by recursion on `k` using `isCompact_Icc.isSeqCompact`.
  have hstep : ∀ (k : ℕ) (g : ℕ → ℕ),
      ∃ (σ : ℕ → ℕ) (l : ℝ), StrictMono σ ∧ Tendsto (fun j => u k (g (σ j))) atTop (𝓝 l) := by
    intro k g
    have hmem : ∀ j, u k (g j) ∈ Icc (-C k) (C k) := fun j => abs_le.1 (hbdd k (g j))
    obtain ⟨l, _, σ, hσ, hlim⟩ := isCompact_Icc.isSeqCompact hmem
    exact ⟨σ, l, hσ, hlim⟩
  choose σ_of l_of hσ_of hlim_of using hstep
  let ψ : ℕ → ℕ → ℕ := Nat.rec (σ_of 0 id) fun k prev => prev ∘ σ_of (k + 1) prev
  have hψ_strict : ∀ k, StrictMono (ψ k) := by
    intro k; induction k with
    | zero => exact hσ_of 0 id
    | succ k ih => exact ih.comp (hσ_of (k + 1) (ψ k))
  have hψ_lim : ∀ k, Tendsto (fun j => u k (ψ k j)) atTop (𝓝 (l_of k (Nat.casesOn k id fun k' => ψ k'))) := by
    intro k; cases k with
    | zero => exact hlim_of 0 id
    | succ k' => exact hlim_of (k' + 1) (ψ k')
  have hψ_sub : ∀ k₁ k₂, k₁ ≤ k₂ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ ψ k₂ = ψ k₁ ∘ τ := by
    intro k₁ k₂ h12
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, hEq⟩ := ih (Nat.le_add_right k₁ d)
      refine ⟨τ ∘ σ_of (k₁ + d + 1) (ψ (k₁ + d)), hτ.comp (hσ_of _ _), ?_⟩
      change ψ (k₁ + d) ∘ σ_of (k₁ + d + 1) (ψ (k₁ + d)) = _
      rw [hEq]; rfl
  let φ : ℕ → ℕ := fun j => ψ j j
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    obtain ⟨τ, hτ, hEq⟩ := hψ_sub j (j + 1) (Nat.le_succ j)
    have h1 : φ (j + 1) = ψ j (τ (j + 1)) := congrFun hEq (j + 1)
    rw [h1]
    exact hψ_strict j (lt_of_lt_of_le (Nat.lt_succ_self j) (hτ.id_le (j + 1)))
  refine ⟨φ, fun k => l_of k (Nat.casesOn k id fun k' => ψ k'), hφ_strict, fun k => ?_⟩
  -- For `j ≥ k`, `φ j = ψ j j = ψ k (τ_j j)` with `τ_j j ≥ j`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hψ_lim k)) ε hε
  refine ⟨max k N, fun j hj => ?_⟩
  have hkj : k ≤ j := le_trans (le_max_left k N) hj
  have hNj : N ≤ j := le_trans (le_max_right k N) hj
  obtain ⟨τ, hτ, hEq⟩ := hψ_sub k j hkj
  have h1 : φ j = ψ k (τ j) := congrFun hEq j
  rw [h1]
  exact hN (τ j) (hNj.trans (hτ.id_le j))

/-- **Banach--Alaoglu weak-* sequential compactness for bounded-mass varifolds on `Plane n M`:**
any sequence `V : ℕ → Measure (Plane n M)` with `V j univ ≠ ⊤` and `(V j).real univ ≤ A` has a
subsequence `φ` converging weakly (`VarifoldTendsto`) to a finite Borel measure `W` with
`W.real univ ≤ A`. -/
theorem varifold_seqCompact_of_mass_le {V : ℕ → Measure (Plane n M)} {A : ℝ}
    (hVfin : ∀ j, V j univ ≠ ⊤) (hVle : ∀ j, (V j).real univ ≤ A) :
    ∃ (φ : ℕ → ℕ) (W : Measure (Plane n M)), StrictMono φ ∧ W univ ≠ ⊤ ∧ W.real univ ≤ A ∧
      VarifoldTendsto (fun j => V (φ j)) W := by
  have hA0 : 0 ≤ A := measureReal_nonneg.trans (hVle 0)
  -- `C(Plane n M, ℝ)` is separable because `Plane n M` is compact metrizable!
  have : TopologicalSpace.SeparableSpace C(Plane n M, ℝ) := inferInstance
  obtain ⟨f, hf_dense⟩ := TopologicalSpace.exists_dense_seq C(Plane n M, ℝ)
  have hbdd : ∀ k j, |∫ P, f k P ∂(V j)| ≤ ‖f k‖ * A := by
    intro k j
    have : IsFiniteMeasure (V j) := ⟨(hVfin j).lt_top⟩
    calc |∫ P, f k P ∂(V j)|
        ≤ ∫ P, |f k P| ∂(V j) := abs_integral_le_integral_abs
      _ ≤ ∫ _P, ‖f k‖ ∂(V j) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
            (Eventually.of_forall fun P => by
              simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f k) P)
      _ = ‖f k‖ * (V j).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ ‖f k‖ * A := mul_le_mul_of_nonneg_left (hVle j) (norm_nonneg _)
  obtain ⟨φ, L, hφ, hL⟩ := exists_subseq_forall_tendsto hbdd
  -- Upgrade convergence from dense `f k` to ALL `g : C(Plane n M, ℝ)` via Cauchyness!
  have hconv_all : ∀ g : C(Plane n M, ℝ), ∃ l : ℝ, Tendsto (fun j => ∫ P, g P ∂(V (φ j))) atTop (𝓝 l) := by
    intro g
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨_, hi, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.1 (hf_dense g) _
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < ε / (4 * (A + 1)))))
    have hgk : ∀ P : Plane n M, |f k P - g P| ≤ ε / (4 * (A + 1)) := fun P => by
      have h1 := (ContinuousMap.dist_lt_iff (by positivity : (0 : ℝ) < ε / (4 * (A + 1)))).1 hi P
      rw [Real.dist_eq] at h1
      exact h1.le
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hL k).cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun j₁ hj₁ j₂ hj₂ => ?_⟩
    have hdiff_j : ∀ j, |∫ P, g P ∂(V (φ j)) - ∫ P, f k P ∂(V (φ j))| ≤ ε / 4 := fun j => by
      have : IsFiniteMeasure (V (φ j)) := ⟨(hVfin (φ j)).lt_top⟩
      have hg_int : Integrable g (V (φ j)) :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hf_int : Integrable (f k) (V (φ j)) :=
        (f k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hg_int hf_int]
      calc |∫ P, (g P - f k P) ∂(V (φ j))|
          ≤ ∫ P, |g P - f k P| ∂(V (φ j)) := abs_integral_le_integral_abs
        _ ≤ ∫ _P, (ε / (4 * (A + 1))) ∂(V (φ j)) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
              (Eventually.of_forall fun P => by dsimp only; rw [abs_sub_comm]; exact hgk P)
        _ = (ε / (4 * (A + 1))) * (V (φ j)).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ ≤ (ε / (4 * (A + 1))) * (A + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hVle (φ j)]) (by positivity)
        _ = ε / 4 := by field_simp
    have hmid := hN j₁ hj₁ j₂ hj₂
    rw [Real.dist_eq] at hmid ⊢
    have h1 := hdiff_j j₁; have h2 := hdiff_j j₂
    rw [abs_sub_comm (∫ P, g P ∂(V (φ j₂)))] at h2
    linarith [abs_sub_le (∫ P, g P ∂(V (φ j₁))) (∫ P, f k P ∂(V (φ j₁))) (∫ P, g P ∂(V (φ j₂))),
      abs_sub_le (∫ P, f k P ∂(V (φ j₁))) (∫ P, f k P ∂(V (φ j₂))) (∫ P, g P ∂(V (φ j₂)))]
  choose Λ_val hΛ_lim using hconv_all
  -- Package `Λ_val` as a positive linear functional on `C_c(Plane n M, ℝ)` and invoke `RealRMK.rieszMeasure`!
  let Λ : C_c(Plane n M, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => Λ_val g.toContinuousMap
      map_add' := fun g₁ g₂ => by
        have h1 := (hΛ_lim g₁.toContinuousMap).add (hΛ_lim g₂.toContinuousMap)
        have h2 := hΛ_lim (g₁ + g₂).toContinuousMap
        refine tendsto_nhds_unique h2 (h1.congr fun j => ?_)
        have : IsFiniteMeasure (V (φ j)) := ⟨(hVfin (φ j)).lt_top⟩
        exact (integral_add
          (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
      map_smul' := fun r g => by
        have h1 := (hΛ_lim g.toContinuousMap).const_mul r
        have h2 := hΛ_lim (r • g).toContinuousMap
        refine tendsto_nhds_unique h2 (h1.congr fun j => ?_)
        exact (integral_const_mul r _).symm
      monotone' := fun g₁ g₂ hle => by
        refine le_of_tendsto_of_tendsto (hΛ_lim g₁.toContinuousMap) (hΛ_lim g₂.toContinuousMap)
          (Eventually.of_forall fun j => ?_)
        have : IsFiniteMeasure (V (φ j)) := ⟨(hVfin (φ j)).lt_top⟩
        exact integral_mono
          (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hle }
  let W : Measure (Plane n M) := RealRMK.rieszMeasure Λ
  have hW_int : ∀ g : C(Plane n M, ℝ), ∫ P, g P ∂W = Λ_val g := fun g => by
    let gc : C_c(Plane n M, ℝ) := ⟨g, HasCompactSupport.of_compactSpace g⟩
    exact RealRMK.integral_rieszMeasure Λ gc
  have hW_fin : W univ ≠ ⊤ := by
    have h1 : W univ < ⊤ := isCompact_univ.measure_lt_top
    exact h1.ne
  have hW_le : W.real univ ≤ A := by
    have h1 : W.real univ = Λ_val (ContinuousMap.const _ (1 : ℝ)) := by
      have h2 := hW_int (ContinuousMap.const _ (1 : ℝ))
      simpa using h2
    rw [h1]
    exact le_of_tendsto (hΛ_lim (ContinuousMap.const _ (1 : ℝ))) (Eventually.of_forall fun j => by
      simpa using hVle (φ j))
  exact ⟨φ, W, hφ, hW_fin, hW_le, fun g => by
    have h1 := hW_int g.toContinuousMap
    have h2 := hΛ_lim g.toContinuousMap
    change Tendsto (fun j => ∫ P, (g.toContinuousMap : Plane n M → ℝ) P ∂(V (φ j))) atTop
      (𝓝 (∫ P, (g.toContinuousMap : Plane n M → ℝ) P ∂W))
    rwa [h1]⟩

/-- **Arzelà–Ascoli:** if `V j → W` weakly (`VarifoldTendsto`) with uniformly bounded mass, then
`pittsDist (V j) W → 0`. -/
theorem tendsto_pittsDist_of_varifoldTendsto {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hVfin : ∀ j, V j univ ≠ ⊤) (hWfin : W univ ≠ ⊤)
    (hlim : VarifoldTendsto V W) :
    Tendsto (fun j => pittsDist (V j) W) atTop (𝓝 0) := by
  -- Bounded mass `B` for `V j` and `W`:
  obtain ⟨B, hB⟩ := hlim.tendsto_mass.bddAbove_range
  let M_bd : ℝ := max (max B (W.real univ)) 0 + 1
  have hM_pos : 0 < M_bd := by positivity
  have hVle : ∀ j, (V j).real univ ≤ M_bd := fun j =>
    (hB ⟨j, rfl⟩).trans ((le_max_left B _).trans ((le_max_left _ 0).trans (by linarith)))
  have hWle : W.real univ ≤ M_bd :=
    (le_max_right B _).trans ((le_max_left _ 0).trans (by linarith))
  -- The set `F := {f : Plane n M →ᵇ ℝ | IsPittsTest M f}` is compact in `Plane n M →ᵇ ℝ` by Arzelà–Ascoli!
  let Fset : Set (Plane n M →ᵇ ℝ) := {f | IsPittsTest M f}
  have hF_closed : IsClosed Fset := by
    rw [← isSeqClosed_iff_isClosed]
    intro u f hu hf
    refine ⟨fun P => ?_, fun P Q => ?_⟩
    · exact le_of_tendsto (((BoundedContinuousFunction.evalCLM ℝ P).continuous.tendsto f).comp hf).abs
        (Eventually.of_forall fun j => (hu j).1 P)
    · have h1 := ((BoundedContinuousFunction.evalCLM ℝ P).continuous.tendsto f).comp hf
      have h2 := ((BoundedContinuousFunction.evalCLM ℝ Q).continuous.tendsto f).comp hf
      exact le_of_tendsto (h1.sub h2).abs (Eventually.of_forall fun j => (hu j).2 P Q)
  have hF_compact : IsCompact Fset := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Icc (-1 : ℝ) 1) isCompact_Icc Fset hF_closed
      (fun f P hf => abs_le.1 (hf.1 P)) ?_
    -- Equicontinuity of `Fset` at every `P₀ : Plane n M` follows from `|f P - f P₀| ≤ planeDist0 M P P₀`!
    intro P₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hcont : ContinuousAt (fun P => planeDist0 M P P₀) P₀ := by
      have h1 : ContinuousAt (fun P => planeDist0 M P₀ P) P₀ :=
        (continuous_planeDist (canonicalAmbient M) P₀).continuousAt
      exact h1.congr (Eventually.of_forall fun P => planeDist_symm _ _ _)
    have hnhds : {P | planeDist0 M P P₀ < ε} ∈ 𝓝 P₀ := by
      have h0 : (fun P => planeDist0 M P P₀) P₀ = 0 := planeDist_self _ _
      have hIio : Iio ε ∈ 𝓝 ((fun P => planeDist0 M P P₀) P₀) := by rw [h0]; exact Iio_mem_nhds hε
      exact hcont hIio
    refine Filter.mem_of_superset hnhds fun P hP f => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact (f.2.2 P P₀).trans_lt hP
  -- Finite `ε / (4 * M_bd)`-net of `Fset` gives uniform convergence!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, htF, ht_cov⟩ := hF_compact.elim_nhds_subcover
    (fun f => Metric.ball f (ε / (4 * M_bd)))
    (fun f _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
  have hfin_lim : ∀ f ∈ t, ∀ᶠ j in atTop, |∫ P, f P ∂(V j) - ∫ P, f P ∂W| < ε / 3 := fun f _ => by
    have h1 := hlim f
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 (ε / 3) (by positivity)
    exact Filter.eventually_atTop.2 ⟨N, fun j hj => by simpa [Real.dist_eq] using hN j hj⟩
  have hall := (Filter.eventually_all_finset t).2 hfin_lim
  rw [eventually_atTop] at hall
  obtain ⟨J, hJ⟩ := hall
  refine ⟨J, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pittsDist_nonneg (hVfin j) hWfin)]
  -- Show `pittsDist (V j) W ≤ 5 * ε / 6 < ε`!
  have hle : pittsDist (V j) W ≤ 5 * ε / 6 := by
    refine csSup_le ⟨0, fun _ => 0, isPittsTest_zero, by simp⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    let gb : Plane n M →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg.continuous⟩ 2
      (fun P Q => by
        rw [Real.dist_eq]
        calc |g P - g Q| ≤ |g P| + |g Q| := by simpa using abs_sub_le (g P) 0 (g Q)
          _ ≤ 1 + 1 := add_le_add (hg.1 P) (hg.1 Q)
          _ = 2 := by norm_num)
    have hgb_mem : gb ∈ Fset := hg
    have hcov := ht_cov hgb_mem
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨f, hft, hfg⟩ := hcov
    have hfg_pt : ∀ P : Plane n M, |g P - f P| ≤ ε / (4 * M_bd) := fun P => by
      have h1 := (BoundedContinuousFunction.dist_coe_le_dist P).trans_lt (Metric.mem_ball.1 hfg)
      simpa [Real.dist_eq, gb] using h1.le
    have hdiff_V : |∫ P, g P ∂(V j) - ∫ P, f P ∂(V j)| ≤ ε / 4 := by
      have : IsFiniteMeasure (V j) := ⟨(hVfin j).lt_top⟩
      rw [← integral_sub (hg.integrable (hVfin j)) ((htF f hft).integrable (hVfin j))]
      calc |∫ P, (g P - f P) ∂(V j)|
          ≤ ∫ P, |g P - f P| ∂(V j) := abs_integral_le_integral_abs
        _ ≤ ∫ _P, (ε / (4 * M_bd)) ∂(V j) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
              (Eventually.of_forall hfg_pt)
        _ = (ε / (4 * M_bd)) * (V j).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ ≤ (ε / (4 * M_bd)) * M_bd := mul_le_mul_of_nonneg_left (hVle j) (by positivity)
        _ = ε / 4 := by field_simp
    have hdiff_W : |∫ P, g P ∂W - ∫ P, f P ∂W| ≤ ε / 4 := by
      have : IsFiniteMeasure W := ⟨hWfin.lt_top⟩
      rw [← integral_sub (hg.integrable hWfin) ((htF f hft).integrable hWfin)]
      calc |∫ P, (g P - f P) ∂W|
          ≤ ∫ P, |g P - f P| ∂W := abs_integral_le_integral_abs
        _ ≤ ∫ _P, (ε / (4 * M_bd)) ∂W :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
              (Eventually.of_forall hfg_pt)
        _ = (ε / (4 * M_bd)) * W.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ ≤ (ε / (4 * M_bd)) * M_bd := mul_le_mul_of_nonneg_left hWle (by positivity)
        _ = ε / 4 := by field_simp
    have hmid : |∫ P, f P ∂(V j) - ∫ P, f P ∂W| < ε / 3 := hJ j hj f hft
    have htri : |∫ P, g P ∂(V j) - ∫ P, g P ∂W| ≤
        |∫ P, g P ∂(V j) - ∫ P, f P ∂(V j)| + |∫ P, f P ∂(V j) - ∫ P, f P ∂W| +
        |∫ P, g P ∂W - ∫ P, f P ∂W| := by
      have h1 := abs_sub_le (∫ P, g P ∂(V j)) (∫ P, f P ∂(V j)) (∫ P, g P ∂W)
      have h2 := abs_sub_le (∫ P, f P ∂(V j)) (∫ P, f P ∂W) (∫ P, g P ∂W)
      rw [abs_sub_comm (∫ P, f P ∂W)] at h2
      linarith
    linarith
  linarith

end MinimalEquidistribution
