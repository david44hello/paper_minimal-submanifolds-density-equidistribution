/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.HolderSpace
public import DistinctAreas.Analysis.C1Lip

/-!
# Superposition on Hölder spaces with parameters

For a smooth function `a (t, k, v)` and a fixed Hölder function `κ` the map
`(t, f) ↦ a (t, κ (·), f (·))` between Hölder spaces is smooth, and it is bounded and Lipschitz on
bounded sets. We reduce this to the superposition with one function: the time and `κ` become
components of a Hölder function with values in a product space.
-/

@[expose] public section

open scoped ContDiff Topology BoundedContinuousFunction
open Filter Set Metric

namespace DistinctAreas

/-- Two bounded continuous functions as one function with values in the product space. -/
private noncomputable def holderParamPairBCF
    {Z V W : Type} [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    (f : Z →ᵇ V) (g : Z →ᵇ W) : Z →ᵇ (V × W) :=
  .ofNormedAddCommGroup (fun x => (f x, g x))
    (f.continuous.prodMk g.continuous) (max ‖f‖ ‖g‖) fun x => by
      change max ‖f x‖ ‖g x‖ ≤ max ‖f‖ ‖g‖
      exact max_le_max (f.norm_coe_le_norm x) (g.norm_coe_le_norm x)

/-- The norm of a pair of functions is at most the maximum of the two norms. -/
private theorem holderParamPairBCF_norm_le
    {Z V W : Type} [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    (f : Z →ᵇ V) (g : Z →ᵇ W) :
    ‖holderParamPairBCF f g‖ ≤ max ‖f‖ ‖g‖ := by
  refine (BoundedContinuousFunction.norm_le
    (le_trans (norm_nonneg f) (le_max_left _ _))).2 ?_
  intro x
  change max ‖f x‖ ‖g x‖ ≤ max ‖f‖ ‖g‖
  exact max_le_max (f.norm_coe_le_norm x) (g.norm_coe_le_norm x)

/-- Two Hölder functions as one Hölder function with values in the product space. -/
private noncomputable def holderParamPairCLM
    (X : Type) [MetricSpace X] (β : ℝ) (V W : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (Holder X β V × Holder X β W) →L[ℝ] Holder X β (V × W) :=
  LinearMap.mkContinuous
    { toFun := fun z =>
        ⟨(holderParamPairBCF z.1.1.1 z.2.1.1,
            holderParamPairBCF z.1.1.2 z.2.1.2), by
          intro p
          change dist p.1.1 p.1.2 ^ β • (z.1.1.2 p, z.2.1.2 p) =
            (z.1.1.1 p.1.1, z.2.1.1 p.1.1) -
              (z.1.1.1 p.1.2, z.2.1.1 p.1.2)
          exact Prod.ext (z.1.property p) (z.2.property p)⟩
      map_add' := by
        intro z w
        apply Subtype.ext
        apply Prod.ext
        · apply BoundedContinuousFunction.ext
          intro x
          rfl
        · apply BoundedContinuousFunction.ext
          intro p
          rfl
      map_smul' := by
        intro c z
        apply Subtype.ext
        apply Prod.ext
        · apply BoundedContinuousFunction.ext
          intro x
          rfl
        · apply BoundedContinuousFunction.ext
          intro p
          rfl }
    1 fun z => by
      rw [one_mul]
      change max ‖holderParamPairBCF z.1.1.1 z.2.1.1‖
        ‖holderParamPairBCF z.1.1.2 z.2.1.2‖ ≤ ‖z‖
      apply max_le
      · exact (holderParamPairBCF_norm_le _ _).trans
          (max_le
            ((norm_fst_le z.1.1).trans (norm_fst_le z))
            ((norm_fst_le z.2.1).trans (norm_snd_le z)))
      · exact (holderParamPairBCF_norm_le _ _).trans
          (max_le
            ((norm_snd_le z.1.1).trans (norm_fst_le z))
            ((norm_snd_le z.2.1).trans (norm_snd_le z)))

/-- A vector as a constant Hölder function. -/
private noncomputable def holderParamConstCLM
    (X : Type) [MetricSpace X] (β : ℝ) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    V →L[ℝ] Holder X β V :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨(BoundedContinuousFunction.const X v, 0), by
          intro p
          change dist p.1.1 p.1.2 ^ β • (0 : V) = v - v
          simp⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        apply Prod.ext
        · apply BoundedContinuousFunction.ext
          intro x
          rfl
        · simp
      map_smul' := by
        intro c v
        apply Subtype.ext
        apply Prod.ext
        · apply BoundedContinuousFunction.ext
          intro x
          rfl
        · simp }
    1 fun v => by
      rw [one_mul]
      change max ‖BoundedContinuousFunction.const X v‖
        ‖(0 : OffDiag X →ᵇ V)‖ ≤ ‖v‖
      apply max_le
      · refine (BoundedContinuousFunction.norm_le (norm_nonneg v)).2 ?_
        intro x
        exact le_rfl
      · simp

/-- A function on `X` as the function `(x, y) ↦ (f x, f y)` on the pairs of different points. -/
private noncomputable def holderParamOffDiagCLM
    (X : Type) [MetricSpace X] (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (X →ᵇ V) →L[ℝ] (OffDiag X →ᵇ (V × V)) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun p : OffDiag X => (f p.1.1, f p.1.2))
          ((f.continuous.comp (OffDiag.left (X := X)).continuous).prodMk
            (f.continuous.comp (OffDiag.right (X := X)).continuous))
          ‖f‖ fun p => by
            change max ‖f p.1.1‖ ‖f p.1.2‖ ≤ ‖f‖
            exact max_le (f.norm_coe_le_norm p.1.1) (f.norm_coe_le_norm p.1.2)
      map_add' := by
        intro f g
        apply BoundedContinuousFunction.ext
        intro p
        rfl
      map_smul' := by
        intro c f
        apply BoundedContinuousFunction.ext
        intro p
        rfl }
    1 fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 ?_
      intro p
      change max ‖f p.1.1‖ ‖f p.1.2‖ ≤ ‖f‖
      exact max_le (f.norm_coe_le_norm p.1.1) (f.norm_coe_le_norm p.1.2)

/-- The composition of a bounded linear map into the bounded continuous functions and a
superposition operator is bounded and Lipschitz on balls. -/
private theorem holderParam_blip_superpose_clm
    {E Z V W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : V → W} (hG : ContDiff ℝ ∞ G)
    (L : E →L[ℝ] (Z →ᵇ V)) (R : ℝ) :
    BLip (fun f => superpose hG.continuous (L f)) (closedBall 0 R) := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  refine (blip_superpose hG1 (‖L‖ * R)).comp
    (blip_clm L isBounded_closedBall) ?_
  intro f hf
  have hf' : ‖f‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hf
  have hnorm : ‖L f‖ ≤ ‖L‖ * R :=
    (L.le_opNorm f).trans
      (mul_le_mul_of_nonneg_left hf' (norm_nonneg L))
  simpa only [mem_closedBall, dist_zero_right] using hnorm

/-- Superposition with a smooth map between finite-dimensional spaces is a smooth map between Hölder
spaces, and it is bounded and Lipschitz on balls. -/
private theorem exists_holder_superpose_blip
    {X : Type} [MetricSpace X] {β : ℝ} {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : V → W} (hG : ContDiff ℝ ∞ G) :
    ∃ N : Holder X β V → Holder X β W, ContDiff ℝ ∞ N ∧
      (∀ R : ℝ, BLip N (closedBall 0 R)) ∧
      ∀ f x, (N f).1.1 x = G (f.1.1 x) := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_hadamard hG
  let p : Holder X β V →L[ℝ] (X →ᵇ V) :=
    (ContinuousLinearMap.fst ℝ (X →ᵇ V) (OffDiag X →ᵇ V)).comp
      (holderSubmodule X β V).subtypeL
  let q : Holder X β V →L[ℝ] (OffDiag X →ᵇ V) :=
    (ContinuousLinearMap.snd ℝ (X →ᵇ V) (OffDiag X →ᵇ V)).comp
      (holderSubmodule X β V).subtypeL
  let r : Holder X β V →L[ℝ] (OffDiag X →ᵇ (V × V)) :=
    (holderParamOffDiagCLM X V).comp p
  let M : Holder X β V → ((X →ᵇ W) × (OffDiag X →ᵇ W)) :=
    fun f =>
      (superpose hG.continuous (p f),
        applyBounded (OffDiag X) V W (superpose hΦ.continuous (r f)) (q f))
  have hmem (f : Holder X β V) : M f ∈ holderSubmodule X β W := by
    intro z
    change dist z.1.1 z.1.2 ^ β •
        (Φ (f.1.1 z.1.1, f.1.1 z.1.2) (f.1.2 z)) =
      G (f.1.1 z.1.1) - G (f.1.1 z.1.2)
    calc
      _ = Φ (f.1.1 z.1.1, f.1.1 z.1.2)
          (dist z.1.1 z.1.2 ^ β • f.1.2 z) :=
        ((Φ (f.1.1 z.1.1, f.1.1 z.1.2)).map_smul
          (dist z.1.1 z.1.2 ^ β) (f.1.2 z)).symm
      _ = Φ (f.1.1 z.1.1, f.1.1 z.1.2)
          (f.1.1 z.1.1 - f.1.1 z.1.2) := by
        rw [f.property z]
      _ = _ := (hΦeq _ _).symm
  let N : Holder X β V → Holder X β W := fun f => ⟨M f, hmem f⟩
  have hMsmooth : ContDiff ℝ ∞ M := by
    exact ((contDiff_superpose hG).comp p.contDiff).prodMk
      (contDiff_applyBounded_comp
        ((contDiff_superpose hΦ).comp r.contDiff) q.contDiff)
  let i : Holder X β W →ₗᵢ[ℝ] ((X →ᵇ W) × (OffDiag X →ᵇ W)) :=
    { toLinearMap := (holderSubmodule X β W).subtype
      norm_map' := fun _ => rfl }
  refine ⟨N, ?_, ?_, ?_⟩
  · apply contDiff_of_isometry i
    change ContDiff ℝ ∞ M
    exact hMsmooth
  · intro R
    have hBM : BLip M (closedBall 0 R) := by
      exact (holderParam_blip_superpose_clm hG p R).prodMk
        (BLip.bilinear (applyBounded (OffDiag X) V W)
          (holderParam_blip_superpose_clm hΦ r R)
          (blip_clm q isBounded_closedBall))
    rcases hBM with ⟨C, hC, hbound, hlip⟩
    refine ⟨C, hC, ?_, ?_⟩
    · intro f hf
      change ‖M f‖ ≤ C
      exact hbound f hf
    · intro f hf g hg
      change ‖M f - M g‖ ≤ C * ‖f - g‖
      exact hlip f hf g hg
  · intro f x
    change superpose hG.continuous (p f) x = G (f.1.1 x)
    rfl

/-- **Superposition with parameters.** For a smooth function `a (t, k, v)` of finitely many real
variables and a fixed Hölder function `κ`, the map `(t, f) ↦ a (t, κ (·), f (·))` between Hölder
spaces is smooth, and it is bounded and Lipschitz on bounded sets. -/
theorem exists_holder_superpose_param {X : Type} [MetricSpace X] {β : ℝ} {K V W : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (κ : Holder X β K) {a : ℝ × K × V → W} (ha : ContDiff ℝ ∞ a) :
    ∃ N : ℝ × Holder X β V → Holder X β W, ContDiff ℝ ∞ N ∧
      (∀ R : ℝ, BLip N (closedBall 0 R)) ∧
      ∀ (t : ℝ) (f : Holder X β V) (x : X), (N (t, f)).1.1 x = a (t, κ.1.1 x, f.1.1 x) := by
  obtain ⟨N₀, hN₀, hBN₀, hN₀val⟩ :=
    exists_holder_superpose_blip (X := X) (β := β) ha
  let C : ℝ →L[ℝ] Holder X β ℝ := holderParamConstCLM X β ℝ
  let Jkv : (Holder X β K × Holder X β V) →L[ℝ] Holder X β (K × V) :=
    holderParamPairCLM X β K V
  let J : (Holder X β ℝ × Holder X β (K × V)) →L[ℝ]
      Holder X β (ℝ × K × V) :=
    holderParamPairCLM X β ℝ (K × V)
  let Lkv : (ℝ × Holder X β V) →L[ℝ] Holder X β (K × V) :=
    Jkv.comp
      ((0 : (ℝ × Holder X β V) →L[ℝ] Holder X β K).prod
        (ContinuousLinearMap.snd ℝ ℝ (Holder X β V)))
  let L : (ℝ × Holder X β V) →L[ℝ] Holder X β (ℝ × K × V) :=
    J.comp
      ((C.comp (ContinuousLinearMap.fst ℝ ℝ (Holder X β V))).prod Lkv)
  let c : Holder X β (ℝ × K × V) := J (0, Jkv (κ, 0))
  refine ⟨fun z => N₀ (L z + c), ?_, ?_, ?_⟩
  · exact hN₀.comp (L.contDiff.add contDiff_const)
  · intro R
    refine (hBN₀ (‖L‖ * R + ‖c‖)).comp
      ((blip_clm L isBounded_closedBall).add (blip_const c)) ?_
    intro z hz
    have hz' : ‖z‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using hz
    have hL : ‖L z‖ ≤ ‖L‖ * R :=
      (L.le_opNorm z).trans
        (mul_le_mul_of_nonneg_left hz' (norm_nonneg L))
    have hnorm : ‖L z + c‖ ≤ ‖L‖ * R + ‖c‖ := by
      calc
        ‖L z + c‖ ≤ ‖L z‖ + ‖c‖ := norm_add_le _ _
        _ ≤ ‖L‖ * R + ‖c‖ := by linarith only [hL]
    simpa only [mem_closedBall, dist_zero_right] using hnorm
  · intro t f x
    rw [hN₀val]
    apply congrArg a
    change ((t, (0 : K), f.1.1 x) +
      ((0 : ℝ), κ.1.1 x, (0 : V))) = (t, κ.1.1 x, f.1.1 x)
    simp

end DistinctAreas
