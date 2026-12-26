/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.Widths
public import DistinctAreas.Main.Families

/-!
# Algebraic, Restriction, and Support Properties of Mod-2 Rectifiable Chains and Cycles

We establish the mod-2 abelian group laws on `RectChain m M`, restriction splitting, mass
subadditivity, disjoint-support decomposition (Prop 4.2 Step 3 eq. `(9)`), mod-2 cycle
addition (`Mod2Cycle.add`), and the flat-distance bound `\mathcal F_g(S - T) ≤ \mathbf M_g(S - T)`
(giving `IsMassContinuous → IsFContinuous`).
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal symmDiff
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

private theorem continuous_planePt_alg : Continuous (Plane.pt : Plane n M → M) := by
  let A := canonicalAmbient M
  have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
    continuous_fst.comp (continuous_planeEmbed A)
  have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
    A.smooth.continuousOn.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
  simpa [A.retract] using h3

/-! ### Part 1: `RectRep` and `RectChain` mod-2 group laws and restrictions -/

namespace RectChain

theorem varifold_restrict (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    (S.restrict B hB).varifold g hg = (S.varifold g hg).restrict (Plane.pt ⁻¹' B) := by
  induction S using Quotient.ind with
  | _ R => exact R.varifold_restrict g hB

theorem mass_restrict_eq_varifold (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    (S.restrict B hB).mass g hg = (S.varifold g hg) (Plane.pt ⁻¹' B) := by
  rw [mass, varifold_restrict, Measure.restrict_apply_univ]

theorem mass_split (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    S.mass g hg = (S.restrict B hB).mass g hg + (S.restrict Bᶜ hB.compl).mass g hg := by
  rw [mass, mass_restrict_eq_varifold, mass_restrict_eq_varifold]
  have hBm : MeasurableSet (Plane.pt ⁻¹' B) := continuous_planePt_alg.measurable hB
  have h1 := congrArg (fun μ : Measure (Plane n M) => μ univ)
    (Measure.restrict_add_restrict_compl (μ := S.varifold g hg) hBm)
  simpa [Measure.add_apply, Measure.restrict_apply_univ, preimage_compl] using h1.symm

theorem eq_of_varifold_eq {S T : RectChain m M}
    (h : ∀ g (hg : g ∈ Met n M), S.varifold g hg = T.varifold g hg) : S = T := by
  induction S using Quotient.ind with
  | _ R₁ =>
    induction T using Quotient.ind with
    | _ R₂ =>
      exact Quotient.sound fun g hg => h g hg

theorem sub_eq_add (S T : RectChain m M) : S - T = S + T := rfl

theorem add_comm (S T : RectChain m M) : S + T = T + S := by
  induction S using Quotient.ind with
  | _ R₁ =>
    induction T using Quotient.ind with
    | _ R₂ =>
      refine Quotient.sound fun g _ => ?_
      rw [RectRep.varifold_symmDiff, RectRep.varifold_symmDiff, _root_.add_comm]

private theorem rectRep_restrict_carrier_compl (g : SymTensor n M) (R : RectRep m M) :
    (R.restrict R.carrierᶜ R.measurableSet_carrier.compl).varifold g = 0 := by
  rw [RectRep.varifold_restrict]
  ext E hE
  rw [Measure.restrict_apply hE, Measure.coe_zero, Pi.zero_apply,
    RectRep.varifold, Measure.sum_apply _ (hE.inter (continuous_planePt_alg.measurable R.measurableSet_carrier.compl))]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  change (Measure.map (tangentPlaneMap (R.F j))
      ((volume.restrict (R.K j)).withDensity fun y => ENNReal.ofReal (areaDensity g (R.F j) y)))
      (E ∩ Plane.pt ⁻¹' R.carrierᶜ) = 0
  rw [Measure.map_apply_of_aemeasurable ((R.piece j).aemeasurable_tangentPlaneMap g)
    (hE.inter (continuous_planePt_alg.measurable R.measurableSet_carrier.compl))]
  have hsub : tangentPlaneMap (R.F j) ⁻¹' (E ∩ Plane.pt ⁻¹' R.carrierᶜ) ⊆ (R.K j)ᶜ := by
    intro y ⟨_, hyc⟩ hyK
    exact hyc (mem_iUnion.2 ⟨j, y, hyK, rfl⟩)
  refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
  exact (withDensity_absolutelyContinuous (volume.restrict (R.K j)) _
    (by rw [Measure.restrict_apply (R.piece j).1.compl, compl_inter_self, measure_empty])).le

theorem add_self (S : RectChain m M) : S + S = 0 := by
  induction S using Quotient.ind with
  | _ R =>
    refine Quotient.sound fun g _ => ?_
    rw [RectRep.varifold_symmDiff, rectRep_restrict_carrier_compl, _root_.add_zero]
    simp [RectRep.varifold, RectRep.zero, pieceVarifold]

theorem add_zero (S : RectChain m M) : S + 0 = S := by
  induction S using Quotient.ind with
  | _ R =>
    refine Quotient.sound fun g _ => ?_
    rw [RectRep.varifold_symmDiff]
    have hc : (RectRep.zero m M).carrier = ∅ := by simp [RectRep.carrier, RectRep.zero]
    have h1 : (R.restrict (RectRep.zero m M).carrierᶜ (RectRep.zero m M).measurableSet_carrier.compl).varifold g =
        R.varifold g := by
      rw [RectRep.varifold_restrict, hc, compl_empty, preimage_univ, Measure.restrict_univ]
    have h2 : ((RectRep.zero m M).restrict R.carrierᶜ R.measurableSet_carrier.compl).varifold g = 0 := by
      rw [RectRep.varifold_restrict]
      have hz : (RectRep.zero m M).varifold g = 0 := by simp [RectRep.varifold, RectRep.zero, pieceVarifold]
      rw [hz, Measure.restrict_zero]
    rw [h1, h2, _root_.add_zero]

theorem zero_add (S : RectChain m M) : 0 + S = S := by
  rw [add_comm, add_zero]

theorem mass_add_le (g : SymTensor n M) (hg : g ∈ Met n M) (S T : RectChain m M) :
    (S + T).mass g hg ≤ S.mass g hg + T.mass g hg := by
  induction S using Quotient.ind with
  | _ R₁ =>
    induction T using Quotient.ind with
    | _ R₂ =>
      change (R₁.symmDiff R₂).varifold g univ ≤ R₁.varifold g univ + R₂.varifold g univ
      rw [RectRep.varifold_symmDiff, Measure.add_apply, RectRep.varifold_restrict, RectRep.varifold_restrict]
      exact add_le_add (Measure.restrict_le_self univ) (Measure.restrict_le_self univ)

theorem restrict_add (S T : RectChain m M) {B : Set M} (hB : MeasurableSet[borel M] B) :
    (S + T).restrict B hB = S.restrict B hB + T.restrict B hB := by
  induction S using Quotient.ind with
  | _ R₁ =>
    induction T using Quotient.ind with
    | _ R₂ =>
      refine Quotient.sound fun g _ => ?_
      rw [RectRep.varifold_restrict, RectRep.varifold_symmDiff, Measure.restrict_add,
        RectRep.varifold_symmDiff, RectRep.varifold_restrict, RectRep.varifold_restrict,
        RectRep.varifold_restrict, RectRep.varifold_restrict, RectRep.varifold_restrict,
        RectRep.varifold_restrict]
      have hBm : MeasurableSet (Plane.pt (n := n) ⁻¹' B) :=
        (continuous_planePt_alg (n := n) (M := M)).measurable hB
      have hc1 : (R₁.restrict B hB).carrier = R₁.carrier ∩ B := by
        ext x; simp only [RectRep.carrier, RectRep.restrict, mem_iUnion, mem_image, mem_inter_iff,
          mem_preimage]
        exact ⟨fun ⟨j, y, ⟨hyK, hyB⟩, hFx⟩ => ⟨⟨j, y, hyK, hFx⟩, hFx ▸ hyB⟩,
          fun ⟨⟨j, y, hyK, hFx⟩, hxB⟩ => ⟨j, y, ⟨hyK, hFx.symm ▸ hxB⟩, hFx⟩⟩
      have hc2 : (R₂.restrict B hB).carrier = R₂.carrier ∩ B := by
        ext x; simp only [RectRep.carrier, RectRep.restrict, mem_iUnion, mem_image, mem_inter_iff,
          mem_preimage]
        exact ⟨fun ⟨j, y, ⟨hyK, hyB⟩, hFx⟩ => ⟨⟨j, y, hyK, hFx⟩, hFx ▸ hyB⟩,
          fun ⟨⟨j, y, hyK, hFx⟩, hxB⟩ => ⟨j, y, ⟨hyK, hFx.symm ▸ hxB⟩, hFx⟩⟩
      have hcompl1 : Plane.pt (n := n) ⁻¹' (R₂.carrier ∩ B)ᶜ ∩ Plane.pt (n := n) ⁻¹' B =
          Plane.pt (n := n) ⁻¹' R₂.carrierᶜ ∩ Plane.pt (n := n) ⁻¹' B := by
        ext P; simp only [mem_inter_iff, mem_preimage, mem_compl_iff]; tauto
      have hcompl2 : Plane.pt (n := n) ⁻¹' (R₁.carrier ∩ B)ᶜ ∩ Plane.pt (n := n) ⁻¹' B =
          Plane.pt (n := n) ⁻¹' R₁.carrierᶜ ∩ Plane.pt (n := n) ⁻¹' B := by
        ext P; simp only [mem_inter_iff, mem_preimage, mem_compl_iff]; tauto
      have hB1 : MeasurableSet[borel M] (R₁.carrier ∩ B) :=
        @MeasurableSet.inter M (borel M) _ _ R₁.measurableSet_carrier hB
      have hB2 : MeasurableSet[borel M] (R₂.carrier ∩ B) :=
        @MeasurableSet.inter M (borel M) _ _ R₂.measurableSet_carrier hB
      rw [hc1, hc2,
        Measure.restrict_restrict hBm, Measure.restrict_restrict hBm,
        Measure.restrict_restrict ((continuous_planePt_alg (n := n) (M := M)).measurable hB2.compl),
        Measure.restrict_restrict ((continuous_planePt_alg (n := n) (M := M)).measurable hB1.compl),
        hcompl1, hcompl2, inter_comm (Plane.pt (n := n) ⁻¹' B), inter_comm (Plane.pt (n := n) ⁻¹' B)]

theorem restrict_zero {B : Set M} (hB : MeasurableSet[borel M] B) :
    (0 : RectChain m M).restrict B hB = 0 := by
  refine eq_of_varifold_eq fun g hg => ?_
  rw [varifold_restrict, varifold_zero, Measure.restrict_zero]

theorem restrict_restrict (S : RectChain m M) {A B : Set M}
    (hA : MeasurableSet[borel M] A) (hB : MeasurableSet[borel M] B) :
    (S.restrict A hA).restrict B hB = S.restrict (A ∩ B) (hA.inter hB) := by
  refine eq_of_varifold_eq fun g hg => ?_
  rw [varifold_restrict, varifold_restrict, varifold_restrict,
    Measure.restrict_restrict (continuous_planePt_alg.measurable hB),
    inter_comm, ← preimage_inter]

theorem eq_zero_of_mass_eq_zero {S : RectChain m M} {g : SymTensor n M} (hg : g ∈ Met n M)
    (h0 : S.mass g hg = 0) : S = 0 := by
  refine eq_of_varifold_eq fun g' hg' => ?_
  -- Find `c > 0` with `g' ≤ c² g` via `exists_comparison_path` on `t ↦ g + t • g'`.
  obtain ⟨ε, hε, L, hL, _, hcomp⟩ :=
    exists_comparison_path (hasPathDeriv_line g g') (t₀ := 0) (by rw [zero_smul, _root_.add_zero]; exact hg)
  let t : ℝ := ε / 2
  have ht_pos : 0 < t := half_pos hε
  have ht_lt : |t - 0| < ε := by
    rw [sub_zero, abs_of_pos ht_pos]
    change ε / 2 < ε; linarith
  have h0_lt : |(0 : ℝ) - 0| < ε := by rw [sub_self, abs_zero]; exact hε
  have h1Lt : 1 ≤ 1 + L * t := by nlinarith [hL, ht_pos]
  let C : ℝ := ((1 + L * t) ^ 2 - 1) / t
  have hC0 : 0 ≤ C := div_nonneg (by nlinarith) ht_pos.le
  let c : ℝ := √(C + 1)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hgg' : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g'.1 x v v ≤ c ^ 2 * g.1 x v v := by
    intro x v
    have h1 := hcomp 0 t h0_lt ht_lt x v
    have h1' : g.1 x v v + t * g'.1 x v v ≤ (1 + L * t) ^ 2 * g.1 x v v := by
      rw [zero_smul, _root_.add_zero, sub_zero, abs_of_pos ht_pos] at h1
      exact h1
    have h2 : g'.1 x v v ≤ C * g.1 x v v := by
      rw [show C = ((1 + L * t) ^ 2 - 1) / t from rfl, div_mul_eq_mul_div, le_div_iff₀ ht_pos]
      linarith
    have hcsq : c ^ 2 = C + 1 := Real.sq_sqrt (by linarith)
    rw [hcsq]
    have hg_nn : 0 ≤ g.1 x v v := Continuity.nonneg_of_mem hg x v
    linarith
  have hm0 : S.mass g' hg' = 0 := by
    refine le_antisymm ?_ bot_le
    calc S.mass g' hg' ≤ ENNReal.ofReal (c ^ m) * S.mass g hg :=
          rectChain_mass_le_mul hg hg' hc_pos.le hgg' S
      _ = 0 := by rw [h0, mul_zero]
  rw [varifold_zero]
  exact Measure.measure_univ_eq_zero.1 hm0

private theorem rectRep_varifold_restrict_self (g : SymTensor n M) (R : RectRep m M) :
    (R.varifold g).restrict (Plane.pt ⁻¹' R.carrier) = R.varifold g := by
  have h0 := R.varifold_split g R.measurableSet_carrier
  rw [rectRep_restrict_carrier_compl, _root_.add_zero, RectRep.varifold_restrict] at h0
  exact h0.symm

theorem add_assoc (S T U : RectChain m M) : (S + T) + U = S + (T + U) := by
  induction S using Quotient.ind with
  | _ R₁ =>
    induction T using Quotient.ind with
    | _ R₂ =>
      induction U using Quotient.ind with
      | _ R₃ =>
        refine Quotient.sound fun g _ => ?_
        have hcar : ∀ (A B : RectRep m M), (A.symmDiff B).carrier = A.carrier ∆ B.carrier := by
          intro A B
          ext x
          simp only [RectRep.carrier, mem_iUnion, mem_image, mem_symmDiff]
          constructor
          · rintro ⟨k, y, hy, hFx⟩
            by_cases hk : k % 2 = 0
            · left
              have hy' : y ∈ A.K (k / 2) ∧ A.F (k / 2) y ∉ B.carrier := by
                simpa [RectRep.symmDiff, RectRep.restrict, hk] using hy
              have hFx' : A.F (k / 2) y = x := by simpa [RectRep.symmDiff, RectRep.restrict, hk] using hFx
              refine ⟨⟨k / 2, y, hy'.1, hFx'⟩, ?_⟩
              have hnot : x ∉ B.carrier := hFx' ▸ hy'.2
              simpa [RectRep.carrier] using hnot
            · right
              have hy' : y ∈ B.K (k / 2) ∧ B.F (k / 2) y ∉ A.carrier := by
                simpa [RectRep.symmDiff, RectRep.restrict, hk] using hy
              have hFx' : B.F (k / 2) y = x := by simpa [RectRep.symmDiff, RectRep.restrict, hk] using hFx
              refine ⟨⟨k / 2, y, hy'.1, hFx'⟩, ?_⟩
              have hnot : x ∉ A.carrier := hFx' ▸ hy'.2
              simpa [RectRep.carrier] using hnot
          · rintro (⟨⟨j, y, hy, hFx⟩, hnot⟩ | ⟨⟨j, y, hy, hFx⟩, hnot⟩)
            · refine ⟨2 * j, y, ?_, ?_⟩
              · have hmod : (2 * j) % 2 = 0 := by omega
                have hdiv : (2 * j) / 2 = j := by omega
                have hnot' : x ∉ B.carrier := by simpa [RectRep.carrier] using hnot
                simpa [RectRep.symmDiff, RectRep.restrict, hmod, hdiv, hFx] using And.intro hy hnot'
              · have hmod : (2 * j) % 2 = 0 := by omega
                have hdiv : (2 * j) / 2 = j := by omega
                simpa [RectRep.symmDiff, RectRep.restrict, hmod, hdiv] using hFx
            · refine ⟨2 * j + 1, y, ?_, ?_⟩
              · have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
                have hdiv : (2 * j + 1) / 2 = j := by omega
                have hnot' : x ∉ A.carrier := by simpa [RectRep.carrier] using hnot
                simpa [RectRep.symmDiff, RectRep.restrict, hmod, hdiv, hFx] using And.intro hy hnot'
              · have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
                have hdiv : (2 * j + 1) / 2 = j := by omega
                simpa [RectRep.symmDiff, RectRep.restrict, hmod, hdiv] using hFx
        change ((R₁.symmDiff R₂).symmDiff R₃).varifold g =
          (R₁.symmDiff (R₂.symmDiff R₃)).varifold g
        simp only [RectRep.varifold_symmDiff, RectRep.varifold_restrict, Measure.restrict_add, hcar]
        set A₁ : Set (Plane n M) := Plane.pt ⁻¹' R₁.carrier
        set A₂ : Set (Plane n M) := Plane.pt ⁻¹' R₂.carrier
        set A₃ : Set (Plane n M) := Plane.pt ⁻¹' R₃.carrier
        have h1m : MeasurableSet A₁ := (continuous_planePt_alg (M := M)).measurable R₁.measurableSet_carrier
        have h2m : MeasurableSet A₂ := (continuous_planePt_alg (M := M)).measurable R₂.measurableSet_carrier
        have h3m : MeasurableSet A₃ := (continuous_planePt_alg (M := M)).measurable R₃.measurableSet_carrier
        have hcompl_sd : ∀ (X Y : Set M), Plane.pt (n := n) ⁻¹' (X ∆ Y)ᶜ =
            ((Plane.pt (n := n) ⁻¹' X)ᶜ ∩ (Plane.pt (n := n) ⁻¹' Y)ᶜ) ∪
            (Plane.pt (n := n) ⁻¹' X ∩ Plane.pt (n := n) ⁻¹' Y) := fun X Y => by
          ext P; simp only [mem_preimage, mem_compl_iff, mem_symmDiff, mem_union,
            mem_inter_iff]; tauto
        have hdisj_sd : ∀ (X Y : Set (Plane n M)), Disjoint (Xᶜ ∩ Yᶜ) (X ∩ Y) := fun X Y =>
          Set.disjoint_left.2 fun _ h1 h2 => h1.1 h2.1
        have hR3_split : (R₃.varifold g).restrict (Plane.pt ⁻¹' (R₁.carrier ∆ R₂.carrier)ᶜ) =
            (R₃.varifold g).restrict (A₁ᶜ ∩ A₂ᶜ) + (R₃.varifold g).restrict (A₁ ∩ A₂) := by
          rw [hcompl_sd]
          exact Measure.restrict_union (hdisj_sd A₁ A₂) (h1m.inter h2m)
        have hR1_split : (R₁.varifold g).restrict (Plane.pt ⁻¹' (R₂.carrier ∆ R₃.carrier)ᶜ) =
            (R₁.varifold g).restrict (A₂ᶜ ∩ A₃ᶜ) + (R₁.varifold g).restrict (A₂ ∩ A₃) := by
          rw [hcompl_sd]
          exact Measure.restrict_union (hdisj_sd A₂ A₃) (h2m.inter h3m)
        have h13 : (R₃.varifold g).restrict A₁ = (R₁.varifold g).restrict A₃ := by
          have h := rectRep_varifold_restrict_inter g R₃ R₁
          rwa [RectRep.varifold_restrict, RectRep.varifold_restrict] at h
        have htriple : (R₃.varifold g).restrict (A₁ ∩ A₂) = (R₁.varifold g).restrict (A₂ ∩ A₃) := by
          rw [inter_comm A₁ A₂, ← Measure.restrict_restrict h2m, h13,
            Measure.restrict_restrict h2m]
        rw [hR3_split, hR1_split, htriple,
          preimage_compl, preimage_compl, preimage_compl,
          Measure.restrict_restrict h3m.compl, Measure.restrict_restrict h3m.compl,
          Measure.restrict_restrict h1m.compl, Measure.restrict_restrict h1m.compl,
          inter_comm A₃ᶜ A₂ᶜ, inter_comm A₃ᶜ A₁ᶜ, inter_comm A₁ᶜ A₂ᶜ]
        abel

noncomputable instance : AddCommGroup (RectChain m M) where
  add := (· + ·)
  add_assoc := add_assoc
  zero := 0
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  neg := id
  zsmul := zsmulRec
  neg_add_cancel := add_self
  add_comm := add_comm

/-- If `U` is open and `S.support ⊆ U`, then `S ⌞ Uᶜ = 0`. -/
theorem restrict_compl_eq_zero_of_support_subset {g₀ : SymTensor n M} (hg₀ : g₀ ∈ Met n M)
    {S : RectChain m M} {U : Set M} (hU : IsOpen U)
    (hsub : S.support ⊆ U) : S.restrict Uᶜ hU.isClosed_compl.measurableSet = 0 := by
  classical
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine eq_zero_of_mass_eq_zero hg₀ ?_
  have hK_compact : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  have hmiss : ∀ x ∈ Uᶜ, ∃ O : Set M, ∃ hO : IsOpen O, x ∈ O ∧
      (S.restrict O hO.measurableSet).mass g₀ hg₀ = 0 := by
    intro x hx
    have hnot : x ∉ S.support := fun hxs => hx (hsub hxs)
    simp only [support, mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨O, hO, hxO, g', hg', h0'⟩ := hnot
    have h0_eq : (S.restrict O hO.measurableSet).mass g' hg' = 0 := le_antisymm h0' bot_le
    have hchain0 : S.restrict O hO.measurableSet = 0 := eq_zero_of_mass_eq_zero hg' h0_eq
    exact ⟨O, hO, hxO, by rw [hchain0, mass_zero]⟩
  choose O hO_open hxO hO_zero using hmiss
  obtain ⟨t, htU, ht_sub⟩ := hK_compact.elim_nhds_subcover
    (fun x : M => if hx : x ∈ Uᶜ then O x hx else univ)
    (fun x hx => by simp only [hx, ↓reduceDIte]; exact (hO_open x hx).mem_nhds (hxO x hx))
  rw [mass_restrict_eq_varifold]
  refine le_antisymm ?_ bot_le
  calc (S.varifold g₀ hg₀) (Plane.pt ⁻¹' Uᶜ)
      ≤ (S.varifold g₀ hg₀) (⋃ x ∈ t, Plane.pt ⁻¹' (if hx : x ∈ Uᶜ then O x hx else univ)) :=
        measure_mono fun P hP => by
          have h1 := ht_sub hP
          simpa using h1
    _ ≤ ∑ x ∈ t, (S.varifold g₀ hg₀) (Plane.pt ⁻¹' (if hx : x ∈ Uᶜ then O x hx else univ)) :=
        measure_biUnion_finset_le t _
    _ = 0 := Finset.sum_eq_zero fun x hx => by
        have hxU : x ∈ Uᶜ := htU x hx
        simp only [hxU, ↓reduceDIte]
        rw [← mass_restrict_eq_varifold g₀ hg₀ S (hO_open x hxU).measurableSet]
        exact hO_zero x hxU

/-- If `U` is open and `S.support ⊆ U`, then `S ⌞ V = 0` for every Borel `V` disjoint from `U`. -/
theorem restrict_eq_zero_of_disjoint_support {g₀ : SymTensor n M} (hg₀ : g₀ ∈ Met n M)
    {S : RectChain m M} {U V : Set M} (hU : IsOpen U)
    (hV : MeasurableSet[borel M] V) (hsub : S.support ⊆ U) (hdisj : Disjoint U V) :
    S.restrict V hV = 0 := by
  have hVU : V ⊆ Uᶜ := fun x hx hU' => Set.disjoint_left.1 hdisj hU' hx
  have hEq : Uᶜ ∩ V = V := inter_eq_right.2 hVU
  have h1 := restrict_restrict S hU.isClosed_compl.measurableSet hV
  rw [restrict_compl_eq_zero_of_support_subset hg₀ hU hsub, restrict_zero] at h1
  refine eq_of_varifold_eq fun g hg => ?_
  rw [varifold_restrict, ← hEq, ← varifold_restrict (hB := hU.isClosed_compl.measurableSet.inter hV),
    ← h1, varifold_zero]

/-- **Proposition 4.2 Step 3 decomposition:** if `D i` (`i ∈ I`) have supports inside
pairwise disjoint open sets `U i`, then
`\mathbf M_g(S₀ + ∑_{i ∈ I} D i) = \mathbf M_g(S₀ ⌞ (⋃_{i ∈ I} U i)ᶜ) + ∑_{i ∈ I} \mathbf M_g((S₀ + D i) ⌞ U i)`. -/
theorem mass_add_sum_disjoint {ι : Type*} [DecidableEq ι] (g : SymTensor n M) (hg : g ∈ Met n M)
    (S₀ : RectChain m M) (I : Finset ι) (U : ι → Set M) (hU : ∀ i ∈ I, IsOpen (U i))
    (hdisj : (I : Set ι).PairwiseDisjoint U)
    (D : ι → RectChain m M) (hD : ∀ i ∈ I, (D i).support ⊆ U i) :
    (S₀ + ∑ i ∈ I, D i).mass g hg =
      (S₀.restrict (⋃ i ∈ I, U i)ᶜ (MeasurableSet.biUnion I.countable_toSet fun i hi => (hU i hi).measurableSet).compl).mass g hg +
      ∑ i ∈ I.attach, ((S₀ + D i.1).restrict (U i.1) (hU i.1 i.2).measurableSet).mass g hg := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, _root_.add_zero, Finset.notMem_empty, iUnion_of_empty,
      iUnion_empty, compl_empty, Finset.attach_empty]
    rw [mass_restrict_eq_varifold, preimage_univ]; rfl
  | @insert a s ha ih =>
    have hUs : ∀ i ∈ s, IsOpen (U i) := fun i hi => hU i (Finset.mem_insert_of_mem hi)
    have hUa : IsOpen (U a) := hU a (Finset.mem_insert_self a s)
    have hdisj_s : (s : Set ι).PairwiseDisjoint U :=
      hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hDs : ∀ i ∈ s, (D i).support ⊆ U i := fun i hi => hD i (Finset.mem_insert_of_mem hi)
    have hDa : (D a).support ⊆ U a := hD a (Finset.mem_insert_self a s)
    have hdisj_a : ∀ i ∈ s, Disjoint (U a) (U i) := fun i hi =>
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hsum_att : ∑ i ∈ (insert a s).attach,
          ((S₀ + D i.1).restrict (U i.1) (hU i.1 i.2).measurableSet).mass g hg =
        ((S₀ + D a).restrict (U a) hUa.measurableSet).mass g hg +
        ∑ i ∈ s.attach, ((S₀ + D i.1).restrict (U i.1) (hUs i.1 i.2).measurableSet).mass g hg := by
      rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finset.sum_image (by
        intro x _ y _ hxy
        exact Subtype.ext (by simpa using congrArg Subtype.val hxy))]
    have hsum_zero : (∑ i ∈ s, D i).restrict (U a) hUa.measurableSet = 0 := by
      have haux : ∀ (s' : Finset ι), (∀ i ∈ s', IsOpen (U i)) →
          (∀ i ∈ s', (D i).support ⊆ U i) → (∀ i ∈ s', Disjoint (U a) (U i)) →
          (∑ i ∈ s', D i).restrict (U a) hUa.measurableSet = 0 := by
        intro s'
        induction s' using Finset.induction_on with
        | empty => intros; simp [restrict_zero]
        | @insert b s'' hb ih' =>
          intro hU' hD' hdj'
          rw [Finset.sum_insert hb, restrict_add,
            restrict_eq_zero_of_disjoint_support hg (hU' b (Finset.mem_insert_self b s''))
              hUa.measurableSet (hD' b (Finset.mem_insert_self b s''))
              (hdj' b (Finset.mem_insert_self b s'')).symm,
            ih' (fun i hi => hU' i (Finset.mem_insert_of_mem hi))
              (fun i hi => hD' i (Finset.mem_insert_of_mem hi))
              (fun i hi => hdj' i (Finset.mem_insert_of_mem hi)),
            zero_add]
      exact haux s hUs hDs hdisj_a
    have hsplit := mass_split g hg (S₀ + (D a + ∑ i ∈ s, D i)) hUa.measurableSet
    rw [Finset.sum_insert ha, hsum_att]
    have hon_Ua : ((S₀ + (D a + ∑ i ∈ s, D i)).restrict (U a) hUa.measurableSet) =
        (S₀ + D a).restrict (U a) hUa.measurableSet := by
      rw [← _root_.add_assoc, restrict_add, hsum_zero, _root_.add_zero]
    have hon_compl : ((S₀ + (D a + ∑ i ∈ s, D i)).restrict (U a)ᶜ hUa.isClosed_compl.measurableSet) =
        (S₀ + ∑ i ∈ s, D i).restrict (U a)ᶜ hUa.isClosed_compl.measurableSet := by
      rw [← _root_.add_assoc, _root_.add_comm S₀ (D a), _root_.add_assoc, restrict_add,
        restrict_compl_eq_zero_of_support_subset hg hUa hDa, zero_add]
    have hih := ih hUs hdisj_s hDs
    have hUa_disj_s : Disjoint (U a) (⋃ i ∈ s, U i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi => hdisj_a i hi
    have hcompl_eq : (⋃ i ∈ insert a s, U i)ᶜ = (⋃ i ∈ s, U i)ᶜ ∩ (U a)ᶜ := by
      ext x; simp [and_comm]
    have hsplit_S0_compl := mass_split g hg
      (S₀.restrict (⋃ i ∈ s, U i)ᶜ (MeasurableSet.biUnion s.countable_toSet fun i hi => (hUs i hi).measurableSet).compl)
      hUa.measurableSet
    have hUa_sub : U a ⊆ (⋃ i ∈ s, U i)ᶜ := fun x hx hU' => Set.disjoint_left.1 hUa_disj_s hx hU'
    have hU_s_meas : MeasurableSet[borel M] (⋃ i ∈ s, U i)ᶜ :=
      (MeasurableSet.biUnion s.countable_toSet fun i hi => (hUs i hi).measurableSet).compl
    have hres_Ua : (S₀.restrict (⋃ i ∈ s, U i)ᶜ hU_s_meas).restrict (U a) hUa.measurableSet =
        S₀.restrict (U a) hUa.measurableSet := by
      refine eq_of_varifold_eq fun g' hg' => ?_
      rw [varifold_restrict, varifold_restrict, varifold_restrict,
        Measure.restrict_restrict (continuous_planePt_alg.measurable hUa.measurableSet),
        ← preimage_inter, inter_eq_left.2 hUa_sub]
    have hres_compl : (S₀.restrict (⋃ i ∈ s, U i)ᶜ hU_s_meas).restrict (U a)ᶜ hUa.isClosed_compl.measurableSet =
        S₀.restrict (⋃ i ∈ insert a s, U i)ᶜ
          (MeasurableSet.biUnion (insert a s).countable_toSet fun i hi => (hU i hi).measurableSet).compl := by
      refine eq_of_varifold_eq fun g' hg' => ?_
      rw [varifold_restrict, varifold_restrict, varifold_restrict,
        Measure.restrict_restrict (continuous_planePt_alg.measurable hUa.isClosed_compl.measurableSet),
        ← preimage_inter, inter_comm, ← hcompl_eq]
    rw [hres_Ua, hres_compl] at hsplit_S0_compl
    have hsplit_s := mass_split g hg (S₀ + ∑ i ∈ s, D i) hUa.measurableSet
    have hS_on_Ua : (S₀ + ∑ i ∈ s, D i).restrict (U a) hUa.measurableSet =
        S₀.restrict (U a) hUa.measurableSet := by
      rw [restrict_add, hsum_zero, _root_.add_zero]
    rw [hS_on_Ua] at hsplit_s
    have hfin_Ua : (S₀.restrict (U a) hUa.measurableSet).mass g hg ≠ ⊤ :=
      (S₀.restrict (U a) hUa.measurableSet).mass_ne_top g hg
    have hcompl_mass : ((S₀ + ∑ i ∈ s, D i).restrict (U a)ᶜ hUa.isClosed_compl.measurableSet).mass g hg =
        (S₀.restrict (⋃ i ∈ insert a s, U i)ᶜ
          (MeasurableSet.biUnion (insert a s).countable_toSet fun i hi => (hU i hi).measurableSet).compl).mass g hg +
        ∑ i ∈ s.attach, ((S₀ + D i.1).restrict (U i.1) (hUs i.1 i.2).measurableSet).mass g hg := by
      have h1 : (S₀.restrict (U a) hUa.measurableSet).mass g hg +
          ((S₀ + ∑ i ∈ s, D i).restrict (U a)ᶜ hUa.isClosed_compl.measurableSet).mass g hg =
          (S₀.restrict (U a) hUa.measurableSet).mass g hg +
          ((S₀.restrict (⋃ i ∈ insert a s, U i)ᶜ
            (MeasurableSet.biUnion (insert a s).countable_toSet fun i hi => (hU i hi).measurableSet).compl).mass g hg +
          ∑ i ∈ s.attach, ((S₀ + D i.1).restrict (U i.1) (hUs i.1 i.2).measurableSet).mass g hg) := by
        rw [← hsplit_s, hih, hsplit_S0_compl, _root_.add_assoc]
      exact (ENNReal.add_right_inj hfin_Ua).1 h1
    rw [hsplit, hon_Ua, hon_compl, hcompl_mass]
    abel

end RectChain

/-! ### Part 2: `Mod2Cycle` addition, flat distance ≤ mass, and `IsMassContinuous → IsFContinuous` -/

namespace Mod2Cycle

/-- Flat distance is bounded above by mass of difference: `\mathcal F_g(S - T) ≤ \mathbf M_g(S - T)`. -/
theorem flatDist_le_mass_sub (g : SymTensor n M) (hg : g ∈ Met n M) (S T : Mod2Cycle m M) :
    flatDist g hg S T ≤ (S.1 - T.1).mass g hg := by
  unfold flatDist
  refine iInf_le_of_le (S.1 - T.1) (iInf_le_of_le 0 (iInf_le_of_le ?_ ?_))
  · -- `IsMod2Boundary 0 ((S.1 - T.1) + (S.1 - T.1))` = `IsMod2Boundary 0 0`!
    rw [RectChain.add_self]
    let A := canonicalAmbient M
    refine ⟨IntRectCurrent.zero A (m + 1), IntRectCurrent.zero A m, IntRectCurrent.zero A m,
      ?_, ?_, fun η => by simp [IntRectCurrent.eval, IntRectCurrent.zero],
      fun _ => ⟨IntRectCurrent.zero A (m - 1), fun α => by simp [IntRectCurrent.eval, IntRectCurrent.zero]⟩⟩
    · refine ⟨RectRep.zero (m + 1) M, rfl, fun g' _ => ?_⟩
      have h1 : (RectRep.zero (m + 1) M).carrier = ∅ := by simp [RectRep.carrier, RectRep.zero]
      have h2 : (IntRectCurrent.zero A (m + 1)).oddCarrier = ∅ :=
        IntRectCurrent.oddCarrier_eq_empty_of_theta_zero _ fun _ => rfl
      rw [h1, h2, symmDiff_self]
      change hausdorffArea (riemDist g') (m + 1) ∅ = 0
      unfold hausdorffArea
      have h0 : (⨆ (r : ℝ≥0∞) (_ : 0 < r),
          ⨅ (t : ℕ → Set M) (_ : (∅ : Set M) ⊆ ⋃ i, t i) (_ : ∀ i, setDiam (riemDist g') (t i) ≤ r),
            ∑' i, ⨆ _ : (t i).Nonempty, setDiam (riemDist g') (t i) ^ (m + 1)) = 0 :=
        le_antisymm (iSup₂_le fun r _ => iInf_le_of_le (fun _ => ∅)
          (iInf_le_of_le (empty_subset _) (iInf_le_of_le (fun _ => by simp [setDiam]) (by simp)))) bot_le
      rw [h0, mul_zero]
    · refine ⟨RectRep.zero m M, rfl, fun g' _ => ?_⟩
      have h1 : (RectRep.zero m M).carrier = ∅ := by simp [RectRep.carrier, RectRep.zero]
      have h2 : (IntRectCurrent.zero A m).oddCarrier = ∅ :=
        IntRectCurrent.oddCarrier_eq_empty_of_theta_zero _ fun _ => rfl
      rw [h1, h2, symmDiff_self]
      change hausdorffArea (riemDist g') m ∅ = 0
      unfold hausdorffArea
      have h0 : (⨆ (r : ℝ≥0∞) (_ : 0 < r),
          ⨅ (t : ℕ → Set M) (_ : (∅ : Set M) ⊆ ⋃ i, t i) (_ : ∀ i, setDiam (riemDist g') (t i) ≤ r),
            ∑' i, ⨆ _ : (t i).Nonempty, setDiam (riemDist g') (t i) ^ m) = 0 :=
        le_antisymm (iSup₂_le fun r _ => iInf_le_of_le (fun _ => ∅)
          (iInf_le_of_le (empty_subset _) (iInf_le_of_le (fun _ => by simp [setDiam]) (by simp)))) bot_le
      rw [h0, mul_zero]
  · rw [RectChain.mass_zero, add_zero]

end Mod2Cycle

/-- A mass-continuous map `Φ : X → Mod2Cycle m M` is flat-continuous (`Continuous Φ`). -/
theorem IsMassContinuous.continuous {X : Type*} [TopologicalSpace X]
    {g : SymTensor n M} {hg : g ∈ Met n M} {Φ : X → Mod2Cycle m M}
    (hΦ : IsMassContinuous g hg Φ) : Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Filter.tendsto_def]
  intro U hU
  rw [mem_nhds_iff] at hU
  obtain ⟨V, hVU, hV_open, hΦV⟩ := hU
  obtain ⟨r, hr, hball⟩ := hV_open (Φ x₀) hΦV g hg
  have hev := (hΦ x₀).eventually (Iio_mem_nhds hr)
  refine Filter.mem_of_superset hev fun x hx => hVU (hball (Φ x) ?_)
  have hsymm : ((Φ x₀).1 - (Φ x).1).mass g hg = ((Φ x).1 - (Φ x₀).1).mass g hg := by
    rw [RectChain.sub_eq_add, RectChain.sub_eq_add, RectChain.add_comm]
  exact (Mod2Cycle.flatDist_le_mass_sub g hg (Φ x₀) (Φ x)).trans_lt (hsymm ▸ hx)

/-- A mass-continuous map `Φ : X → Mod2Cycle m M` is `\mathbf F`-continuous (`IsFContinuous`). -/
theorem IsMassContinuous.isFContinuous {X : Type*} [TopologicalSpace X]
    {g : SymTensor n M} {hg : g ∈ Met n M} {Φ : X → Mod2Cycle m M}
    (hΦ : IsMassContinuous g hg Φ) : IsFContinuous g hg Φ := by
  refine ⟨hΦ.continuous, fun x₀ => ?_⟩
  have htoReal : Tendsto (fun x => (((Φ x).1 - (Φ x₀).1).mass g hg).toReal) (𝓝 x₀) (𝓝 0) := by
    have h1 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp (hΦ x₀)
    rw [ENNReal.toReal_zero] at h1
    exact h1.congr fun _ => rfl
  refine squeeze_zero (fun x => pittsDist_nonneg ((Φ x).1.varifold_univ_ne_top g hg)
      ((Φ x₀).1.varifold_univ_ne_top g hg))
    (fun x => Mod2Cycle.pittsDist_varifold_le_mass_sub g hg (Φ x) (Φ x₀)) htoReal

end MinimalEquidistribution
