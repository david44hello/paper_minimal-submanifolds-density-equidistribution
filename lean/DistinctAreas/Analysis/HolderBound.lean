/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.HolderSpace
public import DistinctAreas.Analysis.FredholmCompact

/-!
# Hölder bounds, compactness, and a Fredholm criterion

`HBd β C f s` says that `f` is bounded by `C` on `s` with a Hölder constant at most `C`. We prove
the rules for sums and products, the way back to the Hölder space, the compactness of the sets of
functions with a Lipschitz bound in the Hölder space, and that an operator with an a priori estimate
and an almost dense range is a Fredholm operator.
-/

@[expose] public section

open scoped Topology BoundedContinuousFunction
open Filter Set Metric

universe u

set_option linter.unusedSectionVars false

namespace DistinctAreas

section Rules

variable {X : Type*} [PseudoMetricSpace X] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {β C D : ℝ} {s : Set X}

/-- The function `f` is bounded by `C` on `s`, and its Hölder constant on `s` is at most `C`. -/
def HBd (β C : ℝ) (f : X → V) (s : Set X) : Prop :=
  (∀ x ∈ s, ‖f x‖ ≤ C) ∧ ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * dist x y ^ β

theorem HBd.mono {f : X → V} (h : HBd β C f s) (hCD : C ≤ D) : HBd β D f s :=
  ⟨fun x hx => (h.1 x hx).trans hCD, fun x hx y hy => (h.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg dist_nonneg _))⟩

theorem HBd.subset {f : X → V} (h : HBd β C f s) {t : Set X} (hts : t ⊆ s) : HBd β C f t :=
  ⟨fun x hx => h.1 x (hts hx), fun x hx y hy => h.2 x (hts hx) y (hts hy)⟩

theorem HBd.congr {f g : X → V} (h : HBd β C f s) (hfg : ∀ x ∈ s, g x = f x) : HBd β C g s :=
  ⟨fun x hx => by rw [hfg x hx]; exact h.1 x hx,
    fun x hx y hy => by rw [hfg x hx, hfg y hy]; exact h.2 x hx y hy⟩

/-- The sum of two Hölder functions. -/
theorem HBd.add {f g : X → V} (hf : HBd β C f s) (hg : HBd β D g s) :
    HBd β (C + D) (fun x => f x + g x) s := by
  refine ⟨fun x hx => (norm_add_le _ _).trans (add_le_add (hf.1 x hx) (hg.1 x hx)),
    fun x hx y hy => ?_⟩
  calc ‖f x + g x - (f y + g y)‖ = ‖(f x - f y) + (g x - g y)‖ := by congr 1; abel
    _ ≤ C * dist x y ^ β + D * dist x y ^ β :=
      (norm_add_le _ _).trans (add_le_add (hf.2 x hx y hy) (hg.2 x hx y hy))
    _ = _ := by ring

theorem hbd_zero : HBd β 0 (fun _ : X => (0 : V)) s := by
  constructor <;> intros <;> simp

/-- A finite sum of Hölder functions. -/
theorem HBd.sum {ι : Type*} (t : Finset ι) {f : ι → X → V} {C : ι → ℝ}
    (h : ∀ i ∈ t, HBd β (C i) (f i) s) : HBd β (∑ i ∈ t, C i) (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hbd_zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A bounded linear map of a Hölder function. -/
theorem HBd.clm {f : X → V} (h : HBd β C f s) (L : V →L[ℝ] W) :
    HBd β (‖L‖ * C) (fun x => L (f x)) s := by
  refine ⟨fun x hx => L.le_opNorm_of_le (h.1 x hx), fun x hx y hy => ?_⟩
  rw [← map_sub, mul_assoc]
  exact L.le_opNorm_of_le (h.2 x hx y hy)

/-- A bounded bilinear map of two Hölder functions. -/
theorem HBd.bilinear {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : V →L[ℝ] W →L[ℝ] Z)
    {f : X → V} {g : X → W} (hf : HBd β C f s) (hg : HBd β D g s) :
    HBd β (2 * (‖B‖ * C * D)) (fun x => B (f x) (g x)) s := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · have h1 := B.le_of_opNorm₂_le_of_le le_rfl (hf.1 x hx) (hg.1 x hx)
    have := (norm_nonneg _).trans h1
    linarith
  · have e : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
      simp
    rw [e]
    calc ‖B (f x - f y) (g x) + B (f y) (g x - g y)‖
        ≤ ‖B‖ * (C * dist x y ^ β) * D + ‖B‖ * C * (D * dist x y ^ β) :=
          (norm_add_le _ _).trans (add_le_add
            (B.le_of_opNorm₂_le_of_le le_rfl (hf.2 x hx y hy) (hg.1 x hx))
            (B.le_of_opNorm₂_le_of_le le_rfl (hf.1 y hy) (hg.2 x hx y hy)))
      _ = _ := by ring

/-- The product of a real function and a function with values in a normed space. -/
theorem HBd.smul {f : X → ℝ} {g : X → V} (hf : HBd β C f s) (hg : HBd β D g s) :
    HBd β (2 * (C * D)) (fun x => f x • g x) s := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · have h1 : ‖f x • g x‖ ≤ C * D := by
      rw [norm_smul]
      exact mul_le_mul (hf.1 x hx) (hg.1 x hx) (norm_nonneg _)
        ((norm_nonneg _).trans (hf.1 x hx))
    have := (norm_nonneg _).trans h1
    linarith
  · have hC : 0 ≤ C := (norm_nonneg _).trans (hf.1 x hx)
    have hd : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
    have e : f x • g x - f y • g y = (f x - f y) • g x + f y • (g x - g y) := by module
    rw [e]
    calc ‖(f x - f y) • g x + f y • (g x - g y)‖
        ≤ C * dist x y ^ β * D + C * (D * dist x y ^ β) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]
            exact mul_le_mul (hf.2 x hx y hy) (hg.1 x hx) (norm_nonneg _) (by positivity)
          · rw [norm_smul]
            exact mul_le_mul (hf.1 y hy) (hg.2 x hx y hy) (norm_nonneg _) hC
      _ = _ := by ring

/-- A function with finitely many Hölder components is a Hölder function. -/
theorem hbd_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {f : X → ∀ i, E i} (hC : 0 ≤ C) (h : ∀ i, HBd β C (fun x => f x i) s) : HBd β C f s :=
  ⟨fun x hx => (pi_norm_le_iff_of_nonneg hC).2 fun i => (h i).1 x hx,
    fun x hx y hy => (pi_norm_le_iff_of_nonneg
      (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _))).2 fun i => (h i).2 x hx y hy⟩

theorem HBd.prodMk {f : X → V} {g : X → W} (hf : HBd β C f s) (hg : HBd β C g s) :
    HBd β C (fun x => (f x, g x)) s :=
  ⟨fun x hx => max_le (hf.1 x hx) (hg.1 x hx),
    fun x hx y hy => max_le (hf.2 x hx y hy) (hg.2 x hx y hy)⟩

/-- A bounded function with a Lipschitz condition is a Hölder function. -/
theorem hbd_of_lip (h0 : 0 ≤ β) (h1 : β ≤ 1) {f : X → V} (hb : ∀ x ∈ s, ‖f x‖ ≤ C)
    (hl : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * dist x y) : HBd β (2 * C) f s := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · have := (norm_nonneg _).trans (hb x hx)
    linarith [hb x hx]
  · have hC := (norm_nonneg _).trans (hb x hx)
    rcases le_total (dist x y) 1 with hd | hd
    · have h2 : dist x y ≤ dist x y ^ β := Real.self_le_rpow_of_le_one dist_nonneg hd h1
      calc _ ≤ C * dist x y := hl x hx y hy
        _ ≤ C * dist x y ^ β := by gcongr
        _ ≤ _ := by
          have := mul_nonneg hC (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) β)
          linarith
    · have h2 : 1 ≤ dist x y ^ β := Real.one_le_rpow hd h0
      calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
        _ ≤ 2 * C * 1 := by linarith [hb x hx, hb y hy]
        _ ≤ _ := by gcongr

/-- A family of functions with Hölder bounds that are uniform multiples of `Λ`. -/
def UHBd {I : Type*} (β : ℝ) (Λ : I → ℝ) (F : I → X → V) (s : Set X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, HBd β (C * Λ i) (F i) s

variable {I : Type*} {Λ : I → ℝ} {F G : I → X → V}

theorem UHBd.congr (h : UHBd β Λ F s) (hFG : ∀ i, ∀ x ∈ s, G i x = F i x) : UHBd β Λ G s := by
  obtain ⟨C, hC, h1⟩ := h
  exact ⟨C, hC, fun i => (h1 i).congr (hFG i)⟩

/-- The sum of two families with uniform Hölder bounds. -/
theorem UHBd.add (hF : UHBd β Λ F s) (hG : UHBd β Λ G s) :
    UHBd β Λ (fun i x => F i x + G i x) s := by
  obtain ⟨C, hC, h1⟩ := hF
  obtain ⟨D, hD, h2⟩ := hG
  refine ⟨C + D, by positivity, fun i => ?_⟩
  rw [add_mul]
  exact (h1 i).add (h2 i)

theorem uhbd_sum {ι : Type*} (t : Finset ι) {F : ι → I → X → V} (h : ∀ j ∈ t, UHBd β Λ (F j) s) :
    UHBd β Λ (fun i x => ∑ j ∈ t, F j i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun i => by simpa using hbd_zero⟩
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The product of a fixed Hölder function and a family with uniform Hölder bounds. -/
theorem UHBd.smul {a : X → ℝ} {A : ℝ} (ha : HBd β A a s) (hF : UHBd β Λ F s) :
    UHBd β Λ (fun i x => a x • F i x) s := by
  obtain ⟨C, hC, h1⟩ := hF
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, le_rfl, fun i => ⟨fun x hx => hx.elim, fun x hx => hx.elim⟩⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha.1 x hx)
  refine ⟨2 * (A * C), by positivity, fun i => ?_⟩
  have h2 := ha.smul (h1 i)
  rwa [show 2 * (A * (C * Λ i)) = 2 * (A * C) * Λ i by ring] at h2

/-- A bounded linear map of a family with uniform Hölder bounds. -/
theorem UHBd.clm (hF : UHBd β Λ F s) (L : V →L[ℝ] W) : UHBd β Λ (fun i x => L (F i x)) s := by
  obtain ⟨C, hC, h1⟩ := hF
  refine ⟨‖L‖ * C, by positivity, fun i => ?_⟩
  rw [mul_assoc]
  exact (h1 i).clm L

/-- A family whose finitely many components have uniform Hölder bounds. -/
theorem uhbd_pi (hΛ : ∀ i, 0 ≤ Λ i) {ι : Type*} [Fintype ι] {F : I → X → ι → V}
    (h : ∀ j, UHBd β Λ (fun i x => F i x j) s) : UHBd β Λ F s := by
  choose C hC h1 using h
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun i => ?_⟩
  refine hbd_pi (mul_nonneg (Finset.sum_nonneg fun j _ => hC j) (hΛ i)) fun j => ?_
  exact (h1 j i).mono (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ j)) (hΛ i))

theorem UHBd.prodMk (hΛ : ∀ i, 0 ≤ Λ i) {G : I → X → W} (hF : UHBd β Λ F s) (hG : UHBd β Λ G s) :
    UHBd β Λ (fun i x => (F i x, G i x)) s := by
  obtain ⟨C, hC, h1⟩ := hF
  obtain ⟨D, hD, h2⟩ := hG
  refine ⟨C + D, by positivity, fun i => HBd.prodMk ((h1 i).mono ?_) ((h2 i).mono ?_)⟩
  · have := mul_nonneg hD (hΛ i); linarith
  · have := mul_nonneg hC (hΛ i); linarith

end Rules

section Space

variable {X : Type u} [MetricSpace X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {β : ℝ}

/-- An element of the Hölder space is determined by its values. -/
theorem Holder.ext' {h h' : Holder X β V} (H : ∀ x, h.1.1 x = h'.1.1 x) : h = h' := by
  have h1 : h.1.1 = h'.1.1 := by ext x; exact H x
  refine Subtype.ext (Prod.ext h1 ?_)
  ext p
  have h2 := h.2 p
  have h3 := h'.2 p
  rw [h1] at h2
  have h4 : dist p.1.1 p.1.2 ^ β ≠ 0 := (Real.rpow_pos_of_pos (dist_pos.2 p.2) _).ne'
  exact smul_right_injective V h4 (h2.trans h3.symm)

/-- The norm of the Hölder space bounds the function and its Hölder constant. -/
theorem Holder.hbd (h : Holder X β V) (s : Set X) : HBd β ‖h‖ h.1.1 s := by
  have h1 : ‖h.1.1‖ ≤ ‖h‖ := norm_fst_le h.1
  have h2 : ‖h.1.2‖ ≤ ‖h‖ := norm_snd_le h.1
  refine ⟨fun x _ => (h.1.1.norm_coe_le_norm x).trans h1, fun x _ y _ => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simpa using mul_nonneg (norm_nonneg h) (Real.rpow_nonneg le_rfl β)
  · have h3 := h.2 ⟨(x, y), hxy⟩
    have h4 : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
    change dist x y ^ β • h.1.2 ⟨(x, y), hxy⟩ = h.1.1 x - h.1.1 y at h3
    rw [← h3, norm_smul, Real.norm_of_nonneg h4, mul_comm]
    exact mul_le_mul_of_nonneg_right ((h.1.2.norm_coe_le_norm _).trans h2) h4

/-- A Hölder bound for the values gives a bound for the norm. -/
theorem Holder.norm_le {h : Holder X β V} {C : ℝ} (hC : 0 ≤ C) (H : HBd β C h.1.1 univ) :
    ‖h‖ ≤ C := by
  refine max_le ((BoundedContinuousFunction.norm_le hC).2 fun x => H.1 x (mem_univ _))
    ((BoundedContinuousFunction.norm_le hC).2 fun p => ?_)
  have h1 := H.2 p.1.1 (mem_univ _) p.1.2 (mem_univ _)
  have h4 : 0 < dist p.1.1 p.1.2 ^ β := Real.rpow_pos_of_pos (dist_pos.2 p.2) _
  rw [← h.2 p, norm_smul, Real.norm_of_nonneg h4.le, mul_comm C] at h1
  exact le_of_mul_le_mul_left h1 h4

/-- A function with a Hölder bound is an element of the Hölder space. -/
theorem exists_holder_of_hbd (hβ : 0 < β) {f : X → V} {C : ℝ} (hf : HBd β C f univ) :
    ∃ h : Holder X β V, ∀ x, h.1.1 x = f x := by
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun y => C * dist y x ^ β) (𝓝 x) (𝓝 0) := by
      have h2 : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 tendsto_id
      have h3 := (h2.rpow_const (p := β) (Or.inr hβ.le)).const_mul C
      simpa [Real.zero_rpow hβ.ne'] using h3
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun y => hf.2 y (mem_univ _) x (mem_univ _)) h1
  have hd : ∀ p : OffDiag X, 0 < dist p.1.1 p.1.2 ^ β := fun p =>
    Real.rpow_pos_of_pos (dist_pos.2 p.2) _
  have hq : Continuous fun p : OffDiag X =>
      (dist p.1.1 p.1.2 ^ β)⁻¹ • (f p.1.1 - f p.1.2) := by
    have h1 : Continuous fun p : OffDiag X => p.1.1 := OffDiag.left.continuous
    have h2 : Continuous fun p : OffDiag X => p.1.2 := OffDiag.right.continuous
    exact (((h1.dist h2).rpow_const fun p => Or.inr hβ.le).inv₀ fun p => (hd p).ne').smul
      ((hc.comp h1).sub (hc.comp h2))
  refine ⟨⟨(BoundedContinuousFunction.ofNormedAddCommGroup f hc C fun x => hf.1 x (mem_univ _),
    BoundedContinuousFunction.ofNormedAddCommGroup _ hq C fun p => ?_), fun p => ?_⟩, fun x => rfl⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (hd p).le, inv_mul_le_iff₀ (hd p), mul_comm]
    exact hf.2 _ (mem_univ _) _ (mem_univ _)
  · exact smul_inv_smul₀ (hd p).ne' _

/-- A linear map into the functions with Hölder bounds is a bounded operator into the Hölder
space. -/
theorem exists_clm_holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hβ : 0 < β)
    (T : E →ₗ[ℝ] X → V) {C : ℝ} (hC : 0 ≤ C) (h : ∀ e, HBd β (C * ‖e‖) (T e) univ) :
    ∃ L : E →L[ℝ] Holder X β V, ∀ e x, (L e).1.1 x = T e x := by
  choose f hf using fun e => exists_holder_of_hbd hβ (h e)
  let L : E →ₗ[ℝ] Holder X β V :=
    { toFun := f
      map_add' := fun a b => Holder.ext' fun x => by
        change (f (a + b)).1.1 x = (f a).1.1 x + (f b).1.1 x
        rw [hf, hf, hf, map_add]; rfl
      map_smul' := fun c a => Holder.ext' fun x => by
        change (f (c • a)).1.1 x = c • (f a).1.1 x
        rw [hf, hf, map_smul]; rfl }
  refine ⟨L.mkContinuous C fun e => Holder.norm_le (by positivity) ((h e).congr fun x _ => hf e x),
    fun e x => hf e x⟩

/-- **Compactness.** Let `X` be a compact metric space, let `V` be finite-dimensional, and let
`0 < β < 1`. The functions with a fixed bound and a fixed Lipschitz constant are a compact subset of
the Hölder space `C^{0,β}(X; V)`. -/
theorem isCompact_holder_lip [CompactSpace X] [FiniteDimensional ℝ V] (h0 : 0 < β) (h1 : β < 1)
    (C : ℝ) : IsCompact {h : Holder X β V | (∀ x, ‖h.1.1 x‖ ≤ C) ∧
      ∀ x y, ‖h.1.1 x - h.1.1 y‖ ≤ C * dist x y} := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : Subsingleton (Holder X β V) := ⟨fun a b => Holder.ext' fun x => (hX.false x).elim⟩
    exact Set.Subsingleton.isCompact fun a _ b _ => Subsingleton.elim a b
  rcases lt_or_ge C 0 with hC | hC
  · convert isCompact_empty using 1
    ext h
    simp only [mem_empty_iff_false, iff_false]
    exact fun hh => (hh.1 x₀).not_gt (hC.trans_le (norm_nonneg _))
  let A : Set (X →ᵇ V) := {f | (∀ x, ‖f x‖ ≤ C) ∧ ∀ x y, ‖f x - f y‖ ≤ C * dist x y}
  have hAc : IsClosed A := by
    have e : A = (⋂ x, {f : X →ᵇ V | ‖f x‖ ≤ C}) ∩
        ⋂ x, ⋂ y, {f : X →ᵇ V | ‖f x - f y‖ ≤ C * dist x y} := by
      ext f; simp [A]
    rw [e]
    exact (isClosed_iInter fun x => isClosed_le (continuous_eval_const x).norm
      continuous_const).inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x).sub (continuous_eval_const y)).norm continuous_const)
  have hA : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (closedBall (0 : V) C)
      (isCompact_closedBall _ _) A hAc (fun f x hf => by simpa using hf.1 x) ?_
    refine equicontinuous_of_continuity_modulus (fun t => C * t) ?_ _ fun x y f => ?_
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C
    · rw [dist_eq_norm]
      exact f.2.2 x y
  have hex : ∀ f : A, ∃ h : Holder X β V, ∀ x, h.1.1 x = f.1 x := fun f =>
    exists_holder_of_hbd h0 (hbd_of_lip h0.le h1.le (fun x _ => f.2.1 x) fun x _ y _ => f.2.2 x y)
  choose g hg using hex
  have key : ∀ f f' : A, ‖g f - g f'‖ ≤
      ‖f.1 - f'.1‖ + (2 * ‖f.1 - f'.1‖) ^ (1 - β) * (2 * C) ^ β := by
    intro f f'
    have hs : 0 ≤ ‖f.1 - f'.1‖ := norm_nonneg _
    have hs' : 0 ≤ (2 * ‖f.1 - f'.1‖) ^ (1 - β) * (2 * C) ^ β := by positivity
    refine Holder.norm_le (by positivity) ⟨fun x _ => ?_, fun x _ y _ => ?_⟩
    · change ‖(g f).1.1 x - (g f').1.1 x‖ ≤ _
      rw [hg, hg]
      have := (f.1 - f'.1).norm_coe_le_norm x
      change ‖f.1 x - f'.1 x‖ ≤ _ at this
      linarith
    · change ‖(g f).1.1 x - (g f').1.1 x - ((g f).1.1 y - (g f').1.1 y)‖ ≤ _
      rw [hg, hg, hg, hg]
      set t := ‖f.1 x - f'.1 x - (f.1 y - f'.1 y)‖ with ht
      have ht0 : 0 ≤ t := norm_nonneg _
      have h2 : t ≤ 2 * ‖f.1 - f'.1‖ := by
        have h3 := (f.1 - f'.1).norm_coe_le_norm x
        have h4 := (f.1 - f'.1).norm_coe_le_norm y
        change ‖f.1 x - f'.1 x‖ ≤ _ at h3
        change ‖f.1 y - f'.1 y‖ ≤ _ at h4
        exact (norm_sub_le _ _).trans (by linarith)
      have h3 : t ≤ 2 * C * dist x y := by
        have h4 := f.2.2 x y
        have h5 := f'.2.2 x y
        have e : f.1 x - f'.1 x - (f.1 y - f'.1 y) = (f.1 x - f.1 y) - (f'.1 x - f'.1 y) := by abel
        rw [ht, e]
        exact (norm_sub_le _ _).trans (by linarith)
      have h4 : t = t ^ (1 - β) * t ^ β := by
        rw [← Real.rpow_add_of_nonneg ht0 (by linarith) h0.le]; simp
      have h5 : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
      calc t = t ^ (1 - β) * t ^ β := h4
        _ ≤ (2 * ‖f.1 - f'.1‖) ^ (1 - β) * (2 * C * dist x y) ^ β := by
          gcongr
        _ = (2 * ‖f.1 - f'.1‖) ^ (1 - β) * (2 * C) ^ β * dist x y ^ β := by
          rw [Real.mul_rpow (by positivity) dist_nonneg, mul_assoc]
        _ ≤ _ := by
          gcongr
          linarith
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro f'
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun f => key f f') ?_
    have h2 : Tendsto (fun f : A => ‖f.1 - f'.1‖) (𝓝 f') (𝓝 0) := by
      have h3 : Continuous fun f : A => ‖f.1 - f'.1‖ :=
        (continuous_subtype_val.sub continuous_const).norm
      simpa using h3.tendsto f'
    have h3 := h2.add (((h2.const_mul 2).rpow_const (p := 1 - β)
      (Or.inr (by linarith))).mul_const ((2 * C) ^ β))
    have h4 : (0 : ℝ) ^ (1 - β) = 0 := Real.zero_rpow (by linarith)
    simpa [h4] using h3
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  convert isCompact_range hgc using 1
  ext h
  constructor
  · intro hh
    exact ⟨⟨h.1.1, hh⟩, Holder.ext' fun x => hg _ x⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun x => by rw [hg]; exact f.2.1 x, fun x y => by rw [hg, hg]; exact f.2.2 x y⟩

end Space

section Fredholm

open ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

omit [CompleteSpace F] in
/-- With an a priori estimate, a bounded sequence with convergent images has a convergent
subsequence. -/
theorem exists_subseq_of_estimate {L : E →L[ℝ] F} {V : E →L[ℝ] G} (hV : IsCompactOperator V)
    {C : ℝ} (hC : ∀ u, ‖u‖ ≤ C * (‖L u‖ + ‖V u‖)) {x : ℕ → E} {R : ℝ} (hx : ∀ n, ‖x n‖ ≤ R) {w : F}
    (hw : Tendsto (fun n => L (x n)) atTop (𝓝 w)) :
    ∃ (y : E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => x (φ n)) atTop (𝓝 y) := by
  obtain ⟨y, φ, hφ, hy⟩ := exists_subseq_of_isCompactOperator hV hx
  have hC' : ∀ u, ‖u‖ ≤ max C 1 * (‖L u‖ + ‖V u‖) := fun u =>
    (hC u).trans (by gcongr; exact le_max_left _ _)
  have hC0 : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hc : CauchySeq fun n => x (φ n) := by
    have h1 := (hw.comp hφ.tendsto_atTop).cauchySeq
    have h2 := hy.cauchySeq
    rw [Metric.cauchySeq_iff'] at h1 h2 ⊢
    intro ε hε
    have hδ : 0 < ε / (2 * max C 1) := by positivity
    rw [Metric.cauchySeq_iff'.symm] at h1 h2
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 h1 _ hδ
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 h2 _ hδ
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h3 := hN₁ n ((le_max_left _ _).trans hn) (max N₁ N₂) (le_max_left _ _)
    have h4 := hN₂ n ((le_max_right _ _).trans hn) (max N₁ N₂) (le_max_right _ _)
    simp only [Function.comp_apply, dist_eq_norm, ← map_sub] at h3 h4
    rw [dist_eq_norm]
    calc _ ≤ max C 1 * (‖L (x (φ n) - x (φ (max N₁ N₂)))‖ + ‖V (x (φ n) - x (φ (max N₁ N₂)))‖) :=
          hC' _
      _ < max C 1 * (ε / (2 * max C 1) + ε / (2 * max C 1)) := by gcongr
      _ = ε := by field_simp; ring
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨z, φ, hφ, hz⟩

/-- **A Fredholm criterion.** An operator with an estimate `‖u‖ ≤ C (‖L u‖ + ‖V u‖)`, `V` compact,
is a Fredholm operator if its range together with a finite-dimensional subspace is dense. -/
theorem isFredholm_of_estimate {L : E →L[ℝ] F} {V : E →L[ℝ] G} (hV : IsCompactOperator V)
    {C : ℝ} (hC : ∀ u, ‖u‖ ≤ C * (‖L u‖ + ‖V u‖)) (M : Submodule ℝ F) [FiniteDimensional ℝ M]
    (hM : Dense ((L.range ⊔ M : Submodule ℝ F) : Set F)) : L.IsFredholm := by
  have hfin : FiniteDimensional ℝ L.ker := by
    apply FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one (c := (0 : L.ker))
    rw [isCompact_iff_isSeqCompact]
    intro x hx
    have hx1 : ∀ n, ‖((x n : L.ker) : E)‖ ≤ 1 := fun n => by simpa using hx n
    have hx2 : Tendsto (fun n => L (x n)) atTop (𝓝 0) := by
      have : ∀ n, L (x n) = 0 := fun n => (x n).2
      simp [this]
    obtain ⟨y, φ, hφ, hy⟩ := exists_subseq_of_estimate hV hC hx1 hx2
    have hmem : y ∈ L.ker :=
      L.isClosed_ker.mem_of_tendsto hy (Eventually.of_forall fun n => (x (φ n)).2)
    have hlim' : Tendsto (x ∘ φ) atTop (𝓝 ⟨y, hmem⟩) := tendsto_subtype_rng.2 hy
    exact ⟨_, Metric.isClosed_closedBall.mem_of_tendsto hlim'
      (Eventually.of_forall fun n => hx (φ n)), φ, hφ, hlim'⟩
  obtain ⟨K, hKcl, hK⟩ := (Submodule.ClosedComplemented.of_finiteDimensional
    L.ker).exists_isClosed_isCompl
  obtain ⟨c, hc, hbound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ‖x‖ ≤ c * ‖L x‖ := by
    by_contra! hcon
    have h1 : ∀ n : ℕ, ∃ z ∈ K, ‖z‖ = 1 ∧ ‖L z‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨x, hxC, hx⟩ := hcon ((n : ℝ) + 1) (by positivity)
      have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
      refine ⟨‖x‖⁻¹ • x, K.smul_mem _ hxC, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
      · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hx0, mul_one_div,
          le_div_iff₀ (by positivity)]
        linarith
    choose z hzC hz1 hzL using h1
    have hLz : Tendsto (fun n => L (z n)) atTop (𝓝 0) :=
      squeeze_zero_norm hzL tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨y, φ, hφ, hy⟩ := exists_subseq_of_estimate hV hC (fun n => (hz1 n).le) hLz
    have hyC : y ∈ K := hKcl.mem_of_tendsto hy (Eventually.of_forall fun n => hzC (φ n))
    have hyK : L y = 0 := tendsto_nhds_unique ((L.continuous.tendsto _).comp hy)
      (hLz.comp hφ.tendsto_atTop)
    have hy1 : ‖y‖ = 1 := tendsto_nhds_unique hy.norm (by simp [hz1])
    have := Submodule.disjoint_def.1 hK.disjoint y hyK hyC
    simp [this] at hy1
  have : CompleteSpace K := hKcl.completeSpace_coe
  have hrange : (L ∘L K.subtypeL).range = L.range := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk, d, hd, rfl⟩ := Submodule.mem_sup.1 (hK.sup_eq_top ▸ Submodule.mem_top (x := x))
      have hk' : L k = 0 := hk
      exact ⟨⟨d, hd⟩, by simp [hk']⟩
  have hanti : AntilipschitzWith c.toNNReal (L ∘L K.subtypeL) := by
    refine AddMonoidHomClass.antilipschitz_of_bound _ fun x => ?_
    rw [Real.coe_toNNReal _ hc.le]
    exact hbound x x.2
  have hcl : IsClosed (L.range : Set F) := by
    have h1 := hanti.isClosed_range (L ∘L K.subtypeL).uniformContinuous
    rw [← hrange]; exact h1
  have htop : L.range ⊔ M = ⊤ := by
    have h1 := Submodule.isClosed_sup_finiteDimensional L.range M hcl
    rw [Submodule.eq_top_iff']
    intro x
    have h2 := h1.closure_eq ▸ hM x
    exact h2
  have hcof1 : L.range.CoFG := by
    have h1 : Function.Surjective (L.range.mkQ ∘ₗ M.subtype) := by
      intro q
      obtain ⟨x, rfl⟩ := L.range.mkQ_surjective q
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := x))
      refine ⟨⟨b, hb⟩, ?_⟩
      have h2 : L.range.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).2 ha
      rw [map_add, h2, zero_add]; rfl
    have : FiniteDimensional ℝ (F ⧸ L.range) := Module.Finite.of_surjective _ h1
    rw [Submodule.CoFG]; infer_instance
  have hcof2 : K.CoFG := by
    have e : (E ⧸ K) ≃ₗ[ℝ] L.ker := Submodule.quotientEquivOfIsCompl K L.ker hK.symm
    have : FiniteDimensional ℝ (E ⧸ K) := e.symm.finiteDimensional
    rw [Submodule.CoFG]; infer_instance
  have hm : Set.MapsTo L K L.range := fun x _ => ⟨x, rfl⟩
  refine IsFredholm.of_isInvertible_restrict hKcl hcl hm ?_
  have : CompleteSpace L.range := hcl.completeSpace_coe
  have hinj : (L.restrict hm).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : L x = 0 := congrArg Subtype.val hx
    exact Subtype.ext (Submodule.disjoint_def.1 hK.disjoint x hx' x.2)
  have hsurj : (L.restrict hm).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, hy⟩
    rw [← hrange] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨ContinuousLinearEquiv.ofBijective _ hinj hsurj, by ext; rfl⟩

end Fredholm

end DistinctAreas
