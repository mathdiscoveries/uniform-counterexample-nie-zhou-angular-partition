/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import AngularPartitionConjectureCounterexample.Symm.Profile

/-! # Uniform second order bounds for the vector field `vField` -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.SymmAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

/-- `F` is twice continuously differentiable on `S`, with derivatives up to order two bounded
by `L`. -/
def Bd (S : Set ℂ) (L : ℝ) (F : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ 2 F S ∧ ∀ i : ℕ, i ≤ 2 → ∀ w ∈ S, ‖iteratedFDerivWithin ℝ i F S w‖ ≤ L

theorem Bd.add {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {L₁ L₂ : ℝ} {F G : ℂ → ℝ} (hF : Bd S L₁ F)
    (hG : Bd S L₂ G) : Bd S (L₁ + L₂) (fun w => F w + G w) := by
  refine ⟨hF.1.add hG.1, fun i hi w hw => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  have := iteratedFDerivWithin_add_apply ((hF.1 w hw).of_le hi') ((hG.1 w hw).of_le hi') hS hw
  change ‖iteratedFDerivWithin ℝ i (F + G) S w‖ ≤ _
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (hF.2 i hi w hw) (hG.2 i hi w hw))

theorem Bd.const_mul {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {L κ c : ℝ} {F : ℂ → ℝ}
    (hF : Bd S L F) (hc : |c| ≤ κ) : Bd S (κ * L) (fun w => c * F w) := by
  refine ⟨contDiffOn_const.mul hF.1, fun i hi w hw => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  have := iteratedFDerivWithin_const_smul_apply (a := c) ((hF.1 w hw).of_le hi') hS hw
  change ‖iteratedFDerivWithin ℝ i (c • F) S w‖ ≤ _
  rw [this, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hc (hF.2 i hi w hw) (norm_nonneg _) ((abs_nonneg _).trans hc)

theorem Bd.sub {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {L₁ L₂ : ℝ} {F G : ℂ → ℝ} (hF : Bd S L₁ F)
    (hG : Bd S L₂ G) : Bd S (L₁ + 1 * L₂) (fun w => F w - G w) := by
  have := hF.add hS (hG.const_mul hS (c := -1) (κ := 1) (by simp))
  convert this using 2
  ring

theorem Bd.mul {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {L₁ L₂ : ℝ} (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂)
    {F G : ℂ → ℝ} (hF : Bd S L₁ F) (hG : Bd S L₂ G) :
    Bd S (4 * (L₁ * L₂)) (fun w => F w * G w) := by
  refine ⟨hF.1.mul hG.1, fun i hi w hw => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  refine (norm_iteratedFDerivWithin_mul_le hF.1 hG.1 hS hw hi').trans ?_
  have h : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j F S w‖ *
      ‖iteratedFDerivWithin ℝ (i - j) G S w‖ ≤ (i.choose j : ℝ) * (L₁ * L₂) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (hF.2 j (by omega) w hw) (hG.2 (i - j) (by omega) w hw) (norm_nonneg _) h₁
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [this]
  calc (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hi
    _ = 4 := by norm_num

theorem exists_Bd {S : Set ℂ} (hS : UniqueDiffOn ℝ S) (hc : IsCompact S) {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ 2 F S) : ∃ L : ℝ, 0 ≤ L ∧ Bd S L F := by
  have h : ∀ i : ℕ, i ≤ 2 → ∃ C : ℝ, ∀ w ∈ S, ‖iteratedFDerivWithin ℝ i F S w‖ ≤ C :=
    fun i hi => hc.exists_bound_of_continuousOn
      (hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hS)
  obtain ⟨C₀, h₀⟩ := h 0 (by norm_num)
  obtain ⟨C₁, h₁⟩ := h 1 (by norm_num)
  obtain ⟨C₂, h₂⟩ := h 2 (by norm_num)
  have a0 := abs_nonneg C₀
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  refine ⟨|C₀| + |C₁| + |C₂|, by positivity, hF, fun i hi w hw => ?_⟩
  interval_cases i
  · linarith [h₀ w hw, le_abs_self C₀]
  · linarith [h₁ w hw, le_abs_self C₁]
  · linarith [h₂ w hw, le_abs_self C₂]

theorem Bd.comp {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    {F : ℂ → ℝ} {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hb : ∀ i : ℕ, i ≤ 2 → ∀ x, |iteratedDeriv i G x| ≤ B) (hF : Bd S L F) :
    Bd S (2 * B * (1 + L) ^ 2) (fun w => G (F w)) := by
  refine ⟨hG.comp_contDiffOn hF.1, fun i hi w hw => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  have := norm_iteratedFDerivWithin_comp_le (g := G) (f := F) (t := Set.univ) (C := B)
    (D := 1 + L) hG.contDiffOn hF.1 hi' uniqueDiffOn_univ hS (Set.mapsTo_univ _ _) hw
    (fun j hj => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hb j (hj.trans hi) _)
    (fun j hj hj' => by
      refine (hF.2 j (hj'.trans hi) w hw).trans ?_
      calc L ≤ (1 + L) ^ 1 := by linarith
        _ ≤ (1 + L) ^ j := pow_le_pow_right₀ (by linarith) hj)
  refine this.trans ?_
  have f : (i.factorial : ℝ) ≤ 2 := by
    exact_mod_cast (Nat.factorial_le hi)
  have g : (1 + L) ^ i ≤ (1 + L) ^ 2 := pow_le_pow_right₀ (by linarith) hi
  gcongr

theorem Bd.lip {S : Set ℂ} (hS : UniqueDiffOn ℝ S) (hc : Convex ℝ S) {L : ℝ}
    {F : ℂ → ℝ} (hF : Bd S L F) {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S) :
    ‖fderivWithin ℝ F S u - fderivWithin ℝ F S v‖ ≤ L * ‖u - v‖ := by
  have h := hc.norm_image_sub_le_of_norm_fderivWithin_le
    (hF.1.differentiableOn_iteratedFDerivWithin (m := 1) (by norm_num) hS)
    (fun x hx => by
      rw [norm_fderivWithin_iteratedFDerivWithin]
      exact hF.2 2 le_rfl x hx) hv hu
  rw [← dist_eq_norm, dist_iteratedFDerivWithin_one F F (hS u hu) (hS v hv), dist_eq_norm] at h
  exact h

/-- Compact trapezoid on which the vector field is estimated. -/
def Trap (ρ : ℝ) : Set ℂ := {w | ρ / 8 ≤ w.re ∧ w.re ≤ 3 ∧ |w.im| ≤ w.re}

/-- Interior points of `Trap ρ`. -/
def TrapO (ρ : ℝ) : Set ℂ := {w | ρ / 8 < w.re ∧ w.re < 3 ∧ |w.im| < w.re}

theorem trapO_subset (ρ : ℝ) : TrapO ρ ⊆ Trap ρ := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem isOpen_trapO (ρ : ℝ) : IsOpen (TrapO ρ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs Complex.continuous_re))

theorem isClosed_trap (ρ : ℝ) : IsClosed (Trap ρ) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs Complex.continuous_re))

theorem isCompact_trap (ρ : ℝ) : IsCompact (Trap ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_trap ρ)
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 6)).subset fun w hw => ?_)
  rw [mem_closedBall_zero_iff]
  have h := Complex.norm_le_abs_re_add_abs_im w
  have h0 : 0 ≤ w.re := (abs_nonneg _).trans hw.2.2
  rw [abs_of_nonneg h0] at h
  linarith [hw.2.1, hw.2.2]

theorem convex_trap (ρ : ℝ) : Convex ℝ (Trap ρ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  rw [abs_le] at x3 y3
  simp only [Trap, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_le]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem uniqueDiffOn_trap {ρ : ℝ} (h : ρ ≤ 1) : UniqueDiffOn ℝ (Trap ρ) := by
  refine uniqueDiffOn_convex (convex_trap ρ) ⟨1, ?_⟩
  refine interior_maximal (trapO_subset ρ) (isOpen_trapO ρ) ?_
  refine ⟨?_, ?_, ?_⟩ <;> norm_num
  linarith

theorem trap_mem_nhds {ρ : ℝ} {w : ℂ} (hw : w ∈ TrapO ρ) : Trap ρ ∈ 𝓝 w :=
  mem_of_superset ((isOpen_trapO ρ).mem_nhds hw) (trapO_subset ρ)

/-- First component of the field, written with the functions `kk`. -/
theorem vField_re {ρ H : ℝ} (hρ : ρ ≠ 0) (P : ℝ → ℝ) (w : ℂ) :
    (vField ρ H P w).re =
      (kk 0 (w.re / ρ) - ρ / H * kk 1 (w.re / ρ)) * deriv P (w.im / w.re) := by
  simp only [vField, gfun_div hρ]

theorem vField_im {ρ H : ℝ} (hρ : ρ ≠ 0) (P : ℝ → ℝ) (w : ℂ) :
    (vField ρ H P w).im =
      (kk 0 (w.re / ρ) - ρ / H * kk 1 (w.re / ρ)) * deriv P (w.im / w.re) * (w.im / w.re)
        - (deriv (kk 1) (w.re / ρ) - ρ / H * deriv (kk 2) (w.re / ρ)) * P (w.im / w.re) := by
  simp only [vField, gfun_div hρ, deriv_gfun hρ]

theorem contDiffOn_slope {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffOn ℝ 2 (fun w : ℂ => w.im / w.re) (Trap ρ) := by
  refine ContDiffOn.div Complex.imCLM.contDiff.contDiffOn Complex.reCLM.contDiff.contDiffOn ?_
  intro w hw
  have : 0 < w.re := lt_of_lt_of_le (by positivity) hw.1
  exact this.ne'

theorem contDiff_re_comp {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (ρ : ℝ) :
    ContDiff ℝ 2 (fun w : ℂ => G (w.re / ρ)) :=
  hG.comp (Complex.reCLM.contDiff.div_const ρ)

theorem contDiff_deriv_P {B : ℝ} {P : ℝ → ℝ} (hP : GoodP B P) : ContDiff ℝ 2 (deriv P) := by
  have h := hP.smooth
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv] at h
  exact h.2.2

/-- Bounds for both components on the trapezoid, uniform in the scale and in the profile. -/
theorem field_bd (B ρ : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (H : ℝ) (P : ℝ → ℝ), 4 * ρ ≤ H → GoodP B P →
      Bd (Trap ρ) L (fun w => (vField ρ H P w).re) ∧
      Bd (Trap ρ) L (fun w => (vField ρ H P w).im) := by
  have hS := uniqueDiffOn_trap hρ1
  have hK := isCompact_trap ρ
  obtain ⟨L₀, p₀, b₀⟩ := exists_Bd hS hK
    (contDiff_re_comp (by exact_mod_cast contDiff_kk 0 (N := 2)) ρ).contDiffOn
  obtain ⟨L₁, p₁, b₁⟩ := exists_Bd hS hK
    (contDiff_re_comp (by exact_mod_cast contDiff_kk 1 (N := 2)) ρ).contDiffOn
  obtain ⟨L₂, p₂, b₂⟩ := exists_Bd hS hK
    (contDiff_re_comp (by exact_mod_cast contDiff_deriv_kk 1 2) ρ).contDiffOn
  obtain ⟨L₃, p₃, b₃⟩ := exists_Bd hS hK
    (contDiff_re_comp (by exact_mod_cast contDiff_deriv_kk 2 2) ρ).contDiffOn
  obtain ⟨Lₛ, pₛ, bₛ⟩ := exists_Bd hS hK (contDiffOn_slope hρ)
  set LP := 2 * B * (1 + Lₛ) ^ 2 with hLP
  have pP : 0 ≤ LP := by positivity
  set M₁ := 4 * ((L₀ + 1 * (1 / 4 * L₁)) * LP) with hM₁
  have pM₁ : 0 ≤ M₁ := by positivity
  set M₂ := 4 * (M₁ * Lₛ) + 1 * (4 * ((L₂ + 1 * (1 / 4 * L₃)) * LP)) with hM₂
  have pM₂ : 0 ≤ M₂ := by positivity
  refine ⟨M₁ + M₂, by positivity, fun H P hH hP => ?_⟩
  have hHp : 0 < H := by linarith
  have hh : |ρ / H| ≤ 1 / 4 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hHp]; linarith
  have bP : Bd (Trap ρ) LP (fun w => P (w.im / w.re)) :=
    Bd.comp hS pₛ hB (hP.smooth.of_le (by norm_num)) (fun i hi x => hP.bound i (by omega) x) bₛ
  have bP' : Bd (Trap ρ) LP (fun w => deriv P (w.im / w.re)) :=
    Bd.comp hS pₛ hB (contDiff_deriv_P hP) (fun i hi x => by
      rw [← iteratedDeriv_succ']; exact hP.bound (i + 1) (by omega) x) bₛ
  have c₁ := (b₀.sub hS (b₁.const_mul hS hh)).mul hS (by positivity) pP bP'
  have c₂ := (c₁.mul hS pM₁ pₛ bₛ).sub hS
    ((b₂.sub hS (b₃.const_mul hS hh)).mul hS (by positivity) pP bP)
  simp only [vField_re hρ.ne', vField_im hρ.ne']
  exact ⟨⟨c₁.1, fun i hi w hw => (c₁.2 i hi w hw).trans (by linarith)⟩,
    ⟨c₂.1, fun i hi w hw => (c₂.2 i hi w hw).trans (by linarith)⟩⟩

/-- The field vanishes near the depot. -/
theorem vField_zero {ρ H : ℝ} (hρ : 0 < ρ) (P : ℝ → ℝ) {w : ℂ} (hw : w.re < ρ / 2) :
    vField ρ H P w = 0 := by
  have h : w.re / ρ < 1 / 2 := by rw [div_lt_iff₀ hρ]; linarith
  apply Complex.ext
  · rw [vField_re hρ.ne', kk_zero 0 h.le, kk_zero 1 h.le]; simp
  · rw [vField_im hρ.ne', kk_zero 0 h.le, kk_zero 1 h.le, dkk_zero 1 h, dkk_zero 2 h]; simp

theorem hasFDerivAt_vField_zero {ρ H : ℝ} (hρ : 0 < ρ) (P : ℝ → ℝ) {w : ℂ}
    (hw : w.re < ρ / 2) : HasFDerivAt (vField ρ H P) (0 : ℂ →L[ℝ] ℂ) w := by
  have h : vField ρ H P =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw] with z hz
    exact vField_zero hρ P hz
  exact (hasFDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq h

theorem differentiableAt_complex {F : ℂ → ℂ} {w : ℂ}
    (h₁ : DifferentiableAt ℝ (fun z => (F z).re) w)
    (h₂ : DifferentiableAt ℝ (fun z => (F z).im) w) : DifferentiableAt ℝ F w := by
  have e : F = fun z => Complex.ofRealCLM (F z).re + Complex.ofRealCLM (F z).im * Complex.I := by
    funext z
    simp [Complex.re_add_im]
  rw [e]
  exact (Complex.ofRealCLM.differentiableAt.comp w h₁).add
    ((Complex.ofRealCLM.differentiableAt.comp w h₂).mul_const _)

theorem differentiableAt_vField {B ρ H : ℝ} (hρ : 0 < ρ) {P : ℝ → ℝ} (hP : GoodP B P) (w : ℂ) :
    DifferentiableAt ℝ (vField ρ H P) w := by
  rcases lt_or_ge w.re (ρ / 2) with hw | hw
  · exact (hasFDerivAt_vField_zero hρ P hw).differentiableAt
  have hw0 : w.re ≠ 0 := (lt_of_lt_of_le (by positivity) hw).ne'
  have r : DifferentiableAt ℝ (fun z : ℂ => z.re) w := Complex.reCLM.differentiableAt
  have i : DifferentiableAt ℝ (fun z : ℂ => z.im) w := Complex.imCLM.differentiableAt
  have s : DifferentiableAt ℝ (fun z : ℂ => z.im / z.re) w :=
    i.mul ((hasDerivAt_inv hw0).differentiableAt.comp w r)
  have rρ : DifferentiableAt ℝ (fun z : ℂ => z.re / ρ) w := r.mul_const ρ⁻¹
  have dk (n : ℕ) : DifferentiableAt ℝ (fun z : ℂ => kk n (z.re / ρ)) w :=
    ((hasDerivAt_kk n _).differentiableAt).comp w rρ
  have ddk (n : ℕ) : DifferentiableAt ℝ (fun z : ℂ => deriv (kk n) (z.re / ρ)) w :=
    ((hasDerivAt_dkk n _).differentiableAt).comp w rρ
  have p : DifferentiableAt ℝ (fun z : ℂ => P (z.im / z.re)) w :=
    ((hP.smooth.differentiable (by norm_num)) _).comp w s
  have p' : DifferentiableAt ℝ (fun z : ℂ => deriv P (z.im / z.re)) w :=
    (((contDiff_deriv_P hP).differentiable (by norm_num)) _).comp w s
  refine differentiableAt_complex ?_ ?_
  · simp only [vField_re hρ.ne']
    exact ((dk 0).sub ((dk 1).const_mul _)).mul p'
  · simp only [vField_im hρ.ne']
    exact ((((dk 0).sub ((dk 1).const_mul _)).mul p').mul s).sub
      (((ddk 1).sub ((ddk 2).const_mul _)).mul p)

theorem fderiv_re {F : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℝ F w) (v : ℂ) :
    (fderiv ℝ F w v).re = fderiv ℝ (fun z => (F z).re) w v := by
  have := (Complex.reCLM.hasFDerivAt.comp w h.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => (F z).re) w = _ at this
  rw [this]; rfl

theorem fderiv_im {F : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℝ F w) (v : ℂ) :
    (fderiv ℝ F w v).im = fderiv ℝ (fun z => (F z).im) w v := by
  have := (Complex.imCLM.hasFDerivAt.comp w h.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => (F z).im) w = _ at this
  rw [this]; rfl

/-- The derivative of the field is Lipschitz on the interior of the trapezoid, uniformly. -/
theorem field_lip (B ρ : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (H : ℝ) (P : ℝ → ℝ), 4 * ρ ≤ H → GoodP B P →
      ∀ u ∈ TrapO ρ, ∀ v ∈ TrapO ρ, ∀ e : ℂ,
        ‖fderiv ℝ (vField ρ H P) u e - fderiv ℝ (vField ρ H P) v e‖ ≤ L * ‖u - v‖ * ‖e‖ := by
  obtain ⟨L, hL, h⟩ := field_bd B ρ hB hρ hρ1
  refine ⟨2 * L, by positivity, fun H P hH hP u hu v hv e => ?_⟩
  obtain ⟨h₁, h₂⟩ := h H P hH hP
  have hS := uniqueDiffOn_trap hρ1
  have hc := convex_trap ρ
  have k₁ := h₁.lip hS hc (trapO_subset ρ hu) (trapO_subset ρ hv)
  have k₂ := h₂.lip hS hc (trapO_subset ρ hu) (trapO_subset ρ hv)
  rw [fderivWithin_of_mem_nhds (trap_mem_nhds hu), fderivWithin_of_mem_nhds (trap_mem_nhds hv)]
    at k₁ k₂
  have g (T : ℂ →L[ℝ] ℝ) (hT : ‖T‖ ≤ L * ‖u - v‖) : |T e| ≤ L * ‖u - v‖ * ‖e‖ :=
    (T.le_opNorm e).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have du := differentiableAt_vField (H := H) hρ hP u
  have dv := differentiableAt_vField (H := H) hρ hP v
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, fderiv_re du, fderiv_re dv, fderiv_im du, fderiv_im dv]
  have g₁ := g _ k₁
  have g₂ := g _ k₂
  rw [sub_apply] at g₁ g₂
  linarith

/-- Derivative of the field along a line. -/
theorem hasDerivAt_path {F : ℂ → ℂ} {w : ℂ} (hd : DifferentiableAt ℝ F w) (v : ℂ) :
    HasDerivAt (fun t : ℝ => F (w + (t : ℂ) * v)) (fderiv ℝ F w v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => w + (t : ℂ) * v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add w
  have h2 : HasFDerivAt F (fderiv ℝ F w) ((fun t : ℝ => w + (t : ℂ) * v) 0) := by
    simpa using hd.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

theorem dx_vField {B ρ H : ℝ} (hρ : 0 < ρ) {P : ℝ → ℝ} (hP : GoodP B P) {w : ℂ}
    (hw : 0 < w.re) : (fderiv ℝ (vField ρ H P) w 1).re
      = (deriv (gfun ρ H) w.re * w.re - gfun ρ H w.re) / w.re ^ 2 * deriv P (w.im / w.re)
        + gfun ρ H w.re / w.re * (deriv (deriv P) (w.im / w.re) * (-w.im / w.re ^ 2)) := by
  have hw0 := hw.ne'
  have dP' : HasDerivAt (deriv P) (deriv (deriv P) (w.im / w.re)) (w.im / w.re) :=
    (((contDiff_deriv_P hP).differentiable (by norm_num)) _).hasDerivAt
  have dg : HasDerivAt (gfun ρ H) (deriv (gfun ρ H) w.re) w.re :=
    (hasDerivAt_gfun hρ.ne' _).differentiableAt.hasDerivAt
  have a : HasDerivAt (fun t : ℝ => (vField ρ H P (w + (t : ℂ) * 1)).re)
      (fderiv ℝ (vField ρ H P) w 1).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_path (differentiableAt_vField hρ hP w) 1)
  have x0 : HasDerivAt (fun t : ℝ => w.re + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add w.re
  have x1 : HasDerivAt (fun t : ℝ => gfun ρ H (w.re + t)) (deriv (gfun ρ H) w.re * 1) 0 :=
    HasDerivAt.comp (h₂ := gfun ρ H) 0 (by simpa using dg) x0
  have x2 : HasDerivAt (fun t : ℝ => w.im / (w.re + t)) (-w.im / w.re ^ 2) 0 := by
    have := (hasDerivAt_const (0 : ℝ) w.im).div x0 (by simpa using hw0)
    exact this.congr_deriv (by simp)
  have x3 : HasDerivAt (fun t : ℝ => deriv P (w.im / (w.re + t)))
      (deriv (deriv P) (w.im / w.re) * (-w.im / w.re ^ 2)) 0 :=
    HasDerivAt.comp (h₂ := deriv P) 0 (by simpa using dP') x2
  have b := (x1.div x0 (by simpa using hw0)).mul x3
  have c : (fun t : ℝ => (vField ρ H P (w + (t : ℂ) * 1)).re)
      = fun t : ℝ => gfun ρ H (w.re + t) / (w.re + t) * deriv P (w.im / (w.re + t)) := by
    funext t; simp [vField]
  rw [c] at a
  rw [a.unique b]; simp

theorem dy_vField {B ρ H : ℝ} (hρ : 0 < ρ) {P : ℝ → ℝ} (hP : GoodP B P) (w : ℂ) :
    (fderiv ℝ (vField ρ H P) w Complex.I).im
      = gfun ρ H w.re / w.re * (deriv (deriv P) (w.im / w.re) * (1 / w.re)) * (w.im / w.re)
        + gfun ρ H w.re / w.re * deriv P (w.im / w.re) * (1 / w.re)
        - deriv (gfun ρ H) w.re * (deriv P (w.im / w.re) * (1 / w.re)) := by
  have dP : HasDerivAt P (deriv P (w.im / w.re)) (w.im / w.re) :=
    ((hP.smooth.differentiable (by norm_num)) _).hasDerivAt
  have dP' : HasDerivAt (deriv P) (deriv (deriv P) (w.im / w.re)) (w.im / w.re) :=
    (((contDiff_deriv_P hP).differentiable (by norm_num)) _).hasDerivAt
  have a : HasDerivAt (fun t : ℝ => (vField ρ H P (w + (t : ℂ) * Complex.I)).im)
      (fderiv ℝ (vField ρ H P) w Complex.I).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_path (differentiableAt_vField hρ hP w) Complex.I)
  have x0 : HasDerivAt (fun t : ℝ => (w.im + t) / w.re) (1 / w.re) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add w.im).div_const w.re
  have x1 : HasDerivAt (fun t : ℝ => P ((w.im + t) / w.re))
      (deriv P (w.im / w.re) * (1 / w.re)) 0 :=
    HasDerivAt.comp (h₂ := P) 0 (by simpa using dP) x0
  have x2 : HasDerivAt (fun t : ℝ => deriv P ((w.im + t) / w.re))
      (deriv (deriv P) (w.im / w.re) * (1 / w.re)) 0 :=
    HasDerivAt.comp (h₂ := deriv P) 0 (by simpa using dP') x0
  have b := ((x2.const_mul (gfun ρ H w.re / w.re)).mul x0).sub
    (x1.const_mul (deriv (gfun ρ H) w.re))
  have c : (fun t : ℝ => (vField ρ H P (w + (t : ℂ) * Complex.I)).im)
      = fun t : ℝ => gfun ρ H w.re / w.re * deriv P ((w.im + t) / w.re) * ((w.im + t) / w.re)
        - deriv (gfun ρ H) w.re * P ((w.im + t) / w.re) := by
    funext t; simp [vField]
  rw [c] at a
  rw [a.unique b]; simp

/-- The field has zero divergence. -/
theorem div_vField {B ρ H : ℝ} (hρ : 0 < ρ) {P : ℝ → ℝ} (hP : GoodP B P) {w : ℂ}
    (hw : 0 < w.re) :
    (fderiv ℝ (vField ρ H P) w 1).re + (fderiv ℝ (vField ρ H P) w Complex.I).im = 0 := by
  rw [dx_vField hρ hP hw, dy_vField hρ hP]
  have := hw.ne'
  field_simp
  ring

end AngularPartitionConjectureCounterexample.SymmAux
