/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic
public import AngularPartitionConjectureCounterexample.Deform.Shear
public import AngularPartitionConjectureCounterexample.Deform.Stream

/-! # Area preserving deformation of the triangle -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace DeformAux

theorem gfun_contDiff (ρ H : ℝ) : ContDiff ℝ 3 (gfun ρ H) :=
  (cut_contDiff ρ).mul (contDiff_id.mul (contDiff_const.sub (contDiff_id.div_const H)))

theorem gfun_zero {ρ H x : ℝ} (hρ : 0 < ρ) (hx : x ≤ ρ / 2) : gfun ρ H x = 0 := by
  rw [gfun, cut_zero hρ hx, zero_mul]

theorem stream_near {ρ H : ℝ} {P : ℝ → ℝ} {z : ℂ} (hz : ‖z‖ < 3) :
    stream ρ H P =ᶠ[𝓝 z] fun w => gfun ρ H w.re * P (slope ρ w) := by
  have h : (bump : ℂ → ℝ) =ᶠ[𝓝 z] 1 :=
    bump.eventuallyEq_one_of_mem_ball (by simpa [bump] using hz)
  filter_upwards [h] with w hw
  rw [stream_eq, hw, Pi.one_apply, one_mul]

/-- On the disc of radius `3` the rotated gradient of the stream function is `vField`. -/
theorem rot_stream {ρ H : ℝ} {P : ℝ → ℝ} (hρ : 0 < ρ) (hP : ContDiff ℝ 3 P) {z : ℂ}
    (hz : ‖z‖ < 3) : rot (fderiv ℝ (stream ρ H P) z) = vField ρ H P z := by
  rcases lt_or_ge z.re (ρ / 2) with hx | hx
  · have h1 : ∀ᶠ w : ℂ in 𝓝 z, w.re < ρ / 2 :=
      Complex.continuous_re.continuousAt.eventually_lt_const hx
    have h2 : stream ρ H P =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [stream_near (ρ := ρ) (H := H) (P := P) hz, h1] with w hw hw1
      rw [hw, gfun_zero hρ hw1.le, zero_mul]
    have h3 : gfun ρ H =ᶠ[𝓝 z.re] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hx] with x hx1
      exact gfun_zero hρ hx1.le
    rw [h2.fderiv_eq, vField, h3.deriv_eq, gfun_zero hρ hx.le]
    apply Complex.ext <;> simp
  · have hx0 : 0 < z.re := by linarith
    have h1 : ∀ᶠ w : ℂ in 𝓝 z, ρ / 4 < w.re :=
      Complex.continuous_re.continuousAt.eventually_const_lt (by linarith)
    have h2 : stream ρ H P =ᶠ[𝓝 z] fun w => gfun ρ H w.re * P (w.im * w.re⁻¹) := by
      filter_upwards [stream_near (ρ := ρ) (H := H) (P := P) hz, h1] with w hw hw1
      rw [hw, slope, rinv_eq hρ hw1.le]
    have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
    have hg : HasDerivAt (gfun ρ H) (deriv (gfun ρ H) z.re) z.re :=
      ((gfun_contDiff ρ H).differentiable (by norm_num) _).hasDerivAt
    have hp : HasDerivAt P (deriv P (z.im * z.re⁻¹)) (z.im * z.re⁻¹) :=
      (hP.differentiable (by norm_num) _).hasDerivAt
    have hg' : HasFDerivAt (fun w : ℂ => gfun ρ H w.re)
        (deriv (gfun ρ H) z.re • Complex.reCLM) z := hg.comp_hasFDerivAt z hre
    have hi : HasFDerivAt (fun w : ℂ => w.re⁻¹) ((-(z.re ^ 2)⁻¹) • Complex.reCLM) z :=
      (hasDerivAt_inv hx0.ne').comp_hasFDerivAt z hre
    have hp' : HasFDerivAt (fun w : ℂ => P (w.im * w.re⁻¹)) (deriv P (z.im * z.re⁻¹) •
        (z.im • ((-(z.re ^ 2)⁻¹) • Complex.reCLM) + z.re⁻¹ • Complex.imCLM)) z :=
      hp.comp_hasFDerivAt z (him.mul hi)
    have hs : HasFDerivAt (fun w : ℂ => gfun ρ H w.re * P (w.im * w.re⁻¹)) _ z := hg'.mul hp'
    rw [h2.fderiv_eq, hs.fderiv]
    apply Complex.ext
    · rw [rot_re]
      simp [vField, div_eq_mul_inv]
      ring
    · rw [rot_im]
      simp [vField, div_eq_mul_inv]
      ring

theorem deriv_left {P : ℝ → ℝ} {B : ℝ} (hP : GoodP B P) : deriv P (1 / 4) = 0 := by
  have h1 : HasDerivWithinAt P (deriv P (1 / 4)) (Set.Iic (1 / 4)) (1 / 4) :=
    (hP.smooth.differentiable (by norm_num) _).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt P 0 (Set.Iic (1 / 4)) (1 / 4) :=
    (hasDerivWithinAt_const (1 / 4 : ℝ) (Set.Iic (1 / 4)) (0 : ℝ)).congr
      (fun x hx => hP.supp x (Or.inl hx)) (hP.supp _ (Or.inl le_rfl))
  exact (uniqueDiffOn_Iic _ _ Set.self_mem_Iic).eq_deriv _ h1 h2

theorem deriv_right {P : ℝ → ℝ} {B : ℝ} (hP : GoodP B P) : deriv P (1 / 2) = 0 := by
  have h1 : HasDerivWithinAt P (deriv P (1 / 2)) (Set.Ici (1 / 2)) (1 / 2) :=
    (hP.smooth.differentiable (by norm_num) _).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt P 0 (Set.Ici (1 / 2)) (1 / 2) :=
    (hasDerivWithinAt_const (1 / 2 : ℝ) (Set.Ici (1 / 2)) (0 : ℝ)).congr
      (fun x hx => hP.supp x (Or.inr hx)) (hP.supp _ (Or.inr le_rfl))
  exact (uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ h1 h2

theorem vField_left {ρ H B : ℝ} {P : ℝ → ℝ} (hP : GoodP B P) {z : ℂ} (hx : 0 < z.re)
    (h : z.re = 4 * z.im) : vField ρ H P z = 0 := by
  have hm : z.im / z.re = 1 / 4 := by rw [div_eq_iff hx.ne']; linarith
  rw [vField, hm, deriv_left hP, hP.supp _ (Or.inl le_rfl)]
  apply Complex.ext <;> simp

theorem vField_right {ρ H B : ℝ} {P : ℝ → ℝ} (hP : GoodP B P) {z : ℂ} (hx : 0 < z.re)
    (h : z.re = 2 * z.im) : vField ρ H P z = 0 := by
  have hm : z.im / z.re = 1 / 2 := by rw [div_eq_iff hx.ne']; linarith
  rw [vField, hm, deriv_right hP, hP.supp _ (Or.inr le_rfl)]
  apply Complex.ext <;> simp

theorem vField_side {ρ H : ℝ} {P : ℝ → ℝ} (hH : 0 < H) {z : ℂ} (h : z.re = H) :
    (vField ρ H P z).re = 0 := by
  simp [vField, gfun, h, div_self hH.ne']

theorem mem_tri {H : ℝ} {z : ℂ} :
    z ∈ tri H ↔ 0 < z.im ∧ 2 * z.im ≤ z.re ∧ z.re < 4 * z.im ∧ z.re < H := by
  simp only [tri, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem norm_lt_three {x y : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) (hy : 0 ≤ y) (hy2 : y ≤ 1 / 2) :
    ‖(⟨x, y⟩ : ℂ)‖ < 3 := by
  have := Complex.norm_le_abs_re_add_abs_im (⟨x, y⟩ : ℂ)
  simp only [abs_of_nonneg hx, abs_of_nonneg hy] at this
  linarith

theorem hmono {t L : ℝ} {F : ℂ → ℂ} (h : Field L F) (ht : 0 < t) (htL : t * L ≤ 1 / 2) (y : ℝ) :
    StrictMono fun x : ℝ => x - t * (F ⟨x, y⟩).re := by
  intro a b hab
  have h1 := (Complex.abs_re_le_norm _).trans (h.lip ⟨a, y⟩ ⟨b, y⟩)
  have h2 : (⟨b, y⟩ : ℂ) - ⟨a, y⟩ = ((b - a : ℝ) : ℂ) := by apply Complex.ext <;> simp
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab), Complex.sub_re] at h1
  have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) ht.le
  show a - t * (F ⟨a, y⟩).re < b - t * (F ⟨b, y⟩).re
  nlinarith

theorem vmono {t L : ℝ} {F : ℂ → ℂ} (h : Field L F) (ht : 0 < t) (htL : t * L ≤ 1 / 2) (x : ℝ) :
    StrictMono fun y : ℝ => y + t * (F ⟨x, y⟩).im := by
  intro a b hab
  have h1 := (Complex.abs_im_le_norm _).trans (h.lip ⟨x, a⟩ ⟨x, b⟩)
  have h2 : (⟨x, b⟩ : ℂ) - ⟨x, a⟩ = ((b - a : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.2 hab), Complex.sub_im] at h1
  have h3 := mul_le_mul_of_nonneg_left ((neg_abs_le _).trans' (neg_le_neg h1)) ht.le
  show a + t * (F ⟨x, a⟩).im < b + t * (F ⟨x, b⟩).im
  nlinarith

theorem hshear_mem {t L ρ H B : ℝ} {F : ℂ → ℂ} {P : ℝ → ℝ} (h : Field L F) (ht : 0 < t)
    (htL : t * L ≤ 1 / 2) (hP : GoodP B P) (hH : 0 < H) (hH1 : H ≤ 1)
    (hF : ∀ z, ‖z‖ < 3 → F z = vField ρ H P z) (w : ℂ) :
    hshear t F w ∈ tri H ↔ w ∈ tri H := by
  obtain ⟨x, y⟩ := w
  have hr : (hshear t F ⟨x, y⟩).re = x - t * (F ⟨x, y⟩).re := by simp [hshear, sub_eq_add_neg]
  have hi : (hshear t F ⟨x, y⟩).im = y := by simp [hshear]
  rw [mem_tri, mem_tri, hr, hi]
  by_cases hy : 0 < y ∧ y ≤ 1 / 2
  swap
  · constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact absurd ⟨h1, by linarith⟩ hy
    · rintro ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h4
      exact absurd ⟨h1, by linarith⟩ hy
  obtain ⟨hy0, hy1⟩ := hy
  have m := hmono h ht htL y
  have e1 : (F ⟨2 * y, y⟩).re = 0 := by
    rw [hF _ (norm_lt_three (by linarith) (by linarith) hy0.le hy1),
      vField_right hP (by simpa using hy0) rfl, Complex.zero_re]
  have e2 : (F ⟨4 * y, y⟩).re = 0 := by
    rw [hF _ (norm_lt_three (by linarith) (by linarith) hy0.le hy1),
      vField_left hP (by simpa using hy0) rfl, Complex.zero_re]
  have e3 : (F ⟨H, y⟩).re = 0 := by
    rw [hF _ (norm_lt_three hH.le (by linarith) hy0.le hy1), vField_side hH rfl]
  have k1 := m.le_iff_le (a := 2 * y) (b := x)
  have k2 := m.lt_iff_lt (a := x) (b := 4 * y)
  have k3 := m.lt_iff_lt (a := x) (b := H)
  simp only [e1, e2, e3, mul_zero, sub_zero] at k1 k2 k3
  dsimp only
  rw [k1, k2, k3]

theorem vshear_mem {t L ρ H B : ℝ} {F : ℂ → ℂ} {P : ℝ → ℝ} (h : Field L F) (ht : 0 < t)
    (htL : t * L ≤ 1 / 2) (hP : GoodP B P) (hH1 : H ≤ 1)
    (hF : ∀ z, ‖z‖ < 3 → F z = vField ρ H P z) (w : ℂ) :
    vshear t F w ∈ tri H ↔ w ∈ tri H := by
  obtain ⟨x, y⟩ := w
  have hr : (vshear t F ⟨x, y⟩).re = x := by simp [vshear]
  have hi : (vshear t F ⟨x, y⟩).im = y + t * (F ⟨x, y⟩).im := by simp [vshear]
  simp only [tri, Set.mem_ofPred_eq]
  rw [hr, hi]
  by_cases hx : 0 < x ∧ x < H
  swap
  · constructor
    · rintro ⟨h1, h2, -⟩
      exact absurd ⟨h1, h2⟩ hx
    · rintro ⟨h1, h2, -⟩
      exact absurd ⟨h1, h2⟩ hx
  obtain ⟨hx0, hx1⟩ := hx
  have m := vmono h ht htL x
  have e1 : (F ⟨x, x / 4⟩).im = 0 := by
    rw [hF _ (norm_lt_three hx0.le (by linarith) (by linarith) (by linarith)),
      vField_left hP hx0 (by dsimp only; ring), Complex.zero_im]
  have e2 : (F ⟨x, x / 2⟩).im = 0 := by
    rw [hF _ (norm_lt_three hx0.le (by linarith) (by linarith) (by linarith)),
      vField_right hP hx0 (by dsimp only; ring), Complex.zero_im]
  have k1 := m.lt_iff_lt (a := x / 4) (b := y)
  have k2 := m.le_iff_le (a := y) (b := x / 2)
  simp only [e1, e2, mul_zero, add_zero] at k1 k2
  rw [k1, k2]

theorem norm_lt_of_mem {H : ℝ} (hH1 : H ≤ 1) {a : ℂ} (ha : a ∈ insert 0 (tri H)) : ‖a‖ < 3 := by
  rcases ha with rfl | ha
  · simp
  · obtain ⟨h1, h2, h3, h4⟩ := mem_tri.1 ha
    exact norm_lt_three (x := a.re) (y := a.im) (by linarith) (by linarith) h1.le (by linarith)

end DeformAux

open DeformAux in
theorem exists_deformation (B ρ H₀ : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ) (hρH : 4 * ρ ≤ H₀) (hH₀ : H₀ ≤ 1) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ (t H : ℝ) (P : ℝ → ℝ), 0 < t → t < t₀ → H₀ ≤ H → H ≤ 1 →
    GoodP B P → ∃ T : ℂ → ℂ, Measurable T ∧ T 0 = 0 ∧ Set.InjOn T (tri H) ∧ T '' tri H = tri H ∧
      (∀ s ⊆ tri H, MeasurableSet s → volume (T '' s) = volume s) ∧
      (∀ a ∈ insert 0 (tri H), ∀ b ∈ insert 0 (tri H), dist (T a) (T b) ≤ 2 * dist a b) ∧
      ∀ a ∈ insert 0 (tri H), ∀ b ∈ insert 0 (tri H),
        ‖T b - T a - (b - a) - (t : ℂ) * (vField ρ H P b - vField ρ H P a)‖
          ≤ C * t ^ 2 * ‖b - a‖ := by
  have hH₀0 : 0 < H₀ := by linarith
  obtain ⟨K, hK0, hK⟩ := stream_bound B ρ H₀ hB hH₀0
  set L := ‖rot‖ * K with hL
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨3 * L ^ 2 + 1, 1 / (2 * L + 1), by positivity, by positivity,
    fun t H P ht ht0 hH hH1 hP => ?_⟩
  have htL : t * L ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at ht0
    linarith
  have hF := field_of_stream (stream_contDiff ρ H hP.smooth) (hK H P hH hP)
  have hv : ∀ z, ‖z‖ < 3 → rot (fderiv ℝ (stream ρ H P) z) = vField ρ H P z :=
    fun z hz => rot_stream hρ hP.smooth hz
  have h00 : rot (fderiv ℝ (stream ρ H P) 0) = 0 := by
    rw [hv 0 (by simp), vField]
    apply Complex.ext <;> simp [hP.supp 0 (Or.inl (by norm_num)), gfun]
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := exists_map hF ht htL (tri H)
    (hshear_mem hF ht htL hP (hH₀0.trans_le hH) hH1 hv) (vshear_mem hF ht htL hP hH1 hv) h00
  refine ⟨T, h1, h2, h3.injOn, h4, fun s _ hs => h5 s hs, fun a _ b _ => h6 a b,
    fun a ha b hb => ?_⟩
  have h8 := h7 a b
  simp only [hv a (norm_lt_of_mem hH1 ha), hv b (norm_lt_of_mem hH1 hb)] at h8
  refine h8.trans ?_
  have : 0 ≤ t ^ 2 * ‖b - a‖ := by positivity
  nlinarith

end AngularPartitionConjectureCounterexample
