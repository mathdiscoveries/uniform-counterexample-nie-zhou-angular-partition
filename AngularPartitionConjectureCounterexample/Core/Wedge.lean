/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic

/-! # Areas of wedges and triangles -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem measurable_im_abs : Measurable fun z : ℂ => |z.im| :=
  (continuous_abs.comp Complex.continuous_im).measurable

theorem measurable_re_abs : Measurable fun z : ℂ => |z.re| :=
  (continuous_abs.comp Complex.continuous_re).measurable

theorem measurableSet_wedge (R u : ℝ) : MeasurableSet (wedge R u) := by
  unfold wedge
  refine (measurableSet_lt measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      (measurableSet_lt measurable_im_abs (Complex.measurable_re.const_mul _)))

theorem measurableSet_tri (H : ℝ) : MeasurableSet (tri H) := by
  unfold tri
  refine (measurableSet_lt measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      ((measurableSet_lt (Complex.measurable_re.div_const _) Complex.measurable_im).inter
        (measurableSet_le Complex.measurable_im (Complex.measurable_re.div_const _))))

theorem measurableSet_amb : MeasurableSet amb := by
  unfold amb
  exact (measurableSet_le measurable_re_abs measurable_const).inter
    (measurableSet_le measurable_im_abs measurable_const)

theorem norm_le_abs_add_abs (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z

theorem amb_subset_ball : amb ⊆ Metric.closedBall 0 4 := by
  intro z hz
  have := norm_le_abs_add_abs z
  have h1 := hz.1
  have h2 := hz.2
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith

theorem lintegral_slices {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f ⟨x, y⟩ := by
  have h := Complex.volume_preserving_equiv_real_prod.symm
  rw [← h.lintegral_comp hf, Measure.volume_eq_prod, lintegral_prod]
  · rfl
  · exact (hf.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable

/-- Fubini for a function of the abscissa over a set with interval slices. -/
theorem setLIntegral_re {S : Set ℂ} (hS : MeasurableSet S) {R : ℝ} (hR : 0 ≤ R) {φ l : ℝ → ℝ}
    (hφ : Continuous φ) (hl : Continuous l) (hφ0 : ∀ x, 0 < x → x < R → 0 ≤ φ x)
    (hl0 : ∀ x, 0 < x → x < R → 0 ≤ l x)
    (hin : ∀ x, 0 < x → x < R → volume {y : ℝ | (⟨x, y⟩ : ℂ) ∈ S} = ENNReal.ofReal (l x))
    (hout : ∀ x y, ¬ (0 < x ∧ x < R) → (⟨x, y⟩ : ℂ) ∉ S) :
    ∫⁻ z in S, ENNReal.ofReal (φ z.re) = ENNReal.ofReal (∫ x in (0 : ℝ)..R, φ x * l x) := by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (φ z.re) :=
    (hφ.measurable.comp Complex.measurable_re).ennreal_ofReal
  rw [← lintegral_indicator hS, lintegral_slices (hm.indicator hS),
    intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal, ← lintegral_indicator measurableSet_Ioo]
  · refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x ∧ x < R
    · have hsl : MeasurableSet {y : ℝ | (⟨x, y⟩ : ℂ) ∈ S} := by
        have : Measurable fun y : ℝ => (⟨x, y⟩ : ℂ) :=
          Complex.measurableEquivRealProd.symm.measurable.comp measurable_prodMk_left
        exact this hS
      have h1 : (fun y : ℝ => S.indicator (fun z : ℂ => ENNReal.ofReal (φ z.re)) ⟨x, y⟩) =
          {y : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.indicator fun _ => ENNReal.ofReal (φ x) := by
        ext y
        by_cases hy : (⟨x, y⟩ : ℂ) ∈ S <;> simp [Set.indicator, hy]
      rw [h1, lintegral_indicator hsl, setLIntegral_const, hin x hx.1 hx.2,
        Set.indicator_of_mem (show x ∈ Set.Ioo 0 R from hx), ENNReal.ofReal_mul (hφ0 x hx.1 hx.2)]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioo 0 R from hx)]
      simp [Set.indicator, hout x _ hx]
  · exact ((hφ.mul hl).integrableOn_Icc (a := 0) (b := R)).mono_set Set.Ioo_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
    exact mul_nonneg (hφ0 x hx.1 hx.2) (hl0 x hx.1 hx.2)

theorem setLIntegral_wedge {R u : ℝ} (hR : 0 < R) (hu : 0 ≤ u) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ0 : ∀ x, 0 < x → x < R → 0 ≤ φ x) :
    ∫⁻ z in wedge R u, ENNReal.ofReal (φ z.re) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..R, φ x * (2 * (u / R ^ 2) * x)) := by
  have hα : 0 ≤ u / R ^ 2 := by positivity
  refine setLIntegral_re (measurableSet_wedge R u) hR.le hφ (by fun_prop) hφ0
    (fun x hx _ => by positivity) (fun x hx hxR => ?_) (fun x y h hy => h ⟨hy.1, hy.2.1⟩)
  have : {y : ℝ | (⟨x, y⟩ : ℂ) ∈ wedge R u} = Set.Ioo (-(u / R ^ 2 * x)) (u / R ^ 2 * x) := by
    ext y
    simp [wedge, hx, hxR, abs_lt]
  rw [this, Real.volume_Ioo]
  congr 1; ring

theorem volume_wedge {R u : ℝ} (hR : 0 < R) (hu : 0 ≤ u) :
    volume (wedge R u) = ENNReal.ofReal u := by
  have h := setLIntegral_wedge hR hu (φ := fun _ => 1) continuous_const (fun _ _ _ => zero_le_one)
  simp only [ENNReal.ofReal_one, setLIntegral_const, one_mul] at h
  rw [h]
  congr 1
  rw [intervalIntegral.integral_const_mul, integral_id]
  field_simp
  ring

theorem volume_real_wedge {R u : ℝ} (hR : 0 < R) (hu : 0 ≤ u) :
    volume.real (wedge R u) = u := by
  rw [measureReal_def, volume_wedge hR hu, ENNReal.toReal_ofReal hu]

theorem volume_tri {H : ℝ} (hH : 0 < H) : volume (tri H) = ENNReal.ofReal (H ^ 2 / 8) := by
  have h := setLIntegral_re (measurableSet_tri H) hH.le (φ := fun _ => 1) (l := fun x => x / 4)
    continuous_const (by fun_prop) (fun _ _ _ => zero_le_one) (fun x hx _ => by positivity)
    (fun x hx hxH => by
      have : {y : ℝ | (⟨x, y⟩ : ℂ) ∈ tri H} = Set.Ioc (x / 4) (x / 2) := by
        ext y
        simp [tri, hx, hxH]
      rw [this, Real.volume_Ioc]
      congr 1; ring) (fun x y h hy => h ⟨hy.1, hy.2.1⟩)
  simp only [ENNReal.ofReal_one, setLIntegral_const, one_mul] at h
  rw [h]
  congr 1
  rw [intervalIntegral.integral_div, integral_id]
  ring

theorem volume_real_tri {H : ℝ} (hH : 0 < H) : volume.real (tri H) = H ^ 2 / 8 := by
  rw [measureReal_def, volume_tri hH, ENNReal.toReal_ofReal (by positivity)]

theorem volume_amb : volume amb = ENNReal.ofReal 16 := by
  have h := Complex.volume_preserving_equiv_real_prod.symm
  have h2 : Complex.measurableEquivRealProd.symm ⁻¹' amb =
      Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 := by
    ext p
    simp only [amb, Complex.measurableEquivRealProd, abs_le, Set.mem_preimage, Set.mem_prod,
      Set.mem_Icc]
    rfl
  rw [← h.measure_preimage measurableSet_amb.nullMeasurableSet, h2, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem volume_real_amb : volume.real amb = 16 := by
  rw [measureReal_def, volume_amb, ENNReal.toReal_ofReal (by norm_num)]

theorem volume_amb_ne_zero : volume amb ≠ 0 := by
  rw [volume_amb]; simp

theorem volume_amb_ne_top : volume amb ≠ ⊤ := by
  rw [volume_amb]; simp

theorem wedge_subset_amb {R u : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (hu : u ≤ R ^ 2) :
    wedge R u ⊆ amb := by
  rintro z ⟨h1, h2, h3⟩
  have h4 : u / R ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hu
  have h5 : u / R ^ 2 * z.re ≤ 1 * z.re := mul_le_mul_of_nonneg_right h4 h1.le
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

theorem tri_subset_amb {H : ℝ} (hH : H ≤ 1) : tri H ⊆ amb := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem norm_le_of_mem_amb {z : ℂ} (hz : z ∈ amb) : ‖z‖ ≤ 4 := by
  simpa using amb_subset_ball hz

/-- Reference cost of a thin wedge. -/
theorem setIntegral_wedge_le {R u β : ℝ} (hR : 0 < R) (hu : 0 ≤ u) (hβ : 0 ≤ β) :
    ∫ z in wedge R u, (β + 2 * ‖z‖) ≤ u * (β + 4 / 3 * R + 4 / 3 * R * (u / R ^ 2)) := by
  have hα : 0 ≤ u / R ^ 2 := by positivity
  set c := 2 * (1 + u / R ^ 2)
  have hc : 0 ≤ c := by positivity
  have h := setLIntegral_wedge hR hu (φ := fun x => β + c * x) (by fun_prop)
    (fun x hx _ => by positivity)
  have hint : ∫ x in (0 : ℝ)..R, (β + c * x) * (2 * (u / R ^ 2) * x) =
      u * (β + 4 / 3 * R + 4 / 3 * R * (u / R ^ 2)) := by
    have : ∀ x : ℝ, (β + c * x) * (2 * (u / R ^ 2) * x) =
        (2 * (u / R ^ 2) * β) * x + (2 * (u / R ^ 2) * c) * x ^ 2 := fun x => by ring
    simp only [this]
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    simp only [c]
    field_simp
    ring
  rw [hint] at h
  have h0 : 0 ≤ u * (β + 4 / 3 * R + 4 / 3 * R * (u / R ^ 2)) := by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => by positivity)
    (by fun_prop)]
  refine ENNReal.toReal_le_of_le_ofReal h0 (le_trans ?_ h.le)
  refine setLIntegral_mono' (measurableSet_wedge R u) fun z hz => ENNReal.ofReal_le_ofReal ?_
  have h1 := norm_le_abs_add_abs z
  rw [abs_of_pos hz.1] at h1
  have h2 := hz.2.2.le
  simp only [c]
  nlinarith

theorem setIntegral_le_volume {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb) {β : ℝ} :
    ∫ z in A, (β + 2 * ‖z‖) ≤ (β + 8) * volume.real A := by
  have hfin : volume A ≠ ⊤ := ne_top_of_le_ne_top volume_amb_ne_top (measure_mono hAB)
  rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on ?_ (integrableOn_const hfin) hA fun z hz => ?_
  · refine Measure.integrableOn_of_bounded (M := |β| + 8) hfin (by fun_prop) ?_
    refine (ae_restrict_iff' hA).2 (ae_of_all _ fun z hz => ?_)
    have := norm_le_of_mem_amb (hAB hz)
    calc ‖β + 2 * ‖z‖‖ ≤ ‖β‖ + ‖2 * ‖z‖‖ := norm_add_le _ _
      _ ≤ |β| + 8 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖z‖)]
        linarith
  · have := norm_le_of_mem_amb (hAB hz)
    linarith

theorem diagC_image_wedge {R u t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    diagC t '' wedge R u = wedge (R / (1 + t)) u := by
  have h1 : 0 < 1 + t := by linarith
  have key : ∀ x : ℝ, u / (R / (1 + t)) ^ 2 * (x / (1 + t)) = (1 + t) * (u / R ^ 2 * x) := by
    intro x; field_simp
  ext z
  constructor
  · rintro ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩
    refine ⟨div_pos hw1 h1, (div_lt_div_iff_of_pos_right h1).2 hw2, ?_⟩
    simp only [diagC]
    rw [key, abs_mul, abs_of_pos h1]
    exact mul_lt_mul_of_pos_left hw3 h1
  · rintro ⟨hz1, hz2, hz3⟩
    refine ⟨⟨(1 + t) * z.re, z.im / (1 + t)⟩, ⟨by positivity, ?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ h1] at hz2; simpa [mul_comm] using hz2
    · have h2 := key ((1 + t) * z.re)
      rw [mul_div_cancel_left₀ _ h1.ne'] at h2
      rw [h2] at hz3
      simp only [abs_div, abs_of_pos h1]
      rw [div_lt_iff₀ h1]
      linarith
    · apply Complex.ext <;> simp only [diagC] <;> field_simp

/-- The part of a wedge near the depot. -/
theorem wedge_near_subset {R u s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    wedge R u ∩ {z | z.re ≤ s} ⊆ wedge (2 * s) (u * (2 * s) ^ 2 / R ^ 2) := by
  rintro z ⟨⟨h1, h2, h3⟩, h4⟩
  have h5 : z.re ≤ s := h4
  refine ⟨h1, by linarith, ?_⟩
  convert h3 using 2
  field_simp

end AngularPartitionConjectureCounterexample.CoreAux
