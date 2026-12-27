/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.RadialKernel.Pairing
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! # From test functions to a density

Let `B` be locally integrable on `(0, ∞)`. If a signed radial kernel without mass at zero pairs with
every smooth function with compact support in `(0, ∞)` like the function `B(R) - B(r)` on `(0, R)`,
then it has this density for almost every outer radius. Integrability of `B` down to zero is a
conclusion, because the signed measures have finite variation. -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff

/-- The signed measure `P R - N R` has density `B(R) - B(r)` on `(0, R)` and no other part, and
`B` is integrable on `(0, R]`. -/
def HasRadialDensity (P N : Kernel ℝ ℝ) (B : ℝ → ℝ) (R : ℝ) : Prop :=
  IntegrableOn B (Ioc 0 R) ∧ ∀ E, MeasurableSet E →
    (P R).real E - (N R).real E = ∫ r in E ∩ Ioo 0 R, (B R - B r)

/-- The measure with density the positive part of `d`, on real values. -/
lemma real_withDensity_ofReal {ρ : Measure ℝ} {d : ℝ → ℝ} (hd : Integrable d ρ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (ρ.withDensity fun r => ENNReal.ofReal (d r)).real E = ∫ r in E, max (d r) 0 ∂ρ := by
  have h1 : Integrable (fun r => max (d r) 0) (ρ.restrict E) := (hd.pos_part).restrict
  have h2 : ENNReal.ofReal (∫ r in E, max (d r) 0 ∂ρ)
      = ∫⁻ r in E, ENNReal.ofReal (max (d r) 0) ∂ρ := ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun r => le_max_right _ _)
  rw [Measure.real, withDensity_apply _ hE]
  have h3 : ∫⁻ r in E, ENNReal.ofReal (d r) ∂ρ = ∫⁻ r in E, ENNReal.ofReal (max (d r) 0) ∂ρ := by
    refine lintegral_congr fun r => ?_
    rcases le_total (d r) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have h4 : 0 ≤ ∫ r in E, max (d r) 0 ∂ρ := integral_nonneg fun r => le_max_right (d r) 0
  rw [h3, ← h2, ENNReal.toReal_ofReal h4]

/-- Let `d` be integrable on `(δ, R)`. Two finite measures whose difference on rational intervals in
`(0, ∞)` is the integral of `d` over the part in `(0, R)` have this property for all measurable sets
above `δ`. -/
lemma real_sub_real_of_intervals {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d : ℝ → ℝ} {R : ℝ} {δ : ℚ} (hδ : 0 < δ) (hd : IntegrableOn d (Ioo (δ : ℝ) R))
    (h : ∀ a b : ℚ, 0 < a → μ.real (Ioo (a : ℝ) b) - ν.real (Ioo (a : ℝ) b)
      = ∫ r in Ioo (a : ℝ) b ∩ Ioo 0 R, d r)
    {E : Set ℝ} (hE : MeasurableSet E) :
    μ.real (E ∩ Ioi (δ : ℝ)) - ν.real (E ∩ Ioi (δ : ℝ)) = ∫ r in E ∩ Ioo (δ : ℝ) R, d r := by
  set ρ : Measure ℝ := volume.restrict (Ioo (δ : ℝ) R) with hρ
  have hd' : Integrable d ρ := hd
  have hdn : Integrable (fun r => -d r) ρ := hd'.neg
  let ν' : Measure ℝ := ρ.withDensity fun r => ENNReal.ofReal (d r)
  let μ' : Measure ℝ := ρ.withDensity fun r => ENNReal.ofReal (-d r)
  have : IsFiniteMeasure ν' := isFiniteMeasure_withDensity_ofReal hd'.2
  have : IsFiniteMeasure μ' := isFiniteMeasure_withDensity_ofReal hdn.2
  have hdiff : ∀ {S : Set ℝ}, MeasurableSet S →
      ν'.real S - μ'.real S = ∫ r in S ∩ Ioo (δ : ℝ) R, d r := by
    intro S hS
    rw [real_withDensity_ofReal hd' hS, real_withDensity_ofReal hdn hS,
      ← integral_sub (hd'.pos_part).restrict (hdn.pos_part).restrict, hρ,
      Measure.restrict_restrict hS]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    change max (d r) 0 - max (-d r) 0 = d r
    rcases le_total (d r) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have hmeas : μ.restrict (Ioi (δ : ℝ)) + μ' = ν.restrict (Ioi (δ : ℝ)) + ν' := by
    refine Real.measure_ext_Ioo_rat fun a b => ?_
    have hset : Ioo (a : ℝ) b ∩ Ioi (δ : ℝ) = Ioo ((max a δ : ℚ) : ℝ) b := by
      ext r
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi, Rat.cast_max, max_lt_iff]
      tauto
    have hset2 : Ioo ((max a δ : ℚ) : ℝ) b ∩ Ioo 0 R = Ioo (a : ℝ) b ∩ Ioo (δ : ℝ) R := by
      have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
      ext r
      simp only [mem_inter_iff, mem_Ioo, Rat.cast_max, max_lt_iff]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
        exact ⟨⟨h1, h3⟩, h2, h5⟩
      · rintro ⟨⟨h1, h3⟩, h2, h5⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, hδ'.trans h2, h5⟩
    have h1 := h (max a δ) b (lt_max_of_lt_right hδ)
    rw [hset2, ← hdiff measurableSet_Ioo] at h1
    rw [Measure.add_apply, Measure.add_apply, Measure.restrict_apply measurableSet_Ioo,
      Measure.restrict_apply measurableSet_Ioo, hset]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [Measure.real] at h1
    linarith
  have h2 : (μ.restrict (Ioi (δ : ℝ)) + μ').real E = (ν.restrict (Ioi (δ : ℝ)) + ν').real E := by
    rw [hmeas]
  rw [measureReal_add_apply, measureReal_add_apply, measureReal_restrict_apply hE,
    measureReal_restrict_apply hE] at h2
  rw [← hdiff hE]
  linarith

/-- **The density of one signed measure.** Let `B` be integrable on `(δ, R)` for every `δ > 0`. If
two finite measures on `[0, R]` with the same mass at zero differ on rational intervals in `(0, ∞)`
by the integral of `β - B(r)` over the part in `(0, R)`, then `B` is integrable on `(0, R]` and the
same holds for all measurable sets. -/
theorem density_of_intervals {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : ℝ → ℝ} {β R : ℝ}
    (hB : ∀ δ : ℝ, 0 < δ → IntegrableOn B (Ioo δ R))
    (h : ∀ a b : ℚ, 0 < a → μ.real (Ioo (a : ℝ) b) - ν.real (Ioo (a : ℝ) b)
      = ∫ r in Ioo (a : ℝ) b ∩ Ioo 0 R, (β - B r))
    (hμ : μ (Icc 0 R)ᶜ = 0) (hν : ν (Icc 0 R)ᶜ = 0) (h0 : μ.real {0} = ν.real {0}) :
    IntegrableOn B (Ioc 0 R) ∧ ∀ E, MeasurableSet E →
      μ.real E - ν.real E = ∫ r in E ∩ Ioo 0 R, (β - B r) := by
  let δ : ℕ → ℚ := fun n => 1 / ((n : ℚ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδ' : ∀ n, (0 : ℝ) < δ n := fun n => by exact_mod_cast hδ n
  have hδc : ∀ n, ((δ n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := fun n => by simp [δ]
  have hδt : Tendsto (fun n => ((δ n : ℚ) : ℝ)) atTop (𝓝 0) := by
    simp only [hδc]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hδa : ∀ {n m : ℕ}, n ≤ m → ((δ m : ℚ) : ℝ) ≤ δ n := fun {n m} hnm => by
    rw [hδc, hδc]
    gcongr
  have hconst : ∀ S : Set ℝ, S ⊆ Ioc 0 R → IntegrableOn (fun _ : ℝ => β) S := fun S hS =>
    (integrableOn_const (s := Ioc 0 R) (by simp)).mono_set hS
  have hdi : ∀ n, IntegrableOn (fun r => β - B r) (Ioo (δ n : ℝ) R) := fun n =>
    (hconst _ fun r hr => ⟨(hδ' n).trans hr.1, hr.2.le⟩).sub (hB _ (hδ' n))
  have hkey := fun (n : ℕ) (E : Set ℝ) (hE : MeasurableSet E) => real_sub_real_of_intervals (μ := μ) (ν := ν) (hδ n) (hdi n) h hE
  have hbound : ∀ n, ∫ r in Ioc (δ n : ℝ) R, ‖β - B r‖ ≤ μ.real univ + ν.real univ := by
    intro n
    obtain ⟨D, hDm, hD⟩ := (hdi n).aestronglyMeasurable
    have hS : MeasurableSet {r | 0 ≤ D r} := measurableSet_le measurable_const hDm.measurable
    have h1 := hkey n _ hS
    have h2 := hkey n _ hS.compl
    have e1 : ∫ r in {r | 0 ≤ D r} ∩ Ioo (δ n : ℝ) R, (β - B r)
        = ∫ r in {r | 0 ≤ D r}, ‖β - B r‖ ∂(volume.restrict (Ioo (δ n : ℝ) R)) := by
      rw [Measure.restrict_restrict hS, ← Measure.restrict_restrict hS]
      refine setIntegral_congr_ae hS ?_
      filter_upwards [hD] with r hr hrS
      rw [hr, Real.norm_of_nonneg hrS]
    have e2 : ∫ r in {r | 0 ≤ D r}ᶜ ∩ Ioo (δ n : ℝ) R, (β - B r)
        = -∫ r in {r | 0 ≤ D r}ᶜ, ‖β - B r‖ ∂(volume.restrict (Ioo (δ n : ℝ) R)) := by
      rw [← Measure.restrict_restrict hS.compl, ← integral_neg]
      refine setIntegral_congr_ae hS.compl ?_
      filter_upwards [hD] with r hr hrS
      have : D r < 0 := not_le.1 hrS
      rw [hr, Real.norm_of_nonpos this.le, neg_neg]
    rw [integral_Ioc_eq_integral_Ioo, ← integral_add_compl hS (hdi n).norm]
    rw [e1] at h1
    rw [e2] at h2
    have b1 : μ.real ({r | 0 ≤ D r} ∩ Ioi (δ n : ℝ)) ≤ μ.real univ :=
      measureReal_mono (subset_univ _)
    have b2 : ν.real ({r | 0 ≤ D r}ᶜ ∩ Ioi (δ n : ℝ)) ≤ ν.real univ :=
      measureReal_mono (subset_univ _)
    have b3 : 0 ≤ ν.real ({r | 0 ≤ D r} ∩ Ioi (δ n : ℝ)) := measureReal_nonneg
    have b4 : 0 ≤ μ.real ({r | 0 ≤ D r}ᶜ ∩ Ioi (δ n : ℝ)) := measureReal_nonneg
    linarith
  have hdint : IntegrableOn (fun r => β - B r) (Ioc 0 R) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (l := atTop)
      (fun n => (hdi n).congr_set_ae Ioo_ae_eq_Ioc.symm) hδt (Eventually.of_forall hbound)
  have hBint : IntegrableOn B (Ioc 0 R) := by
    refine ((hconst _ subset_rfl).sub hdint).congr (ae_of_all _ fun r => ?_)
    change β - (β - B r) = B r
    ring
  refine ⟨hBint, fun E hE => ?_⟩
  have hun : ∀ S : Set ℝ, ⋃ n, S ∩ Ioi (δ n : ℝ) = S ∩ Ioi 0 := by
    intro S
    ext r
    simp only [mem_iUnion, mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, (hδ' n).trans h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := (hδt.eventually (gt_mem_nhds h2)).exists
      exact ⟨n, h1, hn⟩
  have hmono : ∀ S : Set ℝ, Monotone fun n => S ∩ Ioi (δ n : ℝ) := fun S n m hnm =>
    inter_subset_inter_right _ (Ioi_subset_Ioi (hδa hnm))
  have hlim : ∀ κ : Measure ℝ, IsFiniteMeasure κ →
      Tendsto (fun n => κ.real (E ∩ Ioi (δ n : ℝ))) atTop (𝓝 (κ.real (E ∩ Ioi 0))) := by
    intro κ _
    have h1 := tendsto_measure_iUnion_atTop (μ := κ) (hmono E)
    rw [hun] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  have hset : ∀ n, E ∩ Ioo (δ n : ℝ) R = (E ∩ Iio R) ∩ Ioi (δ n : ℝ) := fun n => by
    ext r
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi, mem_Iio]
    tauto
  have hset0 : (E ∩ Iio R) ∩ Ioi 0 = E ∩ Ioo 0 R := by
    ext r
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi, mem_Iio]
    tauto
  have hlimr : Tendsto (fun n => ∫ r in E ∩ Ioo (δ n : ℝ) R, (β - B r)) atTop
      (𝓝 (∫ r in E ∩ Ioo 0 R, (β - B r))) := by
    have h1 := tendsto_setIntegral_of_monotone (μ := volume) (f := fun r => β - B r)
      (s := fun n => (E ∩ Iio R) ∩ Ioi (δ n : ℝ))
      (fun n => (hE.inter measurableSet_Iio).inter measurableSet_Ioi) (hmono _)
      (by rw [hun, hset0]
          exact hdint.mono_set (inter_subset_right.trans Ioo_subset_Ioc_self))
    rw [hun, hset0] at h1
    simpa only [hset] using h1
  have hpos : μ.real (E ∩ Ioi 0) - ν.real (E ∩ Ioi 0) = ∫ r in E ∩ Ioo 0 R, (β - B r) := by
    refine tendsto_nhds_unique ((hlim μ inferInstance).sub (hlim ν inferInstance)) ?_
    simpa only [hkey _ _ hE] using hlimr
  have hsplit : ∀ κ : Measure ℝ, IsFiniteMeasure κ → κ (Icc 0 R)ᶜ = 0 →
      κ.real E = κ.real (E ∩ Ioi 0) + κ.real (E ∩ {0}) := by
    intro κ _ hκ
    rw [← measureReal_union (by
      rw [disjoint_left]
      rintro r ⟨_, h1⟩ ⟨_, h2⟩
      exact (ne_of_gt h1) h2) (hE.inter (measurableSet_singleton 0))]
    refine measureReal_congr ?_
    have h1 : ∀ᵐ r ∂κ, r ∈ Icc 0 R := hκ
    filter_upwards [h1] with r hr
    refine propext ⟨fun hrE => ?_, fun hrE => ?_⟩
    · rcases hr.1.eq_or_lt with h2 | h2
      · exact Or.inr ⟨hrE, h2.symm⟩
      · exact Or.inl ⟨hrE, h2⟩
    · rcases hrE with h2 | h2
      · exact h2.1
      · exact h2.1
  have hz : μ.real (E ∩ {0}) = ν.real (E ∩ {0}) := by
    by_cases h1 : (0 : ℝ) ∈ E
    · rw [inter_eq_right.2 (singleton_subset_iff.2 h1), h0]
    · rw [inter_singleton_eq_empty.2 h1]
      simp
  rw [hsplit μ inferInstance hμ, hsplit ν inferInstance hν, hz, ← hpos]
  ring

/-- Smooth functions which increase to the indicator of `(a, b)`. -/
noncomputable def intervalTest (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (n * (x - a)) * Real.smoothTransition (n * (b - x))

lemma intervalTest_contDiff (a b : ℝ) (n : ℕ) : ContDiff ℝ ∞ (intervalTest a b n) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma intervalTest_eq_zero {a b : ℝ} (n : ℕ) {x : ℝ} (hx : x ∉ Ioo a b) :
    intervalTest a b n x = 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  by_cases h1 : a < x
  · have h2 : b - x ≤ 0 := by
      by_contra hcon
      exact hx ⟨h1, by linarith⟩
    rw [intervalTest, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn h2),
      mul_zero]
  · rw [intervalTest, Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hn (by linarith)), zero_mul]

lemma intervalTest_abs_le (a b : ℝ) (n : ℕ) (x : ℝ) : |intervalTest a b n x| ≤ 1 := by
  rw [intervalTest, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

lemma intervalTest_tendsto (a b x : ℝ) :
    Tendsto (fun n => intervalTest a b n x) atTop (𝓝 ((Ioo a b).indicator (fun _ => 1) x)) := by
  by_cases hx : x ∈ Ioo a b
  · rw [indicator_of_mem hx]
    refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ {y : ℝ}, 0 < y → ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * y := fun {y} hy =>
      (tendsto_natCast_atTop_atTop.atTop_mul_const hy).eventually_ge_atTop 1
    filter_upwards [h1 (sub_pos.2 hx.1), h1 (sub_pos.2 hx.2)] with n h2 h3
    rw [intervalTest, Real.smoothTransition.one_of_one_le h2,
      Real.smoothTransition.one_of_one_le h3, mul_one]
  · rw [indicator_of_notMem hx]
    simp only [intervalTest_eq_zero _ hx]
    exact tendsto_const_nhds

lemma intervalTest_tsupport (a b : ℝ) (n : ℕ) : tsupport (intervalTest a b n) ⊆ Icc a b := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  by_contra hcon
  exact hx (intervalTest_eq_zero n fun h => hcon (Ioo_subset_Icc_self h))

lemma intervalTest_compact (a b : ℝ) (n : ℕ) : HasCompactSupport (intervalTest a b n) :=
  HasCompactSupport.intro isCompact_Icc fun _ hx =>
    intervalTest_eq_zero n fun h => hx (Ioo_subset_Icc_self h)

variable {P N : Kernel ℝ ℝ}

/-- **The density formula (10).** Let `B` be locally integrable on `(0, ∞)`. A signed radial kernel
without mass at zero, which pairs with smooth functions with compact support in `(0, ∞)` like
`B(R) - B(r)` on `(0, R)`, has this density for almost every outer radius. -/
theorem IsRadialPair.hasRadialDensity (h : IsRadialPair P N)
    (h0 : ∀ᵐ R, 0 < R → (P R).real {0} = (N R).real {0}) {B : ℝ → ℝ}
    (hB : LocallyIntegrableOn B (Ioi 0))
    (hq : ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ Ioi 0 →
      ∀ᵐ R, 0 < R → radialPairing P N q R = ∫ r in (0 : ℝ)..R, (B R - B r) * q r) :
    ∀ᵐ R, 0 < R → HasRadialDensity P N B R := by
  have hall : ∀ᵐ R : ℝ, ∀ p : ℚ × ℚ, ∀ n : ℕ, 0 < p.1 → 0 < R →
      radialPairing P N (intervalTest p.1 p.2 n) R
        = ∫ r in (0 : ℝ)..R, (B R - B r) * intervalTest p.1 p.2 n r := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun n => ?_
    by_cases hp : 0 < p.1
    · have hp' : (0 : ℝ) < p.1 := by exact_mod_cast hp
      filter_upwards [hq _ (intervalTest_contDiff p.1 p.2 n) (intervalTest_compact _ _ _)
        ((intervalTest_tsupport _ _ _).trans fun x hx => hp'.trans_le hx.1)] with R hR _ using hR
    · exact ae_of_all _ fun R h1 => absurd h1 hp
  filter_upwards [hall, h.finite, h.supported, h0] with R h1 h2 h3 h4 hR
  obtain ⟨_, _⟩ := h2 hR
  have hBi : ∀ δ : ℝ, 0 < δ → IntegrableOn B (Ioo δ R) := fun δ hδ =>
    (hB.integrableOn_compact_subset (fun x hx => hδ.trans_le hx.1)
      (isCompact_Icc (a := δ) (b := R))).mono_set Ioo_subset_Icc_self
  refine density_of_intervals hBi (fun a b ha => ?_) (h3 hR).1 (h3 hR).2 (h4 hR)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm : ∀ κ : Measure ℝ, IsFiniteMeasure κ →
      Tendsto (fun n => ∫ r, intervalTest a b n r ∂κ) atTop (𝓝 (κ.real (Ioo (a : ℝ) b))) := by
    intro κ _
    have h5 := tendsto_integral_of_dominated_convergence (μ := κ) (fun _ => (1 : ℝ))
      (fun n => (intervalTest_contDiff a b n).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun r => intervalTest_abs_le a b n r)
      (ae_of_all _ fun r => intervalTest_tendsto a b r)
    rwa [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_one] at h5
  have hdi : Integrable ((Ioo (a : ℝ) b).indicator fun r => |B R - B r|)
      (volume.restrict (Ioo 0 R)) := by
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo]
    have h5 : IntegrableOn (fun r => B R - B r) (Ioo (a : ℝ) R) :=
      (integrableOn_const (by simp)).sub (hBi _ ha')
    have h6 : IntegrableOn (fun r => |B R - B r|) (Ioo (a : ℝ) R) := h5.abs
    exact h6.mono_set fun r hr => ⟨hr.1.1, hr.2.2⟩
  have hBm : AEStronglyMeasurable B (volume.restrict (Ioo 0 R)) :=
    (hB.aestronglyMeasurable).mono_set Ioo_subset_Ioi_self
  have hr : Tendsto (fun n => ∫ r in (0 : ℝ)..R, (B R - B r) * intervalTest a b n r) atTop
      (𝓝 (∫ r in Ioo (a : ℝ) b ∩ Ioo 0 R, (B R - B r))) := by
    have h5 := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 R))
      (F := fun n r => (B R - B r) * intervalTest a b n r)
      (f := (Ioo (a : ℝ) b).indicator fun r => B R - B r) _
      (fun n => (aestronglyMeasurable_const.sub hBm).mul
        (intervalTest_contDiff a b n).continuous.aestronglyMeasurable) hdi
      (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
    · rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo] at h5
      refine h5.congr fun n => ?_
      rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    · by_cases hr : r ∈ Ioo (a : ℝ) b
      · rw [indicator_of_mem hr, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (intervalTest_abs_le _ _ _ _)
      · rw [indicator_of_notMem hr, intervalTest_eq_zero n hr, mul_zero, norm_zero]
    · have h6 := (intervalTest_tendsto a b r).const_mul (B R - B r)
      by_cases hr : r ∈ Ioo (a : ℝ) b
      · simpa [indicator_of_mem hr] using h6
      · simpa [indicator_of_notMem hr] using h6
  refine tendsto_nhds_unique ((hm (P R) inferInstance).sub (hm (N R) inferInstance)) ?_
  exact hr.congr fun n => (h1 (a, b) n ha hR).symm

end AngularPartitionConjectureCounterexample
