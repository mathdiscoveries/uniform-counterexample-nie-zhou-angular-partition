/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.RadialKernel.Density
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The integrated identity and the density

Let `P` and `N` be s-finite kernels that satisfy `IsRadialPair` and have equal masses at zero for
almost every `R > 0`, and let `B` be locally integrable on `(0, ∞)`. Then the identity (9) of
`sources/lean-proof.md`, for all smooth test functions of two variables with compact support in the
open quadrant, is equivalent to the density formula (10), with `B` integrable on `(0, R]`, for
almost every `R > 0`. The boundary term at
`r = R` comes from differentiation of an integral with a moving endpoint. -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff

variable {P N : Kernel ℝ ℝ}

/-- The identity (9) of `sources/lean-proof.md`: for every smooth `h(R, r)` with compact support in the
open quadrant, the integral of `∂h/∂R` against the kernel equals the integral of `B(R)` times the
derivative of `∫₀ᴿ h(R, r) dr`. -/
def TestIdentity (P N : Kernel ℝ ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ h : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry h) → HasCompactSupport (Function.uncurry h) →
    tsupport (Function.uncurry h) ⊆ Ioi 0 ×ˢ Ioi 0 →
    ∫ R in Ioi 0, radialPairing P N (fun r => deriv (fun R' => h R' r) R) R
      = ∫ R in Ioi 0, B R * deriv (fun R' => ∫ r in (0 : ℝ)..R', h R' r) R

/-- **From (9) to (10).** The identity for all test functions determines the density. -/
theorem IsRadialPair.density_of_testIdentity [IsSFiniteKernel P] [IsSFiniteKernel N]
    (h : IsRadialPair P N) (h0 : ∀ᵐ R, 0 < R → (P R).real {0} = (N R).real {0}) {B : ℝ → ℝ}
    (hB : LocallyIntegrableOn B (Ioi 0)) (h9 : TestIdentity P N B) :
    ∀ᵐ R, 0 < R → HasRadialDensity P N B R := by
  refine h.hasRadialDensity h0 hB fun q hq hqc hqs => ?_
  refine h.pairing_eq le_rfl hB hq hqc hqs fun x hx => ⟨x / 2, x + 1, half_pos hx,
    half_lt_self hx, lt_add_one x, fun g hg hgc hgs => ?_⟩
  have hg0 : tsupport g ⊆ Ioi 0 := fun y hy => (half_pos hx).trans (hgs hy).1
  have hsupp : tsupport (Function.uncurry fun R r => g R * q r) ⊆ tsupport g ×ˢ tsupport q := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport g).prod (isClosed_tsupport q))
    have hp' : g p.1 * q p.2 ≠ 0 := hp
    exact ⟨subset_tsupport g (left_ne_zero_of_mul hp'),
      subset_tsupport q (right_ne_zero_of_mul hp')⟩
  have h1 := h9 (fun R r => g R * q r)
    ((hg.comp contDiff_fst).mul (hq.comp contDiff_snd))
    ((hgc.isCompact.prod hqc.isCompact).of_isClosed_subset (isClosed_tsupport _) hsupp)
    (hsupp.trans (prod_mono hg0 hqs))
  have h2 : ∀ R, radialPairing P N (fun r => deriv (fun R' => g R' * q r) R) R
      = deriv g R * radialPairing P N q R := fun R => by
    have h3 : (fun r => deriv (fun R' => g R' * q r) R) = fun r => deriv g R * q r :=
      funext fun r => deriv_mul_const (hg.differentiable (by simp) R) _
    rw [h3, radialPairing, integral_const_mul, integral_const_mul, radialPairing]
    ring
  have h3 : (fun R' => ∫ r in (0 : ℝ)..R', g R' * q r) = fun R' => g R' * ∫ r in (0 : ℝ)..R', q r :=
    funext fun R' => intervalIntegral.integral_const_mul _ _
  simp only [h2, h3] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at h1
  · exact h1
  · intro R hR
    have h4 : deriv (fun R' => g R' * ∫ r in (0 : ℝ)..R', q r) R = 0 := by
      by_contra hcon
      exact hR (hg0 (closure_mono (Function.support_mul_subset_left g _)
        (support_deriv_subset hcon)))
    rw [h4, mul_zero]
  · intro R hR
    have h4 : deriv g R = 0 := by
      by_contra hcon
      exact hR (hg0 (support_deriv_subset hcon))
    rw [h4, zero_mul]

/-- Integration of a bounded continuous function against a signed measure with a density. -/
lemma integral_sub_integral_of_density {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d q : ℝ → ℝ} {S : Set ℝ} (hd : IntegrableOn d S)
    (h : ∀ E, MeasurableSet E → μ.real E - ν.real E = ∫ r in E ∩ S, d r)
    (hq : Continuous q) {C : ℝ} (hC : ∀ r, |q r| ≤ C) :
    ∫ r, q r ∂μ - ∫ r, q r ∂ν = ∫ r in S, d r * q r := by
  set ρ : Measure ℝ := volume.restrict S with hρ
  have hd' : Integrable d ρ := hd
  have hdn : Integrable (fun r => -d r) ρ := hd'.neg
  let ν' : Measure ℝ := ρ.withDensity fun r => ENNReal.ofReal (d r)
  let μ' : Measure ℝ := ρ.withDensity fun r => ENNReal.ofReal (-d r)
  have : IsFiniteMeasure ν' := isFiniteMeasure_withDensity_ofReal hd'.2
  have : IsFiniteMeasure μ' := isFiniteMeasure_withDensity_ofReal hdn.2
  have hqi : ∀ κ : Measure ℝ, IsFiniteMeasure κ → Integrable q κ := fun κ _ =>
    (integrable_const C).mono' hq.aestronglyMeasurable (ae_of_all _ hC)
  have hmeas : μ + μ' = ν + ν' := by
    refine Measure.ext fun E hE => ?_
    have h1 := h E hE
    have h2 : ν'.real E - μ'.real E = ∫ r in E ∩ S, d r := by
      rw [real_withDensity_ofReal hd' hE, real_withDensity_ofReal hdn hE,
        ← integral_sub (hd'.pos_part).restrict (hdn.pos_part).restrict, hρ,
        Measure.restrict_restrict hE]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      change max (d r) 0 - max (-d r) 0 = d r
      rcases le_total (d r) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
    rw [Measure.add_apply, Measure.add_apply,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [Measure.real] at h1 h2
    linarith
  have h3 : ∫ r, q r ∂(μ + μ') = ∫ r, q r ∂(ν + ν') := by rw [hmeas]
  rw [integral_add_measure (hqi μ inferInstance) (hqi μ' inferInstance),
    integral_add_measure (hqi ν inferInstance) (hqi ν' inferInstance)] at h3
  have h4 : ∀ {e : ℝ → ℝ}, Integrable e ρ →
      ∫ r, q r ∂(ρ.withDensity fun r => ENNReal.ofReal (e r)) = ∫ r, max (e r) 0 * q r ∂ρ := by
    intro e he
    rw [integral_withDensity_eq_integral_toReal_smul₀ he.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun r => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    change (ENNReal.ofReal (e r)).toReal • q r = _
    rw [ENNReal.toReal_ofReal', smul_eq_mul]
  have h5 : ∀ {e : ℝ → ℝ}, Integrable e ρ → Integrable (fun r => max (e r) 0 * q r) ρ :=
    fun {e} he => he.pos_part.mul_bdd (c := C) hq.aestronglyMeasurable (ae_of_all _ hC)
  rw [h4 hd', h4 hdn] at h3
  have h6 : ∫ r, d r * q r ∂ρ = ∫ r, max (d r) 0 * q r ∂ρ - ∫ r, max (-d r) 0 * q r ∂ρ := by
    rw [← integral_sub (h5 hd') (h5 hdn)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    change d r * q r = max (d r) 0 * q r - max (-d r) 0 * q r
    rcases le_total (d r) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  rw [h6]
  linarith

/-- The derivative of an integral whose integrand and upper endpoint both move. The value on the
diagonal is the boundary term. -/
lemma hasDerivAt_integral_moving {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ ∞ (Function.uncurry h))
    {D : ℝ → ℝ → ℝ} (hD : ∀ R r, HasDerivAt (fun R' => h R' r) (D R r) R)
    (hDc : Continuous (Function.uncurry D)) {C : ℝ} (hC : ∀ R r, |D R r| ≤ C) (R : ℝ) :
    HasDerivAt (fun R' => ∫ r in (0 : ℝ)..R', h R' r) ((∫ r in (0 : ℝ)..R, D R r) + h R R) R := by
  have hc : ∀ x, Continuous (h x) := fun x =>
    hh.continuous.comp (continuous_const.prodMk continuous_id)
  have hDx : ∀ x, Continuous (D x) := fun x => hDc.comp (continuous_const.prodMk continuous_id)
  have h1 : HasDerivAt (fun x => ∫ r in (0 : ℝ)..R, h x r) (∫ r in (0 : ℝ)..R, D R r) R :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
      (F := h) (F' := D) univ_mem
      (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
      ((hc R).intervalIntegrable _ _) (hDx R).aestronglyMeasurable
      (ae_of_all _ fun r _ x _ => hC x r) intervalIntegrable_const
      (ae_of_all _ fun r _ x _ => hD x r)).2
  have h2 : HasDerivAt (fun x => ∫ r in R..x, h x r) (h R R) R := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have h3 : ContinuousAt (Function.uncurry h) (R, R) := hh.continuous.continuousAt
    obtain ⟨δ, hδ, h4⟩ := Metric.continuousAt_iff.1 h3 ε hε
    filter_upwards [Metric.ball_mem_nhds R hδ] with x hx
    have h5 : (∫ r in R..x, h x r) - (∫ r in R..R, h R r) - (x - R) • h R R
        = ∫ r in R..x, (h x r - h R R) := by
      rw [intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_same, sub_zero]
    rw [h5, Real.norm_eq_abs (x - R)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have h6 : dist (x, r) (R, R) < δ := by
      rw [Prod.dist_eq]
      refine max_lt hx (lt_of_le_of_lt ?_ hx)
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hr)
    exact (h4 h6).le
  have h7 : (fun R' => ∫ r in (0 : ℝ)..R', h R' r)
      = fun x => (∫ r in (0 : ℝ)..R, h x r) + ∫ r in R..x, h x r := funext fun x =>
    (intervalIntegral.integral_add_adjacent_intervals ((hc x).intervalIntegrable _ _)
      ((hc x).intervalIntegrable _ _)).symm
  rw [h7]
  exact h1.add h2

/-- **From (10) to (9).** A kernel with density `B(R) - B(r)` satisfies the identity for all test
functions. The term with `B(r)` is integrated first in `R`. -/
theorem IsRadialPair.testIdentity_of_density (hk : IsRadialPair P N) {B : ℝ → ℝ}
    (hB : LocallyIntegrableOn B (Ioi 0)) (hd : ∀ᵐ R, 0 < R → HasRadialDensity P N B R) :
    TestIdentity P N B := by
  intro h hh hhc hhs
  let D : ℝ → ℝ → ℝ := fun R r => fderiv ℝ (Function.uncurry h) (R, r) (1, 0)
  have hD : ∀ R r, HasDerivAt (fun R' => h R' r) (D R r) R := fun R r => by
    have h1 : HasDerivAt (fun x : ℝ => (x, r)) ((1 : ℝ), (0 : ℝ)) R :=
      (hasDerivAt_id R).prodMk (hasDerivAt_const R r)
    have h2 : HasFDerivAt (Function.uncurry h) (fderiv ℝ (Function.uncurry h) (R, r)) (R, r) :=
      ((hh.differentiable (by simp)) (R, r)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := Function.uncurry h) (f := fun x : ℝ => (x, r)) R h2 h1
  have hDc : Continuous (Function.uncurry D) :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : ∀ R r, D R r ≠ 0 → (R, r) ∈ tsupport (Function.uncurry h) := fun R r hne => by
    refine support_fderiv_subset ℝ fun h1 => hne ?_
    change fderiv ℝ (Function.uncurry h) (R, r) (1, 0) = 0
    rw [h1]
    rfl
  obtain ⟨C, hC⟩ : ∃ C, ∀ R r, |D R r| ≤ C := by
    have h1 : HasCompactSupport (Function.uncurry D) :=
      HasCompactSupport.intro hhc.isCompact fun p hp => by
        by_contra hne
        exact hp (hDs p.1 p.2 hne)
    obtain ⟨C, h2⟩ := h1.exists_bound_of_continuous hDc
    exact ⟨C, fun R r => h2 (R, r)⟩
  obtain ⟨K, hK, hKs, hK1, hK2⟩ : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioi 0 ∧
      (∀ R r, (R, r) ∈ tsupport (Function.uncurry h) → R ∈ K) ∧
      ∀ R r, (R, r) ∈ tsupport (Function.uncurry h) → r ∈ K := by
    refine ⟨Prod.fst '' tsupport (Function.uncurry h) ∪ Prod.snd '' tsupport (Function.uncurry h),
      (hhc.isCompact.image continuous_fst).union (hhc.isCompact.image continuous_snd), ?_,
      fun R r h1 => Or.inl ⟨_, h1, rfl⟩, fun R r h1 => Or.inr ⟨_, h1, rfl⟩⟩
    rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (hhs hp).1
    · exact (hhs hp).2
  have hBK : IntegrableOn B K := hB.integrableOn_compact_subset hKs hK
  have hhr : ∀ r, HasCompactSupport fun R => h R r := fun r =>
    HasCompactSupport.intro hK fun R hR => by
      by_contra hne
      exact hR (hK1 R r (subset_tsupport _ hne))
  have hhd : HasCompactSupport fun R => h R R :=
    HasCompactSupport.intro hK fun R hR => by
      by_contra hne
      exact hR (hK1 R R (subset_tsupport _ hne))
  have hhdc : Continuous fun R => h R R := hh.continuous.comp (continuous_id.prodMk continuous_id)
  let V : ℝ → ℝ := fun R => ∫ r in (0 : ℝ)..R, D R r
  have hVc : Continuous V :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hDc continuous_id
  have hV0 : ∀ R ∉ K, V R = 0 := fun R hR => by
    have h1 : D R = fun _ => 0 := funext fun r => by
      by_contra hne
      exact hR (hK1 R r (hDs R r hne))
    simp only [V, h1, intervalIntegral.integral_zero]
  have hmulK : ∀ {k : ℝ → ℝ}, Continuous k → (∀ R ∉ K, k R = 0) →
      Integrable (fun R => B R * k R) := fun {k} hkc hk0 =>
    (integrable_mul_of_support hkc (HasCompactSupport.intro hK hk0)
      (fun R hR => by
        by_contra hne
        exact hR (hk0 R hne)) hBK).congr (ae_of_all _ fun R => mul_comm _ _)
  have hBV : Integrable fun R => B R * V R := hmulK hVc hV0
  have hBh : Integrable fun R => B R * h R R := hmulK hhdc fun R hR => by
    by_contra hne
    exact hR (hK1 R R (subset_tsupport _ hne))
  let f : ℝ → ℝ → ℝ := fun R r => (Iio R).indicator (fun r => B r * D R r) r
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have h1 : Integrable (K.indicator fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioi 0)) :=
      ((integrable_indicator_iff hK.measurableSet).2
        (integrableOn_const (hK.measure_lt_top.ne))).restrict
    have h2 : Integrable (K.indicator fun r => C * |B r|) (volume.restrict (Ioi 0)) :=
      ((integrable_indicator_iff hK.measurableSet).2 (hBK.abs.const_mul C)).restrict
    refine (h1.mul_prod h2).mono' ?_ (ae_of_all _ fun p => ?_)
    · have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => B p.2 * D p.1 p.2)
          ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
        (hB.aestronglyMeasurable.comp_snd).mul hDc.aestronglyMeasurable
      have h4 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
        measurableSet_lt measurable_snd measurable_fst
      exact (h3.indicator h4).congr (ae_of_all _ fun p => rfl)
    · change ‖(Iio p.1).indicator (fun r => B r * D p.1 r) p.2‖ ≤ _
      by_cases h3 : D p.1 p.2 = 0
      · have h4 : (Iio p.1).indicator (fun r => B r * D p.1 r) p.2 = 0 := by
          by_cases h5 : p.2 ∈ Iio p.1
          · rw [indicator_of_mem h5, h3, mul_zero]
          · rw [indicator_of_notMem h5]
        rw [h4, norm_zero]
        refine mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (indicator_nonneg (fun r _ => mul_nonneg ((abs_nonneg _).trans (hC 0 0))
            (abs_nonneg _)) _)
      · have h4 := hDs _ _ h3
        rw [indicator_of_mem (hK1 _ _ h4), indicator_of_mem (hK2 _ _ h4), one_mul]
        refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC _ _) (abs_nonneg _)
  have hinner : ∀ R, 0 < R → ∫ r in Ioi 0, f R r = ∫ r in Ioo 0 R, B r * D R r := fun R _ => by
    change ∫ r in Ioi 0, (Iio R).indicator (fun r => B r * D R r) r = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio]
  have hswap : ∫ R in Ioi 0, ∫ r in Ioi 0, f R r = -∫ r in Ioi 0, B r * h r r := by
    rw [integral_integral_swap hf, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h1 : ∀ R, f R r = (Ioi r).indicator (fun R => B r * D R r) R := fun R => by
      by_cases h2 : r < R
      · rw [indicator_of_mem (mem_Ioi.2 h2)]
        exact indicator_of_mem (mem_Iio.2 h2) _
      · rw [indicator_of_notMem (by simpa using h2)]
        exact indicator_of_notMem (by simpa using h2) _
    simp only [h1]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi (le_of_lt hr)), integral_const_mul]
    have h3 : (fun R => D R r) = deriv fun R => h R r := funext fun R => (hD R r).deriv.symm
    have h4 : ContDiff ℝ ∞ fun R => h R r := hh.comp (contDiff_id.prodMk contDiff_const)
    have h5 : ∫ R in Ioi r, deriv (fun R => h R r) R = -h r r :=
      HasCompactSupport.integral_Ioi_deriv_eq (h4.of_le (by simp)) (hhr r) r
    rw [h3, h5]
    ring
  have hleft : ∫ R in Ioi 0, radialPairing P N (fun r => deriv (fun R' => h R' r) R) R
      = ∫ R in Ioi 0, (B R * V R - ∫ r in Ioi 0, f R r) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hd, hk.finite] with R h1 h2 hR
    obtain ⟨_, _⟩ := h2 hR
    have h3 : (fun r => deriv (fun R' => h R' r) R) = D R := funext fun r => (hD R r).deriv
    have hDR : Continuous (D R) := hDc.comp (continuous_const.prodMk continuous_id)
    have hBi : IntegrableOn B (Ioo 0 R) := (h1 hR).1.mono_set Ioo_subset_Ioc_self
    have hdi : IntegrableOn (fun r => B R - B r) (Ioo 0 R) :=
      (integrableOn_const (by simp)).sub hBi
    have h4 : IntegrableOn (fun r => B r * D R r) (Ioo 0 R) :=
      Integrable.mul_bdd (c := C) hBi hDR.aestronglyMeasurable (ae_of_all _ (hC R))
    have h5 : IntegrableOn (fun r => B R * D R r) (Ioo 0 R) :=
      ((hDR.integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self).const_mul _
    rw [h3, radialPairing, integral_sub_integral_of_density hdi (h1 hR).2 hDR (hC R), hinner R hR]
    have h6 : (fun r => (B R - B r) * D R r) = fun r => B R * D R r - B r * D R r :=
      funext fun r => sub_mul _ _ _
    rw [h6, integral_sub h5 h4, integral_const_mul]
    simp only [V]
    rw [intervalIntegral.integral_of_le (le_of_lt hR), integral_Ioc_eq_integral_Ioo]
  have hright : ∀ R, B R * deriv (fun R' => ∫ r in (0 : ℝ)..R', h R' r) R
      = B R * V R + B R * h R R := fun R => by
    rw [(hasDerivAt_integral_moving hh hD hDc hC R).deriv, mul_add]
  have hfi : Integrable (fun R => ∫ r in Ioi 0, f R r) (volume.restrict (Ioi 0)) :=
    hf.integral_prod_left
  simp only [hright]
  rw [hleft, integral_sub hBV.restrict hfi, hswap,
    integral_add hBV.restrict hBh.restrict, sub_neg_eq_add]

end AngularPartitionConjectureCounterexample
