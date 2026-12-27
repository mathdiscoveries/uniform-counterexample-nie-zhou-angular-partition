/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Functions with vanishing distributional derivative

An integrable function on a bounded interval whose integral against the derivative of every test
function vanishes is constant almost everywhere. The lemma is combined with an integration by parts
for products of a test function and a primitive. -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A property which holds almost everywhere holds somewhere in every nonempty open set. -/
lemma exists_mem_open_of_ae {O : Set ℝ} (hO : IsOpen O) (hne : O.Nonempty) {p : ℝ → Prop}
    (h : ∀ᵐ x, p x) : ∃ x ∈ O, p x := by
  by_contra hcon
  push Not at hcon
  have h0 : volume O = 0 := measure_mono_null (fun x hx => hcon x hx) h
  exact (hO.measure_pos volume hne).ne' h0

/-- The product of a continuous compactly supported function and a function integrable on a set
containing the support is integrable. -/
lemma integrable_mul_of_support {k D : ℝ → ℝ} {U : Set ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k) (hs : Function.support k ⊆ U) (hD : IntegrableOn D U) :
    Integrable (fun x => k x * D x) := by
  obtain ⟨C, hC⟩ := hkc.exists_bound_of_continuous hk
  rw [← integrableOn_iff_integrable_of_support_subset (s := U)]
  · exact Integrable.bdd_mul hD hk.aestronglyMeasurable (ae_of_all _ hC)
  · intro x hx
    apply hs
    intro h0
    exact hx (by simp [h0])

/-- A compact subset of an open interval lies in a closed subinterval. -/
lemma exists_Icc_of_compact {a b : ℝ} (hab : a < b) {K : Set ℝ} (hK : IsCompact K)
    (hKs : K ⊆ Ioo a b) : ∃ p q, a < p ∧ q < b ∧ p ≤ q ∧ K ⊆ Icc p q := by
  have hK' : IsCompact (insert ((a + b) / 2) K) := hK.insert _
  have hne : (insert ((a + b) / 2) K).Nonempty := insert_nonempty _ _
  have hsub : insert ((a + b) / 2) K ⊆ Ioo a b := by
    rw [insert_subset_iff]
    exact ⟨⟨by linarith, by linarith⟩, hKs⟩
  obtain ⟨p, hp, hpl⟩ := hK'.exists_isLeast hne
  obtain ⟨q, hq, hqu⟩ := hK'.exists_isGreatest hne
  exact ⟨p, q, (hsub hp).1, (hsub hq).2, hpl hq,
    fun x hx => ⟨hpl (mem_insert_of_mem _ hx), hqu (mem_insert_of_mem _ hx)⟩⟩

/-- **The du Bois-Reymond lemma.** An integrable function on a bounded interval which integrates to
zero against the derivative of every test function is constant almost everywhere. -/
theorem ae_const_of_integral_deriv_mul {a b : ℝ} (hab : a < b) {D : ℝ → ℝ}
    (hD : IntegrableOn D (Ioo a b))
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      ∫ x, deriv g x * D x = 0) :
    ∃ c, ∀ᵐ x, x ∈ Ioo a b → D x = c := by
  let u : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  let g0 : ℝ → ℝ := u.normed volume
  have hg0 : ContDiff ℝ ∞ g0 := u.contDiff_normed
  have hg0i : ∫ x, g0 x = 1 := u.integral_normed
  have hg0c : HasCompactSupport g0 := u.hasCompactSupport_normed
  have hg0s : tsupport g0 ⊆ Ioo a b := by
    rw [u.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    simp only [u, mem_Icc] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨∫ x, g0 x * D x, ?_⟩
  set c := ∫ x, g0 x * D x with hc
  have key := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f := fun x => D x - c) (μ := volume) (U := Ioo a b)
    ((hD.sub (integrableOn_const (by simp))).locallyIntegrableOn) ?_
  · filter_upwards [key] with x hx hxU
    linarith [hx hxU]
  intro g hg hgc hgs
  set J := ∫ x, g x with hJ
  let w : ℝ → ℝ := fun x => g x - J * g0 x
  have hwd : ContDiff ℝ ∞ w := hg.sub (contDiff_const.mul hg0)
  have hwc : Continuous w := hwd.continuous
  obtain ⟨p, q, hap, hqb, hpq, hsub⟩ := exists_Icc_of_compact hab
    (hgc.isCompact.union hg0c.isCompact) (union_subset hgs hg0s)
  have hw0 : ∀ x, x ∉ Icc p q → w x = 0 := by
    intro x hx
    have h1 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hh => hx (hsub (Or.inl hh))
    have h2 : g0 x = 0 := image_eq_zero_of_notMem_tsupport fun hh => hx (hsub (Or.inr hh))
    simp [w, h1, h2]
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hg0int : Integrable g0 := hg0.continuous.integrable_of_hasCompactSupport hg0c
  have hwint : ∫ x, w x = 0 := by
    simp only [w]
    rw [integral_sub hgi (hg0int.const_mul _), integral_const_mul, hg0i]
    simp [hJ]
  let G : ℝ → ℝ := fun x => ∫ t in a..x, w t
  have hG' : ∀ x, HasDerivAt G (w x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable _ _)
      (hwc.stronglyMeasurableAtFilter _ _) hwc.continuousAt
  have hGd : deriv G = w := funext fun x => (hG' x).deriv
  have hGc : ContDiff ℝ ∞ G := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hG' x).differentiableAt, hGd ▸ hwd⟩
  have hG0 : ∀ x, x ∉ Icc p q → G x = 0 := by
    intro x hx
    by_cases hxp : x < p
    · apply intervalIntegral.integral_zero_ae
      refine ae_of_all _ fun t ht => hw0 t fun ht' => ?_
      rw [uIoc, mem_Ioc] at ht
      have := ht.2.trans_lt (max_lt hap hxp)
      linarith [ht'.1]
    · have hxq : q < x := by
        by_contra hcon
        exact hx ⟨not_lt.1 hxp, not_lt.1 hcon⟩
      change ∫ t in a..x, w t = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hwint]
      intro t ht
      have : t ∈ Icc p q := by
        by_contra hcon
        exact ht (hw0 t hcon)
      exact ⟨hap.trans_le this.1, this.2.trans hxq.le⟩
  have hGs : tsupport G ⊆ Icc p q := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    by_contra hcon
    exact hx (hG0 x hcon)
  have h0 := h G hGc (HasCompactSupport.intro isCompact_Icc hG0)
    (hGs.trans fun x hx => ⟨hap.trans_le hx.1, hx.2.trans_lt hqb⟩)
  rw [hGd] at h0
  have i1 : Integrable fun x => g x * D x :=
    integrable_mul_of_support hg.continuous hgc ((subset_tsupport g).trans hgs) hD
  have i2 : Integrable fun x => g0 x * D x :=
    integrable_mul_of_support hg0.continuous hg0c ((subset_tsupport g0).trans hg0s) hD
  have h1 : ∫ x, w x * D x = (∫ x, g x * D x) - J * c := by
    rw [hc, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [w]
    ring
  have h2 : ∫ x, g x • (D x - c) = (∫ x, g x * D x) - J * c := by
    rw [hJ, ← integral_mul_const, ← integral_sub i1 (hgi.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    ring
  rw [h2, ← h1, h0]

/-- A function which is constant almost everywhere near every point of a half-line is constant
almost everywhere on the half-line. -/
theorem ae_const_of_locally {a : ℝ} {D : ℝ → ℝ}
    (h : ∀ x, a < x → ∃ c, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ᵐ y, y ∈ U → D y = c) :
    ∃ c, ∀ᵐ y, a < y → D y = c := by
  choose! c U hU hx hc using h
  have hloc : ∀ x ∈ Ioi a, ∀ᶠ y in 𝓝[Ioi a] x, c x = c y := by
    intro x hxa
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hU x hxa).mem_nhds (hx x hxa))] with y hy hyU
    obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_open_of_ae ((hU x hxa).inter (hU y hy))
      ⟨y, hyU, hx y hy⟩ ((hc x hxa).and (hc y hy))
    rw [← hz1 hz.1, ← hz2 hz.2]
  have hconst : ∀ x ∈ Ioi a, ∀ y ∈ Ioi a, c x = c y := fun x hxa y hya =>
    isPreconnected_Ioi.induction₂ (fun x y => c x = c y) hloc
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) hxa hya
  have ha1 : a + 1 ∈ Ioi a := by simp
  refine ⟨c (a + 1), ?_⟩
  change volume {y | ¬(a < y → D y = c (a + 1))} = 0
  refine measure_null_of_locally_null _ fun y hy => ?_
  have hya : a < y := by
    by_contra hcon
    exact hy fun h => absurd h hcon
  refine ⟨U y ∩ {z | ¬(a < z → D z = c (a + 1))},
    inter_mem (mem_nhdsWithin_of_mem_nhds ((hU y hya).mem_nhds (hx y hya)))
      self_mem_nhdsWithin, ?_⟩
  refine measure_mono_null (fun z hz => ?_) (hc y hya)
  intro hcon
  exact hz.2 fun _ => (hcon hz.1).trans (hconst y hya _ ha1)

/-- If the distributional derivative of `Hq` on `(a, b)` agrees with that of the primitive built
from `B` and `q`, the two differ by a constant almost everywhere on `(a, b)`. Here `∫ B (g Q)'` has
the form of the right-hand side of the identity (9) for the product test function `g(R) q(r)`, with
`Q(R) = ∫₀ᴿ q`. -/
theorem ae_const_of_product_tests {a b : ℝ} (ha : 0 < a) (hab : a < b) {Hq B q : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (hqB : Integrable fun r => q r * B r)
    (hHq : IntegrableOn Hq (Ioo a b)) (hB : IntegrableOn B (Ioo a b))
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      ∫ R, deriv g R * Hq R = ∫ R, B R * deriv (fun R => g R * ∫ r in (0 : ℝ)..R, q r) R) :
    ∃ c, ∀ᵐ R, R ∈ Ioo a b →
      Hq R - (∫ r in (0 : ℝ)..R, q r) * B R + ∫ r in (0 : ℝ)..R, q r * B r = c := by
  let Q : ℝ → ℝ := fun R => ∫ r in (0 : ℝ)..R, q r
  let W : ℝ → ℝ := fun R => ∫ r in (0 : ℝ)..R, q r * B r
  have hQ' : ∀ x, HasDerivAt Q (q x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable _ _)
      (hq.continuous.stronglyMeasurableAtFilter _ _) hq.continuous.continuousAt
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun x => (hQ' x).continuousAt
  have hWc : Continuous W := intervalIntegral.continuous_primitive
    (fun _ _ => hqB.intervalIntegrable) 0
  have hWac : AbsolutelyContinuousOnInterval W a b := by
    have h1 := (hqB.intervalIntegrable (a := 0) (b := b)).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)
    exact h1.mono (by rw [uIcc_of_le hab.le, uIcc_of_le (ha.trans hab).le]
                      exact Icc_subset_Icc_left ha.le)
  have hQB : IntegrableOn (fun R => Q R * B R) (Ioo a b) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hQc.continuousOn
    refine Integrable.bdd_mul hB hQc.aestronglyMeasurable (c := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  have hWi : IntegrableOn W (Ioo a b) :=
    (hWc.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ae_const_of_integral_deriv_mul hab ((hHq.sub hQB).add hWi) ?_
  intro g hg hgc hgs
  have hg1 : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hg1c : HasCompactSupport (deriv g) := hgc.deriv
  have hg1s : Function.support (deriv g) ⊆ Ioo a b :=
    (support_deriv_subset).trans hgs
  have hgsu : Function.support g ⊆ Ioo a b := (subset_tsupport g).trans hgs
  have i1 := integrable_mul_of_support hg1 hg1c hg1s hHq
  have i2 := integrable_mul_of_support hg1 hg1c hg1s hQB
  have i3 := integrable_mul_of_support hg1 hg1c hg1s hWi
  have hqBi : IntegrableOn (fun r => q r * B r) (Ioo a b) := hqB.integrableOn
  have i4 := integrable_mul_of_support hg.continuous hgc hgsu hqBi
  have hprod : ∀ R, deriv (fun R => g R * Q R) R = deriv g R * Q R + g R * q R := fun R =>
    ((hg.differentiable (by simp) R).hasDerivAt.mul (hQ' R)).deriv
  have e1 : ∫ R, deriv g R * Hq R
      = (∫ R, deriv g R * (Q R * B R)) + ∫ R, g R * (q R * B R) := by
    rw [h g hg hgc hgs, ← integral_add i2 i4]
    refine integral_congr_ae (ae_of_all _ fun R => ?_)
    change B R * deriv (fun R => g R * Q R) R = _
    rw [hprod]
    ring
  have ga : g a = 0 := by
    by_contra hcon
    exact lt_irrefl _ (hgsu hcon).1
  have gb : g b = 0 := by
    by_contra hcon
    exact lt_irrefl _ (hgsu hcon).2
  have e2 : (∫ R, deriv g R * W R) + ∫ R, g R * (q R * B R) = 0 := by
    obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
    have hgac : AbsolutelyContinuousOnInterval g a b :=
      (hK.lipschitzOnWith).absolutelyContinuousOnInterval
    have h1 := hgac.integral_deriv_mul_eq_sub hWac
    rw [ga, gb, zero_mul, zero_mul, sub_zero] at h1
    rw [← integral_add i3 i4, ← h1, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo a b)]
    · refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hqB.locallyIntegrable] with x hx _
      rw [(hx 0).deriv]
    · intro x hx
      have h1 : g x = 0 := by
        by_contra hcon
        exact hx (hgsu hcon)
      have h2 : deriv g x = 0 := by
        by_contra hcon
        exact hx (hg1s hcon)
      simp [h1, h2]
  calc ∫ R, deriv g R * (Hq R - Q R * B R + W R)
      = ∫ R, (deriv g R * Hq R - deriv g R * (Q R * B R)) + deriv g R * W R := by
        refine integral_congr_ae (ae_of_all _ fun R => ?_)
        ring
    _ = 0 := by
        have h12 : Integrable fun R => deriv g R * Hq R - deriv g R * (Q R * B R) := i1.sub i2
        rw [integral_add h12 i3, integral_sub i1 i2, e1]
        linarith

end AngularPartitionConjectureCounterexample
