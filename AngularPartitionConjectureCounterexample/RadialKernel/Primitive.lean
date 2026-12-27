/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.RadialKernel.Pairing
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # The global primitive

Let `P` and `N` be s-finite kernels that satisfy `IsRadialPair`, and let the variation identity hold
for outer radii near every point of `(0, ∞)`. Then there is one measurable function `B`,
essentially bounded on compact intervals of positive radii, with the following property. For every
smooth `q` with compact support in `(0, ∞)` and for almost every `R > 0`, the kernel pairs with `q`
like the density `B(R) - B(r)` on `(0, R)`. -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff

variable {P N : Kernel ℝ ℝ}

/-- The identity with product test functions near every point above the support of `f`. -/
lemma IsRadialPair.local_identity [IsSFiniteKernel P] [IsSFiniteKernel N]
    (h : IsRadialPair P N)
    (hv : ∀ x : ℝ, 0 < x → ∃ a b, 0 < a ∧ a < x ∧ x < b ∧ VariationIdentity P N (Ioo a b))
    {e : ℝ} (he : 0 < e) {f q : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ioo 0 e)
    (hf1 : ∫ r, f r = 1)
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ioi 0) :
    ∀ x, e < x → ∃ a b, e < a ∧ a < x ∧ x < b ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
        ∫ R, deriv g R * radialPairing P N q R
          = ∫ R, radialPairing P N f R * deriv (fun R => g R * ∫ r in (0 : ℝ)..R, q r) R := by
  intro x hx
  obtain ⟨a, b, ha, hax, hxb, hI⟩ := hv x (he.trans hx)
  refine ⟨max a ((e + x) / 2), b, lt_max_of_lt_right (by linarith),
    max_lt hax (by linarith), hxb, fun g hg hgc hgs => ?_⟩
  have hgI : tsupport g ⊆ Ioo a b := hgs.trans (Ioo_subset_Ioo_left (le_max_left _ _))
  have hge : tsupport g ⊆ Ioi e := fun y hy =>
    (lt_max_of_lt_right (by linarith : e < (e + x) / 2)).trans (hgs hy).1
  have hg0 : tsupport g ⊆ Ioi 0 := fun y hy => he.trans (hge hy)
  have hgQ : ContDiff ℝ ∞ fun R => g R * ∫ r in (0 : ℝ)..R, q r := hg.mul (contDiff_primitive hq)
  have hgQc : HasCompactSupport fun R => g R * ∫ r in (0 : ℝ)..R, q r := hgc.mul_right
  have hsub : Function.support (deriv fun R => g R * ∫ r in (0 : ℝ)..R, q r) ⊆ tsupport g :=
    support_deriv_subset.trans (closure_mono (Function.support_mul_subset_left g _))
  refine h.product_identity measurableSet_Ioo (fun y hy => ha.trans hy.1) hI hf hfc hfs hf1 hq
    hqc hqs hg hgc hgI hge ?_ ?_
  · exact integrable_mul_of_support (hg.continuous_deriv (by simp)) hgc.deriv
      support_deriv_subset
      ((h.pairing_locallyIntegrableOn hq.continuous hqc).integrableOn_compact_subset hg0
        hgc.isCompact)
  · have h1 := integrable_mul_of_support (hgQ.continuous_deriv (by simp)) hgQc.deriv hsub
      ((h.pairing_locallyIntegrableOn hf.continuous hfc).integrableOn_compact_subset hg0
        hgc.isCompact)
    exact h1.congr (ae_of_all _ fun R => mul_comm _ _)

/-- **The global primitive.** If the variation identity holds for outer radii near every point of
`(0, ∞)`, there is one function `B`, essentially bounded on compact intervals of positive
radii, with the following property. For every smooth `q` with compact support in `(0, ∞)` and for
almost every `R > 0`, the kernel pairs with `q` like the density `B(R) - B(r)` on `(0, R)`. -/
theorem IsRadialPair.exists_primitive [IsSFiniteKernel P] [IsSFiniteKernel N]
    (h : IsRadialPair P N)
    (hv : ∀ x : ℝ, 0 < x → ∃ a b, 0 < a ∧ a < x ∧ x < b ∧ VariationIdentity P N (Ioo a b)) :
    ∃ B : ℝ → ℝ, Measurable B ∧
      (∀ ε > 0, ∀ A, ∃ C, ∀ᵐ R, ε < R → R ≤ A → |B R| ≤ C) ∧
      ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ Ioi 0 →
        ∀ᵐ R, 0 < R → radialPairing P N q R = ∫ r in (0 : ℝ)..R, (B R - B r) * q r := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have hanti : ∀ {n m : ℕ}, n ≤ m → e m ≤ e n := fun {n m} hnm => by
    simp only [e]
    gcongr
  choose f hf hfc hfs hf1 using fun n => exists_unit_bump (he n)
  let β : ℕ → ℝ → ℝ := fun n => radialPairing P N (f n)
  have hβm : ∀ n, Measurable (β n) := fun n => measurable_radialPairing (hf n).continuous
  have hβi : ∀ n, LocallyIntegrableOn (β n) (Ioi 0) := fun n =>
    h.pairing_locallyIntegrableOn (hf n).continuous (hfc n)
  have hfs0 : ∀ n, tsupport (f n) ⊆ Ioi 0 := fun n => (hfs n).trans Ioo_subset_Ioi_self
  have hstep : ∀ n m, n ≤ m → ∃ c, ∀ᵐ R, e n < R → β m R = β n R + c := by
    intro n m hnm
    obtain ⟨c, hc⟩ := h.pairing_const (he n).le (hβi n) (hf m) (hfc m) (hfs0 m)
      (h.local_identity hv (he n) (hf n) (hfc n) (hfs n) (hf1 n) (hf m) (hfc m) (hfs0 m))
    refine ⟨c - ∫ r, f m r * β n r, ?_⟩
    filter_upwards [hc] with R hR hnR
    have h1 : ∫ r in (0 : ℝ)..R, f m r = 1 := by
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hf1 m]
      intro r hr
      have := hfs m (subset_tsupport _ hr)
      exact ⟨this.1, this.2.le.trans ((hanti hnm).trans hnR.le)⟩
    have h2 : ∫ r in (0 : ℝ)..R, f m r * β n r = ∫ r, f m r * β n r := by
      rw [intervalIntegral.integral_eq_integral_of_support_subset]
      intro r hr
      have h3 : r ∈ Function.support (f m) := fun h0 => hr (by simp [h0])
      have := hfs m (subset_tsupport _ h3)
      exact ⟨this.1, this.2.le.trans ((hanti hnm).trans hnR.le)⟩
    have h3 := hR hnR
    rw [h1, h2] at h3
    change β m R - 1 * β n R + _ = c at h3
    linarith
  choose d hd using fun m => hstep 0 m (Nat.zero_le m)
  have hglue : ∀ n m, n ≤ m → ∀ᵐ R, e n < R → β m R - d m = β n R - d n := by
    intro n m hnm
    obtain ⟨c, hc⟩ := hstep n m hnm
    have hcd : d m = d n + c := by
      obtain ⟨R, hR, h1, h2, h3⟩ := exists_mem_open_of_ae (O := Ioi (e 0)) isOpen_Ioi
        ⟨e 0 + 1, by simp⟩ (hc.and ((hd n).and (hd m)))
      have h4 := h1 ((hanti (Nat.zero_le n)).trans_lt hR)
      have h5 := h2 hR
      have h6 := h3 hR
      linarith
    filter_upwards [hc] with R hR h1
    rw [hR h1, hcd]
    ring
  let B : ℝ → ℝ := fun R => β ⌊1 / R⌋₊ R - d ⌊1 / R⌋₊
  have hBm : Measurable B := by
    have h1 : Measurable fun p : ℕ × ℝ => β p.1 p.2 - d p.1 :=
      measurable_from_prod_countable_right fun n => by
        change Measurable fun y => β n y - d n
        exact (hβm n).sub measurable_const
    exact h1.comp ((Nat.measurable_floor.comp (measurable_const.div measurable_id)).prodMk
      measurable_id)
  have hBn : ∀ n, ∀ᵐ R, e n < R → B R = β n R - d n := by
    intro n
    have hall : ∀ᵐ R : ℝ, ∀ k : ℕ, k ≤ n → e k < R → β n R - d n = β k R - d k :=
      ae_all_iff.2 fun k => by
        by_cases hk : k ≤ n
        · filter_upwards [hglue k n hk] with R hR _ using hR
        · exact ae_of_all _ fun R hkn => absurd hkn hk
    filter_upwards [hall] with R hR hnR
    have hR0 : 0 < R := (he n).trans hnR
    refine (hR ⌊1 / R⌋₊ ?_ ?_).symm
    · have h1 : 1 / R < n + 1 := by
        rw [div_lt_iff₀ hR0]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).1 hnR
        linarith
      have h2 : ⌊1 / R⌋₊ < n + 1 := by
        rw [Nat.floor_lt (by positivity)]
        exact_mod_cast h1
      omega
    · have h1 := Nat.lt_floor_add_one (1 / R)
      change 1 / ((⌊1 / R⌋₊ : ℝ) + 1) < R
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hR0] at h1
      linarith
  have hBb : ∀ ε > 0, ∀ A, ∃ C, ∀ᵐ R, ε < R → R ≤ A → |B R| ≤ C := by
    intro ε hε A
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨C, hC⟩ := h.pairing_bound (hf n).continuous (hfc n) A
    refine ⟨C + |d n|, ?_⟩
    filter_upwards [hC, hBn n] with R h1 h2 h3 h4
    have h5 : e n < R := lt_trans hn h3
    rw [h2 h5]
    exact (abs_sub _ _).trans (add_le_add_left (h1 ((he n).trans h5) h4) _)
  refine ⟨B, hBm, hBb, fun q hq hqc hqs => ?_⟩
  obtain ⟨p, hp, hK⟩ := exists_gap_of_compact hqc.isCompact hqs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
  have hnp : e n < p := hn
  have hqn : tsupport q ⊆ Ioi (e n) := fun y hy => hnp.trans_le (hK hy)
  have h1 := h.pairing_eq (he n).le (hβi n) hq hqc hqn
    (h.local_identity hv (he n) (hf n) (hfc n) (hfs n) (hf1 n) hq hqc hqs)
  filter_upwards [h1, hBn n] with R h2 h3 hR
  rw [h2 hR]
  by_cases hnR : e n < R
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [hBn n] with r h4 _
    by_cases hr : e n < r
    · rw [h3 hnR, h4 hr]
      ring
    · have : q r = 0 := image_eq_zero_of_notMem_tsupport fun hh => hr (hqn hh)
      rw [this, mul_zero, mul_zero]
  · have hz : ∀ r < p, q r = 0 := fun r hr =>
      image_eq_zero_of_notMem_tsupport fun hh => absurd (hK hh) (not_le.2 hr)
    have hRp : R < p := (not_lt.1 hnR).trans_lt hnp
    rw [primitive_eq_zero hp.le (fun r hr => by rw [hz r hr, mul_zero]) hRp,
      primitive_eq_zero hp.le (fun r hr => by rw [hz r hr, mul_zero]) hRp]

end AngularPartitionConjectureCounterexample
