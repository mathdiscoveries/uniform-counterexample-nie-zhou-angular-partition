/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.BHH
public import AngularPartitionConjectureCounterexample.Mix.Routes
public import AngularPartitionConjectureCounterexample.Mix.Sample

/-! # A strict saving in thin wedges

For `1/2 ≤ R ≤ 1` and sufficiently small `u > 0`, the wedge of radius `R` and area `u` contains a
near box `[1/4, 3/10) × [0, ω]` and a far box `[3/10, 3/10 + 10⁻⁵) × [0, W]`, with the heights `ω`
and `W` chosen below. Mixed routes, which combine groups of about `k/400` near points with groups of
far points, give for large `k` the upper bound `k u (β + 4 R / 3 - δ)` for the expected cost of the
wedge. Here `β` is a constant as in `IsBeta`, and `δ > 0` depends on neither `R` nor `u`. -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace MixAux

theorem integral_box_ge {β a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hA : box a b d ⊆ amb) :
    (β + 2 * a) * ((b - a) * d) ≤ ∫ z in box a b d, (β + 2 * ‖z‖) := by
  have h1 : ∫ _ in box a b d, (β + 2 * a) = (β + 2 * a) * ((b - a) * d) := by
    rw [setIntegral_const, volume_box hab hd, smul_eq_mul, mul_comm]
  rw [← h1]
  refine setIntegral_mono_on (integrableOn_of_continuous continuous_const hA)
    (integrableOn_of_continuous (by fun_prop) hA) (measurableSet_box a b d) fun z hz => ?_
  have h2 := (mem_box.1 hz).1.1
  have h3 := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  linarith

theorem box_subset_wedge {R u a b d : ℝ} (hR : 1 / 2 ≤ R) (hR1 : R ≤ 1) (hu : 0 < u)
    (ha : 1 / 4 ≤ a) (hb : b ≤ 1 / 2) (hd : d < u / 4) : box a b d ⊆ wedge R u := by
  intro z hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_box.1 hz
  have h5 : u ≤ u / R ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : R ^ 2 ≤ 1 := by nlinarith
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_of_nonneg h3]
  have h6 : u * (1 / 4) ≤ u / R ^ 2 * z.re := by gcongr; linarith
  linarith

/-- The two group sizes: about `k/400` near points and the rest far points. -/
theorem exists_groups {k : ℕ} (hk : 100000 ≤ k) : ∃ g f : ℕ, g + f ≤ k ∧
    (1 / 400 : ℝ) * k ≤ g ∧ (g : ℝ) ≤ (1 / 400 + 1 / 100000) * k ∧ (99749 / 100000 : ℝ) * k ≤ f := by
  have hk' : (100000 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 / 400 : ℝ) * k ≤ ⌈(1 / 400 : ℝ) * k⌉₊ := Nat.le_ceil _
  have h2 : (⌈(1 / 400 : ℝ) * k⌉₊ : ℝ) < (1 / 400 : ℝ) * k + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h3 : ⌈(1 / 400 : ℝ) * k⌉₊ ≤ k := by
    have : (⌈(1 / 400 : ℝ) * k⌉₊ : ℝ) ≤ k := by linarith
    exact_mod_cast this
  refine ⟨_, k - ⌈(1 / 400 : ℝ) * k⌉₊, by omega, h1, by linarith, ?_⟩
  rw [Nat.cast_sub h3]
  linarith

theorem saving_arith {β R u I k E₁ E₂ g : ℝ} (hβ : 1 / 5 ≤ β) (hu : 0 < u)
    (hu1 : u < 1 / 10 ^ 12) (hk : 0 < k) (hkl : 1000 ≤ u / 10 ^ 12 * k)
    (hg : g ≤ (1 / 400 + 1 / 100000) * k)
    (hI : I ≤ u * (β + 4 / 3 * R) + 6 * u ^ 2
      - (β + 1 / 2) * (1 / 400 * (u / 10 ^ 6)) - (β + 3 / 5) * (99749 / 100000 * (u / 10 ^ 6)))
    (h1 : E₁ ≤ k * (I + u / 10 ^ 12))
    (h2 : E₂ ≤ (β * (99749 / 100000 * (u / 10 ^ 6)) + u / 10 ^ 12) * k
      + (2 * (3 / 10 + 1 / 100000) + 3 * (99749 / 1000000 * u)) * (u / 10 ^ 6 * k
        + (1 + (u / 10 ^ 6 + 1 / (1 / 400)) / 2 + (u / 10 ^ 6 + 1 / (99749 / 100000)) / 2))
      + g * (u / (2 * 10 ^ 7))) :
    E₁ + E₂ ≤ k * u * (β + 4 / 3 * R - 1 / (2 * 10 ^ 10)) := by
  have hu2 : u ^ 2 ≤ 1 / 10 ^ 12 * u := by nlinarith
  have hβu : 1 / 5 * u ≤ β * u := by nlinarith
  have a1 : (2 * (3 / 10 + 1 / 100000) + 3 * (99749 / 1000000 * u))
      * (1 + (u / 10 ^ 6 + 1 / (1 / 400)) / 2 + (u / 10 ^ 6 + 1 / (99749 / 100000)) / 2)
      ≤ u / 10 ^ 12 * k := by
    refine le_trans ?_ hkl
    calc _ ≤ (1 : ℝ) * 1000 := by
          apply mul_le_mul <;> first | positivity | (norm_num at hu1 ⊢; linarith)
      _ = 1000 := by norm_num
  have a2 : g * (u / (2 * 10 ^ 7)) ≤ (1 / 400 + 1 / 100000) * k * (u / (2 * 10 ^ 7)) := by gcongr
  have a3 : k * (I + u / 10 ^ 12) + (β * (99749 / 100000 * (u / 10 ^ 6)) + u / 10 ^ 12) * k
      + (2 * (3 / 10 + 1 / 100000) + 3 * (99749 / 1000000 * u)) * (u / 10 ^ 6 * k)
      + u / 10 ^ 12 * k + (1 / 400 + 1 / 100000) * k * (u / (2 * 10 ^ 7))
      = k * (I + u / 10 ^ 12 + β * (99749 / 100000 * (u / 10 ^ 6)) + u / 10 ^ 12
        + (2 * (3 / 10 + 1 / 100000) + 3 * (99749 / 1000000 * u)) * (u / 10 ^ 6)
        + u / 10 ^ 12 + (1 / 400 + 1 / 100000) * (u / (2 * 10 ^ 7))) := by ring
  have a4 : I + u / 10 ^ 12 + β * (99749 / 100000 * (u / 10 ^ 6)) + u / 10 ^ 12
        + (2 * (3 / 10 + 1 / 100000) + 3 * (99749 / 1000000 * u)) * (u / 10 ^ 6)
        + u / 10 ^ 12 + (1 / 400 + 1 / 100000) * (u / (2 * 10 ^ 7))
      ≤ u * (β + 4 / 3 * R - 1 / (2 * 10 ^ 10)) := by
    norm_num at hu2 hI ⊢
    linarith
  have a5 := mul_le_mul_of_nonneg_left a4 hk.le
  rw [← mul_assoc] at a5
  linarith

end MixAux

open MixAux in
theorem wedge_saving {β : ℝ} (hβ : IsBeta β) : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 1 / 2 ≤ R → R ≤ 1 →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
    ∀ᶠ k : ℕ in atTop, eOpt k (wedge R u) ≤ k * u * (β + 4 / 3 * R - δ) := by
  refine ⟨1 / (2 * 10 ^ 10), by norm_num, fun R hR hR1 => ⟨1 / 10 ^ 12, by norm_num,
    fun u hu hu1 => ?_⟩⟩
  have hu4 : u ≤ 1 / 4 := hu1.le.trans (by norm_num)
  set ω : ℝ := u / (2 * 10 ^ 7) with hω
  set W : ℝ := 99749 / 1000000 * u with hW
  set N : Set ℂ := box (1 / 4) (3 / 10) ω with hN
  set F : Set ℂ := box (3 / 10) (3 / 10 + 1 / 100000) W with hF
  have hω0 : 0 ≤ ω := by positivity
  have hW0 : 0 ≤ W := by positivity
  have hωW : ω ≤ W := by rw [hω, hW]; norm_num; linarith
  have hWu : W < u / 4 := by rw [hW]; linarith
  have hNw : N ⊆ wedge R u :=
    box_subset_wedge hR hR1 hu le_rfl (by norm_num) (hωW.trans_lt hWu)
  have hFw : F ⊆ wedge R u := box_subset_wedge hR hR1 hu (by norm_num) (by norm_num) hWu
  have hwa := wedge_subset_amb hR hR1 hu.le hu4
  have hNm : MeasurableSet N := measurableSet_box _ _ _
  have hFm : MeasurableSet F := measurableSet_box _ _ _
  have hwm := measurableSet_wedge R u
  have hNF : Disjoint N F := Set.disjoint_left.2 fun z h1 h2 =>
    absurd (mem_box.1 h1).1.2 (not_lt.2 (mem_box.1 h2).1.1)
  have hNv : volume.real N = 1 / 400 * (u / 10 ^ 6) := by
    rw [hN, volume_box (by norm_num) hω0, hω]; ring
  have hFv : volume.real F = 99749 / 100000 * (u / 10 ^ 6) := by
    rw [hF, volume_box (by norm_num) hW0, hW]; ring
  -- the reference cost of the rest of the wedge
  have hc : Continuous fun z : ℂ => β + 2 * ‖z‖ := by fun_prop
  have hI : ∫ z in wedge R u \ (N ∪ F), (β + 2 * ‖z‖) ≤ u * (β + 4 / 3 * R) + 6 * u ^ 2
      - (β + 1 / 2) * (1 / 400 * (u / 10 ^ 6))
      - (β + 3 / 5) * (99749 / 100000 * (u / 10 ^ 6)) := by
    rw [setIntegral_sdiff (hNm.union hFm) (integrableOn_of_continuous hc hwa)
      (Set.union_subset hNw hFw), setIntegral_union hNF hFm
      (integrableOn_of_continuous hc (hNw.trans hwa))
      (integrableOn_of_continuous hc (hFw.trans hwa))]
    have h1 := integral_wedge_le (β := β) hR hR1 hu.le hu4
    have h2 := integral_box_ge (β := β) (by norm_num) hω0 (hNw.trans hwa)
    have h3 := integral_box_ge (β := β) (by norm_num) hW0 (hFw.trans hwa)
    rw [← volume_box (by norm_num) hω0] at h2
    rw [← volume_box (by norm_num) hW0] at h3
    rw [← hN, hNv] at h2
    rw [← hF, hFv] at h3
    linarith
  have hε : 0 < u / 10 ^ 12 := by positivity
  have hT : ∀ᶠ k : ℕ in atTop, eTour k F / k < β * volume.real F + u / 10 ^ 12 :=
    (hβ.2 F hFm (hFw.trans hwa)).eventually_lt_const (by linarith)
  filter_upwards [eOpt_upper hβ (hwm.diff (hNm.union hFm)) (Set.sdiff_subset.trans hwa) hε, hT,
    eventually_ge_atTop 100000,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1000 / (u / 10 ^ 12))] with k h1 h2 h3 h4
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨g, f, hgf, hg1, hg2, hf⟩ := exists_groups h3
  have h5 := eOpt_mix_le (ν := u / 10 ^ 6) (X₀ := 3 / 10) (X := 3 / 10 + 1 / 100000) hk1 hgf hω0
    hωW (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hg1 hf hNm hFm
    hNF (hNw.trans hwa) (hFw.trans hwa)
    (fun z hz => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_box.1 hz
      exact ⟨by linarith, a2.le, a3, a4⟩)
    (fun z hz => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_box.1 hz
      exact ⟨a1, a2.le, a3, a4⟩) hNv hFv
  have h6 := eOpt_union_le hk1 (hwm.diff (hNm.union hFm)) (hNm.union hFm) Set.disjoint_sdiff_left
  rw [Set.sdiff_union_of_subset (Set.union_subset hNw hFw)] at h6
  rw [div_lt_iff₀ hk0, hFv] at h2
  rw [div_le_iff₀ hε, mul_comm] at h4
  refine h6.trans (saving_arith hβ.1 hu hu1 hk0 h4 hg2 hI h1 (h5.trans ?_))
  exact add_le_add (add_le_add h2.le le_rfl) le_rfl

end AngularPartitionConjectureCounterexample
