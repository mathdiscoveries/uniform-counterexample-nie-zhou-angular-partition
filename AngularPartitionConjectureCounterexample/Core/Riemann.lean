/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Core.Grid
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Midpoint sums over the slopes -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology

/-- Midpoint of the `q`-th of `N` equal parts of `[1/4, 1/2]`. -/
noncomputable def mid (N q : ℕ) : ℝ := 1 / 4 + (q + 1 / 2) / (4 * N)

theorem mid_ge (N q : ℕ) : 1 / 4 ≤ mid N q := by
  have : (0 : ℝ) ≤ (q + 1 / 2) / (4 * N) := by positivity
  unfold mid; linarith

theorem mid_le {N q : ℕ} (h : q < N) : mid N q ≤ 1 / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le q).trans_lt h
  have h1 : (q : ℝ) + 1 ≤ N := by exact_mod_cast h
  have : ((q : ℝ) + 1 / 2) / (4 * N) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold mid; linarith

/-- The step function sending a slope `m` in `[1/4, 1/2)` to the midpoint of its half-open part.
At `m = 1/2` it takes the value `mid N N`. -/
noncomputable def stp (N : ℕ) (m : ℝ) : ℝ := mid N ⌊4 * N * (m - 1 / 4)⌋₊

theorem stp_dist {N : ℕ} (hN : 0 < N) {m : ℝ} (hm : 1 / 4 ≤ m) : |stp N m - m| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ 4 * N * (m - 1 / 4) := mul_nonneg (by positivity) (by linarith)
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (4 * N * (m - 1 / 4))
  have e : stp N m - m = ((⌊4 * N * (m - 1 / 4)⌋₊ : ℝ) + 1 / 2 - 4 * N * (m - 1 / 4)) / (4 * N) := by
    unfold stp mid; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * N), div_le_div_iff₀ (by positivity) hN']
  have h3 : |(⌊4 * N * (m - 1 / 4)⌋₊ : ℝ) + 1 / 2 - 4 * N * (m - 1 / 4)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

theorem measurable_stp (N : ℕ) : Measurable (stp N) := by
  unfold stp
  exact (measurable_of_countable (mid N)).comp (Nat.measurable_floor.comp (by fun_prop))

theorem integral_stp {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) :
    ∫ m in (1 / 4 : ℝ)..(1 / 2), g (stp N m) = (∑ q ∈ Finset.range N, g (mid N q)) / (4 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℕ → ℝ := fun q => 1 / 4 + q / (4 * N) with ha
  have hstep : ∀ q, a (q + 1) - a q = 1 / (4 * N) := by
    intro q; simp only [ha]; push_cast; field_simp; ring
  have hle : ∀ q, a q ≤ a (q + 1) := by
    intro q
    have := hstep q
    have h2 : (0 : ℝ) < 1 / (4 * N) := by positivity
    linarith
  have hcongr : ∀ q, ∀ᵐ m, m ∈ Set.uIoc (a q) (a (q + 1)) → g (stp N m) = g (mid N q) := by
    intro q
    have hne : ∀ᵐ m : ℝ, m ≠ a (q + 1) := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with m hm hmem
    rw [Set.uIoc_of_le (hle q)] at hmem
    have h1 : a q < m := hmem.1
    have h2 : m < a (q + 1) := lt_of_le_of_ne hmem.2 hm
    simp only [ha] at h1 h2
    have h3 : (q : ℝ) ≤ 4 * N * (m - 1 / 4) := by
      have : (q : ℝ) / (4 * N) ≤ m - 1 / 4 := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have h4 : 4 * N * (m - 1 / 4) < q + 1 := by
      have : m - 1 / 4 < ((q + 1 : ℕ) : ℝ) / (4 * N) := by linarith
      rw [lt_div_iff₀ (by positivity)] at this
      push_cast at this
      linarith
    unfold stp
    rw [(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h3)).2 ⟨h3, h4⟩]
  have hint : ∀ q, ∫ m in (a q)..(a (q + 1)), g (stp N m) = g (mid N q) / (4 * N) := by
    intro q
    rw [intervalIntegral.integral_congr_ae (hcongr q), intervalIntegral.integral_const, hstep,
      smul_eq_mul]
    ring
  have hii : ∀ q < N, IntervalIntegrable (fun m => g (stp N m)) volume (a q) (a (q + 1)) := by
    intro q _
    have h0 : IntervalIntegrable (fun _ : ℝ => g (mid N q)) volume (a q) (a (q + 1)) :=
      intervalIntegrable_const
    refine h0.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hcongr q] with m hm hmem
    exact (hm hmem).symm
  have h := intervalIntegral.sum_integral_adjacent_intervals hii
  have h0 : a 0 = 1 / 4 := by simp [ha]
  have h1 : a N = 1 / 2 := by simp only [ha]; field_simp; norm_num
  rw [h0, h1] at h
  rw [← h, Finset.sum_div]
  exact Finset.sum_congr rfl fun q _ => hint q

/-- Midpoint sums of a bounded function with countably many discontinuities converge. -/
theorem tendsto_mid_sum {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ m, |g m| ≤ C)
    {s : Set ℝ} (hs : s.Countable) (hc : ∀ m, 1 / 4 < m → m ∉ s → ContinuousAt g m) :
    Tendsto (fun N : ℕ => (∑ q ∈ Finset.range N, g (mid N q)) / (4 * N)) atTop
      (𝓝 (∫ m in (1 / 4 : ℝ)..(1 / 2), g m)) := by
  have h : Tendsto (fun N : ℕ => ∫ m in (1 / 4 : ℝ)..(1 / 2), g (stp N m)) atTop
      (𝓝 (∫ m in (1 / 4 : ℝ)..(1 / 2), g m)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun N => (hg.comp (measurable_stp N)).aestronglyMeasurable)
      (Eventually.of_forall fun N => ae_of_all _ fun m _ => hC _) intervalIntegrable_const ?_
    have hns : ∀ᵐ m : ℝ, m ∉ s := by
      rw [ae_iff]; simpa using hs.measure_zero volume
    filter_upwards [hns] with m hm hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have h1 : Tendsto (fun N : ℕ => stp N m) atTop (𝓝 m) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [Real.dist_eq]
      exact stp_dist hN hmem.1.le
    exact (hc m hmem.1 hm).tendsto.comp h1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact integral_stp hN g

/-- Number of parts used at scale `H`. -/
noncomputable def ncell (l H u : ℝ) : ℕ := ⌊H ^ 2 / (8 * l ^ 6) / u⌋₊

theorem tendsto_ncell {l H : ℝ} (hl : 0 < l) (hH : 0 < H) :
    Tendsto (ncell l H) (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity))

theorem tendsto_mul_ncell {l H : ℝ} (hl : 0 < l) (hH : 0 < H) :
    Tendsto (fun u => u * (ncell l H u : ℝ)) (𝓝[>] 0) (𝓝 (H ^ 2 / (8 * l ^ 6))) := by
  set a := H ^ 2 / (8 * l ^ 6) with ha
  have ha0 : 0 < a := by positivity
  have h1 : Tendsto (fun u : ℝ => a / u) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop ha0
  have h2 := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp h1).const_mul a
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : (0 : ℝ) < u := hu
  simp only [Function.comp, ncell, ← ha]
  field_simp

theorem ncell_mul_le {l H u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    8 * (ncell l H u : ℝ) * u * l ^ 6 ≤ H ^ 2 := by
  have h := Nat.floor_le (a := H ^ 2 / (8 * l ^ 6) / u) (by positivity)
  rw [div_div, le_div_iff₀ (by positivity)] at h
  unfold ncell
  rw [div_div]
  linarith

theorem tendsto_cell_sum {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ m, |g m| ≤ C)
    {s : Set ℝ} (hs : s.Countable) (hc : ∀ m, 1 / 4 < m → m ∉ s → ContinuousAt g m)
    {l H : ℝ} (hl : 0 < l) (hH : 0 < H) :
    Tendsto (fun u => u * ∑ q ∈ Finset.range (ncell l H u), g (mid (ncell l H u) q)) (𝓝[>] 0)
      (𝓝 (H ^ 2 / (2 * l ^ 6) * ∫ m in (1 / 4 : ℝ)..(1 / 2), g m)) := by
  have h1 := (tendsto_mid_sum hg hC hs hc).comp (tendsto_ncell hl hH)
  have h2 := ((tendsto_mul_ncell hl hH).const_mul 4).mul h1
  have e : 4 * (H ^ 2 / (8 * l ^ 6)) = H ^ 2 / (2 * l ^ 6) := by field_simp; norm_num
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_ncell hl hH).eventually_gt_atTop 0] with u hu
  have : (0 : ℝ) < ncell l H u := by exact_mod_cast hu
  simp only [Function.comp]
  field_simp

end AngularPartitionConjectureCounterexample.CoreAux
