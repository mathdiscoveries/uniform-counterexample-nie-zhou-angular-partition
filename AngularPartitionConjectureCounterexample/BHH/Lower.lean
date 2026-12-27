/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.BHH.Limit
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The explicit lower bound `1/5` for the constant of the tour through uniform points -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.BHHAux

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal ComplexConjugate

theorem cond_unit_ball_le {r : ℝ} (hr : 0 ≤ r) (a : ℂ) :
    ProbabilityTheory.cond volume (sq 1 0) (Metric.closedBall a r) ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [ProbabilityTheory.cond, volume_sq, ENNReal.ofReal_one, one_mul, inv_one, one_smul]
  refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
  rw [Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_pow hr]
  congr 1
  exact (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm

theorem near_measure_le {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (i : Fin n) (a : ℂ) :
    unif (sq 1 0) n {W | dist a (W i) ≤ r} ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  have := cond_isProbabilityMeasure_of_finite (volume_sq_ne_zero one_pos 0)
    (volume_sq_ne_top 1 0)
  have h1 : {W : Fin n → ℂ | dist a (W i) ≤ r} = Function.eval i ⁻¹' Metric.closedBall a r := by
    ext W
    simp [dist_comm]
  rw [h1, unif, (measurePreserving_eval (fun _ : Fin n => cond volume (sq 1 0)) i).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  exact cond_unit_ball_le hr a

theorem pair_measure_le {r : ℝ} (hr : 0 ≤ r) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    unif (sq 1 0) n {W | dist (W i) (W j) ≤ r} ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  have := cond_isProbabilityMeasure_of_finite (volume_sq_ne_zero one_pos 0)
    (volume_sq_ne_top 1 0)
  have h1 : IndepFun (fun W : Fin n → ℂ => W i) (fun W : Fin n → ℂ => W j)
      (Measure.pi fun _ : Fin n => cond volume (sq 1 0)) :=
    (iIndepFun_pi (X := fun (_ : Fin n) (z : ℂ) => z) (fun _ => aemeasurable_id)).indepFun hij
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable] at h1
  have h2 : ∀ i : Fin n, (Measure.pi fun _ : Fin n => cond volume (sq 1 0)).map (fun W => W i)
      = cond volume (sq 1 0) := fun i =>
    (measurePreserving_eval (fun _ : Fin n => cond volume (sq 1 0)) i).map_eq
  rw [h2, h2] at h1
  have hT : MeasurableSet {p : ℂ × ℂ | dist p.1 p.2 ≤ r} :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have h3 : unif (sq 1 0) n {W | dist (W i) (W j) ≤ r} =
      ((cond volume (sq 1 0)).prod (cond volume (sq 1 0))) {p : ℂ × ℂ | dist p.1 p.2 ≤ r} := by
    rw [← h1, Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hT]
    rfl
  rw [h3, Measure.prod_apply hT]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (Real.pi * r ^ 2) ∂(cond volume (sq 1 0)) := by
        refine lintegral_mono fun x => ?_
        refine (measure_mono ?_).trans (cond_unit_ball_le hr x)
        intro y hy
        simpa [dist_comm] using hy
    _ = _ := by simp

theorem near_customers (r : ℝ) (a : ℂ) {n : ℕ} (W : Fin n → ℂ) :
    near r a (customers W) = ∑ i, if dist a (W i) ≤ r then (1 : ℝ) else 0 := by
  rw [near, customers, Multiset.map_map]
  rfl

theorem pairs_customers (r : ℝ) {n : ℕ} (W : Fin n → ℂ) :
    pairs r (customers W) = ∑ i, ∑ j, if dist (W i) (W j) ≤ r then (1 : ℝ) else 0 := by
  simp only [pairs, near_customers]
  rw [customers, Multiset.map_map]
  rfl

theorem integral_ite_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω}) {c : ℝ} (hc : 0 ≤ c)
    (h : μ {ω | p ω} ≤ ENNReal.ofReal c) :
    Integrable (fun ω => if p ω then (1 : ℝ) else 0) μ ∧
      ∫ ω, (if p ω then (1 : ℝ) else 0) ∂μ ≤ c := by
  have h1 : (fun ω => if p ω then (1 : ℝ) else 0) = {ω | p ω}.indicator 1 := by
    ext ω
    simp [Set.indicator_apply]
  rw [h1]
  refine ⟨(integrable_const (1 : ℝ)).indicator hp, ?_⟩
  rw [integral_indicator_one hp]
  exact ENNReal.toReal_le_of_le_ofReal hc h

theorem measurableSet_near (r : ℝ) (a : ℂ) {n : ℕ} (i : Fin n) :
    MeasurableSet {W : Fin n → ℂ | dist a (W i) ≤ r} :=
  (isClosed_le (continuous_const.dist (continuous_apply i)) continuous_const).measurableSet

theorem measurableSet_pair (r : ℝ) {n : ℕ} (i j : Fin n) :
    MeasurableSet {W : Fin n → ℂ | dist (W i) (W j) ≤ r} :=
  (isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const).measurableSet

theorem integral_near_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Integrable (fun W : Fin n → ℂ => near r 0 (customers W)) (unif (sq 1 0) n) ∧
    ∫ W, near r 0 (customers W) ∂(unif (sq 1 0) n) ≤ n * (Real.pi * r ^ 2) := by
  have hp := unif_isProbabilityMeasure (volume_sq_ne_zero one_pos 0) (volume_sq_ne_top 1 0) n
  have h := fun i : Fin n => integral_ite_le (measurableSet_near r 0 i)
    (by positivity : 0 ≤ Real.pi * r ^ 2) (near_measure_le hr i 0)
  simp only [near_customers]
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  refine (Finset.sum_le_sum fun i _ => (h i).2).trans (le_of_eq ?_)
  simp

theorem integral_pairs_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Integrable (fun W : Fin n → ℂ => pairs r (customers W)) (unif (sq 1 0) n) ∧
    ∫ W, pairs r (customers W) ∂(unif (sq 1 0) n) ≤ n + n ^ 2 * (Real.pi * r ^ 2) := by
  have hp := unif_isProbabilityMeasure (volume_sq_ne_zero one_pos 0) (volume_sq_ne_top 1 0) n
  have h0 : 0 ≤ Real.pi * r ^ 2 := by positivity
  have h : ∀ i j : Fin n, Integrable (fun W : Fin n → ℂ =>
      if dist (W i) (W j) ≤ r then (1 : ℝ) else 0) (unif (sq 1 0) n) ∧
      ∫ W, (if dist (W i) (W j) ≤ r then (1 : ℝ) else 0) ∂(unif (sq 1 0) n) ≤
        (if i = j then 1 else 0) + Real.pi * r ^ 2 := by
    intro i j
    refine integral_ite_le (measurableSet_pair r i j) (by positivity) ?_
    by_cases hij : i = j
    · refine prob_le_one.trans ?_
      rw [ite_eq_left hij, ENNReal.one_le_ofReal]
      linarith
    · rw [ite_eq_right hij, zero_add]
      exact pair_measure_le hr hij
  have h1 : ∀ i : Fin n, Integrable (fun W : Fin n → ℂ =>
      ∑ j, if dist (W i) (W j) ≤ r then (1 : ℝ) else 0) (unif (sq 1 0) n) := fun i =>
    integrable_finsetSum _ fun j _ => (h i j).1
  simp only [pairs_customers]
  refine ⟨integrable_finsetSum _ fun i _ => h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h1 i]
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ W, (∑ j, if dist (W i) (W j) ≤ r then (1 : ℝ)
      else 0) ∂(unif (sq 1 0) n) ≤ 1 + n * (Real.pi * r ^ 2) := by
    intro i _
    rw [integral_finsetSum _ fun j _ => (h i j).1]
    refine (Finset.sum_le_sum fun j _ => (h i j).2).trans (le_of_eq ?_)
    simp [Finset.sum_add_distrib]
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  simp
  ring

theorem tau_ge {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    r * (n - n ^ 2 * (Real.pi * r ^ 2) / 2 - 2 * (n * (Real.pi * r ^ 2))) ≤ tau n := by
  have hp := unif_isProbabilityMeasure (volume_sq_ne_zero one_pos 0) (volume_sq_ne_top 1 0) n
  obtain ⟨i1, h1⟩ := integral_near_le hr n
  obtain ⟨i2, h2⟩ := integral_pairs_le hr n
  have i3 : Integrable (fun W : Fin n → ℂ => tour 0 (customers W)) (unif (sq 1 0) n) := by
    refine (integrable_tour 0 (measurableSet_sq 1 0) (measurableSet_sq 1 0)
      sq_unit_subset (volume_sq_ne_zero one_pos 0) n).congr ?_
    classical
    filter_upwards [ae_mem_unif (measurableSet_sq 1 0) (volume_sq_ne_zero one_pos 0)
      (volume_sq_ne_top 1 0) n] with V hV
    rw [restr, Multiset.filter_eq_self.2]
    intro z hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hV i
  have i5 : Integrable (fun W : Fin n → ℂ => ((n : ℝ) + n / 2) - pairs r (customers W) / 2)
      (unif (sq 1 0) n) := (integrable_const _).sub (i2.div_const 2)
  have i4 : Integrable (fun W : Fin n → ℂ => r * (((n : ℝ) + n / 2) -
      pairs r (customers W) / 2 - 2 * near r 0 (customers W))) (unif (sq 1 0) n) :=
    (i5.sub (i1.const_mul 2)).const_mul r
  have h3 := integral_mono i4 i3 (fun W => by
    have := tour_ge hr (customers W)
    have hc : ((customers W).card : ℝ) = n := by simp [customers]
    rw [hc] at this
    simp only
    refine le_trans (le_of_eq ?_) this
    ring)
  rw [integral_const_mul, integral_sub i5 (i1.const_mul 2), integral_sub (integrable_const _) (i2.div_const 2), integral_const,
    integral_div, integral_const_mul, probReal_univ, one_smul] at h3
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr) h3
  linarith

theorem limit_ge {β : ℝ} (h : Tendsto (fun n : ℕ => tau n / √(n : ℝ)) atTop (𝓝 β)) :
    1 / 5 ≤ β := by
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  have h1 := tau_ge (r := 3 / 10 / √(n : ℝ)) (by positivity) n
  rw [le_div_iff₀ hs]
  refine le_trans ?_ h1
  have h2 : Real.pi * (3 / 10 / √(n : ℝ)) ^ 2 = 9 / 100 * Real.pi / n := by
    rw [div_pow, hsn]; ring
  have h3 : 3 / 10 / √(n : ℝ) * n = 3 / 10 * √(n : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc, ← pow_two, hsn]
  have h4 : 3 / 10 / √(n : ℝ) * (n - n ^ 2 * (Real.pi * (3 / 10 / √(n : ℝ)) ^ 2) / 2
      - 2 * (n * (Real.pi * (3 / 10 / √(n : ℝ)) ^ 2)))
      = 3 / 10 * √(n : ℝ) * (1 - 9 / 200 * Real.pi - 9 / 50 * Real.pi / n) := by
    rw [h2, ← h3]
    field_simp
    ring
  rw [h4]
  have h5 : 9 / 50 * Real.pi / n ≤ 9 / 200 * Real.pi := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have h6 := Real.pi_lt_d2
  nlinarith

end AngularPartitionConjectureCounterexample.BHHAux
