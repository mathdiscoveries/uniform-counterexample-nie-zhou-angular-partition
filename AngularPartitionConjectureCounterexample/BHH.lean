/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Cost
public import AngularPartitionConjectureCounterexample.Prob
public import AngularPartitionConjectureCounterexample.BHH.Lower
public import AngularPartitionConjectureCounterexample.BHH.Region

/-! # Tours through uniform points -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace BHHAux

theorem exists_Growth_tour_opt : ∃ K : ℝ, 0 < K ∧
    ∀ k : ℕ, 1 ≤ k → Growth K k (tour 0) ∧ Growth K k (opt 0 k) := by
  obtain ⟨K, hK, h1, h2⟩ := exists_growth
  exact ⟨K, hK, fun k hk => ⟨h2 k hk, h1 k hk 0 (by simp)⟩⟩

/-- Upper bound for the mean tour of a measurable set. -/
theorem eTour_upper {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : Tendsto (fun n : ℕ => tau n / √(n : ℝ)) atTop (𝓝 β)) {A : Set ℂ}
    (hA : MeasurableSet A) (hAB : A ⊆ amb) {a : ℝ} (ha : β * volume.real A < a) :
    ∀ᶠ k : ℕ in atTop, eTour k A / k < a := by
  obtain ⟨K, hK, hG⟩ := exists_Growth_tour_opt
  have hε : 0 < a - β * volume.real A := sub_pos.2 ha
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (β + 2 * K) * δ < a - β * volume.real A := by
    have hc : 0 < β + 2 * K + 1 := by linarith
    refine ⟨min 1 ((a - β * volume.real A) / (β + 2 * K + 1)), lt_min one_pos (by positivity),
      min_le_left _ _, ?_⟩
    have h1 := min_le_right 1 ((a - β * volume.real A) / (β + 2 * K + 1))
    have h2 : 0 < min 1 ((a - β * volume.real A) / (β + 2 * K + 1)) :=
      lt_min one_pos (by positivity)
    rw [le_div_iff₀ hc] at h1
    nlinarith
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  obtain ⟨N, hN, s, hs, D, hD, hDB, hDv, hcov, hsum⟩ := exists_cover hA hAB
    (by positivity : 0 < δ ^ 2)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Tendsto (fun k : ℕ => ∑ p ∈ s, eTour k (cell N p) / k +
      (K * (δ + δ ^ 2) + K / k)) atTop
      (𝓝 (∑ p ∈ s, β * (1 / (N : ℝ)) ^ 2 + (K * (δ + δ ^ 2) + 0))) :=
    (tendsto_finsetSum _ fun p hp => tendsto_eTour_sq hβ (by positivity) _
      (cell_subset hN (hs hp))).add
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat K))
  have h2 : ∑ p ∈ s, β * (1 / (N : ℝ)) ^ 2 + (K * (δ + δ ^ 2) + 0) < a := by
    rw [← Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left hsum hβ0
    have h4 := mul_le_mul_of_nonneg_left hδ2 hβ0
    have h5 := mul_le_mul_of_nonneg_left hδ2 hK.le
    linarith
  filter_upwards [h1.eventually_lt_const h2, eventually_ge_atTop 1] with k hk hk1
  refine lt_of_le_of_lt ?_ hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hms : ∀ p : ℕ × ℕ, MeasurableSet (cell N p) := fun p => measurableSet_sq _ _
  have h3 := Ex_le_add (tour_adm 0) (hG k hk1).1 measurableSet_amb amb_subset volume_amb_ne_zero
    (16 * k ^ 2) hA (Finset.measurableSet_biUnion s fun p _ => hms p) hD hcov
  have h4 := Ex_le_sum (tour_adm 0) (hG k hk1).1 measurableSet_amb amb_subset volume_amb_ne_zero
    (16 * k ^ 2) s (Finset.measurableSet_biUnion s fun p _ => hms p) (fun p _ => hms p)
    (fun z hz => by simpa using hz)
  have h5 := Ex_small hK.le hk1 (tour_adm 0) (hG k hk1).1 hD hDB hδ0 hDv
  rw [← Finset.sum_div, div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne', add_mul,
    div_mul_cancel₀ _ hk'.ne']
  unfold eTour
  linarith

/-- The limit for a measurable subset of the ambient square. -/
theorem tendsto_eTour {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : Tendsto (fun n : ℕ => tau n / √(n : ℝ)) atTop (𝓝 β)) {A : Set ℂ}
    (hA : MeasurableSet A) (hAB : A ⊆ amb) :
    Tendsto (fun k : ℕ => eTour k A / k) atTop (𝓝 (β * volume.real A)) := by
  obtain ⟨K, hK, hG⟩ := exists_Growth_tour_opt
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => eTour_upper hβ0 hβ hA hAB ha⟩
  have hv : volume.real (amb \ A) = 16 - volume.real A := by
    rw [measureReal_sdiff hAB hA volume_amb_ne_top, volume_real_amb]
  have h1 := eTour_upper hβ0 hβ (measurableSet_amb.diff hA) Set.sdiff_subset
    (a := β * volume.real (amb \ A) + (β * volume.real A - a) / 2) (by linarith)
  have h2 := (tendsto_eTour_sq hβ (by norm_num : (0 : ℝ) < 4) ⟨-2, -2⟩
    hamb_subset).eventually_const_lt
    (by linarith : β * 4 ^ 2 - (β * volume.real A - a) / 2 < β * 4 ^ 2)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with k hk1 hk2 hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 := Ex_le_add (tour_adm 0) (hG k hk).1 measurableSet_amb amb_subset volume_amb_ne_zero
    (16 * k ^ 2) (measurableSet_sq 4 ⟨-2, -2⟩) hA (measurableSet_amb.diff hA)
    (fun z hz => by
      by_cases hzA : z ∈ A
      · exact Or.inl hzA
      · exact Or.inr ⟨hamb_subset hz, hzA⟩)
  have h4 := div_le_div_of_nonneg_right h3 hk'.le
  rw [add_div] at h4
  unfold eTour at *
  rw [hv] at hk1
  linarith

/-- Cost of a part `D` of the sample of bounded distance `r` from the depot. -/
theorem eOpt_le_eTour {k : ℕ} (hk : 1 ≤ k) {D : Set ℂ} (hD : MeasurableSet D) (hDB : D ⊆ amb)
    {r : ℝ} (hr : 0 ≤ r) (hDr : ∀ z ∈ D, ‖z‖ ≤ r) :
    eOpt k D ≤ eTour k D + 2 * r * (k * volume.real D + 1) := by
  obtain ⟨K, hK, hG⟩ := exists_Growth_tour_opt
  have hp := unif_amb_prob (16 * k ^ 2)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hi := integrable_card hD (16 * k ^ 2)
  have i1 := integrable_restr (tour_adm 0) (hG k hk).1 hD measurableSet_amb amb_subset
    volume_amb_ne_zero (16 * k ^ 2)
  have i2 := integrable_restr (opt_adm 0 hk) (hG k hk).2 hD measurableSet_amb amb_subset
    volume_amb_ne_zero (16 * k ^ 2)
  have i3 : Integrable (fun V : Fin (16 * k ^ 2) → ℂ =>
      2 * r * (((restr V D).card : ℝ) / k + 1)) (unif amb (16 * k ^ 2)) :=
    ((hi.div_const _).add (integrable_const _)).const_mul _
  have h1 := integral_mono i2 (i1.add i3) fun V =>
    opt_le_tour_add hk hr (restr V D) fun z hz => hDr z (mem_restr hz)
  simp only [Pi.add_apply] at h1
  rw [integral_add i1 i3, integral_const_mul, integral_add (hi.div_const _) (integrable_const _),
    integral_div, integral_card hD hDB, integral_const, probReal_univ, one_smul] at h1
  have h2 : (k : ℝ) ^ 2 * volume.real D / k = k * volume.real D := by field_simp
  rw [h2] at h1
  exact h1

theorem integrableOn_cost {β : ℝ} {A : Set ℂ} (hAB : A ⊆ amb) :
    IntegrableOn (fun z : ℂ => β + 2 * ‖z‖) A := by
  have h1 : IntegrableOn (fun z : ℂ => β + 2 * ‖z‖) (Metric.closedBall 0 4) :=
    (continuous_const.add (continuous_const.mul continuous_norm)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 4)
  exact h1.mono_set (hAB.trans amb_subset)

/-- The limit cost of a cell, compared with the integral of `β + 2‖z‖`. -/
theorem cell_cost_le {β : ℝ} {N : ℕ} (p : ℕ × ℕ) {A : Set ℂ} (hA : MeasurableSet A)
    (hAB : A ⊆ amb) {r : ℝ} (hr : r = ‖(⟨-2 + (p.1 : ℝ) / N, -2 + (p.2 : ℝ) / N⟩ : ℂ)‖ + 2 / N) :
    β * volume.real (A ∩ cell N p) + 2 * r * volume.real (A ∩ cell N p) ≤
      (∫ z in A ∩ cell N p, (β + 2 * ‖z‖)) + 8 / N * volume.real (A ∩ cell N p) := by
  have hm : MeasurableSet (A ∩ cell N p) := hA.inter (measurableSet_sq _ _)
  have ht : volume (A ∩ cell N p) ≠ ⊤ := ne_top_of_le_ne_top volume_amb_ne_top
    (measure_mono (Set.inter_subset_left.trans hAB))
  have h1 := setIntegral_mono_on (f := fun _ : ℂ => β + 2 * r - 8 / N)
    (integrableOn_const ht) (integrableOn_cost (Set.inter_subset_left.trans hAB)) hm
    (g := fun z : ℂ => β + 2 * ‖z‖) (fun z hz => by
      have h2 := dist_corner_le hz.2
      rw [dist_eq_norm] at h2
      have h3 := norm_sub_norm_le (⟨-2 + (p.1 : ℝ) / N, -2 + (p.2 : ℝ) / N⟩ : ℂ) z
      rw [norm_sub_rev] at h3
      have h4 : (8 : ℝ) / N = 2 * (2 / N) + 2 * (2 / N) := by ring
      rw [h4]
      linarith)
  rw [setIntegral_const, smul_eq_mul] at h1
  linarith

/-- Summation of the cell costs. -/
theorem sum_cell_cost_le {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) {A : Set ℂ}
    (hA : MeasurableSet A) (hAB : A ⊆ amb) :
    ∑ p ∈ cells N, (β * volume.real (A ∩ cell N p) +
      2 * (‖(⟨-2 + (p.1 : ℝ) / N, -2 + (p.2 : ℝ) / N⟩ : ℂ)‖ + 2 / N) *
        volume.real (A ∩ cell N p)) ≤ (∫ z in A, (β + 2 * ‖z‖)) + 128 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine (Finset.sum_le_sum fun p _ => cell_cost_le p hA hAB rfl).trans ?_
  have hm : ∀ p ∈ cells N, MeasurableSet (A ∩ cell N p) := fun p _ =>
    hA.inter (measurableSet_sq _ _)
  have hd : Set.PairwiseDisjoint (↑(cells N)) fun p => A ∩ cell N p := fun p _ q _ hpq =>
    (cell_disjoint hN hpq).mono Set.inter_subset_right Set.inter_subset_right
  have hs : ⋃ p ∈ cells N, A ∩ cell N p ⊆ A := Set.iUnion₂_subset fun p _ => Set.inter_subset_left
  have ht : ∀ p ∈ cells N, volume (A ∩ cell N p) ≠ ⊤ := fun p _ =>
    ne_top_of_le_ne_top volume_amb_ne_top (measure_mono (Set.inter_subset_left.trans hAB))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← measureReal_biUnion_finset hd hm ht,
    ← integral_biUnion_finset (cells N) hm hd
      fun p _ => integrableOn_cost (Set.inter_subset_left.trans hAB)]
  have h1 : ∫ z in ⋃ p ∈ cells N, A ∩ cell N p, (β + 2 * ‖z‖) ≤ ∫ z in A, (β + 2 * ‖z‖) :=
    setIntegral_mono_set (integrableOn_cost hAB)
      (Eventually.of_forall fun z => by
        have := norm_nonneg z
        simp only [Pi.zero_apply]
        positivity) (Eventually.of_forall hs)
  have h2 : volume.real (⋃ p ∈ cells N, A ∩ cell N p) ≤ 16 := by
    rw [← volume_real_amb]
    exact measureReal_mono (hs.trans hAB) volume_amb_ne_top
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 / N)
  have h4 : (8 : ℝ) / N * 16 = 128 / N := by ring
  linarith

end BHHAux

open BHHAux

theorem exists_isBeta : ∃ β : ℝ, IsBeta β := by
  obtain ⟨β, hβ⟩ := exists_tau_limit
  have h := limit_ge hβ
  exact ⟨β, h, fun A hA hAB => tendsto_eTour (by linarith) hβ hA hAB⟩

theorem eOpt_upper {β : ℝ} (hβ : IsBeta β) {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, eOpt k A ≤ k * ((∫ z in A, (β + 2 * ‖z‖)) + ε) := by
  obtain ⟨K, hK, hG⟩ := exists_Growth_tour_opt
  have hβ0 : 0 ≤ β := by linarith [hβ.1]
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (128 / (ε / 3)))
  have hN1 : 1 ≤ N := by
    have := (le_max_left _ _).trans_lt hN
    exact_mod_cast this.le
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNε : 128 / (N : ℝ) < ε / 3 := by
    have := (le_max_right _ _).trans_lt hN
    rwa [div_lt_comm₀ hN' (by positivity)]
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ K * (δ + δ ^ 2) < ε / 3 := by
    have h1 : Tendsto (fun δ : ℝ => K * (δ + δ ^ 2)) (𝓝[>] 0) (𝓝 (K * (0 + 0 ^ 2))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually_lt_const (by simpa using hε :
      K * (0 + 0 ^ 2) < ε / 3)).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ × ℕ → ℝ, ∀ p, r p =
      ‖(⟨-2 + (p.1 : ℝ) / N, -2 + (p.2 : ℝ) / N⟩ : ℂ)‖ + 2 / N := ⟨_, fun _ => rfl⟩
  have hr0 : ∀ p, 0 ≤ r p := fun p => by rw [hr]; positivity
  have hm : ∀ p : ℕ × ℕ, MeasurableSet (A ∩ cell N p) := fun p =>
    hA.inter (measurableSet_sq _ _)
  have hsub : ∀ p : ℕ × ℕ, A ∩ cell N p ⊆ amb := fun p => Set.inter_subset_left.trans hAB
  have h1 : Tendsto (fun k : ℕ => ∑ p ∈ cells N, (eTour k (A ∩ cell N p) / k +
      (2 * r p * volume.real (A ∩ cell N p) + 2 * r p / k)) + (K * (δ + δ ^ 2) + K / k)) atTop
      (𝓝 (∑ p ∈ cells N, (β * volume.real (A ∩ cell N p) +
        (2 * r p * volume.real (A ∩ cell N p) + 0)) + (K * (δ + δ ^ 2) + 0))) :=
    (tendsto_finsetSum _ fun p _ => (hβ.2 _ (hm p) (hsub p)).add
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _))).add
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat K))
  have h2 := sum_cell_cost_le hβ0 hN1 hA hAB
  simp only [← hr] at h2
  simp only [add_zero] at h1
  filter_upwards [h1.eventually_lt_const (by linarith :
    _ < (∫ z in A, (β + 2 * ‖z‖)) + ε), eventually_ge_atTop 1] with k hk hk1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [mul_comm, ← div_le_iff₀ hk']
  refine le_trans ?_ hk.le
  have hmH : MeasurableSet (A \ hamb) := hA.diff (measurableSet_sq _ _)
  have h3 := Ex_le_add (opt_adm 0 hk1) (hG k hk1).2 measurableSet_amb amb_subset
    volume_amb_ne_zero (16 * k ^ 2) hA (Finset.measurableSet_biUnion (cells N) fun p _ => hm p) hmH
    (fun z hz => by
      by_cases hzH : z ∈ hamb
      · obtain ⟨p, hp, hzp⟩ := exists_mem_cell hN1 hzH
        exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hp) ⟨hz, hzp⟩)
      · exact Or.inr ⟨hz, hzH⟩)
  have h4 := Ex_le_sum (opt_adm 0 hk1) (hG k hk1).2 measurableSet_amb amb_subset
    volume_amb_ne_zero (16 * k ^ 2) (cells N)
    (Finset.measurableSet_biUnion (cells N) fun p _ => hm p) (fun p _ => hm p)
    (fun z hz => by
      obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 hz
      exact ⟨p, hp, hzp⟩)
  have h5 := Ex_small hK.le hk1 (opt_adm 0 hk1) (hG k hk1).2 hmH (Set.sdiff_subset.trans hAB) hδ0
    (by
      have h6 : volume.real (A \ hamb) ≤ volume.real (amb \ hamb) :=
        measureReal_mono (Set.sdiff_subset_sdiff_left hAB)
          (ne_top_of_le_ne_top volume_amb_ne_top (measure_mono Set.sdiff_subset))
      rw [volume_real_amb_sdiff] at h6
      exact h6.trans (by positivity))
  have h6 : ∀ p ∈ cells N, Ex amb (16 * k ^ 2) (opt 0 k) (A ∩ cell N p) ≤
      (eTour k (A ∩ cell N p) / k +
        (2 * r p * volume.real (A ∩ cell N p) + 2 * r p / k)) * k := by
    intro p _
    refine (eOpt_le_eTour hk1 (hm p) (hsub p) (hr0 p) fun z hz => ?_).trans (le_of_eq ?_)
    · have h7 := dist_corner_le hz.2
      rw [dist_eq_norm] at h7
      have h8 := norm_sub_norm_le z (⟨-2 + (p.1 : ℝ) / N, -2 + (p.2 : ℝ) / N⟩ : ℂ)
      rw [hr]
      linarith
    · field_simp
  have h7 := Finset.sum_le_sum h6
  rw [← Finset.sum_mul] at h7
  rw [div_le_iff₀ hk', add_mul _ _ (k : ℝ), add_mul _ _ (k : ℝ), div_mul_cancel₀ _ hk'.ne']
  unfold eOpt
  linarith

theorem eOpt_lower {β : ℝ} (hβ : IsBeta β) {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, k * (β * volume.real A - ε) ≤ eOpt k A := by
  obtain ⟨K, hK, hG⟩ := exists_Growth_tour_opt
  filter_upwards [(hβ.2 A hA hAB).eventually_const_lt (sub_lt_self _ hε),
    eventually_ge_atTop 1] with k hk hk1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [lt_div_iff₀ hk', mul_comm] at hk
  refine hk.le.trans ?_
  exact integral_mono
    (integrable_restr (tour_adm 0) (hG k hk1).1 hA measurableSet_amb amb_subset
      volume_amb_ne_zero (16 * k ^ 2))
    (integrable_restr (opt_adm 0 hk1) (hG k hk1).2 hA measurableSet_amb amb_subset
      volume_amb_ne_zero (16 * k ^ 2))
    fun V => tour_le_opt 0 hk1 (restr V A)

end AngularPartitionConjectureCounterexample
