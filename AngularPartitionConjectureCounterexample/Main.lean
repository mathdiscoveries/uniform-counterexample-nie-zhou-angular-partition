/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Core
public import AngularPartitionConjectureCounterexample.Sweep
public import AngularPartitionConjectureCounterexample.Main.Local

/-! # The sweep heuristic loses a constant factor near the square -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem sweep_loses_near_square :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ Λ : Finset ℝ, (∀ l ∈ Λ, 0 < l) ∧ ∃ k₀ : ℕ,
      ∀ O : ℂ, Metric.infDist O unitSquare ≤ ρ → ∃ L : ℕ → ℝ, (∀ k ≥ k₀, L k ∈ Λ) ∧
        (∀ k ≥ k₀, k ≤ ⌊L k ^ 2 * (k : ℝ) ^ 2⌋₊) ∧
        ∀ M : ℕ → ℕ, (∀ k, 1 ≤ M k) → Tendsto (fun k => (M k : ℝ) / k) atTop (𝓝 0) →
          Tendsto (fun k : ℕ => sampleLaw ⌊L k ^ 2 * (k : ℝ) ^ 2⌋₊
            {V | sweepCost O k (M k) V < (1 + γ) * opt O k (customers V)}) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, ρ, hρ, Λ, hΛ, k₀, h⟩ := MainAux.sweep_loses_strong
  refine ⟨γ, hγ, ρ, hρ, Λ, hΛ, k₀, fun O hO => ?_⟩
  obtain ⟨L, h1, h2, h3⟩ := h O hO
  refine ⟨L, h1, h2, fun M hM hM0 => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h3 M hM hM0)
    (fun _ => zero_le) fun k => measure_mono fun V hV => ?_
  rw [Set.mem_ofPred_eq] at hV ⊢
  exact hV.le

theorem not_nieZhouConjecture_near_square :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ O : ℂ, Metric.infDist O unitSquare ≤ ρ → ¬ NieZhouConjecture O := by
  obtain ⟨γ, hγ, ρ, hρ, Λ, _, k₀, h⟩ := MainAux.sweep_loses_strong
  refine ⟨ρ, hρ, fun O hO hconj => ?_⟩
  obtain ⟨L, -, hL, hprob⟩ := h O hO
  obtain ⟨M, hM, hc⟩ := hconj γ hγ
  have hT := hprob (fun _ => M) (fun _ => hM) (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  have hhalf : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hT _ hhalf)
  set J' : ℕ := max J (max k₀ 1) with hJ'
  have hJ1 : J ≤ J' := le_max_left _ _
  have hJ2 : k₀ ≤ J' := (le_max_left _ _).trans (le_max_right _ _)
  have hJ3 : 1 ≤ J' := (le_max_right _ _).trans (le_max_right _ _)
  -- the probability along `n = ⌊L j ^ 2 * j ^ 2⌋`
  have key : ∀ m j : ℕ, J' ≤ j → ⌊L j ^ 2 * (j : ℝ) ^ 2⌋₊ = m →
      sampleLaw m {V | sweepCost O j M V ≤ (1 + γ) * opt O j (customers V)} ≤ 1 / 2 := by
    rintro _ j hj rfl
    exact hJ j (hJ1.trans hj)
  have hκ : ∀ m : ℕ, ∃ κ : ℕ, (1 ≤ m → 1 ≤ κ ∧ κ ≤ m) ∧
      ((∃ j, J' ≤ j ∧ ⌊L j ^ 2 * (j : ℝ) ^ 2⌋₊ = m) →
        J' ≤ κ ∧ ⌊L κ ^ 2 * (κ : ℝ) ^ 2⌋₊ = m) := by
    intro m
    by_cases hm : ∃ j, J' ≤ j ∧ ⌊L j ^ 2 * (j : ℝ) ^ 2⌋₊ = m
    · obtain ⟨j, hj, hjm⟩ := hm
      exact ⟨j, fun _ => ⟨hJ3.trans hj, (hL j (hJ2.trans hj)).trans_eq hjm⟩, fun _ => ⟨hj, hjm⟩⟩
    · exact ⟨1, fun h1 => ⟨le_rfl, h1⟩, fun h1 => absurd h1 hm⟩
  choose κ hκ1 hκ2 using hκ
  have hlt : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [one_div]; exact ENNReal.one_half_lt_one
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 ((hc κ hκ1).eventually_const_lt hlt)
  have hj : J' ≤ max J' m₀ := le_max_left _ _
  have hm := (le_max_right J' m₀).trans (hL _ (hJ2.trans hj))
  obtain ⟨h1, h2⟩ := hκ2 _ ⟨max J' m₀, hj, rfl⟩
  exact absurd (hm₀ _ hm) (not_lt.2 (key _ _ h1 h2))


end AngularPartitionConjectureCounterexample
