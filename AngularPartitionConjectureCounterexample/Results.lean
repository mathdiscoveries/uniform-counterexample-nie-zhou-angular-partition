/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Main

/-! # Compared theorems -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology

theorem isProbabilityMeasure_sampleLaw (n : ℕ) : IsProbabilityMeasure (sampleLaw n) := by
  have h : volume unitSquare = 1 := by
    have e : unitSquare = Complex.measurableEquivRealProd ⁻¹'
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext z
      simp [unitSquare, Complex.measurableEquivRealProd_apply]
      tauto
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have : IsProbabilityMeasure (volume.restrict unitSquare) :=
    ⟨by rw [Measure.restrict_apply_univ, h]⟩
  unfold sampleLaw
  infer_instance

theorem tendsto_one_of_compl_zero {n : ℕ → ℕ} {E F : ∀ k, Set (Fin (n k) → ℂ)}
    (hF : Tendsto (fun k => sampleLaw (n k) (F k)) atTop (𝓝 0))
    (h : ∀ k, (E k)ᶜ ⊆ F k) : Tendsto (fun k => sampleLaw (n k) (E k)) atTop (𝓝 1) := by
  have hp : ∀ m, IsProbabilityMeasure (sampleLaw m) := isProbabilityMeasure_sampleLaw
  have lower : ∀ k, 1 - sampleLaw (n k) (F k) ≤ sampleLaw (n k) (E k) := fun k => by
    have := hp (n k)
    rw [tsub_le_iff_right]
    calc (1 : ENNReal) = sampleLaw (n k) Set.univ := measure_univ.symm
      _ ≤ sampleLaw (n k) (E k ∪ F k) := measure_mono fun V _ => by
          by_cases hV : V ∈ E k
          · exact Or.inl hV
          · exact Or.inr (h k hV)
      _ ≤ _ := measure_union_le _ _
  have hlim : Tendsto (fun k => 1 - sampleLaw (n k) (F k)) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hF (Or.inl ENNReal.one_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds lower
    fun k => by have := hp (n k); exact prob_le_one

/-- The target theorem. There are constants `γ, ρ > 0`, a finite set `Λ` of positive scales and
`k₀` such that for every depot `O` within distance `ρ` of the unit square there are deterministic
scales `L k ∈ Λ` (`k ≥ k₀`), chosen before the block parameters, for which with
`n_k = ⌊(L k)² k²⌋` uniform customers and any `M k ≥ 1` with `M k / k → 0`, the sweep with exactly
solved blocks costs at least `(1 + γ) OPT` with probability tending to one. In particular
Conjecture 2 fails for each such depot. -/
theorem uniform_gap_near_unitSquare :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ Λ : Finset ℝ, (∀ l ∈ Λ, 0 < l) ∧ ∃ k₀ : ℕ,
      ∀ O : ℂ, Metric.infDist O unitSquare ≤ ρ →
        ¬ NieZhouConjecture O ∧
        ∃ L : ℕ → ℝ, (∀ k ≥ k₀, L k ∈ Λ) ∧
          ∀ M : ℕ → ℕ, (∀ k, 1 ≤ M k) → Tendsto (fun k => (M k : ℝ) / k) atTop (𝓝 0) →
            Tendsto (fun k : ℕ => sampleLaw ⌊L k ^ 2 * (k : ℝ) ^ 2⌋₊
              {V | (1 + γ) * opt O k (customers V) ≤ sweepCost O k (M k) V}) atTop (𝓝 1) := by
  obtain ⟨γ, hγ, ρ, hρ, Λ, hΛ, k₀, h⟩ := sweep_loses_near_square
  obtain ⟨ρ', hρ', h'⟩ := not_nieZhouConjecture_near_square
  refine ⟨γ, hγ, min ρ ρ', lt_min hρ hρ', Λ, hΛ, k₀, fun O hO => ⟨h' O (hO.trans (min_le_right _ _)), ?_⟩⟩
  obtain ⟨L, hL, -, H⟩ := h O (hO.trans (min_le_left _ _))
  exact ⟨L, hL, fun M hM hMk =>
    tendsto_one_of_compl_zero (H M hM hMk) fun k V hV => by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hV
      exact hV⟩

/-- The same loss for every feasible output of Algorithm 1: any feasible plan for each block, not
necessarily optimal, has total length at least `(1 + γ) OPT` with probability tending to one. -/
theorem uniform_gap_feasible_outputs :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ Λ : Finset ℝ, (∀ l ∈ Λ, 0 < l) ∧ ∃ k₀ : ℕ,
      ∀ O : ℂ, Metric.infDist O unitSquare ≤ ρ →
        ∃ L : ℕ → ℝ, (∀ k ≥ k₀, L k ∈ Λ) ∧
          ∀ M : ℕ → ℕ, (∀ k, 1 ≤ M k) → Tendsto (fun k => (M k : ℝ) / k) atTop (𝓝 0) →
            Tendsto (fun k : ℕ => sampleLaw ⌊L k ^ 2 * (k : ℝ) ^ 2⌋₊
              {V | ∀ Rs : List (List (List ℂ)),
                List.Forall₂ (fun b R => IsPlan k (b.map V : List ℂ) R)
                  (sweepBlocks O k (M k) V) Rs →
                (1 + γ) * opt O k (customers V) ≤ (Rs.map (planCost O)).sum}) atTop (𝓝 1) := by
  obtain ⟨γ, hγ, ρ, hρ, Λ, hΛ, k₀, h⟩ := sweep_loses_near_square
  refine ⟨γ, hγ, ρ, hρ, Λ, hΛ, k₀, fun O hO => ?_⟩
  obtain ⟨L, hL, -, H⟩ := h O hO
  refine ⟨L, hL, fun M hM hMk => tendsto_one_of_compl_zero (H M hM hMk) fun k V hV => ?_⟩
  by_contra hc
  rw [Set.mem_ofPred_eq, not_lt] at hc
  exact hV fun Rs hRs => hc.trans (sweepCost_le_of_blockwise hRs)

/-- Conjecture 2 of Nie and Zhou is false for every depot in a closed neighbourhood of the unit
square, including depots at positive distance outside it. -/
theorem nieZhouConjecture_fails_near_unitSquare :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ O : ℂ, Metric.infDist O unitSquare ≤ ρ → ¬ NieZhouConjecture O :=
  not_nieZhouConjecture_near_square

end AngularPartitionConjectureCounterexample
