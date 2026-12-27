/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Core.PerIndex

/-! # Upper bound for the total change of the cost -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Summation of the estimates for all radius indices. -/
theorem sum_upper : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Θ χ w : ℝ → ℝ)
    (ρ b C₂ CE t u X As β L ε₁ H₀ e₀ e₁ : ℝ) (M J JJ k : ℕ) (T : ℕ → ℂ → ℂ),
    0 < ρ → ρ ≤ 1 → 0 ≤ b → 0 ≤ C₂ → 0 ≤ CE → 0 < t → t ≤ 1 / 2 → 0 < M → 0 < u → 0 ≤ As →
    0 ≤ β → 0 < L → 0 ≤ X → J ≤ JJ → 1 ≤ k →
    (∀ h < J, GoodT Θ χ ρ CE t (scl t M h) (T h)) → (∀ h < J, GoodV Θ χ ρ b C₂ (scl t M h)) →
    (∀ x ∈ cells t M J u, ∀ z : ℂ, 0 < z.re → z.re < wrad t M (cidx t M u x) →
      |z.im| ≤ u / wrad t M (cidx t M u x) ^ 2 * z.re →
      dir (cmid t M u x) * z ∈ tri (scl t M x.1)) →
    (∀ j < J, 0 ≤ X / 2 * w (rad t M j) ∧ X / 2 * w (rad t M j) ≤ L ∧
      |X / 2 * Bc w Θ (rad t M j)| ≤ L) →
    (∀ j < JJ, u / wrad t M j ^ 2 ≤ ε₁) → ε₁ ≤ 1 / 4 → ε₁ ≤ ρ / 4 →
    (∀ j < J, |u * cellSum t M J j (phiI Θ χ) u - X / 2 * w (rad t M j)| ≤ 2 * L * t ∧
      |u * cellSum t M J j (phiG Θ χ) u - X / 2 * Bc w Θ (rad t M j)| ≤ 2 * L * t) →
    (∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 → |phiI Θ χ m R| ≤ L ∧ |phiG Θ χ m R| ≤ L) →
    lam t M ^ 4 ≤ 2 → (∀ j < JJ, u * (cellsAt t M J u j).card ≤ rad t M j ^ 2 / 4) →
    (∀ j < JJ, eOpt k (wedge (wrad t M j) u) ≤ k * u * As) →
    (∀ j < JJ, eOpt k (wedge (wrad t M j) u ∩ {z | z.re ≤ 2 * (2 * ρ)}) ≤ k * ((β + 8) *
      volume.real (wedge (wrad t M j) u ∩ {z | z.re ≤ 2 * (2 * ρ)}) + ρ ^ 2 * u)) →
    1 ≤ k * u * ρ → L ≤ k * u * ρ → (∀ j, J ≤ j → rad t M j ≤ 2 * H₀) →
    C₀ * (L * H₀ ^ 2) * (As + 2) ≤ e₁ →
    C₀ * (2 * L * t) * (As + 2) + ((C₀ * L * As + C₀ * (CE * As)) * t
        + ρ * (2 + C₀ * (b * (32 * (β + 8) + 1) + 66 * b))
        + ε₁ * (C₀ * (2 * b / ρ + (CE + C₂) * As))) ≤ e₀ →
    (∀ x ∈ cells t M J u, cidx t M u x < JJ) →
    ∑ x ∈ cells t M J u, cellDiff T t M k u x ≤
      k * (X / 2 * ∑ j ∈ Finset.range J,
        (w (rad t M j) * (eOpt k (wedge (wrad t M j) u) / (k * u)
          - eOpt k (wedge (wrad t M (j + M)) u) / (k * u)) + 2 * t * Bp w Θ (rad t M j)))
      + t * k * (J * e₀ + (JJ - J : ℕ) * (e₁ + e₀)) := by
  obtain ⟨C₀, hC₀, hib⟩ := index_bound
  refine ⟨C₀, hC₀, fun Θ χ w ρ b C₂ CE t u X As β L ε₁ H₀ e₀ e₁ M J JJ k T hρ hρ1 hb hC₂ hCE ht
    ht2 hM hu hAs hβ hL hX hJ hk hT hV hcell hw hang hε hερ hsum hφ hl hcard heW heZ hk2 hk3 hradJ
    he₁ he₀ hidx => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hK : 0 ≤ C₀ * (2 * b / ρ + (CE + C₂) * As) := by positivity
  have hαρ : ∀ j < JJ, 4 * (u / wrad t M j ^ 2) * wrad t M j ≤ 2 * ρ := by
    intro j hj
    have h1 := hang j hj
    have h2 : wrad t M j ≤ 9 / 8 := rad_le ht hM _
    have h3 : 0 < wrad t M j := rad_pos ht _
    have h4 := mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans hερ) zero_le_four) h2 h3.le
      (by positivity : 0 ≤ 4 * (ρ / 4))
    linarith
  have herr : ∀ j < JJ, u / wrad t M j ^ 2 * (C₀ * (2 * b / ρ + (CE + C₂) * As)) ≤
      ε₁ * (C₀ * (2 * b / ρ + (CE + C₂) * As)) :=
    fun j hj => mul_le_mul_of_nonneg_right (hang j hj) hK
  have b1 : ∀ j ∈ Finset.range J, ∑ x ∈ cellsAt t M J u j, cellDiff T t M k u x ≤
      k * (X / 2 * (w (rad t M j) * (eOpt k (wedge (wrad t M j) u) / (k * u)
          - eOpt k (wedge (wrad t M (j + M)) u) / (k * u)) + 2 * t * Bp w Θ (rad t M j)))
        + t * k * e₀ := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have hj' : j < JJ := hj.trans_le hJ
    obtain ⟨w1, w2, w3⟩ := hw j hj
    have key := hib Θ χ ρ b C₂ CE t u (X / 2 * w (rad t M j)) (X / 2 * Bc w Θ (rad t M j))
      (2 * L * t) As β L M J j k T hρ hρ1 hb hC₂ hCE ht ht2 hM hu hAs hβ (by positivity) w1 w2 w3
      hk hT hV hcell ((hang j hj').trans hε) (hαρ j hj') (hsum j hj).1 (hsum j hj).2 hl
      (hcard j hj') (heW j hj') (heZ j hj') hk2 hk3
    have e3 : max (X / 2 * Bc w Θ (rad t M j)) (2 * (X / 2 * Bc w Θ (rad t M j))) =
        X / 2 * Bp w Θ (rad t M j) := by
      rw [Bp, mul_max_of_nonneg _ _ (by positivity : 0 ≤ X / 2)]
      congr 1
      ring
    rw [e3] at key
    refine key.trans ?_
    have e4 := mul_le_mul_of_nonneg_left (le_trans (add_le_add_right (add_le_add_right
      (herr j hj') _) _) he₀) (by positivity : 0 ≤ t * k)
    refine (add_le_add_right e4 _).trans (le_of_eq ?_)
    ring
  have b2 : ∀ j ∈ Finset.Ico J JJ, ∑ x ∈ cellsAt t M J u j, cellDiff T t M k u x ≤
      t * k * (e₁ + e₀) := by
    intro j hj
    obtain ⟨hj, hj'⟩ := Finset.mem_Ico.1 hj
    have hr := hradJ j hj
    have hr0 := rad_pos (M := M) ht j
    have hs : ∀ φ : ℝ → ℝ → ℝ, (∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 → |φ m R| ≤ L) →
        |u * cellSum t M J j φ u - 0| ≤ L * H₀ ^ 2 := by
      intro φ h
      rw [sub_zero, abs_mul, abs_of_pos hu]
      have h1 := mul_le_mul_of_nonneg_left (abs_cellSum_le h ht hM J j u) hu.le
      have h2 := mul_le_mul_of_nonneg_left (hcard j hj') hL.le
      have h3 : rad t M j ^ 2 / 4 ≤ H₀ ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hL.le
      linarith
    have key := hib Θ χ ρ b C₂ CE t u 0 0
      (L * H₀ ^ 2) As β L M J j k T hρ hρ1 hb hC₂ hCE ht ht2 hM hu hAs hβ (by positivity) le_rfl
      hL.le (by simpa using hL.le)
      hk hT hV hcell ((hang j hj').trans hε) (hαρ j hj')
      (hs _ fun m a b R c d => (hφ m a b R c d).1) (hs _ fun m a b R c d => (hφ m a b R c d).2) hl
      (hcard j hj') (heW j hj') (heZ j hj') hk2 hk3
    refine key.trans ?_
    have e0 : (0 : ℝ) ≤ C₀ * (2 * L * t) * (As + 2) := by positivity
    have e4 : C₀ * (L * H₀ ^ 2) * (As + 2) + ((C₀ * L * As + C₀ * (CE * As)) * t
        + ρ * (2 + C₀ * (b * (32 * (β + 8) + 1) + 66 * b))
        + u / wrad t M j ^ 2 * (C₀ * (2 * b / ρ + (CE + C₂) * As))) ≤ e₁ + e₀ := by
      have := herr j hj'
      linarith
    have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ t * k)
    simpa using e5
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range JJ) (g := cidx t M u)
    fun x hx => Finset.mem_range.2 (hidx x hx), ← Finset.sum_range_add_sum_Ico _ hJ]
  refine (add_le_add (Finset.sum_le_sum b1) (Finset.sum_le_sum b2)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico,
    nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end AngularPartitionConjectureCounterexample.CoreAux
