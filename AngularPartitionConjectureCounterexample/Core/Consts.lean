/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Core.Grid

/-! # Choice of the constants -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

theorem exists_small {b K c : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ x : ℝ, 0 < x ∧ x ≤ b ∧ x * K ≤ c := by
  refine ⟨min b (c / (K + 1)), lt_min hb (by positivity), min_le_left _ _, ?_⟩
  calc _ ≤ c / (K + 1) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK
    _ ≤ c / (K + 1) * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = c := div_mul_cancel₀ _ (by positivity)

theorem lam_bounds {t : ℝ} {M : ℕ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hM : 11 ≤ M) :
    lam t M ^ 2 ≤ 11 / 10 ∧ lam t M ^ 4 ≤ 2 ∧ lam t M ≤ 3 / 2 := by
  have hM0 : 0 < M := by omega
  have hM' : (11 : ℝ) ≤ M := by exact_mod_cast hM
  have hl := one_lt_lam ht hM0
  have h1 : lam t M ≤ 23 / 22 := by
    have h2 : t / M ≤ 1 / 22 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith [lam_le ht hM0]
  have h2 : lam t M ^ 2 ≤ 11 / 10 := by nlinarith
  refine ⟨h2, ?_, by linarith⟩
  have h3 : lam t M ^ 4 = lam t M ^ 2 * lam t M ^ 2 := by ring
  rw [h3]
  nlinarith [sq_nonneg (lam t M)]

/-- Number of scales down to `H₀`. -/
theorem exists_scales {t H₀ : ℝ} {M : ℕ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hM : 11 ≤ M)
    (hH : 0 < H₀) (hH1 : H₀ ≤ 1) :
    ∃ J : ℕ, t * J ≤ 2 * M / H₀ ∧ J * (lam t M - 1) ≤ 1 / H₀ ∧ (∀ h < J, H₀ ≤ scl t M h) ∧
      ∀ j, J ≤ j → rad t M j ≤ 2 * H₀ := by
  have hM0 : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hl := one_lt_lam ht hM0
  have hl0 : 0 < lam t M := by linarith
  obtain ⟨J, h1, h2⟩ := exists_nat_pow_near (one_le_one_div hH hH1) hl
  refine ⟨J, ?_, ?_, fun h hh => ?_, fun j hj => ?_⟩
  · have := pow_lam_le ht (by linarith) hM0 h1
    calc t * J = J * t := mul_comm _ _
      _ ≤ 2 * M * (1 / H₀ - 1) := this
      _ ≤ 2 * M * (1 / H₀) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · linarith [mul_lam_sub_one_le ht hM0 J]
  · have h3 := (pow_le_pow_right₀ hl.le hh.le).trans h1
    unfold scl
    rw [le_inv_comm₀ hH (by positivity), ← one_div]
    exact h3
  · refine (rad_anti ht hM0 hj).trans ?_
    rw [rad_eq ht hM0, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hH, pow_succ] at h2
    have h3 := (lam_bounds ht ht2 hM).2.2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ lam t M ^ J * H₀)
    linarith [mu_half_le]

/-- Number of radius indices. -/
theorem exists_indices {t : ℝ} {M : ℕ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hM : 11 ≤ M) :
    ∃ I : ℕ, M ≤ I ∧ t * I ≤ 3 * M ∧ ∀ m, 0 ≤ m → m ≤ 1 / 2 → idx t M m < I := by
  have hM0 : 0 < M := by omega
  have hM' : (11 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨⌊2 * M / t⌋₊ + 1, ?_, ?_, fun m h0 h => ?_⟩
  · refine Nat.le_succ_of_le (Nat.le_floor ?_)
    rw [le_div_iff₀ ht]
    nlinarith
  · have h1 := Nat.floor_le (by positivity : 0 ≤ 2 * M / t)
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    rw [mul_div_cancel₀ _ ht.ne'] at h2
    push_cast
    linarith
  · refine Nat.lt_succ_of_le (Nat.le_floor ?_)
    rw [le_div_iff₀ ht]
    exact idx_mul_le ht (by linarith) hM0 h0 h

/-- The two bounds for the total change of the cost are incompatible. -/
theorem final_num {k X δ₂ M S Q t J I H₀ e₀ e₁ η e : ℝ} (hk : 0 < k) (hX : 0 < X) (hδ₂ : 0 < δ₂)
    (hM : 0 < M) (he₀ : 0 < e₀) (he₁ : 0 < e₁)
    (h0 : e₀ * (2 / H₀ + 3) ≤ X * δ₂ / 16) (h1 : e₁ ≤ X * δ₂ / 48)
    (hJt : t * J ≤ 2 * M / H₀) (hIt : t * I ≤ 3 * M) (hη : J * η ≤ X * δ₂ * M / 16)
    (he : 2 * (J * e) ≤ X * δ₂ * M / 16) (hQ : Q ≤ -δ₂ * M)
    (hup : S ≤ k * (X / 2 * Q) + t * k * (J * e₀ + I * (e₁ + e₀)))
    (hlow : -(k * (J * (η + 2 * e))) ≤ S) : False := by
  have a1 := mul_le_mul_of_nonneg_right hJt he₀.le
  have a2 := mul_le_mul_of_nonneg_right hIt (by positivity : 0 ≤ e₁ + e₀)
  have a3 := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ X / 2)
  have a4 := mul_le_mul_of_nonneg_left h0 hM.le
  have a5 := mul_le_mul_of_nonneg_left h1 hM.le
  have a6 : 2 * M / H₀ * e₀ + 3 * M * e₀ = M * (e₀ * (2 / H₀ + 3)) := by ring
  have a7 : 0 < X * δ₂ * M := by positivity
  have a8 : 0 ≤ X / 2 * Q + (t * J * e₀ + t * I * (e₁ + e₀)) + J * (η + 2 * e) := by
    refine nonneg_of_mul_nonneg_right (a := k) ?_ hk
    linarith
  linarith

end AngularPartitionConjectureCounterexample.CoreAux
