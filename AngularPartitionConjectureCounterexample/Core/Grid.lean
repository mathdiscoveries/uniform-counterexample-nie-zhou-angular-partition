/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic
public import AngularPartitionConjectureCounterexample.Core.Expect
public import Mathlib.MeasureTheory.Function.Floor

/-! # The geometric grid of radii -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology

/-- Ratio of the grid. -/
noncomputable def lam (t : ℝ) (M : ℕ) : ℝ := (1 + t) ^ (1 / (M : ℝ))

theorem one_lt_lam {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) : 1 < lam t M :=
  Real.one_lt_rpow (by linarith) (by positivity)

theorem lam_pow_M {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) : lam t M ^ M = 1 + t := by
  unfold lam
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div,
    inv_mul_cancel₀ (by positivity), Real.rpow_one]

theorem lam_le {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) : lam t M ≤ 1 + t / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := one_add_mul_le_pow (a := t / M) (by have : 0 < t / M := by positivity
                                                 linarith) M
  have h2 : (M : ℝ) * (t / M) = t := by field_simp
  rw [h2, ← lam_pow_M ht hM] at h1
  exact le_of_pow_le_pow_left₀ hM.ne' (by positivity) h1

theorem rad_eq {t : ℝ} {M : ℕ} (ht : 0 < t) (_hM : 0 < M) (j : ℕ) :
    rad t M j = mu (1 / 2) / lam t M ^ j := by
  have h : (1 + t) ^ (-(j : ℝ) / M) = (lam t M ^ j)⁻¹ := by
    unfold lam
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg (by linarith)]
    congr 1
    ring
  rw [rad, h]
  exact (div_eq_mul_inv _ _).symm

theorem rad_pos {t : ℝ} {M : ℕ} (ht : 0 < t) (j : ℕ) : 0 < rad t M j :=
  mul_pos (mu_pos _) (Real.rpow_pos_of_pos (by linarith) _)

theorem rad_add {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) (j n : ℕ) :
    rad t M (j + n) = rad t M j / lam t M ^ n := by
  rw [rad_eq ht hM, rad_eq ht hM, pow_add, div_div]

theorem rad_add_M {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) (j : ℕ) :
    rad t M (j + M) = rad t M j / (1 + t) := by rw [rad_add ht hM, lam_pow_M ht hM]

theorem rad_anti {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) {i j : ℕ} (h : i ≤ j) :
    rad t M j ≤ rad t M i := by
  have h1 := one_lt_lam ht hM
  rw [rad_eq ht hM, rad_eq ht hM]
  exact div_le_div_of_nonneg_left (mu_pos _).le (by positivity) (pow_le_pow_right₀ h1.le h)

theorem one_le_mu (m : ℝ) : 1 ≤ mu m := by
  unfold mu; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg m])

theorem mu_half_le : mu (1 / 2) ≤ 9 / 8 := by
  unfold mu; rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem mu_le_half {m : ℝ} (h0 : 0 ≤ m) (h : m ≤ 1 / 2) : mu m ≤ mu (1 / 2) := by
  unfold mu; exact Real.sqrt_le_sqrt (by nlinarith)

theorem rad_le {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) (j : ℕ) : rad t M j ≤ 9 / 8 := by
  refine le_trans ?_ mu_half_le
  rw [rad_eq ht hM]
  exact div_le_self (mu_pos _).le (one_le_pow₀ (one_lt_lam ht hM).le)

theorem pow_lam_le {t : ℝ} {M : ℕ} (ht : 0 < t) (ht1 : t ≤ 1) (hM : 0 < M) {n : ℕ} {c : ℝ}
    (h : lam t M ^ n ≤ c) : (n : ℝ) * t ≤ 2 * M * (c - 1) := by
  have h1 := one_lt_lam ht hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : 0 < c := lt_of_lt_of_le (by positivity) h
  have h2 : (1 + t) ^ n ≤ c ^ M := by
    rw [← lam_pow_M ht hM, ← pow_mul, mul_comm M n, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h M
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h3
  have h4 := Real.log_le_sub_one_of_pos hc
  have h5 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
  have h6 : t / 2 ≤ 1 - (1 + t)⁻¹ := by
    have : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_left ht.le (by linarith) (by linarith)
  have h7 : (n : ℝ) * (t / 2) ≤ n * Real.log (1 + t) :=
    mul_le_mul_of_nonneg_left (h6.trans h5) (Nat.cast_nonneg n)
  have h8 := mul_le_mul_of_nonneg_left h4 hM'.le
  linarith

theorem mul_lam_sub_one_le {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) (n : ℕ) :
    (n : ℝ) * (lam t M - 1) ≤ lam t M ^ n - 1 := by
  have h1 := one_lt_lam ht hM
  have := one_add_mul_sub_le_pow (a := lam t M) (by linarith) n
  linarith

theorem one_sub_inv_pow_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 - (x ^ n)⁻¹ ≤ n * (x - 1) := by
  have h0 : 0 < x := by linarith
  have h := one_add_mul_le_pow (a := x⁻¹ - 1) (by have := inv_pos.2 h0; linarith) n
  have h2 : 1 - x⁻¹ ≤ x - 1 := by
    have : 1 - x⁻¹ = (x - 1) / x := by field_simp
    rw [this]
    exact div_le_self (by linarith) hx
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
  rw [show 1 + (x⁻¹ - 1) = x⁻¹ by ring, inv_pow] at h
  linarith

/-- The scales of the triangles. -/
noncomputable def scl (t : ℝ) (M h : ℕ) : ℝ := (lam t M ^ h)⁻¹

theorem scl_pos {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) (h : ℕ) : 0 < scl t M h := by
  have := one_lt_lam ht hM
  unfold scl; positivity

theorem scl_le_one {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) (h : ℕ) : scl t M h ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (one_lt_lam ht hM).le)

/-- Number of grid steps from slope `m` to slope `1/2`. -/
noncomputable def idx (t : ℝ) (M : ℕ) (m : ℝ) : ℕ :=
  ⌊Real.log (mu (1 / 2) / mu m) / Real.log (lam t M)⌋₊

theorem idx_spec {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) {m : ℝ} (h0 : 0 ≤ m)
    (h : m ≤ 1 / 2) : lam t M ^ idx t M m ≤ mu (1 / 2) / mu m ∧
      mu (1 / 2) / mu m < lam t M ^ (idx t M m + 1) := by
  have h1 := one_lt_lam ht hM
  have hl := Real.log_pos h1
  have hq : 1 ≤ mu (1 / 2) / mu m := (one_le_div (mu_pos m)).2 (mu_le_half h0 h)
  have hq0 : 0 < mu (1 / 2) / mu m := by linarith
  have h2 : 0 ≤ Real.log (mu (1 / 2) / mu m) / Real.log (lam t M) :=
    div_nonneg (Real.log_nonneg hq) hl.le
  have h3 := Nat.floor_le h2
  have h4 := Nat.lt_floor_add_one (Real.log (mu (1 / 2) / mu m) / Real.log (lam t M))
  rw [le_div_iff₀ hl] at h3
  rw [div_lt_iff₀ hl] at h4
  constructor
  · rw [← Real.log_le_log_iff (by positivity) hq0, Real.log_pow]
    exact h3
  · rw [← Real.log_lt_log_iff hq0 (by positivity), Real.log_pow]
    push_cast
    exact h4

theorem scl_mu_le {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) {m : ℝ} (h0 : 0 ≤ m)
    (h : m ≤ 1 / 2) (n : ℕ) : scl t M n * mu m ≤ rad t M (n + idx t M m) := by
  have h1 := one_lt_lam ht hM
  have h2 := (idx_spec ht hM h0 h).1
  rw [le_div_iff₀ (mu_pos m)] at h2
  rw [rad_eq ht hM, pow_add, scl, le_div_iff₀ (by positivity)]
  have : (lam t M ^ n)⁻¹ * mu m * (lam t M ^ n * lam t M ^ idx t M m) =
    lam t M ^ idx t M m * mu m := by field_simp
  rwa [this]

theorem rad_lt_scl_mu {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) {m : ℝ} (h0 : 0 ≤ m)
    (h : m ≤ 1 / 2) (n : ℕ) : rad t M (n + idx t M m + 1) < scl t M n * mu m := by
  have h1 := one_lt_lam ht hM
  have h2 := (idx_spec ht hM h0 h).2
  rw [div_lt_iff₀ (mu_pos m)] at h2
  rw [rad_eq ht hM, add_assoc, pow_add, scl, div_lt_iff₀ (by positivity)]
  have : (lam t M ^ n)⁻¹ * mu m * (lam t M ^ n * lam t M ^ (idx t M m + 1)) =
    lam t M ^ (idx t M m + 1) * mu m := by field_simp
  rwa [this]

theorem idx_mul_le {t : ℝ} {M : ℕ} (ht : 0 < t) (ht1 : t ≤ 1) (hM : 0 < M) {m : ℝ} (h0 : 0 ≤ m)
    (h : m ≤ 1 / 2) : (idx t M m : ℝ) * t ≤ 2 * M := by
  have h1 : lam t M ^ idx t M m ≤ 2 := by
    refine (idx_spec ht hM h0 h).1.trans ((div_le_self (mu_pos _).le (one_le_mu m)).trans ?_)
    linarith [mu_half_le]
  have := pow_lam_le ht ht1 hM h1
  linarith

theorem measurable_mu : Measurable mu := by unfold mu; fun_prop

theorem continuous_mu : Continuous mu := by unfold mu; fun_prop

theorem measurable_idx (t : ℝ) (M : ℕ) : Measurable (idx t M) := by
  unfold idx
  exact Nat.measurable_floor.comp
    ((Real.measurable_log.comp (measurable_mu.const_div _)).div_const _)

/-- Away from a countable set of slopes the index is locally constant. -/
theorem idx_locally_const {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) :
    ∃ s : Set ℝ, s.Countable ∧ ∀ m, 0 < m → m ∉ s → ∀ᶠ x in 𝓝 m, idx t M x = idx t M m := by
  set b : ℝ → ℝ := fun m => Real.log (mu (1 / 2) / mu m) / Real.log (lam t M) with hb
  have hl := Real.log_pos (one_lt_lam ht hM)
  refine ⟨{m | 0 < m ∧ b m ∈ Set.range ((↑) : ℤ → ℝ)}, ?_, ?_⟩
  · refine Set.MapsTo.countable_of_injOn (f := b) (t := Set.range ((↑) : ℤ → ℝ))
      (fun m hm => hm.2) ?_ (Set.countable_range _)
    intro x hx y hy hxy
    have h1 : Real.log (mu (1 / 2) / mu x) = Real.log (mu (1 / 2) / mu y) :=
      (div_left_inj' hl.ne').1 hxy
    have h2 := Real.log_injOn_pos (Set.mem_Ioi.2 (div_pos (mu_pos _) (mu_pos x)))
      (Set.mem_Ioi.2 (div_pos (mu_pos _) (mu_pos y))) h1
    have h3 : mu x = mu y := by
      have hx' := mu_pos x
      have hy' := mu_pos y
      have hh := mu_pos (1 / 2)
      field_simp at h2
      exact h2.symm
    have h4 : x ^ 2 = y ^ 2 := by
      have := congrArg (· ^ 2) h3
      simp only [mu_sq] at this
      linarith
    exact (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).1 h4
  · intro m hm hms
    have hbm : ∀ n : ℤ, (n : ℝ) ≠ b m := fun n hn => hms ⟨hm, n, hn⟩
    have hcont : ContinuousAt b m := by
      have h0 : ContinuousAt (fun x => mu (1 / 2) / mu x) m :=
        continuousAt_const.div continuous_mu.continuousAt (mu_pos m).ne'
      exact (h0.log (div_pos (mu_pos _) (mu_pos m)).ne').div_const _
    change ∀ᶠ x in 𝓝 m, ⌊b x⌋₊ = ⌊b m⌋₊
    rcases lt_or_ge (b m) 0 with h | h
    · filter_upwards [hcont.eventually_lt continuousAt_const h] with x hx
      rw [Nat.floor_of_nonpos hx.le, Nat.floor_of_nonpos h.le]
    · have h1 : (⌊b m⌋₊ : ℝ) < b m :=
        lt_of_le_of_ne (Nat.floor_le h) (by exact_mod_cast hbm (⌊b m⌋₊ : ℤ))
      have h2 := Nat.lt_floor_add_one (b m)
      filter_upwards [continuousAt_const.eventually_lt hcont h1,
        hcont.eventually_lt continuousAt_const h2] with x hx hx2
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hx.le)).2 ⟨hx.le, hx2⟩

end AngularPartitionConjectureCounterexample.CoreAux
