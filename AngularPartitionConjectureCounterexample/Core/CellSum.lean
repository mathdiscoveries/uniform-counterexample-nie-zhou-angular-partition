/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Core.Limits

/-! # The coefficients of one radius index for small cells -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology

theorem cellDens_close {φ : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 → ∀ R', 0 ≤ R' → R' ≤ 2 →
      |psi φ m R - psi φ m R'| ≤ L * |R - R'|)
    (hz : ∀ m R, 1 ≤ R → psi φ m R = 0) {t : ℝ} {M J j : ℕ} (ht : 0 < t) (hM : 0 < M)
    (hj : j < J) {m : ℝ} (hm : 1 / 4 ≤ m) (hm2 : m ≤ 1 / 2) :
    |cellDens t M J j φ m - psi φ m (rad t M j)| ≤ 2 * L * (lam t M - 1) := by
  have hl := one_lt_lam ht hM
  have h0 : (0 : ℝ) ≤ m := by linarith
  have hr := rad_le ht hM j
  have hr0 := rad_pos (M := M) ht j
  rcases le_or_gt (idx t M m) j with hi | hi
  · have e : cellDens t M J j φ m = psi φ m (scl t M (j - idx t M m) * mu m) := by
      rw [psi_eq, cellDens, Finset.sum_eq_single (j - idx t M m)]
      · exact ite_eq_left (by omega)
      · intro h _ hne; exact ite_eq_right (by omega)
      · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
    have h1 := scl_mu_le ht hM h0 hm2 (j - idx t M m)
    have h2 := rad_lt_scl_mu ht hM h0 hm2 (j - idx t M m)
    rw [show j - idx t M m + idx t M m = j by omega] at h1 h2
    rw [rad_add ht hM j 1, pow_one, div_lt_iff₀ (by linarith)] at h2
    set Q := scl t M (j - idx t M m) * mu m with hQ
    have hQ0 : 0 < Q := mul_pos (scl_pos ht hM _) (mu_pos m)
    rw [e]
    refine (hlip m hm hm2 Q hQ0.le (by linarith) _ hr0.le (by linarith)).trans ?_
    rw [abs_of_nonpos (by linarith)]
    have : -(Q - rad t M j) ≤ 2 * (lam t M - 1) := by nlinarith
    nlinarith
  · have e : cellDens t M J j φ m = 0 := by
      refine Finset.sum_eq_zero fun h _ => ite_eq_right (by omega)
    have h1 := scl_mu_le ht hM h0 hm2 0
    have h2 : scl t M 0 = 1 := by simp [scl]
    rw [h2, one_mul, zero_add] at h1
    have h3 := rad_anti ht hM hi.le
    have h4 := one_le_mu m
    rw [e, hz m _ (by linarith)]
    simp only [sub_self, abs_zero]
    have : 0 ≤ lam t M - 1 := by linarith
    positivity

theorem intervalIntegrable_cellDens {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 → |φ m R| ≤ L) {t : ℝ} {M : ℕ}
    (ht : 0 < t) (hM : 0 < M) (J j : ℕ) :
    IntervalIntegrable (cellDens t M J j φ) volume (1 / 4 : ℝ) (1 / 2) := by
  have h1 : IntervalIntegrable (∑ h ∈ Finset.range J, fun m =>
      scl t M h ^ 2 * cutTerm t M j h φ m) volume (1 / 4 : ℝ) (1 / 2) := by
    refine IntervalIntegrable.sum _ fun h _ => IntervalIntegrable.const_mul ?_ _
    refine (intervalIntegrable_const (c := L)).mono_fun
      (measurable_cutTerm hφ t M j h).aestronglyMeasurable (ae_of_all _ fun m => ?_)
    change |cutTerm t M j h φ m| ≤ |L|
    rw [abs_of_nonneg hL]
    exact cutTerm_bound hL hb ht hM j h m
  refine h1.congr fun m hm => ?_
  rw [Set.uIoc_of_le (by norm_num)] at hm
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [cutTerm, Set.indicator_of_mem (Set.Ioc_subset_Icc_self hm)]
  split_ifs <;> simp

/-- For small cells the total coefficient of radius index `j` is close to its integral. -/
theorem cellSum_close {φ : ℝ → ℝ → ℝ} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) {L : ℝ}
    (hL : 0 < L)
    (hb : ∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 → |φ m R| ≤ L ∧ |psi φ m R| ≤ L ∧
      ∀ R', 0 ≤ R' → R' ≤ 2 → |psi φ m R - psi φ m R'| ≤ L * |R - R'|)
    (hz : ∀ m R, 1 ≤ R → psi φ m R = 0) {t : ℝ} {M J j : ℕ} (ht : 0 < t) (hM : 0 < M)
    (hj : j < J) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), |u * cellSum t M J j φ u -
      1 / 2 * ∫ m in (1 / 4 : ℝ)..(1 / 2), psi φ m (rad t M j)| ≤ 2 * L * (lam t M - 1) := by
  have hl := one_lt_lam ht hM
  have hb1 := fun m hm hm2 R hR hR2 => (hb m hm hm2 R hR hR2).1
  have hlim := tendsto_cellSum hφ hL.le hb1 ht hM J j
  have hr := rad_le ht hM j
  have hr0 := rad_pos (M := M) ht j
  set I₁ := ∫ m in (1 / 4 : ℝ)..(1 / 2), cellDens t M J j φ m with hI₁
  set I₂ := ∫ m in (1 / 4 : ℝ)..(1 / 2), psi φ m (rad t M j) with hI₂
  have hψc : Continuous fun m => psi φ m (rad t M j) := by
    unfold psi
    refine Continuous.mul (continuous_const.div (by fun_prop) fun m => by positivity) ?_
    exact hφ.comp (continuous_id.prodMk continuous_const)
  have h1 : |I₁ - I₂| ≤ 2 * L * (lam t M - 1) * (1 / 4) := by
    rw [hI₁, hI₂, ← intervalIntegral.integral_sub
      (intervalIntegrable_cellDens hφ hL.le hb1 ht hM J j) (hψc.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (f := fun m => cellDens t M J j φ m - psi φ m (rad t M j)) (C := 2 * L * (lam t M - 1))
      fun m hm => by
        rw [Set.uIoc_of_le (by norm_num)] at hm
        exact cellDens_close hL.le (fun m hm hm2 R hR hR2 => (hb m hm hm2 R hR hR2).2.2) hz ht hM
          hj hm.1.le hm.2
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    norm_num [abs_of_pos]
  have h2 : |I₂| ≤ L * (1 / 4) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (f := fun m => psi φ m (rad t M j)) (C := L) fun m hm => by
        rw [Set.uIoc_of_le (by norm_num)] at hm
        exact (hb m hm.1.le hm.2 _ hr0.le (by linarith)).2.1
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    norm_num [abs_of_pos]
  have h3 := one_sub_inv_pow_le hl.le 6
  have h4 : (1 : ℝ) ≤ lam t M ^ 6 := one_le_pow₀ hl.le
  have h5 : (lam t M ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
  have h6 : 0 < (lam t M ^ 6)⁻¹ := by positivity
  have h7 : |1 / (2 * lam t M ^ 6) * I₁ - 1 / 2 * I₂| ≤ L * (lam t M - 1) := by
    set v := (lam t M ^ 6)⁻¹ with hv
    have e : 1 / (2 * lam t M ^ 6) * I₁ - 1 / 2 * I₂
        = v / 2 * (I₁ - I₂) + -((1 - v) / 2) * I₂ := by
      rw [hv]; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < v / 2),
      abs_of_nonneg (by linarith : 0 ≤ (1 - v) / 2)]
    have a1 : v / 2 * |I₁ - I₂| ≤ 1 / 2 * (2 * L * (lam t M - 1) * (1 / 4)) :=
      mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)
    have a2 : (1 - v) / 2 * |I₂| ≤ (6 * (lam t M - 1)) / 2 * (L * (1 / 4)) := by
      refine mul_le_mul ?_ h2 (abs_nonneg _) (by linarith)
      push_cast at h3; linarith
    linarith
  have h8 : 0 < L * (lam t M - 1) := mul_pos hL (by linarith)
  filter_upwards [(Metric.tendsto_nhds.1 hlim) _ h8] with u hu
  rw [Real.dist_eq] at hu
  have := abs_sub_le (u * cellSum t M J j φ u) (1 / (2 * lam t M ^ 6) * I₁) (1 / 2 * I₂)
  linarith

/-- For small cells the number of cells with radius index `j` is at most `rad j ^ 2 / (4 u)`. -/
theorem cellSum_card {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) (J j : ℕ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), u * cellSum t M J j (fun _ _ => 1) u ≤ rad t M j ^ 2 / 4 := by
  have hl := one_lt_lam ht hM
  have hr0 := rad_pos (M := M) ht j
  have hb1 : ∀ m, (1 : ℝ) / 4 ≤ m → m ≤ 1 / 2 → ∀ R, (0 : ℝ) ≤ R → R ≤ 2 →
      |(fun _ _ => 1 : ℝ → ℝ → ℝ) m R| ≤ 1 := fun _ _ _ _ _ _ => by simp
  have hlim := tendsto_cellSum (φ := fun _ _ => 1) continuous_const zero_le_one hb1 ht hM J j
  have hii := intervalIntegrable_cellDens (φ := fun _ _ => 1) continuous_const zero_le_one hb1
    ht hM J j
  have h1 : ∫ m in (1 / 4 : ℝ)..(1 / 2), cellDens t M J j (fun _ _ => 1) m ≤
      ∫ _ in (1 / 4 : ℝ)..(1 / 2), rad t M j ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hii intervalIntegrable_const ?_
    intro m hm
    have h0 : (0 : ℝ) ≤ m := by linarith [hm.1]
    rcases le_or_gt (idx t M m) j with hi | hi
    · have e : cellDens t M J j (fun _ _ => 1) m ≤ scl t M (j - idx t M m) ^ 2 := by
        rw [cellDens]
        rcases lt_or_ge (j - idx t M m) J with h | h
        · rw [Finset.sum_eq_single (j - idx t M m)]
          · rw [ite_eq_left (by omega), mul_one]
          · intro h _ hne; exact ite_eq_right (by omega)
          · intro hn; exact absurd (Finset.mem_range.2 h) hn
        · rw [Finset.sum_eq_zero]
          · positivity
          · intro h' hh
            have := Finset.mem_range.1 hh
            exact ite_eq_right (by omega)
      have h1 := scl_mu_le ht hM h0 hm.2 (j - idx t M m)
      rw [show j - idx t M m + idx t M m = j by omega] at h1
      have h2 := scl_pos ht hM (j - idx t M m)
      have h3 := one_le_mu m
      have h4 : scl t M (j - idx t M m) ≤ rad t M j := by nlinarith
      exact e.trans (pow_le_pow_left₀ h2.le h4 2)
    · have e : cellDens t M J j (fun _ _ => 1) m = 0 := by
        refine Finset.sum_eq_zero fun h _ => ite_eq_right (by omega)
      rw [e]; positivity
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h4 : (1 : ℝ) ≤ lam t M ^ 6 := one_le_pow₀ hl.le
  have h5 : 1 / (2 * lam t M ^ 6) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le <;> linarith
  have h6 : 1 / (2 * lam t M ^ 6) * ∫ m in (1 / 4 : ℝ)..(1 / 2), cellDens t M J j (fun _ _ => 1) m
      < rad t M j ^ 2 / 4 := by
    have h7 : 0 < rad t M j ^ 2 := by positivity
    calc _ ≤ 1 / (2 * lam t M ^ 6) * ((1 / 2 - 1 / 4) * rad t M j ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 2 * ((1 / 2 - 1 / 4) * rad t M j ^ 2) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ < _ := by linarith
  exact (hlim.eventually_lt_const h6).mono fun u hu => hu.le

/-! ## Cells of one radius index -/

/-- Midpoint slope of the cell `x`. -/
noncomputable def cmid (t : ℝ) (M : ℕ) (u : ℝ) (x : Σ _ : ℕ, ℕ) : ℝ :=
  mid (ncell (lam t M) (scl t M x.1) u) x.2

/-- Radius index of the cell `x`. -/
noncomputable def cidx (t : ℝ) (M : ℕ) (u : ℝ) (x : Σ _ : ℕ, ℕ) : ℕ :=
  x.1 + idx t M (cmid t M u x)

/-- All cells of the first `J` fans. -/
noncomputable def cells (t : ℝ) (M J : ℕ) (u : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range J).sigma fun h => Finset.range (ncell (lam t M) (scl t M h) u)

/-- The cells with radius index `j`. -/
noncomputable def cellsAt (t : ℝ) (M J : ℕ) (u : ℝ) (j : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (cells t M J u).filter fun x => cidx t M u x = j

theorem mem_cells {t : ℝ} {M J : ℕ} {u : ℝ} {x : Σ _ : ℕ, ℕ} :
    x ∈ cells t M J u ↔ x.1 < J ∧ x.2 < ncell (lam t M) (scl t M x.1) u := by
  simp [cells]

theorem cellSum_eq (t : ℝ) (M J j : ℕ) (φ : ℝ → ℝ → ℝ) (u : ℝ) :
    cellSum t M J j φ u =
      ∑ x ∈ cellsAt t M J u j, φ (cmid t M u x) (scl t M x.1 * mu (cmid t M u x)) := by
  rw [cellsAt, Finset.sum_filter, cells, Finset.sum_sigma]
  rfl

theorem cellSum_one (t : ℝ) (M J j : ℕ) (u : ℝ) :
    cellSum t M J j (fun _ _ => 1) u = (cellsAt t M J u j).card := by
  rw [cellSum_eq]; simp

theorem abs_cellSum_le {φ : ℝ → ℝ → ℝ} {L : ℝ}
    (hb : ∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 → |φ m R| ≤ L) {t : ℝ} {M : ℕ}
    (ht : 0 < t) (hM : 0 < M) (J j : ℕ) (u : ℝ) :
    |cellSum t M J j φ u| ≤ L * (cellsAt t M J u j).card := by
  rw [cellSum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ L fun x hx => ?_).trans (by rw [nsmul_eq_mul, mul_comm])
  have hx' := mem_cells.1 (Finset.mem_filter.1 hx).1
  have h1 : 1 / 4 ≤ cmid t M u x := mid_ge _ _
  have h2 : cmid t M u x ≤ 1 / 2 := mid_le hx'.2
  refine hb _ h1 h2 _ (mul_pos (scl_pos ht hM _) (mu_pos _)).le ?_
  have h3 := scl_mu_le ht hM (by linarith) h2 x.1
  have h4 := rad_le ht hM (x.1 + idx t M (cmid t M u x))
  linarith

end AngularPartitionConjectureCounterexample.CoreAux
