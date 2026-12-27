/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.BHH
public import AngularPartitionConjectureCounterexample.Core.Lower

/-! # Costs of thin wedges and of uncovered parts for large capacities -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology

theorem eventually_forall_lt {α : Type*} {l : Filter α} {n : ℕ} {p : ℕ → α → Prop}
    (h : ∀ j < n, ∀ᶠ x in l, p j x) : ∀ᶠ x in l, ∀ j < n, p j x :=
  (Filter.eventually_all_finite (Set.finite_lt_nat n)).2 h

/-- For large `k`, upper and lower bounds for the expected cost of a thin wedge, and an upper bound
for the expected cost of its part near the depot. -/
theorem wedge_asym {β : ℝ} (hβ : IsBeta β) {R u ρ e : ℝ} (hR : 0 < R) (hR2 : R ≤ 9 / 8)
    (hu : 0 < u) (hα : u / R ^ 2 ≤ 1) (hαe : u / R ^ 2 ≤ e / 3) (he : 0 < e) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop, eOpt k (wedge R u) ≤ k * u * (β + 4 / 3 * R + e) ∧
      k * u * (β - e) ≤ eOpt k (wedge R u) ∧
      eOpt k (wedge R u ∩ {z | z.re ≤ 2 * (2 * ρ)}) ≤ k * ((β + 8) *
        volume.real (wedge R u ∩ {z | z.re ≤ 2 * (2 * ρ)}) + ρ ^ 2 * u) := by
  have hβ0 : 0 ≤ β := by linarith [hβ.1]
  have huR : u ≤ R ^ 2 := by rwa [div_le_one (pow_pos hR 2)] at hα
  have hsub := wedge_subset_amb hR (by linarith) huR
  have hm := measurableSet_wedge R u
  have hm' : MeasurableSet (wedge R u ∩ {z : ℂ | z.re ≤ 2 * (2 * ρ)}) :=
    hm.inter (measurableSet_le Complex.measurable_re measurable_const)
  have hsub' := (Set.inter_subset_left (s := wedge R u) (t := {z | z.re ≤ 2 * (2 * ρ)})).trans hsub
  filter_upwards [eOpt_upper hβ hm hsub (by positivity : 0 < e / 2 * u),
    eOpt_lower hβ hm hsub (by positivity : 0 < e * u),
    eOpt_upper hβ hm' hsub' (by positivity : 0 < ρ ^ 2 * u)] with k h1 h2 h3
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨h1.trans ?_, le_trans (le_of_eq ?_) h2, h3.trans ?_⟩
  · have a1 := setIntegral_wedge_le hR hu.le hβ0
    have a2 : 4 / 3 * R * (u / R ^ 2) ≤ e / 2 := by
      have := mul_le_mul (by linarith : 4 / 3 * R ≤ 3 / 2) hαe (by positivity) (by norm_num)
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hu.le
    calc _ ≤ (k : ℝ) * (u * (β + 4 / 3 * R + e)) := mul_le_mul_of_nonneg_left (by linarith) hk
      _ = _ := by ring
  · rw [volume_real_wedge hR hu.le]; ring
  · have := setIntegral_le_volume hm' hsub' (β := β)
    exact mul_le_mul_of_nonneg_left (by linarith) hk

/-- The cost of a set of area at most `v`. -/
theorem small_set_asym {β : ℝ} (hβ : IsBeta β) {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb)
    {v : ℝ} (hv : 0 < v) (h : volume.real A ≤ v) :
    ∀ᶠ k : ℕ in atTop, eOpt k A ≤ k * ((β + 9) * v) := by
  have hβ0 : 0 ≤ β := by linarith [hβ.1]
  filter_upwards [eOpt_upper hβ hA hAB hv] with k h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
  have := setIntegral_le_volume hA hAB (β := β)
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ β + 8)
  linarith

theorem measurableSet_rest (t : ℝ) (M : ℕ) (u : ℝ) (h : ℕ) : MeasurableSet (rest t M u h) :=
  (measurableSet_tri _).diff
    (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_rot_image _ _ _)

theorem volume_rest {t : ℝ} {M J JJ : ℕ} (ht : 0 < t) (hM : 0 < M) (hl2 : lam t M ≤ 2) {u : ℝ}
    (hu : 0 < u) (hang : ∀ j < JJ, u / wrad t M j ^ 2 ≤ lam t M - 1)
    (hidx : ∀ x ∈ cells t M J u, cidx t M u x < JJ)
    (hs : ∀ h < J, 1 + 1 / (4 * (ncell (lam t M) (scl t M h) u : ℝ)) ≤ lam t M)
    {h : ℕ} (hh : h < J) (hN : 0 < ncell (lam t M) (scl t M h) u) :
    volume.real (rest t M u h) =
      scl t M h ^ 2 / 8 - ncell (lam t M) (scl t M h) u * u := by
  refine volume_leftover (scl_pos ht hM h) (uFan (scl t M h) (ncell (lam t M) (scl t M h) u)
    (scl_pos ht hM h) (scl_le_one ht hM h) hN) (fun q hq => ?_)
    (fun q => measurableSet_rot_image _ _ _) fun q _ => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [rot_apply]
    exact cell_in ht hM hl2 hu hang hidx hs hh hN hq hz.1 hz.2.1 hz.2.2.le
  · rw [Measure.real, volume_isometry_image _ (measurableSet_wedge _ _)]
    exact volume_real_wedge (rad_pos ht _) hu.le

/-! ## Conditions satisfied by all small cells -/

theorem small_cells {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) (J JJ : ℕ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ (∀ j < JJ, u / wrad t M j ^ 2 ≤ ε₁) ∧
      (∀ j < JJ, u * (cellsAt t M J u j).card ≤ rad t M j ^ 2 / 4) ∧
      ∀ h < J, 0 < ncell (lam t M) (scl t M h) u ∧
        1 + 1 / (4 * (ncell (lam t M) (scl t M h) u : ℝ)) ≤ lam t M ∧
        scl t M h ^ 2 / 8 - ncell (lam t M) (scl t M h) u * u ≤ lam t M - 1 := by
  have hl := one_lt_lam ht hM
  have hl0 : 0 < lam t M := by linarith
  have h0 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  refine h0.and ((eventually_forall_lt fun j _ => ?_).and
    ((eventually_forall_lt fun j _ => ?_).and (eventually_forall_lt fun h _ => ?_)))
  · have hR : 0 < wrad t M j := rad_pos ht _
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < ε₁ * wrad t M j ^ 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    filter_upwards [h1] with u hu
    rw [div_le_iff₀ (by positivity)]
    exact hu.le
  · filter_upwards [cellSum_card ht hM J j] with u hu
    rwa [cellSum_one] at hu
  · have hH := scl_pos ht hM h
    have hH1 := scl_le_one ht hM h
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / (4 * (lam t M - 1)))
    have h1 := (tendsto_ncell hl0 hH).eventually_ge_atTop (n + 1)
    have h2 : scl t M h ^ 2 / 8 - (lam t M - 1) < scl t M h ^ 2 / (8 * lam t M ^ 6) := by
      have a1 := one_sub_inv_pow_le hl.le 6
      push_cast at a1
      have a2 : scl t M h ^ 2 / (8 * lam t M ^ 6) = scl t M h ^ 2 / 8 * (lam t M ^ 6)⁻¹ := by
        field_simp
      have a3 : scl t M h ^ 2 / 8 ≤ 1 / 8 := by nlinarith
      have a4 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ scl t M h ^ 2 / 8)
      have a5 := mul_le_mul_of_nonneg_right a3 (by linarith : 0 ≤ 6 * (lam t M - 1))
      rw [a2]
      linarith
    have h3 := (tendsto_mul_ncell hl0 hH).eventually_const_lt h2
    filter_upwards [h1, h3] with u h1 h3
    have h1' : (n : ℝ) + 1 ≤ ncell (lam t M) (scl t M h) u := by exact_mod_cast h1
    refine ⟨by omega, ?_, by linarith⟩
    have h4 : 0 < lam t M - 1 := by linarith
    have h5 : 1 / (4 * (ncell (lam t M) (scl t M h) u : ℝ)) ≤ lam t M - 1 := by
      rw [div_le_iff₀ (by linarith)] at hn ⊢
      nlinarith
    linarith

/-- The coefficient sums for small cells. -/
theorem small_sums {Θ χ w : ℝ → ℝ} (hΘ : ContDiff ℝ 4 Θ) (hχ : ContDiff ℝ 4 χ)
    (hs : ∀ m, m ≤ 1 / 4 ∨ 1 / 2 ≤ m → χ m = 0) (hw : ∀ R, 0 < R → R ^ 3 * deriv Θ R = -w R)
    (hΘ0 : ∀ R, 9 / 10 ≤ R → Θ R = 0) :
    ∃ L : ℝ, 0 < L ∧
      (∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 →
        |phiI Θ χ m R| ≤ L ∧ |phiG Θ χ m R| ≤ L) ∧
      (∀ R, 0 < R → R ≤ 2 →
        |(∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) / 2 * w R| ≤ L ∧
        |(∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) / 2 * Bc w Θ R| ≤ L) ∧
      ∀ (t : ℝ) (M J : ℕ), 0 < t → 0 < M → ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ j < J,
        |u * cellSum t M J j (phiI Θ χ) u -
          (∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) / 2 * w (rad t M j)|
            ≤ 2 * L * t ∧
        |u * cellSum t M J j (phiG Θ χ) u -
          (∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) / 2 * Bc w Θ (rad t M j)|
            ≤ 2 * L * t := by
  obtain ⟨c1, c2⟩ := contDiff_phi hΘ hχ
  obtain ⟨L₁, hL₁, h1⟩ := exists_phi_bound c1
  obtain ⟨L₂, hL₂, h2⟩ := exists_phi_bound c2
  set X := ∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2) with hX
  have hint : ∀ (f : ℝ → ℝ) (L Y : ℝ), 0 < L → (∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → |f m| ≤ L) →
      ∫ m in (1 / 4 : ℝ)..(1 / 2), f m = X * Y → |X / 2 * Y| ≤ L := by
    intro f L Y hL hb e
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (f := f) (C := L) fun m hm => by
        rw [Set.uIoc_of_le (by norm_num)] at hm
        exact hb m hm.1.le hm.2
    rw [Real.norm_eq_abs, e, show |(1 / 2 : ℝ) - 1 / 4| = 1 / 4 by norm_num [abs_of_pos]] at this
    rw [show X / 2 * Y = X * Y / 2 by ring, abs_div, abs_two]
    linarith
  refine ⟨L₁ + L₂, by positivity, fun m hm hm2 R hR hR2 => ⟨?_, ?_⟩, fun R hR hR2 => ⟨?_, ?_⟩,
    fun t M J ht hM => eventually_forall_lt fun j hj => ?_⟩
  · linarith [(h1 m hm hm2 R hR hR2).1]
  · linarith [(h2 m hm hm2 R hR hR2).1]
  · have := hint _ L₁ _ hL₁ (fun m hm hm2 => (h1 m hm hm2 R hR.le hR2).2.1)
      (integral_psi hΘ hχ hs hw hR).1
    linarith
  · have := hint _ L₂ _ hL₂ (fun m hm hm2 => (h2 m hm hm2 R hR.le hR2).2.1)
      (integral_psi hΘ hχ hs hw hR).2
    linarith
  · have hl : lam t M - 1 ≤ t := by
      have a1 := lam_le ht hM
      have a2 : t / M ≤ t := div_le_self ht.le (by exact_mod_cast hM)
      linarith
    obtain ⟨e1, e2⟩ := integral_psi hΘ hχ hs hw (rad_pos (M := M) ht j)
    filter_upwards [cellSum_close c1.continuous hL₁ h1 (fun m R hR => (phi_zero hΘ0 m hR).1) ht hM
        hj, cellSum_close c2.continuous hL₂ h2 (fun m R hR => (phi_zero hΘ0 m hR).2) ht hM hj]
      with u a1 a2
    rw [e1, ← hX, show 1 / 2 * (X * w (rad t M j)) = X / 2 * w (rad t M j) by ring] at a1
    rw [e2, ← hX, show 1 / 2 * (X * Bc w Θ (rad t M j)) = X / 2 * Bc w Θ (rad t M j) by ring] at a2
    have b1 := mul_le_mul_of_nonneg_left hl hL₁.le
    have b2 := mul_le_mul_of_nonneg_left hl hL₂.le
    have b3 := mul_pos hL₁ ht
    have b4 := mul_pos hL₂ ht
    constructor <;> linarith

end AngularPartitionConjectureCounterexample.CoreAux
