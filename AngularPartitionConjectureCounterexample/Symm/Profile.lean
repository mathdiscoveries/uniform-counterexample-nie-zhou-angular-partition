/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic

/-! # Derivative bounds for the radial displacement profile -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.SymmAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

/-- `ξ ^ n` times the smooth step. -/
noncomputable def kk (n : ℕ) (ξ : ℝ) : ℝ := ξ ^ n * cut ξ

theorem contDiff_cut {N : ℕ∞} : ContDiff ℝ N cut := by
  unfold cut
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_kk (n : ℕ) {N : ℕ∞} : ContDiff ℝ N (kk n) := by
  unfold kk
  exact (contDiff_id.pow n).mul contDiff_cut

theorem contDiff_deriv_kk (n N : ℕ) : ContDiff ℝ N (deriv (kk n)) := by
  have h : ContDiff ℝ ((N + 1 : ℕ) : ℕ∞) (kk n) := contDiff_kk n
  exact ((contDiff_succ_iff_deriv (n := (N : WithTop ℕ∞))).1 (by exact_mod_cast h)).2.2

theorem contDiff_deriv2_kk (n N : ℕ) : ContDiff ℝ N (deriv (deriv (kk n))) := by
  have h := contDiff_deriv_kk n (N + 1)
  exact ((contDiff_succ_iff_deriv (n := (N : WithTop ℕ∞))).1 (by exact_mod_cast h)).2.2

theorem cut_zero {ξ : ℝ} (h : ξ ≤ 1 / 2) : cut ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_one {ξ : ℝ} (h : 1 ≤ ξ) : cut ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem kk_zero (n : ℕ) {ξ : ℝ} (h : ξ ≤ 1 / 2) : kk n ξ = 0 := by simp [kk, cut_zero h]

theorem kk_one (n : ℕ) {ξ : ℝ} (h : 1 ≤ ξ) : kk n ξ = ξ ^ n := by simp [kk, cut_one h]

theorem kk_ev_zero (n : ℕ) {ξ : ℝ} (h : ξ < 1 / 2) : kk n =ᶠ[𝓝 ξ] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds h] with x hx using kk_zero n (le_of_lt hx)

theorem kk_ev_one (n : ℕ) {ξ : ℝ} (h : 1 < ξ) : kk n =ᶠ[𝓝 ξ] fun x => x ^ n := by
  filter_upwards [Ioi_mem_nhds h] with x hx using kk_one n (le_of_lt hx)

theorem dkk_zero (n : ℕ) {ξ : ℝ} (h : ξ < 1 / 2) : deriv (kk n) ξ = 0 := by
  rw [(kk_ev_zero n h).deriv_eq]; simp

theorem ddkk_zero (n : ℕ) {ξ : ℝ} (h : ξ < 1 / 2) : deriv (deriv (kk n)) ξ = 0 := by
  rw [(kk_ev_zero n h).deriv.deriv_eq]; simp

theorem dkk_one (n : ℕ) {ξ : ℝ} (h : 1 < ξ) : deriv (kk n) ξ = n * ξ ^ (n - 1) := by
  rw [(kk_ev_one n h).deriv_eq]; simp

theorem ddkk1_one {ξ : ℝ} (h : 1 < ξ) : deriv (deriv (kk 1)) ξ = 0 := by
  rw [(kk_ev_one 1 h).deriv.deriv_eq]; simp

theorem ddkk2_one {ξ : ℝ} (h : 1 < ξ) : deriv (deriv (kk 2)) ξ = 2 := by
  rw [(kk_ev_one 2 h).deriv.deriv_eq]
  have : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by ext x; simp
  rw [this]
  simp

/-- A continuous function which is constant to the left of `1/2` and to the right of `1` is
bounded. -/
theorem bdd_of_const (h : ℝ → ℝ) (hc : Continuous h) (c₁ c₂ : ℝ) (h₁ : ∀ x < 1 / 2, h x = c₁)
    (h₂ : ∀ x, 1 < x → h x = c₂) : ∃ K : ℝ, 0 < K ∧ ∀ x, |h x| ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|C| + |c₁| + |c₂| + 1, by positivity, fun x => ?_⟩
  have a1 := abs_nonneg C
  have a2 := abs_nonneg c₁
  have a3 := abs_nonneg c₂
  rcases lt_or_ge x (1 / 2) with hx | hx
  · rw [h₁ x hx]; linarith
  rcases lt_or_ge 1 x with hx' | hx'
  · rw [h₂ x hx']; linarith
  have := hC x ⟨hx, hx'⟩
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self C]

theorem bdd_lip_of_const (h : ℝ → ℝ) (hc : ContDiff ℝ 1 h) (c₁ c₂ : ℝ)
    (h₁ : ∀ x < 1 / 2, h x = c₁) (h₂ : ∀ x, 1 < x → h x = c₂) :
    ∃ K : ℝ, 0 < K ∧ (∀ x, |h x| ≤ K) ∧ ∀ x y, |h x - h y| ≤ K * |x - y| := by
  obtain ⟨K, hK, hb⟩ := bdd_of_const h hc.continuous c₁ c₂ h₁ h₂
  obtain ⟨L, hL, hl⟩ := bdd_of_const (deriv h) (hc.continuous_deriv le_rfl) 0 0
    (fun x hx => by
      have : h =ᶠ[𝓝 x] fun _ => c₁ := by
        filter_upwards [Iio_mem_nhds hx] with y hy using h₁ y hy
      rw [this.deriv_eq]; simp)
    (fun x hx => by
      have : h =ᶠ[𝓝 x] fun _ => c₂ := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using h₂ y hy
      rw [this.deriv_eq]; simp)
  refine ⟨K + L, by positivity, fun x => (hb x).trans (by linarith), fun x y => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := h) (C := L)
    (fun z _ => (hc.differentiable one_ne_zero) z) (fun z _ => hl z) (Set.mem_univ y)
    (Set.mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- Uniform bounds for the four functions entering the derivative of the profile. -/
theorem kk_bounds : ∃ K : ℝ, 0 < K ∧
    (∀ x, |deriv (kk 0) x| ≤ K ∧ |deriv (kk 1) x - 1| ≤ K ∧ |deriv (deriv (kk 1)) x| ≤ K ∧
      |deriv (deriv (kk 2)) x - 2| ≤ K) ∧
    ∀ x y, |deriv (kk 0) x - deriv (kk 0) y| ≤ K * |x - y| ∧
      |deriv (kk 1) x - deriv (kk 1) y| ≤ K * |x - y| ∧
      |deriv (deriv (kk 1)) x - deriv (deriv (kk 1)) y| ≤ K * |x - y| ∧
      |deriv (deriv (kk 2)) x - deriv (deriv (kk 2)) y| ≤ K * |x - y| := by
  obtain ⟨K₁, p₁, b₁, l₁⟩ := bdd_lip_of_const (deriv (kk 0))
    (by exact_mod_cast contDiff_deriv_kk 0 1) 0 0
    (fun x hx => dkk_zero 0 hx) (fun x hx => by rw [dkk_one 0 hx]; simp)
  obtain ⟨K₂, p₂, b₂, l₂⟩ := bdd_lip_of_const (deriv (kk 1))
    (by exact_mod_cast contDiff_deriv_kk 1 1) 0 1
    (fun x hx => dkk_zero 1 hx) (fun x hx => by rw [dkk_one 1 hx]; simp)
  obtain ⟨K₃, p₃, b₃, l₃⟩ := bdd_lip_of_const (deriv (deriv (kk 1)))
    (by exact_mod_cast contDiff_deriv2_kk 1 1) 0 0
    (fun x hx => ddkk_zero 1 hx) (fun x hx => ddkk1_one hx)
  obtain ⟨K₄, p₄, b₄, l₄⟩ := bdd_lip_of_const (deriv (deriv (kk 2)))
    (by exact_mod_cast contDiff_deriv2_kk 2 1) 0 2
    (fun x hx => ddkk_zero 2 hx) (fun x hx => ddkk2_one hx)
  refine ⟨K₁ + K₂ + K₃ + K₄ + 2, by positivity, fun x => ⟨?_, ?_, ?_, ?_⟩,
    fun x y => ⟨?_, ?_, ?_, ?_⟩⟩
  · linarith [b₁ x]
  · obtain ⟨h1, h2⟩ := abs_le.1 (b₂ x)
    rw [abs_le]; constructor <;> linarith
  · linarith [b₃ x]
  · obtain ⟨h1, h2⟩ := abs_le.1 (b₄ x)
    rw [abs_le]; constructor <;> linarith
  · exact (l₁ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · exact (l₂ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · exact (l₃ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · exact (l₄ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

theorem hasDerivAt_kk (n : ℕ) (x : ℝ) : HasDerivAt (kk n) (deriv (kk n) x) x :=
  (((contDiff_kk n (N := 1)).differentiable (by simp)) x).hasDerivAt

theorem hasDerivAt_dkk (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (kk n)) (deriv (deriv (kk n)) x) x :=
  (((contDiff_deriv_kk n 1).differentiable (by simp)) x).hasDerivAt

theorem gfun_eq {ρ H : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    gfun ρ H x = ρ * kk 1 (x / ρ) - ρ ^ 2 / H * kk 2 (x / ρ) := by
  unfold gfun kk
  field_simp

theorem hasDerivAt_gfun {ρ H : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    HasDerivAt (gfun ρ H) (deriv (kk 1) (x / ρ) - ρ / H * deriv (kk 2) (x / ρ)) x := by
  have i : HasDerivAt (fun x => x / ρ) (1 / ρ) x := (hasDerivAt_id x).div_const ρ
  have d (n : ℕ) : HasDerivAt (fun x => kk n (x / ρ)) (deriv (kk n) (x / ρ) * (1 / ρ)) x :=
    HasDerivAt.comp (h₂ := kk n) x (hasDerivAt_kk n (x / ρ)) i
  rw [show gfun ρ H = _ from funext (gfun_eq hρ)]
  convert ((d 1).const_mul ρ).sub ((d 2).const_mul (ρ ^ 2 / H)) using 1
  field_simp

theorem deriv_gfun {ρ H : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    deriv (gfun ρ H) x = deriv (kk 1) (x / ρ) - ρ / H * deriv (kk 2) (x / ρ) :=
  (hasDerivAt_gfun hρ x).deriv

theorem gfun_div {ρ H : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    gfun ρ H x / x = kk 0 (x / ρ) - ρ / H * kk 1 (x / ρ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_div, kk_zero 0 (by norm_num), kk_zero 1 (by norm_num)]; simp
  · unfold gfun kk
    field_simp

theorem mu_pos (m : ℝ) : 0 < mu m := Real.sqrt_pos.2 (by positivity)

theorem mu_sq (m : ℝ) : mu m ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_mu (m : ℝ) : 1 ≤ mu m := by
  have := mu_sq m
  nlinarith [mu_pos m, sq_nonneg m]

theorem mu_le {m : ℝ} (h0 : 0 ≤ m) (h : m ≤ 1 / 2) : mu m ≤ 9 / 8 := by
  have := mu_sq m
  nlinarith [mu_pos m]

theorem prof_eq {ρ H : ℝ} (hρ : ρ ≠ 0) (P : ℝ → ℝ) (m r : ℝ) :
    prof ρ H P m r =
      mu m * deriv P m * (kk 0 (r / mu m / ρ) - ρ / H * kk 1 (r / mu m / ρ))
        - m / mu m * P m *
          (deriv (kk 1) (r / mu m / ρ) - ρ / H * deriv (kk 2) (r / mu m / ρ)) := by
  unfold prof
  rw [deriv_gfun hρ]
  have : cut (r / mu m / ρ) * (1 - r / mu m / H)
      = kk 0 (r / mu m / ρ) - ρ / H * kk 1 (r / mu m / ρ) := by
    have h : ρ / H * (r / mu m / ρ) = r / mu m / H := by field_simp
    unfold kk
    rw [pow_one, pow_zero, ← mul_assoc, h]
    ring
  rw [this]; ring

/-- The derivative of the profile. -/
noncomputable def dprof (ρ H : ℝ) (P : ℝ → ℝ) (m r : ℝ) : ℝ :=
  (mu m * deriv P m * (deriv (kk 0) (r / mu m / ρ) - ρ / H * deriv (kk 1) (r / mu m / ρ))
    - m / mu m * P m * (deriv (deriv (kk 1)) (r / mu m / ρ)
      - ρ / H * deriv (deriv (kk 2)) (r / mu m / ρ))) * (1 / mu m / ρ)

theorem hasDerivAt_prof {ρ H : ℝ} (hρ : ρ ≠ 0) (P : ℝ → ℝ) (m r : ℝ) :
    HasDerivAt (prof ρ H P m) (dprof ρ H P m r) r := by
  have i : HasDerivAt (fun r => r / mu m / ρ) (1 / mu m / ρ) r :=
    ((hasDerivAt_id r).div_const _).div_const _
  have d (n : ℕ) : HasDerivAt (fun r => kk n (r / mu m / ρ))
      (deriv (kk n) (r / mu m / ρ) * (1 / mu m / ρ)) r :=
    (hasDerivAt_kk n _).comp r i
  have dd (n : ℕ) : HasDerivAt (fun r => deriv (kk n) (r / mu m / ρ))
      (deriv (deriv (kk n)) (r / mu m / ρ) * (1 / mu m / ρ)) r :=
    (hasDerivAt_dkk n _).comp r i
  have := ((((d 0).sub ((d 1).const_mul (ρ / H))).const_mul (mu m * deriv P m)).sub
    (((dd 1).sub ((dd 2).const_mul (ρ / H))).const_mul (m / mu m * P m)))
  rw [show prof ρ H P m = _ from funext (prof_eq hρ P m)]
  convert this using 1
  unfold dprof; ring

theorem deriv_prof {ρ H : ℝ} (hρ : ρ ≠ 0) (P : ℝ → ℝ) (m r : ℝ) :
    deriv (prof ρ H P m) r = dprof ρ H P m r := (hasDerivAt_prof hρ P m r).deriv

theorem cId_eq {ρ H : ℝ} (hρ : ρ ≠ 0) (P : ℝ → ℝ) (m : ℝ) :
    cId H P m = (mu m * deriv P m * (0 - ρ / H * 1)
      - m / mu m * P m * (0 - ρ / H * 2)) * (1 / mu m / ρ) := by
  have := mu_pos m
  unfold cId
  rcases eq_or_ne H 0 with rfl | hH
  · simp
  field_simp
  ring

/-- Elementary estimate for the bilinear expression in the derivative of the profile. -/
theorem comb_bound {B κ e₁ e₂ e₃ e₄ u v h : ℝ} (hB : 0 ≤ B) (hu : |u| ≤ 9 / 8 * B)
    (hv : |v| ≤ 9 / 8 * B) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 4) (h₁ : |e₁| ≤ κ) (h₂ : |e₂| ≤ κ)
    (h₃ : |e₃| ≤ κ) (h₄ : |e₄| ≤ κ) :
    |u * (e₁ - h * e₂) - v * (e₃ - h * e₄)| ≤ 3 * B * κ := by
  have hκ : 0 ≤ κ := (abs_nonneg _).trans h₁
  have tri2 (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have k (a b : ℝ) (ha : |a| ≤ κ) (hb : |b| ≤ κ) : |a - h * b| ≤ 5 / 4 * κ := by
    have h1 := tri2 a (h * b)
    rw [abs_mul, abs_of_nonneg hh0] at h1
    have := mul_le_mul hh hb (abs_nonneg b) (by norm_num)
    linarith
  have h1 := tri2 (u * (e₁ - h * e₂)) (v * (e₃ - h * e₄))
  rw [abs_mul, abs_mul] at h1
  have h2 := mul_le_mul hu (k _ _ h₁ h₂) (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul hv (k _ _ h₃ h₄) (abs_nonneg _) (by positivity)
  nlinarith [mul_nonneg hB hκ]

theorem coef_bounds {B m : ℝ} {P : ℝ → ℝ} (hP : GoodP B P) (h0 : 0 ≤ m)
    (h : m ≤ 1 / 2) : |mu m * deriv P m| ≤ 9 / 8 * B ∧ |m / mu m * P m| ≤ 9 / 8 * B := by
  have h1 := hP.bound 1 (by norm_num) m
  have h2 := hP.bound 0 (by norm_num) m
  rw [iteratedDeriv_one] at h1
  rw [iteratedDeriv_zero] at h2
  have hμ := mu_pos m
  constructor
  · rw [abs_mul, abs_of_pos hμ]
    exact mul_le_mul (mu_le h0 h) h1 (abs_nonneg _) (by norm_num)
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ h2 (abs_nonneg _) (by norm_num)
    rw [div_le_iff₀ hμ]
    linarith [one_le_mu m]

/-- Profile facts, in the form used in the main file. -/
theorem prof_facts_aux : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (B ρ H₀ : ℝ), 0 ≤ B → 0 < ρ → 4 * ρ ≤ H₀ →
    H₀ ≤ 1 → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (H m : ℝ) (P : ℝ → ℝ), H₀ ≤ H → H ≤ 1 → GoodP B P →
      1 / 4 ≤ m → m ≤ 1 / 2 →
      Differentiable ℝ (prof ρ H P m) ∧ prof ρ H P m 0 = 0 ∧
      (∀ r, 2 * ρ ≤ r → prof ρ H P m r = cId H P m * r + cG P m) ∧
      (∀ r, |deriv (prof ρ H P m) r - cId H P m| ≤ C₁ * B / ρ) ∧
      ∀ r s, |deriv (prof ρ H P m) r - deriv (prof ρ H P m) s| ≤ C₂ * |r - s| := by
  obtain ⟨K, hK, hb, hl⟩ := kk_bounds
  refine ⟨3 * K, by positivity, fun B ρ H₀ hB hρ hρH hH₀ => ?_⟩
  refine ⟨3 * B * K / ρ ^ 2 + 1, by positivity, fun H m P hH hH1 hP hm hm' => ?_⟩
  have hHp : 0 < H := by linarith
  have hμ := mu_pos m
  have hμ1 := one_le_mu m
  have hh0 : 0 ≤ ρ / H := by positivity
  have hh : ρ / H ≤ 1 / 4 := by rw [div_le_iff₀ hHp]; linarith
  obtain ⟨hu, hv⟩ := coef_bounds hP (by linarith) hm'
  have hinv : |1 / mu m / ρ| ≤ 1 / ρ := by
    rw [abs_of_pos (by positivity)]
    gcongr
    rw [div_le_one hμ]; exact hμ1
  refine ⟨fun r => (hasDerivAt_prof hρ.ne' P m r).differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [prof_eq hρ.ne']
    simp only [zero_div]
    rw [kk_zero 0 (by norm_num), kk_zero 1 (by norm_num), dkk_zero 1 (by norm_num),
      dkk_zero 2 (by norm_num)]
    simp
  · intro r hr
    have hx : 1 < r / mu m / ρ := by
      rw [lt_div_iff₀ hρ, lt_div_iff₀ hμ]
      nlinarith [mu_le (by linarith) hm']
    rw [prof_eq hρ.ne', kk_one 0 hx.le, kk_one 1 hx.le, dkk_one 1 hx, dkk_one 2 hx]
    unfold cId cG
    push_cast
    simp only [pow_zero, pow_one]
    field_simp
    ring
  · intro r
    rw [deriv_prof hρ.ne', cId_eq hρ.ne']
    unfold dprof
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hb (r / mu m / ρ)
    have := comb_bound hB hu hv hh0 hh b₁ b₂ b₃ b₄
    have h2 := mul_le_mul this hinv (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h2
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · congr 1; ring
    · ring
  · intro r s
    rw [deriv_prof hρ.ne', deriv_prof hρ.ne']
    unfold dprof
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hl (r / mu m / ρ) (s / mu m / ρ)
    have := comb_bound hB hu hv hh0 hh b₁ b₂ b₃ b₄
    have h2 := mul_le_mul this hinv (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h2
    have h3 : |r / mu m / ρ - s / mu m / ρ| ≤ |r - s| * (1 / ρ) := by
      rw [show r / mu m / ρ - s / mu m / ρ = (r - s) * (1 / mu m / ρ) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    refine le_trans (le_of_eq ?_) (h2.trans ?_)
    · congr 1; ring
    · calc 3 * B * (K * |r / mu m / ρ - s / mu m / ρ|) * (1 / ρ)
          ≤ 3 * B * (K * (|r - s| * (1 / ρ))) * (1 / ρ) := by gcongr
        _ = 3 * B * K / ρ ^ 2 * |r - s| := by field_simp
        _ ≤ _ := by nlinarith [abs_nonneg (r - s)]

end AngularPartitionConjectureCounterexample.SymmAux
