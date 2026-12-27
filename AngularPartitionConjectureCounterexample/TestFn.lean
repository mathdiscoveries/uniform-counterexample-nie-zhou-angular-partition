/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic

/-! # Test functions and the numerical contradiction -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace TestFnAux

theorem mu_pos (m : ℝ) : 0 < mu m := Real.sqrt_pos.2 (by positivity)

theorem mu_sq (m : ℝ) : mu m ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)

theorem mu_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n mu := by
  unfold mu
  exact ContDiff.sqrt (by fun_prop) fun m => by positivity

theorem mu_hasDerivAt (m : ℝ) : HasDerivAt mu (m / mu m) m := by
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * m) m := by
    simpa using (hasDerivAt_pow 2 m).const_add 1
  have h2 := h.sqrt (by positivity)
  have e : 2 * m / (2 * √(1 + m ^ 2)) = m / mu m := by
    unfold mu
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [e] at h2
  exact h2

theorem Pfam_hasDerivAt {Θ χ : ℝ → ℝ} (hΘ : Differentiable ℝ Θ) (hχ : Differentiable ℝ χ)
    (H m : ℝ) :
    HasDerivAt (Pfam Θ χ H)
      ((deriv χ m * (H * (1 + m ^ 2)) + χ m * (H * (2 * m))) * Θ (H * mu m)
        + χ m * (H * (1 + m ^ 2)) * (deriv Θ (H * mu m) * (H * (m / mu m)))) m := by
  have h1 : HasDerivAt (fun x : ℝ => H * (1 + x ^ 2)) (H * (2 * m)) m := by
    have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * m) m := by
      simpa using (hasDerivAt_pow 2 m).const_add 1
    exact h.const_mul H
  have h2 : HasDerivAt (fun x : ℝ => H * mu x) (H * (m / mu m)) m :=
    (mu_hasDerivAt m).const_mul H
  have h3 : HasDerivAt (fun x : ℝ => Θ (H * mu x)) (deriv Θ (H * mu m) * (H * (m / mu m))) m :=
    HasDerivAt.comp m (hΘ (H * mu m)).hasDerivAt h2
  exact ((hχ m).hasDerivAt.mul h1).mul h3

/-- Derivatives in the second variable of a jointly smooth function are jointly smooth. -/
theorem contDiff_iteratedDeriv_snd (i : ℕ) : ∀ (n : ℕ) (F : ℝ × ℝ → ℝ),
    ContDiff ℝ ((n + i : ℕ) : WithTop ℕ∞) F →
    ContDiff ℝ (n : WithTop ℕ∞)
      (fun p : ℝ × ℝ => iteratedDeriv i (fun m => F (p.1, m)) p.2) := by
  induction i with
  | zero => intro n F hF; simpa using hF
  | succ i ih =>
    intro n F hF
    have hd : ∀ H m : ℝ, deriv (fun m => F (H, m)) m = fderiv ℝ F (H, m) (0, 1) := by
      intro H m
      have hF1 : DifferentiableAt ℝ F (H, m) :=
        (hF.differentiable (by norm_cast)) _
      have hl : HasDerivAt (fun m : ℝ => (H, m)) ((0 : ℝ), (1 : ℝ)) m :=
        (hasDerivAt_const m H).prodMk (hasDerivAt_id m)
      exact (hF1.hasFDerivAt.comp_hasDerivAt m hl).deriv
    have hG : ContDiff ℝ ((n + i : ℕ) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => fderiv ℝ F p (0, 1)) := by
      have : ContDiff ℝ ((n + i : ℕ) : WithTop ℕ∞) (fderiv ℝ F) :=
        hF.fderiv_right (by norm_cast)
      exact this.clm_apply contDiff_const
    have h := ih n _ hG
    have e : (fun p : ℝ × ℝ => iteratedDeriv (i + 1) (fun m => F (p.1, m)) p.2)
        = fun p : ℝ × ℝ => iteratedDeriv i (fun m => fderiv ℝ F (p.1, m) (0, 1)) p.2 := by
      funext p
      rw [iteratedDeriv_succ', show deriv (fun m => F (p.1, m))
        = fun m => fderiv ℝ F (p.1, m) (0, 1) from funext fun m => hd p.1 m]
    rw [e]
    exact h

end TestFnAux

open TestFnAux

theorem Pfam_good {Θ χ : ℝ → ℝ} (hΘ : ContDiff ℝ 4 Θ) (hχ : ContDiff ℝ 4 χ)
    (hs : ∀ m, m ≤ 1 / 4 ∨ 1 / 2 ≤ m → χ m = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ H : ℝ, 0 < H → H ≤ 1 → GoodP B (Pfam Θ χ H) := by
  have hF : ContDiff ℝ ((1 + 3 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ => Pfam Θ χ p.1 p.2) := by
    have h1 : ContDiff ℝ ((1 + 3 : ℕ) : WithTop ℕ∞) Θ := by exact_mod_cast hΘ
    have h2 : ContDiff ℝ ((1 + 3 : ℕ) : WithTop ℕ∞) χ := by exact_mod_cast hχ
    have h3 : ContDiff ℝ ((1 + 3 : ℕ) : WithTop ℕ∞) mu := mu_contDiff
    unfold Pfam
    fun_prop
  have hb : ∀ i : ℕ, i ≤ 3 → ∃ C : ℝ, ∀ H ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℝ,
      |iteratedDeriv i (Pfam Θ χ H) m| ≤ C := by
    intro i hi
    have hc : Continuous fun p : ℝ × ℝ => iteratedDeriv i (Pfam Θ χ p.1) p.2 :=
      (contDiff_iteratedDeriv_snd i 0 _ (hF.of_le (by norm_cast; omega))).continuous
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, fun H hH m => ?_⟩
    by_cases hm : m ∈ Set.Icc (0 : ℝ) 1
    · exact hC (H, m) ⟨hH, hm⟩
    · have h0 : Pfam Θ χ H =ᶠ[𝓝 m] fun _ => (0 : ℝ) := by
        have : m < 1 / 4 ∨ 1 / 2 < m := by
          by_contra hcon
          push Not at hcon
          exact hm ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
        rcases this with h | h
        · filter_upwards [Iio_mem_nhds h] with x hx
          simp [Pfam, hs x (Or.inl (le_of_lt hx))]
        · filter_upwards [Ioi_mem_nhds h] with x hx
          simp [Pfam, hs x (Or.inr (le_of_lt hx))]
      rw [h0.iteratedDeriv_eq i]
      have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC (0, 0) (by simp))
      simpa [iteratedDeriv_const] using hC0
  choose! C hC using hb
  refine ⟨1 + ∑ i ∈ Finset.range 4, |C i|, by positivity, fun H hH hH1 => ⟨?_, ?_, ?_⟩⟩
  · have : ContDiff ℝ ((1 + 3 : ℕ) : WithTop ℕ∞) (Pfam Θ χ H) :=
      hF.comp (contDiff_const.prodMk contDiff_id)
    exact this.of_le (by norm_cast)
  · intro m hm
    simp [Pfam, hs m hm]
  · intro i hi m
    have h1 := hC i hi H ⟨hH.le, hH1⟩ m
    have h2 : |C i| ≤ ∑ i ∈ Finset.range 4, |C i| :=
      Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith [le_abs_self (C i)]

theorem cId_Pfam {Θ χ : ℝ → ℝ} (hΘ : Differentiable ℝ Θ) (hχ : Differentiable ℝ χ) {H : ℝ}
    (hH : 0 < H) (m : ℝ) :
    cId H (Pfam Θ χ H) m = -(deriv χ m) * (1 + m ^ 2) * Θ (H * mu m)
      - χ m * m * (H * mu m) * deriv Θ (H * mu m) := by
  have hm := mu_pos m
  have hm2 := mu_sq m
  unfold cId
  rw [(Pfam_hasDerivAt hΘ hχ H m).deriv]
  unfold Pfam
  rw [← hm2]
  field_simp
  ring

theorem cG_Pfam {Θ χ : ℝ → ℝ} (hΘ : Differentiable ℝ Θ) (hχ : Differentiable ℝ χ) {H : ℝ}
    (hH : 0 < H) (m : ℝ) :
    cG (Pfam Θ χ H) m = (H * mu m) * (deriv χ m * (1 + m ^ 2) * Θ (H * mu m)
      + m * χ m * (Θ (H * mu m) + (H * mu m) * deriv Θ (H * mu m))) := by
  have hm := mu_pos m
  have hm2 := mu_sq m
  unfold cG
  rw [(Pfam_hasDerivAt hΘ hχ H m).deriv]
  unfold Pfam
  rw [← hm2]
  field_simp
  ring

theorem integral_cId_Pfam {Θ χ : ℝ → ℝ} (hΘ : ContDiff ℝ 4 Θ) (hχ : ContDiff ℝ 4 χ)
    (hs : ∀ m, m ≤ 1 / 4 ∨ 1 / 2 ≤ m → χ m = 0) {R : ℝ} (hR : 0 < R) :
    ∫ m in (1 / 4 : ℝ)..(1 / 2), cId (R / mu m) (Pfam Θ χ (R / mu m)) m / (1 + m ^ 2)
      = (∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) * (-(R * deriv Θ R)) := by
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
  have hc : Continuous fun m : ℝ => χ m * m / (1 + m ^ 2) :=
    (hχ.continuous.mul continuous_id).div (by fun_prop) fun m => by positivity
  have e : ∀ m : ℝ, cId (R / mu m) (Pfam Θ χ (R / mu m)) m / (1 + m ^ 2)
      = deriv χ m * (-Θ R) + χ m * m / (1 + m ^ 2) * (-(R * deriv Θ R)) := by
    intro m
    have hm := mu_pos m
    rw [cId_Pfam (hΘ.differentiable (by norm_num)) (hχ.differentiable (by norm_num))
      (div_pos hR hm) m, div_mul_cancel₀ _ hm.ne']
    have : (1 + m ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have h0 : ∫ m in (1 / 4 : ℝ)..(1 / 2), deriv χ m = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hχ.differentiable (by norm_num) x)
      (hdχ.intervalIntegrable _ _), hs _ (Or.inr le_rfl), hs _ (Or.inl le_rfl), sub_zero]
  simp only [e]
  have i1 : ∀ c : ℝ, IntervalIntegrable (fun m => deriv χ m * c) volume (1 / 4) (1 / 2) :=
    fun c => (hdχ.mul continuous_const).intervalIntegrable _ _
  have i2 : ∀ c : ℝ, IntervalIntegrable (fun m => χ m * m / (1 + m ^ 2) * c) volume
      (1 / 4) (1 / 2) := fun c => (hc.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1 _) (i2 _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, h0, zero_mul, zero_add]

theorem integral_cG_Pfam {Θ χ : ℝ → ℝ} (hΘ : ContDiff ℝ 4 Θ) (hχ : ContDiff ℝ 4 χ)
    (hs : ∀ m, m ≤ 1 / 4 ∨ 1 / 2 ≤ m → χ m = 0) {R : ℝ} (hR : 0 < R) :
    ∫ m in (1 / 4 : ℝ)..(1 / 2), cG (Pfam Θ χ (R / mu m)) m / (1 + m ^ 2)
      = (∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) * (R * (Θ R + R * deriv Θ R)) := by
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
  have hc : Continuous fun m : ℝ => χ m * m / (1 + m ^ 2) :=
    (hχ.continuous.mul continuous_id).div (by fun_prop) fun m => by positivity
  have e : ∀ m : ℝ, cG (Pfam Θ χ (R / mu m)) m / (1 + m ^ 2)
      = deriv χ m * (R * Θ R) + χ m * m / (1 + m ^ 2) * (R * (Θ R + R * deriv Θ R)) := by
    intro m
    have hm := mu_pos m
    rw [cG_Pfam (hΘ.differentiable (by norm_num)) (hχ.differentiable (by norm_num))
      (div_pos hR hm) m, div_mul_cancel₀ _ hm.ne']
    have : (1 + m ^ 2) ≠ 0 := by positivity
    field_simp
  have h0 : ∫ m in (1 / 4 : ℝ)..(1 / 2), deriv χ m = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hχ.differentiable (by norm_num) x)
      (hdχ.intervalIntegrable _ _), hs _ (Or.inr le_rfl), hs _ (Or.inl le_rfl), sub_zero]
  simp only [e]
  have i1 : ∀ c : ℝ, IntervalIntegrable (fun m => deriv χ m * c) volume (1 / 4) (1 / 2) :=
    fun c => (hdχ.mul continuous_const).intervalIntegrable _ _
  have i2 : ∀ c : ℝ, IntervalIntegrable (fun m => χ m * m / (1 + m ^ 2) * c) volume
      (1 / 4) (1 / 2) := fun c => (hc.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1 _) (i2 _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, h0, zero_mul, zero_add]

namespace TestFnAux

/-- Decreasing smooth profile, `1` up to `3/5` and `0` from `9/10` on. -/
noncomputable def w1 (R : ℝ) : ℝ := 1 - Real.smoothTransition ((R - 3 / 5) / (3 / 10))

/-- The weight: `w1` switched off below `ε/2`. -/
noncomputable def ww (ε R : ℝ) : ℝ := cut (R / ε) * w1 R

/-- For `0 < ε ≤ 1/4`, the part of `w1` removed near `0`, that is, `w1 - ww ε`. -/
noncomputable def vv (ε R : ℝ) : ℝ := 1 - cut (R / ε)

/-- The integrand of `Th`. -/
noncomputable def ps (ε z : ℝ) : ℝ := ww ε z / z ^ 3

/-- Tail integral of `w/z³`. -/
noncomputable def Th (ε R : ℝ) : ℝ := ∫ z in R..1, ps ε z

/-- `∫ w1` over the whole range. -/
noncomputable def KK : ℝ := ∫ z in (0 : ℝ)..(mu (1 / 2)), w1 z

/-- The first moment of `-w1'` over `[R, ∞)`, written without derivatives. -/
noncomputable def Y (R : ℝ) : ℝ := R * w1 R + ∫ z in R..(mu (1 / 2)), w1 z

theorem r0_lo : 11 / 10 ≤ mu (1 / 2) := by
  unfold mu
  exact Real.le_sqrt_of_sq_le (by norm_num)

theorem r0_hi : mu (1 / 2) ≤ 6 / 5 := by
  unfold mu
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem w1_contDiff {n : ℕ∞} : ContDiff ℝ n w1 := by
  unfold w1
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem cut_contDiff {n : ℕ∞} (ε : ℝ) : ContDiff ℝ n (fun R => cut (R / ε)) := by
  unfold cut
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem ww_contDiff {n : ℕ∞} (ε : ℝ) : ContDiff ℝ n (ww ε) :=
  (cut_contDiff ε).mul w1_contDiff

theorem w1_cont : Continuous w1 := (w1_contDiff (n := 0)).continuous

theorem ww_cont (ε : ℝ) : Continuous (ww ε) := (ww_contDiff (n := 0) ε).continuous

theorem st_mono : Monotone Real.smoothTransition := by
  exact Real.smoothTransition.monotone

theorem w1_anti : Antitone w1 := by
  intro a b h
  unfold w1
  have : Real.smoothTransition ((a - 3 / 5) / (3 / 10))
      ≤ Real.smoothTransition ((b - 3 / 5) / (3 / 10)) := st_mono (by gcongr)
  linarith

theorem w1_nonneg (R : ℝ) : 0 ≤ w1 R := by
  unfold w1
  linarith [Real.smoothTransition.le_one ((R - 3 / 5) / (3 / 10))]

theorem w1_le_one (R : ℝ) : w1 R ≤ 1 := by
  unfold w1
  linarith [Real.smoothTransition.nonneg ((R - 3 / 5) / (3 / 10))]

theorem w1_one {R : ℝ} (h : R ≤ 3 / 5) : w1 R = 1 := by
  unfold w1
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem w1_zero {R : ℝ} (h : 9 / 10 ≤ R) : w1 R = 0 := by
  unfold w1
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem cut_zero {ε R : ℝ} (hε : 0 < ε) (h : R ≤ ε / 2) : cut (R / ε) = 0 := by
  unfold cut
  apply Real.smoothTransition.zero_of_nonpos
  have : R / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
  linarith

theorem cut_one {ε R : ℝ} (hε : 0 < ε) (h : ε ≤ R) : cut (R / ε) = 1 := by
  unfold cut
  apply Real.smoothTransition.one_of_one_le
  have : 1 ≤ R / ε := by rw [le_div_iff₀ hε]; linarith
  linarith

theorem cut_nonneg (s : ℝ) : 0 ≤ cut s := Real.smoothTransition.nonneg _

theorem cut_le_one (s : ℝ) : cut s ≤ 1 := Real.smoothTransition.le_one _

theorem vv_anti {ε : ℝ} (hε : 0 < ε) : Antitone (vv ε) := by
  intro a b h
  unfold vv cut
  have : Real.smoothTransition (2 * (a / ε) - 1) ≤ Real.smoothTransition (2 * (b / ε) - 1) :=
    st_mono (by gcongr)
  linarith

theorem ww_eq {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (R : ℝ) : ww ε R = w1 R - vv ε R := by
  unfold ww vv
  rcases le_total R ε with h | h
  · rw [w1_one (by linarith)]; ring
  · rw [cut_one hε h]; ring

theorem ww_nonneg (ε R : ℝ) : 0 ≤ ww ε R := mul_nonneg (cut_nonneg _) (w1_nonneg _)

theorem ww_le (ε R : ℝ) : ww ε R ≤ w1 R := by
  unfold ww
  have := mul_le_mul_of_nonneg_right (cut_le_one (R / ε)) (w1_nonneg R)
  linarith

theorem ww_low {ε R : ℝ} (hε : 0 < ε) (h : R ≤ ε / 2) : ww ε R = 0 := by
  unfold ww; rw [cut_zero hε h, zero_mul]

theorem ww_high {ε R : ℝ} (h : 9 / 10 ≤ R) : ww ε R = 0 := by
  unfold ww; rw [w1_zero h, mul_zero]

theorem ps_contDiff {n : ℕ∞} {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ n (ps ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have : ps ε =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)] with x hx
      unfold ps
      rw [ww_low hε (le_of_lt hx), zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact (ww_contDiff ε).contDiffAt.div (by fun_prop) (pow_ne_zero 3 hz)

theorem ps_cont {ε : ℝ} (hε : 0 < ε) : Continuous (ps ε) :=
  (ps_contDiff (n := 0) hε).continuous

theorem Th_hasDerivAt {ε : ℝ} (hε : 0 < ε) (R : ℝ) : HasDerivAt (Th ε) (-ps ε R) R := by
  unfold Th
  exact intervalIntegral.integral_hasDerivAt_left ((ps_cont hε).intervalIntegrable _ _)
    ((ps_cont hε).stronglyMeasurableAtFilter _ _) (ps_cont hε).continuousAt

theorem Th_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 4 (Th ε) := by
  have h : ContDiff ℝ ((3 : WithTop ℕ∞) + 1) (Th ε) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun R => (Th_hasDerivAt hε R).differentiableAt, by simp, ?_⟩
    have e : deriv (Th ε) = fun R => -ps ε R := funext fun R => (Th_hasDerivAt hε R).deriv
    rw [e]
    exact (ps_contDiff (n := 3) hε).neg
  have e : (3 : WithTop ℕ∞) + 1 = 4 := by norm_num
  rwa [e] at h

theorem Th_high {ε R : ℝ} (h : 9 / 10 ≤ R) : Th ε R = 0 := by
  unfold Th
  have : ∀ z ∈ Set.uIcc R 1, ps ε z = 0 := by
    intro z hz
    have h1 : 9 / 10 ≤ z := le_trans (le_min h (by norm_num)) hz.1
    unfold ps
    rw [ww_high h1, zero_div]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) this]
  simp

theorem ps_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℝ) : 0 ≤ ps ε z := by
  unfold ps
  rcases le_total z 0 with h | h
  · rw [ww_low hε (by linarith), zero_div]
  · exact div_nonneg (ww_nonneg _ _) (by positivity)

theorem Th_nonneg {ε : ℝ} (hε : 0 < ε) (R : ℝ) : 0 ≤ Th ε R := by
  rcases le_total R 1 with h | h
  · exact intervalIntegral.integral_nonneg h fun z _ => ps_nonneg hε z
  · rw [Th_high (by linarith)]

/-- If `w ≤ c` on `[R, ∞)` then `R² Θ(R) ≤ c/2`. -/
theorem Th_le {ε R c : ℝ} (hε : 0 < ε) (hR : 0 < R) (hc : 0 ≤ c)
    (h : ∀ z, R ≤ z → ww ε z ≤ c) : R ^ 2 * Th ε R ≤ c / 2 := by
  rcases le_total R 1 with h1 | h1
  swap
  · rw [Th_high (by linarith)]; linarith
  have hne : ∀ z ∈ Set.uIcc R 1, z ≠ 0 := by
    intro z hz
    rw [Set.uIcc_of_le h1] at hz
    exact (lt_of_lt_of_le hR hz.1).ne'
  have hco : ContinuousOn (fun z : ℝ => c / z ^ 3) (Set.uIcc R 1) :=
    continuousOn_const.div (by fun_prop) fun z hz => pow_ne_zero 3 (hne z hz)
  have hI : ∫ z in R..1, c / z ^ 3 = -(c / 2) / 1 ^ 2 - -(c / 2) / R ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => -(c / 2) / z ^ 2) ?_
      hco.intervalIntegrable
    intro z hz
    have hz0 := hne z hz
    have := (hasDerivAt_const z (-(c / 2))).div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz0)
    refine this.congr_deriv ?_
    field_simp
    ring
  have hle : Th ε R ≤ ∫ z in R..1, c / z ^ 3 := by
    refine intervalIntegral.integral_mono_on h1 ((ps_cont hε).intervalIntegrable _ _)
      hco.intervalIntegrable fun z hz => ?_
    have hz0 : 0 < z := lt_of_lt_of_le hR hz.1
    unfold ps
    exact div_le_div_of_nonneg_right (h z hz.1) (by positivity)
  rw [hI] at hle
  have h2 : R ^ 2 * Th ε R ≤ R ^ 2 * (-(c / 2) / 1 ^ 2 - -(c / 2) / R ^ 2) := by gcongr
  have h3 : R ^ 2 * (-(c / 2) / 1 ^ 2 - -(c / 2) / R ^ 2) = c / 2 - R ^ 2 * (c / 2) := by
    field_simp
    ring
  nlinarith [mul_nonneg (sq_nonneg R) hc]

/-- `Bc/R`. -/
noncomputable def ph (ε R : ℝ) : ℝ := R ^ 2 * Th ε R - ww ε R

/-- An antiderivative of `ph`. -/
noncomputable def G (ε R : ℝ) : ℝ := R ^ 3 * Th ε R / 3 - 2 / 3 * ∫ z in (0 : ℝ)..R, ww ε z

theorem Bc_eq (ε R : ℝ) : Bc (ww ε) (Th ε) R = R * ph ε R := by
  unfold Bc ph; ring

theorem G_hasDerivAt {ε : ℝ} (hε : 0 < ε) (R : ℝ) : HasDerivAt (G ε) (ph ε R) R := by
  have h1 : HasDerivAt (fun R => ∫ z in (0 : ℝ)..R, ww ε z) (ww ε R) R :=
    intervalIntegral.integral_hasDerivAt_right ((ww_cont ε).intervalIntegrable _ _)
      ((ww_cont ε).stronglyMeasurableAtFilter _ _) (ww_cont ε).continuousAt
  have h2 := (((hasDerivAt_pow 3 R).mul (Th_hasDerivAt hε R)).div_const 3).sub
    (h1.const_mul (2 / 3))
  have key : R ^ 3 * ps ε R = ww ε R := by
    unfold ps
    rcases eq_or_ne R 0 with rfl | hz
    · rw [ww_low hε (by linarith)]; simp
    · field_simp
  refine h2.congr_deriv ?_
  unfold ph
  have e : R ^ 3 * -ps ε R = -ww ε R := by rw [mul_neg, key]
  rw [e]
  push_cast
  ring

theorem ph_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (ph ε) := by
  unfold ph
  have h1 : ContDiff ℝ 1 (Th ε) := (Th_contDiff hε).of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (ww ε) := ww_contDiff (n := 1) ε
  fun_prop

theorem ph_lip {ε : ℝ} (hε : 0 < ε) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.Icc (0 : ℝ) 2,
    ∀ y ∈ Set.Icc (0 : ℝ) 2, |ph ε y - ph ε x| ≤ L * |y - x| := by
  have hc : Continuous (deriv (ph ε)) := (ph_contDiff hε).continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨L, le_trans (norm_nonneg _) (hL 0 (by norm_num)), fun x hx y hy => ?_⟩
  exact (convex_Icc (0 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => ((ph_contDiff hε).differentiable (by norm_num)) z) hL hx hy

/-- One step of the Riemann sum. -/
theorem riemann_step {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 2, |ph ε y - ph ε x| ≤ L * |y - x|)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    (b - a) * ph ε b ≤ G ε b - G ε a + L * (b - a) ^ 2 := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (G ε) (ph ε) hab
    (fun x _ => (G_hasDerivAt hε x).continuousAt.continuousWithinAt)
    fun x _ => G_hasDerivAt hε x
  have hba : 0 < b - a := by linarith
  have e : G ε b - G ε a = (b - a) * ph ε c := by
    rw [he]; field_simp
  have h1 := h c ⟨by linarith [hc.1], by linarith [hc.2]⟩ b ⟨by linarith, hb⟩
  have h2 : |b - c| ≤ b - a := by
    rw [abs_of_nonneg (by linarith [hc.2])]; linarith [hc.1]
  have h3 : ph ε b - ph ε c ≤ L * (b - a) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hL))
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h3 hba.le]

theorem ph_nonpos {ε R : ℝ} (hε : 0 < ε) (h : ε ≤ R) : ph ε R ≤ 0 := by
  have hw : ww ε R = w1 R := by unfold ww; rw [cut_one hε h, one_mul]
  have := Th_le (c := ww ε R) hε (lt_of_lt_of_le hε h) (ww_nonneg _ _) fun z hz => by
    rw [hw]; exact (ww_le ε z).trans (w1_anti hz)
  unfold ph
  linarith [ww_nonneg ε R]

theorem ph_le_half {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) : ph ε R ≤ 1 / 2 := by
  have := Th_le (c := 1) hε hR zero_le_one fun z _ => (ww_le ε z).trans (w1_le_one z)
  unfold ph
  linarith [ww_nonneg ε R]

/-- Positive part of the coefficient, in telescoping form. -/
theorem Bp_step {ε a b : ℝ} (hε : 0 < ε) (hab : a < b) (hb : 0 < b) :
    (b - a) * max (ph ε b) (2 * ph ε b)
      ≤ (b - a) * ph ε b + (min b ε - min a ε) / 2 := by
  have hba : 0 < b - a := by linarith
  rcases le_total ε b with h | h
  · have h0 := ph_nonpos hε h
    rw [max_eq_left (by linarith)]
    have : min a ε ≤ min b ε := min_le_min_right _ hab.le
    linarith
  · have h0 := ph_le_half hε hb
    rw [min_eq_left h, min_eq_left (hab.le.trans h)]
    have : max (ph ε b) (2 * ph ε b) ≤ ph ε b + 1 / 2 := max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hba.le]

theorem Bp_eq {ε R : ℝ} (hR : 0 ≤ R) :
    Bp (ww ε) (Th ε) R = R * max (ph ε R) (2 * ph ε R) := by
  unfold Bp
  rw [Bc_eq, mul_max_of_nonneg _ _ hR]
  congr 1
  ring

theorem int_ww_ge {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    KK - ε ≤ ∫ z in (0 : ℝ)..(mu (1 / 2)), ww ε z := by
  have hr := r0_lo
  have hi1 : ∀ a b, IntervalIntegrable w1 volume a b := fun a b => w1_cont.intervalIntegrable a b
  have hi2 : ∀ a b, IntervalIntegrable (ww ε) volume a b :=
    fun a b => (ww_cont ε).intervalIntegrable a b
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi1 0 ε) (hi1 ε (mu (1 / 2)))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi2 0 ε) (hi2 ε (mu (1 / 2)))
  have h1 : ∫ z in (0 : ℝ)..ε, w1 z ≤ ε := by
    have := intervalIntegral.integral_mono_on hε.le (hi1 0 ε)
      (intervalIntegrable_const (c := (1 : ℝ))) fun z _ => w1_le_one z
    simpa using this
  have h2 : 0 ≤ ∫ z in (0 : ℝ)..ε, ww ε z :=
    intervalIntegral.integral_nonneg hε.le fun z _ => ww_nonneg ε z
  have h3 : ∫ z in ε..(mu (1 / 2)), w1 z = ∫ z in ε..(mu (1 / 2)), ww ε z := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by linarith)] at hz
    simp only [ww]
    rw [cut_one hε hz.1, one_mul]
  unfold KK
  linarith

theorem KK_ge : 1 / 4 ≤ KK := by
  have hr := r0_lo
  have hi1 : ∀ a b, IntervalIntegrable w1 volume a b := fun a b => w1_cont.intervalIntegrable a b
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi1 0 (1 / 4))
    (hi1 (1 / 4) (mu (1 / 2)))
  have h2 : 0 ≤ ∫ z in (1 / 4 : ℝ)..(mu (1 / 2)), w1 z :=
    intervalIntegral.integral_nonneg (by linarith) fun z _ => w1_nonneg z
  have h3 : ∫ z in (0 : ℝ)..(1 / 4), w1 z = ∫ z in (0 : ℝ)..(1 / 4), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hz
    exact w1_one (by linarith [hz.2])
  rw [intervalIntegral.integral_const] at h3
  simp only [smul_eq_mul] at h3
  unfold KK
  linarith

theorem Y_low {R : ℝ} (h : R ≤ 3 / 5) (h0 : 0 ≤ R) : Y R = KK := by
  have hi1 : ∀ a b, IntervalIntegrable w1 volume a b := fun a b => w1_cont.intervalIntegrable a b
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi1 0 R) (hi1 R (mu (1 / 2)))
  have h3 : ∫ z in (0 : ℝ)..R, w1 z = ∫ z in (0 : ℝ)..R, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le h0] at hz
    exact w1_one (by linarith [hz.2])
  rw [intervalIntegral.integral_const] at h3
  simp only [smul_eq_mul] at h3
  unfold Y KK
  rw [w1_one h]
  linarith

theorem Y_high {R : ℝ} (h : 9 / 10 ≤ R) : Y R = 0 := by
  have hr := r0_lo
  have h3 : ∫ z in R..(mu (1 / 2)), w1 z = ∫ z in R..(mu (1 / 2)), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    exact w1_zero (le_trans (le_min h (by linarith)) hz.1)
  unfold Y
  rw [h3, w1_zero h]
  simp

theorem Y_step {a b : ℝ} (hab : a ≤ b) : (w1 a - w1 b) * a ≤ Y a - Y b := by
  have hi1 : ∀ a b, IntervalIntegrable w1 volume a b := fun a b => w1_cont.intervalIntegrable a b
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi1 a b) (hi1 b (mu (1 / 2)))
  have h1 : (b - a) * w1 b ≤ ∫ z in a..b, w1 z := by
    have := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := w1 b))
      (hi1 a b) fun z hz => w1_anti hz.2
    simpa using this
  unfold Y
  linarith

/-- A shifted sum along the grid telescopes in blocks of length `M`. -/
theorem sum_shift {F : ℝ → ℝ} {r : ℕ → ℝ} {t c : ℝ} {J M : ℕ}
    (h0 : ∀ i < M, F ((1 + t) * r i) = 0) (hr : ∀ j, (1 + t) * r (j + M) = r j)
    (hc : ∀ i, J ≤ i → F (r i) = c) :
    ∑ i ∈ Finset.range (J + M), (F (r i) - F ((1 + t) * r i)) = M * c := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_add, Nat.add_comm J M, Finset.sum_range_add _ M J,
    Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_range.1 hi)]
  have e1 : ∑ x ∈ Finset.range M, F (r (J + x)) = M * c := by
    rw [Finset.sum_congr rfl fun x _ => hc (J + x) (Nat.le_add_right _ _)]
    simp
  have e2 : ∑ x ∈ Finset.range J, F ((1 + t) * r (M + x)) = ∑ x ∈ Finset.range J, F (r x) :=
    Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm M x, hr]
  rw [e1, e2]
  ring

/-- Summation by parts along the grid. -/
theorem sum_parts {F : ℝ → ℝ} {r a : ℕ → ℝ} {t : ℝ} {J M : ℕ}
    (h0 : ∀ i < M, F ((1 + t) * r i) = 0) (hr : ∀ j, (1 + t) * r (j + M) = r j)
    (hc : ∀ i, J ≤ i → F (r i) = 0) :
    ∑ j ∈ Finset.range J, F (r j) * (a j - a (j + M))
      = ∑ i ∈ Finset.range (J + M), (F (r i) - F ((1 + t) * r i)) * a i := by
  simp only [sub_mul, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_add, Nat.add_comm J M,
    Finset.sum_range_add _ M J]
  have e1 : ∑ x ∈ Finset.range M, F (r (J + x)) * a (J + x) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hc _ (Nat.le_add_right _ _), zero_mul]
  have e2 : ∑ x ∈ Finset.range M, F ((1 + t) * r x) * a x = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [h0 x (Finset.mem_range.1 hx), zero_mul]
  have e3 : ∑ x ∈ Finset.range J, F ((1 + t) * r (M + x)) * a (M + x)
      = ∑ x ∈ Finset.range J, F (r x) * a (x + M) :=
    Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm M x, hr]
  rw [e1, e2, e3]
  ring

/-- The grid ratio. -/
noncomputable def qq (t : ℝ) (M : ℕ) : ℝ := (1 + t) ^ (-(1 : ℝ) / M)

theorem rad_succ {t : ℝ} (ht : 0 < t) (M j : ℕ) : rad t M (j + 1) = qq t M * rad t M j := by
  unfold rad qq
  have e : -((j + 1 : ℕ) : ℝ) / M = -(1 : ℝ) / M + -(j : ℝ) / M := by push_cast; ring
  rw [e, Real.rpow_add (by linarith)]
  ring

theorem rad_shift {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) (j : ℕ) :
    (1 + t) * rad t M (j + M) = rad t M j := by
  unfold rad
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have e : -((j + M : ℕ) : ℝ) / M = -(j : ℝ) / M + -1 := by push_cast; field_simp; ring
  have h1 : (1 + t) ≠ 0 := by linarith
  rw [e, Real.rpow_add (by linarith), Real.rpow_neg_one]
  field_simp

theorem rad_zero (t : ℝ) (M : ℕ) : rad t M 0 = mu (1 / 2) := by
  unfold rad; simp

theorem rad_pos {t : ℝ} (ht : 0 < t) (M j : ℕ) : 0 < rad t M j :=
  mul_pos (mu_pos _) (Real.rpow_pos_of_pos (by linarith) _)

theorem qq_pos {t : ℝ} (ht : 0 < t) (M : ℕ) : 0 < qq t M := Real.rpow_pos_of_pos (by linarith) _

theorem qq_pow {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) : (1 + t) * qq t M ^ M = 1 := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  unfold qq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hM',
    Real.rpow_neg_one]
  exact mul_inv_cancel₀ (by linarith)

theorem qq_lt {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) : qq t M < 1 := by
  by_contra h
  have h1 := one_le_pow₀ (n := M) (not_lt.1 h)
  nlinarith [qq_pow ht hM]

theorem qq_gap_le {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) : M * (1 - qq t M) ≤ t := by
  have hq := qq_pos ht M
  have hq1 := qq_lt ht hM
  have hb := one_add_mul_le_pow (a := (qq t M)⁻¹ - 1)
    (by have := inv_pos.2 hq; linarith) M
  have e : (1 + ((qq t M)⁻¹ - 1)) ^ M = 1 + t := by
    rw [add_sub_cancel, inv_pow]
    exact inv_eq_of_mul_eq_one_left (qq_pow ht hM)
  rw [e] at hb
  have h1 : 1 - qq t M ≤ (qq t M)⁻¹ - 1 := by
    have : 0 ≤ (qq t M)⁻¹ * (1 - qq t M) ^ 2 := by positivity
    have e2 : (qq t M)⁻¹ * (1 - qq t M) ^ 2 = (qq t M)⁻¹ - 2 + qq t M := by
      field_simp
      ring
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) M)
  linarith

theorem qq_gap_ge {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) :
    t ≤ (1 + t) * (M * (1 - qq t M)) := by
  have hq := qq_pos ht M
  have hb := one_add_mul_le_pow (a := qq t M - 1) (by linarith) M
  rw [add_sub_cancel] at hb
  have h := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 + t by linarith)
  rw [qq_pow ht hM] at h
  linarith

theorem rad_lt {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) (j : ℕ) :
    rad t M (j + 1) < rad t M j := by
  rw [rad_succ ht]
  nlinarith [rad_pos ht M j, qq_lt ht hM]

theorem rad_anti {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) : Antitone (rad t M) :=
  antitone_nat_of_succ_le fun j => (rad_lt ht hM j).le

theorem rad_le {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) (j : ℕ) : rad t M j ≤ 6 / 5 :=
  ((rad_anti ht hM (Nat.zero_le j)).trans_eq (rad_zero t M)).trans r0_hi

theorem rad_first {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) {i : ℕ} (hi : i < M) :
    11 / 10 ≤ (1 + t) * rad t M i := by
  have h1 := rad_anti ht hM hi.le
  have h2 := rad_shift ht hM 0
  rw [zero_add, rad_zero] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + t by linarith)
  linarith [r0_lo]

/-- The contribution of the values `a`. -/
theorem sum_a_le {δ ε ε' t β : ℝ} {M J : ℕ} {a : ℕ → ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (ht : 0 < t) (ht1 : t < 1 / 20) (hM : 0 < M) (hJ : rad t M J ≤ ε / 2)
    (h1 : ∀ j < J + M, β - ε' ≤ a j)
    (h3 : ∀ j < J + M, 11 / 20 ≤ rad t M j → rad t M j ≤ 19 / 20 →
      a j ≤ β + 4 / 3 * rad t M j - δ) :
    ∑ j ∈ Finset.range J, ww ε (rad t M j) * (a j - a (j + M))
      ≤ M * (4 / 3 * KK - δ + ε') := by
  have hs := rad_shift ht hM
  have hlow : ∀ i, J ≤ i → rad t M i ≤ ε / 2 := fun i hi => (rad_anti ht hM hi).trans hJ
  have hf : ∀ i < M, 9 / 10 ≤ (1 + t) * rad t M i := fun i hi => by
    linarith [rad_first ht hM hi]
  rw [sum_parts (F := ww ε) (t := t) (fun i hi => ww_high (hf i hi)) hs
    fun i hi => ww_low hε (hlow i hi)]
  have s1 := sum_shift (F := w1) (r := rad t M) (t := t) (c := 1) (J := J) (M := M)
    (fun i hi => w1_zero (hf i hi)) hs fun i hi => w1_one (by linarith [hlow i hi])
  have s2 := sum_shift (F := vv ε) (r := rad t M) (t := t) (c := 1) (J := J) (M := M)
    (fun i hi => by unfold vv; rw [cut_one hε (by linarith [hf i hi]), sub_self]) hs
    fun i hi => by unfold vv; rw [cut_zero hε (hlow i hi), sub_zero]
  have s3 := sum_shift (F := Y) (r := rad t M) (t := t) (c := KK) (J := J) (M := M)
    (fun i hi => Y_high (hf i hi)) hs
    fun i hi => Y_low (by linarith [hlow i hi]) (rad_pos ht M i).le
  have hle : ∀ i ∈ Finset.range (J + M),
      (ww ε (rad t M i) - ww ε ((1 + t) * rad t M i)) * a i
        ≤ (β - δ) * (w1 (rad t M i) - w1 ((1 + t) * rad t M i))
          + 4 / 3 * (Y (rad t M i) - Y ((1 + t) * rad t M i))
          - (β - ε') * (vv ε (rad t M i) - vv ε ((1 + t) * rad t M i)) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have h1i := h1 i hi
    have h3i := h3 i hi
    have hr := rad_pos ht M i
    generalize rad t M i = R at *
    have hR : R ≤ (1 + t) * R := by nlinarith
    have d1 : 0 ≤ w1 R - w1 ((1 + t) * R) := sub_nonneg.2 (w1_anti hR)
    have d2 : 0 ≤ vv ε R - vv ε ((1 + t) * R) := sub_nonneg.2 (vv_anti hε hR)
    have y := Y_step hR
    have m2 := mul_le_mul_of_nonneg_left h1i d2
    have m1 : (w1 R - w1 ((1 + t) * R)) * a i
        ≤ (w1 R - w1 ((1 + t) * R)) * (β + 4 / 3 * R - δ) := by
      by_cases hA : 11 / 20 ≤ R
      · by_cases hB : R ≤ 19 / 20
        · exact mul_le_mul_of_nonneg_left (h3i hA hB) d1
        · rw [w1_zero (by linarith : 9 / 10 ≤ R), w1_zero (by linarith)]; simp
      · rw [w1_one (by linarith : R ≤ 3 / 5), w1_one (by nlinarith)]; simp
    rw [ww_eq hε hε4, ww_eq hε hε4]
    linarith
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, s1, s2, s3]
  apply le_of_eq
  ring

/-- The contribution of the coefficients `Bp`, before division by the grid step. -/
theorem sum_Bp_le {ε t L : ℝ} {M J : ℕ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hL : 0 ≤ L)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 2, |ph ε y - ph ε x| ≤ L * |y - x|)
    (ht : 0 < t) (hM : 0 < M) (hJ : rad t M J ≤ ε / 2) :
    (1 - qq t M) * ∑ j ∈ Finset.range J, Bp (ww ε) (Th ε) (rad t M j)
      ≤ -(2 / 3) * (KK - ε) + ε / 2 + 2 * L * (1 - qq t M) := by
  have hq : 0 < 1 - qq t M := by linarith [qq_lt ht hM]
  have hstep : ∀ j ∈ Finset.range J, (1 - qq t M) * Bp (ww ε) (Th ε) (rad t M j)
      ≤ (G ε (rad t M j) - G ε (rad t M (j + 1)))
        + (min (rad t M j) ε - min (rad t M (j + 1)) ε) / 2
        + L * (1 - qq t M) * (6 / 5) * (rad t M j - rad t M (j + 1)) := by
    intro j _
    have hb := rad_pos ht M j
    have ha := rad_pos ht M (j + 1)
    have hab := rad_lt ht hM j
    have hb2 := rad_le ht hM j
    have e : rad t M j - rad t M (j + 1) = (1 - qq t M) * rad t M j := by
      rw [rad_succ ht]; ring
    rw [Bp_eq hb.le, ← mul_assoc, ← e]
    have s1 := Bp_step hε hab hb
    have s2 := riemann_step hε hL h ha.le hab (by linarith)
    have s3 : L * (rad t M j - rad t M (j + 1)) ^ 2
        ≤ L * (1 - qq t M) * (6 / 5) * (rad t M j - rad t M (j + 1)) := by
      have h4 : rad t M j - rad t M (j + 1) ≤ (1 - qq t M) * (6 / 5) := by
        rw [e]; exact mul_le_mul_of_nonneg_left hb2 hq.le
      have h5 := mul_le_mul_of_nonneg_left h4
        (mul_nonneg hL (sub_nonneg.2 hab.le))
      nlinarith
    linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_range_sub', Finset.sum_range_sub' (fun j => min (rad t M j) ε),
    Finset.sum_range_sub' (fun j => rad t M j), rad_zero]
  have hr := r0_lo
  have hr2 := r0_hi
  have hJ0 := rad_pos ht M J
  have g0 : G ε (mu (1 / 2)) ≤ -(2 / 3) * (KK - ε) := by
    unfold G
    rw [Th_high (by linarith)]
    linarith [int_ww_ge hε hε4]
  have gJ : 0 ≤ G ε (rad t M J) := by
    have h3 : ∫ z in (0 : ℝ)..(rad t M J), ww ε z = ∫ z in (0 : ℝ)..(rad t M J), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hJ0.le] at hz
      exact ww_low hε (hz.2.trans hJ)
    unfold G
    rw [h3]
    have := mul_nonneg (pow_nonneg hJ0.le 3) (Th_nonneg hε (rad t M J))
    simp only [intervalIntegral.integral_zero]
    linarith
  have m0 : min (mu (1 / 2)) ε ≤ ε := min_le_right _ _
  have mJ : 0 ≤ min (rad t M J) ε := le_min hJ0.le hε.le
  have l0 : L * (1 - qq t M) * (6 / 5) * (mu (1 / 2) - rad t M J)
      ≤ L * (1 - qq t M) * (6 / 5) * (6 / 5) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have l1 : 0 ≤ L * (1 - qq t M) := by positivity
  linarith

/-- The two contributions together. -/
theorem total_le {δ ε ε' t β L : ℝ} {M J : ℕ} {a : ℕ → ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (hεδ : ε ≤ δ / 40) (hε' : ε' = δ / 10) (hL : 0 ≤ L)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 2, |ph ε y - ph ε x| ≤ L * |y - x|)
    (ht : 0 < t) (ht1 : t < 1 / 20) (hM : 0 < M) (hML : 10 * L / δ ≤ M)
    (hJ : rad t M J ≤ ε / 2) (h1 : ∀ j < J + M, β - ε' ≤ a j)
    (h3 : ∀ j < J + M, 11 / 20 ≤ rad t M j → rad t M j ≤ 19 / 20 →
      a j ≤ β + 4 / 3 * rad t M j - δ) :
    ∑ j ∈ Finset.range J, (ww ε (rad t M j) * (a j - a (j + M))
      + 2 * t * Bp (ww ε) (Th ε) (rad t M j)) ≤ -(δ / 2) * M := by
  have hA := sum_a_le (δ := δ) hε hε4 ht ht1 hM hJ h1 h3
  have hB := sum_Bp_le hε hε4 hL h ht hM hJ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  generalize ∑ j ∈ Finset.range J, ww ε (rad t M j) * (a j - a (j + M)) = S at *
  generalize ∑ j ∈ Finset.range J, Bp (ww ε) (Th ε) (rad t M j) = T at *
  have hp : 0 < 1 - qq t M := by linarith [qq_lt ht hM]
  have g1 := qq_gap_le ht hM
  have g2 := qq_gap_ge ht hM
  have hK := KK_ge
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  generalize 1 - qq t M = p at *
  have hML' : 10 * L ≤ M * δ := by rwa [div_le_iff₀ hδ] at hML
  have k1 : M * p * (KK - ε) ≤ t * (KK - ε) :=
    mul_le_mul_of_nonneg_right g1 (by linarith)
  have k2 : t * ε ≤ 21 / 20 * (M * p) * ε := by
    refine mul_le_mul_of_nonneg_right (g2.trans ?_) hε.le
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k3 : t * (L * p) ≤ 1 / 20 * (L * p) :=
    mul_le_mul_of_nonneg_right ht1.le (by positivity)
  have k4 : p * (10 * L) ≤ p * (M * δ) := mul_le_mul_of_nonneg_left hML' hp.le
  have k5 : p * M * ε ≤ p * M * (δ / 40) := mul_le_mul_of_nonneg_left hεδ (by positivity)
  have k6 := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ 2 * t by linarith)
  have k7 := mul_le_mul_of_nonneg_left hA hp.le
  have k8 : 0 < p * M * δ := by positivity
  subst hε'
  have : p * (S + 2 * t * T) ≤ p * (-(δ / 2) * M) := by
    linarith
  exact le_of_mul_le_mul_left this hp

/-- A smooth nonnegative bump which is nonzero exactly on `(1/4, 1/2)`. -/
noncomputable def ch (m : ℝ) : ℝ :=
  Real.smoothTransition (8 * m - 2) * Real.smoothTransition (4 - 8 * m)

theorem ch_contDiff : ContDiff ℝ 4 ch := by
  unfold ch
  have h : ContDiff ℝ 4 Real.smoothTransition := Real.smoothTransition.contDiff (n := 4)
  exact (h.comp (by fun_prop)).mul (h.comp (by fun_prop))

theorem ch_nonneg (m : ℝ) : 0 ≤ ch m :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem ch_supp (m : ℝ) (h : m ≤ 1 / 4 ∨ 1 / 2 ≤ m) : ch m = 0 := by
  unfold ch
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 4 - 8 * m) (by linarith), mul_zero]

theorem ch_integral_pos : 0 < ∫ m in (1 / 4 : ℝ)..(1 / 2), ch m * m / (1 + m ^ 2) := by
  have hc : Continuous fun m : ℝ => ch m * m / (1 + m ^ 2) :=
    (ch_contDiff.continuous.mul continuous_id).div (by fun_prop) fun m => by positivity
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) ?_
    (by norm_num)
  intro m hm
  have h1 : 0 < ch m := mul_pos (Real.smoothTransition.pos_of_pos (by linarith [hm.1]))
    (Real.smoothTransition.pos_of_pos (by linarith [hm.2]))
  have h2 : 0 < m := by linarith [hm.1]
  positivity

end TestFnAux

theorem exists_testFunctions (δ : ℝ) (hδ : 0 < δ) :
    ∃ (w Θ χ : ℝ → ℝ) (ε δ₂ ε' t₁ : ℝ), 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < δ₂ ∧ 0 < ε' ∧ 0 < t₁ ∧ t₁ ≤ 1 / 2 ∧
      ContDiff ℝ 4 w ∧ ContDiff ℝ 4 Θ ∧ ContDiff ℝ 4 χ ∧
      (∀ R, 0 ≤ w R) ∧ (∀ R, R ≤ ε / 2 ∨ 9 / 10 ≤ R → w R = 0) ∧
      (∀ R, 0 < R → R ^ 3 * deriv Θ R = -w R) ∧ (∀ R, 9 / 10 ≤ R → Θ R = 0) ∧ (∀ R, 0 ≤ Θ R) ∧
      (∀ m, 0 ≤ χ m) ∧ (∀ m, m ≤ 1 / 4 ∨ 1 / 2 ≤ m → χ m = 0) ∧
      0 < (∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) ∧
      ∀ t, 0 < t → t < t₁ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ (J : ℕ) (β : ℝ) (a : ℕ → ℝ),
        rad t M J ≤ ε / 2 →
        (∀ j < J + M, β - ε' ≤ a j) → (∀ j < J + M, a j ≤ β + 4 / 3 * rad t M j + ε') →
        (∀ j < J + M, 11 / 20 ≤ rad t M j → rad t M j ≤ 19 / 20 →
          a j ≤ β + 4 / 3 * rad t M j - δ) →
        ∑ j ∈ Finset.range J,
          (w (rad t M j) * (a j - a (j + M)) + 2 * t * Bp w Θ (rad t M j)) ≤ -δ₂ * M := by
  obtain ⟨ε, hε, hε4, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ δ / 40 :=
    ⟨min (1 / 4) (δ / 40), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨L, hL, hlip⟩ := ph_lip hε
  refine ⟨ww ε, Th ε, ch, ε, δ / 2, δ / 10, 1 / 20, hε, hε4, by positivity, by positivity,
    by norm_num, by norm_num, ww_contDiff (n := 4) ε, Th_contDiff hε, ch_contDiff,
    ww_nonneg ε, ?_, ?_, fun R h => Th_high h, Th_nonneg hε, ch_nonneg, ch_supp,
    ch_integral_pos, ?_⟩
  · rintro R (h | h)
    · exact ww_low hε h
    · exact ww_high h
  · intro R hR
    rw [(Th_hasDerivAt hε R).deriv]
    unfold ps
    field_simp
  · intro t ht ht1
    refine ⟨⌈10 * L / δ⌉₊, fun M hM hM0 J β a hJ h1 _ h3 => ?_⟩
    exact total_le hδ hε hε4 hεδ rfl hL hlip ht ht1 hM0
      ((Nat.le_ceil _).trans (by exact_mod_cast hM)) hJ h1 h3

end AngularPartitionConjectureCounterexample
