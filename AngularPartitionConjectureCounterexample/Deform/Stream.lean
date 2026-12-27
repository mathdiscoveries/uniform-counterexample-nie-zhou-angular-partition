/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Deform.Shear
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The stream function, cut off to a compact set, and its uniform derivative bounds -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.DeformAux

open MeasureTheory Filter Topology

/-- The rotated gradient: a differential `l` is sent to `l I - i l 1`. -/
noncomputable def rot : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ Complex.I) -
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ))

theorem rot_re (l : ℂ →L[ℝ] ℝ) : (rot l).re = l Complex.I := by simp [rot]

theorem rot_im (l : ℂ →L[ℝ] ℝ) : (rot l).im = -l 1 := by simp [rot]

theorem fderiv_lip {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℂ → G} {K : ℝ}
    (hg : ContDiff ℝ 2 g) (hK : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ K) (z w : ℂ) :
    ‖fderiv ℝ g z - fderiv ℝ g w‖ ≤ K * ‖z - w‖ := by
  have c2 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have d2 : Differentiable ℝ (fderiv ℝ g) := c2.differentiable (by norm_num)
  have b3 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K := fun z => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hK z
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => d2 x) (fun x _ => b3 x)
    (Set.mem_univ w) (Set.mem_univ z)

theorem field_of_stream {S : ℂ → ℝ} {K : ℝ} (hS : ContDiff ℝ 3 S)
    (hK : ∀ i ≤ 3, ∀ z, ‖iteratedFDeriv ℝ i S z‖ ≤ K) :
    Field (‖rot‖ * K) (fun z => rot (fderiv ℝ S z)) := by
  have c1 : ContDiff ℝ 2 (fderiv ℝ S) := hS.fderiv_right (by norm_num)
  have d1 : Differentiable ℝ (fderiv ℝ S) := c1.differentiable (by norm_num)
  have b1 : ∀ z, ‖fderiv ℝ S z‖ ≤ K := fun z => by
    rw [← norm_iteratedFDeriv_one]; exact hK 1 (by norm_num) z
  have b2 : ∀ z, ‖fderiv ℝ (fderiv ℝ S) z‖ ≤ K := fun z => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hK 2 (by norm_num) z
  have hF : ∀ z, HasFDerivAt (fun z => rot (fderiv ℝ S z))
      (rot.comp (fderiv ℝ (fderiv ℝ S) z)) z := fun z =>
    rot.hasFDerivAt.comp z (d1 z).hasFDerivAt
  refine ⟨fun z => (hF z).differentiableAt, fun z => ?_, fun z => ?_, fun z w => ?_, fun z => ?_⟩
  · exact (rot.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b1 z) (norm_nonneg _))
  · rw [(hF z).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (b2 z) (norm_nonneg _))
  · rw [(hF z).fderiv, (hF w).fderiv, ← ContinuousLinearMap.comp_sub, mul_assoc]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact fderiv_lip c1 (fun x => by
      rw [norm_iteratedFDeriv_fderiv]; exact hK 3 le_rfl x) z w
  · rw [(hF z).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rot_re,
      rot_im]
    have : IsSymmSndFDerivAt ℝ S z :=
      hS.contDiffAt.isSymmSndFDerivAt (by simp; norm_num)
    rw [this.eq 1 Complex.I]
    ring

theorem exists_bound {g : ℂ → ℝ} (hg : ContDiff ℝ 3 g) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ 3, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖iteratedFDeriv ℝ i g z‖ ≤ K := by
  have h : ∀ i : ℕ, ∃ C : ℝ, i ≤ 3 → ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖iteratedFDeriv ℝ i g z‖ ≤ C := by
    intro i
    by_cases hi : i ≤ 3
    · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
        (hg.continuous_iteratedFDeriv (m := i) (by exact_mod_cast hi)).continuousOn
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using h
  refine ⟨∑ i ∈ Finset.range 4, |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i hi z hz => (hC i hi z hz).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

/-- Cutoff equal to one on the disc of radius `3` and to zero outside the disc of radius `4`. -/
noncomputable def bump : ContDiffBump (0 : ℂ) := ⟨3, 4, by norm_num, by norm_num⟩

/-- A smooth function on the line equal to `1 / x` for `x ≥ ρ / 4`, where `ρ > 0`. -/
noncomputable def rinv (ρ x : ℝ) : ℝ := x / (x ^ 2 + (1 - Real.smoothTransition (4 * x / ρ)))

theorem rinv_eq {ρ x : ℝ} (hρ : 0 < ρ) (hx : ρ / 4 ≤ x) : rinv ρ x = x⁻¹ := by
  have h1 : 1 ≤ 4 * x / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hx0 : x ≠ 0 := by linarith [div_pos hρ (by norm_num : (0 : ℝ) < 4)] |> ne_of_gt
  rw [rinv, Real.smoothTransition.one_of_one_le h1]
  field_simp
  ring

theorem contDiff_transition : ContDiff ℝ 3 Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := 3)

theorem rinv_contDiff (ρ : ℝ) : ContDiff ℝ 3 (rinv ρ) := by
  have h1 : ContDiff ℝ 3 fun x : ℝ => Real.smoothTransition (4 * x / ρ) :=
    contDiff_transition.comp ((contDiff_const.mul contDiff_id).div_const ρ)
  refine contDiff_id.div ((contDiff_id.pow 2).add (contDiff_const.sub h1)) fun x => ?_
  have h2 := Real.smoothTransition.le_one (4 * x / ρ)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have : 0 < x ^ 2 := by positivity
    have h3 : 0 < x ^ 2 + (1 - Real.smoothTransition (4 * x / ρ)) := by linarith
    exact h3.ne'

theorem cut_contDiff (ρ : ℝ) : ContDiff ℝ 3 fun x : ℝ => cut (x / ρ) :=
  contDiff_transition.comp ((contDiff_const.mul (contDiff_id.div_const ρ)).sub contDiff_const)

theorem cut_zero {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ≤ ρ / 2) : cut (x / ρ) = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : x / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
  linarith

/-- Amplitude with the factor `x`. -/
noncomputable def amp0 (ρ : ℝ) (z : ℂ) : ℝ := bump z * (cut (z.re / ρ) * z.re)

/-- Amplitude with the factor `x ^ 2`. -/
noncomputable def amp1 (ρ : ℝ) (z : ℂ) : ℝ := bump z * (cut (z.re / ρ) * z.re ^ 2)

/-- The slope `im / re`, regularised near the vertical axis. -/
noncomputable def slope (ρ : ℝ) (z : ℂ) : ℝ := z.im * rinv ρ z.re

/-- The stream function, cut off to the disc of radius `4`. -/
noncomputable def stream (ρ H : ℝ) (P : ℝ → ℝ) (z : ℂ) : ℝ :=
  (amp0 ρ z + (-H⁻¹) • amp1 ρ z) * P (slope ρ z)

theorem stream_eq (ρ H : ℝ) (P : ℝ → ℝ) (z : ℂ) :
    stream ρ H P z = bump z * (gfun ρ H z.re * P (slope ρ z)) := by
  simp only [stream, amp0, amp1, gfun, smul_eq_mul, div_eq_mul_inv]
  ring

theorem re_contDiff : ContDiff ℝ 3 fun z : ℂ => z.re := Complex.reCLM.contDiff

theorem im_contDiff : ContDiff ℝ 3 fun z : ℂ => z.im := Complex.imCLM.contDiff

theorem bump_contDiff : ContDiff ℝ 3 (bump : ℂ → ℝ) := bump.contDiff (n := 3)

theorem amp0_contDiff (ρ : ℝ) : ContDiff ℝ 3 (amp0 ρ) :=
  bump_contDiff.mul (((cut_contDiff ρ).comp re_contDiff).mul re_contDiff)

theorem amp1_contDiff (ρ : ℝ) : ContDiff ℝ 3 (amp1 ρ) :=
  bump_contDiff.mul (((cut_contDiff ρ).comp re_contDiff).mul (re_contDiff.pow 2))

theorem slope_contDiff (ρ : ℝ) : ContDiff ℝ 3 (slope ρ) :=
  im_contDiff.mul ((rinv_contDiff ρ).comp re_contDiff)

theorem stream_contDiff (ρ H : ℝ) {P : ℝ → ℝ} (hP : ContDiff ℝ 3 P) :
    ContDiff ℝ 3 (stream ρ H P) :=
  ((amp0_contDiff ρ).add ((amp1_contDiff ρ).const_smul (-H⁻¹))).mul (hP.comp (slope_contDiff ρ))

theorem stream_support (ρ H : ℝ) (P : ℝ → ℝ) :
    tsupport (stream ρ H P) ⊆ Metric.closedBall 0 4 := by
  have h : stream ρ H P = fun z => bump z * (gfun ρ H z.re * P (slope ρ z)) :=
    funext (stream_eq ρ H P)
  rw [h]
  refine (tsupport_mul_subset_left (f := (bump : ℂ → ℝ))).trans ?_
  rw [bump.tsupport_eq]
  exact subset_rfl

/-- Derivative bounds for the stream function, uniform in the scale and in the profile. -/
theorem stream_bound (B ρ H₀ : ℝ) (hB : 0 ≤ B) (hH₀ : 0 < H₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (H : ℝ) (P : ℝ → ℝ), H₀ ≤ H → GoodP B P →
      ∀ i ≤ 3, ∀ z, ‖iteratedFDeriv ℝ i (stream ρ H P) z‖ ≤ K := by
  obtain ⟨K0, hK0, h0⟩ := exists_bound (amp0_contDiff ρ) 4
  obtain ⟨K1, hK1, h1⟩ := exists_bound (amp1_contDiff ρ) 4
  obtain ⟨D, hD, h2⟩ := exists_bound (slope_contDiff ρ) 4
  set A := K0 + H₀⁻¹ * K1 with hA
  set E := 6 * B * (D + 1) ^ 3 with hE
  have hH₀i : 0 < H₀⁻¹ := inv_pos.2 hH₀
  have hA0 : 0 ≤ A := by positivity
  have hE0 : 0 ≤ E := by positivity
  refine ⟨8 * (A * E), by positivity, fun H P hH hP i hi z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 4
  swap
  · have : iteratedFDeriv ℝ i (stream ρ H P) z = 0 := by
      by_contra hne
      exact hz (stream_support ρ H P (support_iteratedFDeriv_subset i hne))
    rw [this, norm_zero]
    positivity
  have hHi : ‖-H⁻¹‖ ≤ H₀⁻¹ := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hH₀.trans_le hH))]
    exact inv_anti₀ hH₀ hH
  have ha : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun z => amp0 ρ z + (-H⁻¹) • amp1 ρ z) z‖ ≤ A := by
    intro j hj
    have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have c0 : ContDiffAt ℝ j (amp0 ρ) z := ((amp0_contDiff ρ).of_le hj').contDiffAt
    have c1 : ContDiffAt ℝ j (amp1 ρ) z := ((amp1_contDiff ρ).of_le hj').contDiffAt
    have e : iteratedFDeriv ℝ j (fun z => amp0 ρ z + (-H⁻¹) • amp1 ρ z) z
        = iteratedFDeriv ℝ j (amp0 ρ) z + (-H⁻¹) • iteratedFDeriv ℝ j (amp1 ρ) z := by
      have e1 := iteratedFDeriv_add_apply c0 (c1.const_smul (-H⁻¹))
      have e2 := iteratedFDeriv_const_smul_apply (a := -H⁻¹) c1
      rw [← e2]
      exact e1
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (h0 j hj z hz) ?_)
    rw [norm_smul]
    exact mul_le_mul hHi (h1 j hj z hz) (norm_nonneg _) hH₀i.le
  have hb : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (P ∘ slope ρ) z‖ ≤ E := by
    intro j hj
    have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have h3 := norm_iteratedFDeriv_comp_le hP.smooth (slope_contDiff ρ) hj' z (C := B) (D := D + 1)
      (fun l hl => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hP.bound l (hl.trans hj) _)
      (fun l hl1 hl => (h2 l (hl.trans hj) z hz).trans <| by
        have : (D + 1) ^ 1 ≤ (D + 1) ^ l := pow_le_pow_right₀ (by linarith) hl1
        linarith)
    refine h3.trans ?_
    have f1 : (Nat.factorial j : ℝ) ≤ 6 := by
      have := Nat.factorial_le hj
      exact_mod_cast this
    have f2 : (D + 1) ^ j ≤ (D + 1) ^ 3 := pow_le_pow_right₀ (by linarith) hj
    rw [hE]
    gcongr
  have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  have hm := norm_iteratedFDeriv_mul_le
    ((amp0_contDiff ρ).add ((amp1_contDiff ρ).const_smul (-H⁻¹)))
    (hP.smooth.comp (slope_contDiff ρ)) z hi'
  refine hm.trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * E) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (ha j (by omega)) (hb (i - j) (by omega))
          (norm_nonneg _) hA0) (Nat.cast_nonneg _)
    _ = 2 ^ i * (A * E) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 8 * (A * E) := by
        have : (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end AngularPartitionConjectureCounterexample.DeformAux
