/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Symm.Field

/-! # Reflection average of the deformation field in a thin wedge -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace SymmAux

theorem dir_re (m : ℝ) : (dir m).re = 1 / mu m := rfl

theorem dir_im (m : ℝ) : (dir m).im = m / mu m := rfl

theorem dir_sq (m : ℝ) : (dir m).re ^ 2 + (dir m).im ^ 2 = 1 := by
  have := mu_pos m
  have h := mu_sq m
  rw [dir_re, dir_im]
  field_simp
  linarith

theorem norm_dir (m : ℝ) : ‖dir m‖ = 1 := by
  have h : ‖dir m‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith [dir_sq m]
  nlinarith [norm_nonneg (dir m)]

theorem conj_dir_mul (m : ℝ) : conj (dir m) * dir m = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dir]; simp

/-- The profile is the radial component of the field on the ray of slope `m`. -/
theorem prof_eq_re {ρ H : ℝ} (hρ : 0 < ρ) (P : ℝ → ℝ) (m r : ℝ) :
    prof ρ H P m r = (conj (dir m) * vField ρ H P (dir m * (r : ℂ))).re := by
  have hμ := mu_pos m
  have h2 := mu_sq m
  have hre : (dir m * (r : ℂ)).re = r / mu m := by
    rw [Complex.re_mul_ofReal, dir_re]; ring
  have him : (dir m * (r : ℂ)).im = m * (r / mu m) := by
    rw [Complex.im_mul_ofReal, dir_im]; ring
  rcases eq_or_ne r 0 with rfl | hr
  · rw [vField_zero hρ P (by simpa using hρ), prof_eq hρ.ne']
    simp only [zero_div]
    rw [kk_zero 0 (by norm_num), kk_zero 1 (by norm_num), dkk_zero 1 (by norm_num),
      dkk_zero 2 (by norm_num)]
    simp
  have hx : r / mu m ≠ 0 := div_ne_zero hr hμ.ne'
  have hs : m * (r / mu m) / (r / mu m) = m := mul_div_cancel_right₀ m hx
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, vField_re hρ.ne', vField_im hρ.ne', hre,
    him, hs, prof_eq hρ.ne', dir_re, dir_im]
  field_simp
  rw [h2]
  ring

/-- Location of a point of the rotated wedge. -/
theorem wedge_cases {ρ m x y : ℝ} (hρ : 0 < ρ) (hm : 1 / 4 ≤ m) (hm' : m ≤ 1 / 2) (hx : 0 ≤ x)
    (hx2 : x ≤ 2) (hy : |y| ≤ x / 4) :
    (x < ρ / 4 ∧ (dir m * (⟨x, y⟩ : ℂ)).re < ρ / 2) ∨
      (ρ / 4 ≤ x ∧ dir m * (⟨x, y⟩ : ℂ) ∈ TrapO ρ) := by
  have hμ := mu_pos m
  have hμ1 := one_le_mu m
  have hμ2 := mu_le (by linarith) hm'
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  have hre : (dir m * (⟨x, y⟩ : ℂ)).re = (x - m * y) / mu m := by
    rw [Complex.mul_re, dir_re, dir_im]; ring
  have him : (dir m * (⟨x, y⟩ : ℂ)).im = (y + m * x) / mu m := by
    rw [Complex.mul_im, dir_re, dir_im]; ring
  have k1 : x - m * y ≤ 9 / 8 * x := by nlinarith
  have k2 : 7 / 8 * x ≤ x - m * y := by nlinarith
  rcases lt_or_ge x (ρ / 4) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [hre, div_lt_iff₀ hμ]
    nlinarith
  · refine Or.inr ⟨h, ?_, ?_, ?_⟩
    · rw [hre, lt_div_iff₀ hμ]; nlinarith
    · rw [hre, div_lt_iff₀ hμ]; nlinarith
    · rw [hre, him, abs_div, abs_of_pos hμ]
      refine div_lt_div_of_pos_right ?_ hμ
      rw [abs_lt]
      constructor <;> nlinarith

/-- The derivative of the field near the axis is close to its value on the axis. -/
theorem fderiv_close {ρ H L m x y : ℝ} {P : ℝ → ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hlip : ∀ u ∈ TrapO ρ, ∀ v ∈ TrapO ρ, ∀ e : ℂ,
      ‖fderiv ℝ (vField ρ H P) u e - fderiv ℝ (vField ρ H P) v e‖ ≤ L * ‖u - v‖ * ‖e‖)
    (hm : 1 / 4 ≤ m) (hm' : m ≤ 1 / 2) (hx : 0 ≤ x) (hx2 : x ≤ 2) (hy : |y| ≤ x / 4) (e : ℂ) :
    ‖fderiv ℝ (vField ρ H P) (dir m * (⟨x, y⟩ : ℂ)) e
      - fderiv ℝ (vField ρ H P) (dir m * (x : ℂ)) e‖ ≤ L * |y| * ‖e‖ := by
  have c₁ := wedge_cases hρ hm hm' hx hx2 hy
  have c₂ := wedge_cases (y := 0) hρ hm hm' hx hx2 (by rw [abs_zero]; linarith)
  change _ ∨ ρ / 4 ≤ x ∧ dir m * (x : ℂ) ∈ TrapO ρ at c₂
  change (_ ∧ (dir m * (x : ℂ)).re < ρ / 2) ∨ _ at c₂
  rcases c₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases c₂ with ⟨_, h3⟩ | ⟨h3, _⟩
    · rw [(hasFDerivAt_vField_zero hρ P h2).fderiv, (hasFDerivAt_vField_zero hρ P h3).fderiv]
      simp only [zero_apply, sub_self, norm_zero]
      positivity
    · exact absurd h1 (not_lt.2 h3)
  · rcases c₂ with ⟨h3, _⟩ | ⟨_, h3⟩
    · exact absurd h3 (not_lt.2 h1)
    · have := hlip _ h2 _ h3 e
      have n : ‖dir m * (⟨x, y⟩ : ℂ) - dir m * (x : ℂ)‖ = |y| := by
        rw [← mul_sub, norm_mul, norm_dir, one_mul]
        have : (⟨x, y⟩ : ℂ) - (x : ℂ) = (y : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rwa [n] at this

/-- Reflection average of a real linear map with zero trace. -/
theorem linear_symm (A : ℂ →L[ℝ] ℂ) (htr : (A 1).re + (A Complex.I).im = 0) {d : ℂ}
    (hd : d.re ^ 2 + d.im ^ 2 = 1) (v : ℂ) :
    conj d * A (d * v) + conj (conj d * A (d * conj v))
      = 2 * (((conj d * A d).re * v.re : ℝ) - ((conj d * A d).re * v.im : ℝ) * Complex.I) := by
  have e (z : ℂ) : A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A Complex.I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by
      apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [e (d * v), e (d * conj v), e d]
  set p := A 1
  set q := A Complex.I
  have hq : q.im = -p.re := by linarith
  apply Complex.ext
  · simp
    ring
  · simp [hq]
    linear_combination (0 : ℝ) * hd

/-- Reflection average of the derivative of the field on the axis. -/
theorem axis_symm {B ρ H m r : ℝ} {P : ℝ → ℝ} (hρ : 0 < ρ) (hP : GoodP B P) (hr : 0 ≤ r)
    (v : ℂ) :
    conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * (r : ℂ)) (dir m * v)
      + conj (conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * (r : ℂ)) (dir m * conj v))
      = 2 * ((deriv (prof ρ H P m) r * v.re : ℝ)
        - (deriv (prof ρ H P m) r * v.im : ℝ) * Complex.I) := by
  have hp : deriv (prof ρ H P m) r
      = (conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * (r : ℂ)) (dir m)).re := by
    have h1 : HasDerivAt (fun t : ℝ => dir m * (t : ℂ)) (dir m) r := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := r))).const_mul (dir m)
    have h2 := (differentiableAt_vField (H := H) hρ hP (dir m * (r : ℂ))).hasFDerivAt
    have h3 := (HasFDerivAt.comp_hasDerivAt r h2 h1).const_mul (conj (dir m))
    have h4 : HasDerivAt (fun t : ℝ => (conj (dir m) * vField ρ H P (dir m * (t : ℂ))).re)
        (conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * (r : ℂ)) (dir m)).re r :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h3
    rw [show prof ρ H P m = _ from funext (prof_eq_re hρ P m)]
    exact h4.deriv
  rw [hp]
  refine linear_symm _ ?_ (dir_sq m) v
  have hre : (dir m * (r : ℂ)).re = r / mu m := by
    rw [Complex.re_mul_ofReal, dir_re]; ring
  rcases hr.eq_or_lt with h | h
  · subst h
    rw [(hasFDerivAt_vField_zero hρ P (by simpa using hρ)).fderiv]; simp
  · exact div_vField hρ hP (by rw [hre]; exact div_pos h (mu_pos m))

/-- Derivative of the reflection average along a segment. -/
theorem hasDerivAt_symm {B ρ H m : ℝ} {P : ℝ → ℝ} (hρ : 0 < ρ) (hP : GoodP B P) (a v : ℂ)
    (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => (conj (dir m) * vField ρ H P (dir m * (a + (τ : ℂ) * v))
      + conj (conj (dir m) * vField ρ H P (dir m * conj (a + (τ : ℂ) * v)))) / 2)
      ((conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * (a + (τ : ℂ) * v)) (dir m * v)
        + conj (conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * conj (a + (τ : ℂ) * v))
          (dir m * conj v))) / 2) τ := by
  have h0 : HasDerivAt (fun τ : ℝ => a + (τ : ℂ) * v) v τ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const v).const_add a
  have h0' : HasDerivAt (fun τ : ℝ => conj (a + (τ : ℂ) * v)) (conj v) τ :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ h0
  have k (z : ℝ → ℂ) (z' : ℂ) (hz : HasDerivAt z z' τ) :
      HasDerivAt (fun τ : ℝ => conj (dir m) * vField ρ H P (dir m * z τ))
        (conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * z τ) (dir m * z')) τ :=
    (HasFDerivAt.comp_hasDerivAt τ
      (differentiableAt_vField (H := H) hρ hP (dir m * z τ)).hasFDerivAt
      (hz.const_mul (dir m))).const_mul (conj (dir m))
  have k2 : HasDerivAt (fun τ : ℝ => conj (conj (dir m) * vField ρ H P
      (dir m * conj (a + (τ : ℂ) * v)))) _ τ :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ (k _ _ h0')
  exact ((k _ _ h0).add k2).div_const 2

/-- Estimate of the derivative along a segment in the thin wedge. -/
theorem deriv_bound {B ρ H m L C₂ α b₁ : ℝ} {P : ℝ → ℝ} (hρ : 0 < ρ) (hP : GoodP B P)
    (hL : 0 ≤ L) (hC : 0 ≤ C₂)
    (hlip : ∀ u ∈ TrapO ρ, ∀ v ∈ TrapO ρ, ∀ e : ℂ,
      ‖fderiv ℝ (vField ρ H P) u e - fderiv ℝ (vField ρ H P) v e‖ ≤ L * ‖u - v‖ * ‖e‖)
    (hp : ∀ r s, |deriv (prof ρ H P m) r - deriv (prof ρ H P m) s| ≤ C₂ * |r - s|)
    (hm : 1 / 4 ≤ m) (hm' : m ≤ 1 / 2) (hα : 0 < α) (hα' : α ≤ 1 / 4) {z v : ℂ}
    (hz : 0 ≤ z.re) (hz2 : z.re ≤ 2) (hzi : |z.im| ≤ α * z.re) (hv : |v.im| ≤ 4 * α)
    (hb : |b₁ - z.re| ≤ ‖v‖) :
    ‖(conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * z) (dir m * v)
        + conj (conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * conj z)
          (dir m * conj v))) / 2 - (deriv (prof ρ H P m) z.re * v.re : ℝ)
        + (deriv (prof ρ H P m) b₁ * v.im : ℝ) * Complex.I‖
      ≤ (2 * L + 4 * C₂) * α * ‖v‖ := by
  have hy : |z.im| ≤ z.re / 4 := by nlinarith
  have hy2 : |z.im| ≤ 2 * α := by nlinarith
  have e₁ := fderiv_close (y := z.im) hρ hL hlip hm hm' hz hz2 hy (dir m * v)
  have e₂ := fderiv_close (y := -z.im) hρ hL hlip hm hm' hz hz2 (by rwa [abs_neg])
    (dir m * conj v)
  change ‖fderiv ℝ (vField ρ H P) (dir m * z) _ - _‖ ≤ _ at e₁
  change ‖fderiv ℝ (vField ρ H P) (dir m * conj z) _ - _‖ ≤ _ at e₂
  rw [norm_mul, norm_dir, one_mul] at e₁ e₂
  rw [abs_neg, Complex.norm_conj] at e₂
  have ax := axis_symm (H := H) (m := m) hρ hP hz v
  set A := fderiv ℝ (vField ρ H P) (dir m * z) (dir m * v)
  set A' := fderiv ℝ (vField ρ H P) (dir m * conj z) (dir m * conj v)
  set D := fderiv ℝ (vField ρ H P) (dir m * (z.re : ℂ)) (dir m * v)
  set D' := fderiv ℝ (vField ρ H P) (dir m * (z.re : ℂ)) (dir m * conj v)
  set p := deriv (prof ρ H P m) z.re
  set q := deriv (prof ρ H P m) b₁
  have key : (conj (dir m) * A + conj (conj (dir m) * A')) / 2 - (p * v.re : ℝ)
        + (q * v.im : ℝ) * Complex.I
      = (conj (dir m) * (A - D) + conj (conj (dir m) * (A' - D'))) / 2
        + (((q - p) * v.im : ℝ) : ℂ) * Complex.I := by
    rw [mul_sub, mul_sub, map_sub]
    push_cast at ax ⊢
    linear_combination (1 / 2 : ℂ) * ax
  rw [key]
  have n₁ : ‖conj (dir m) * (A - D)‖ ≤ L * |z.im| * ‖v‖ := by
    rw [norm_mul, Complex.norm_conj, norm_dir, one_mul]; exact e₁
  have n₂ : ‖conj (conj (dir m) * (A' - D'))‖ ≤ L * |z.im| * ‖v‖ := by
    rw [Complex.norm_conj, norm_mul, Complex.norm_conj, norm_dir, one_mul]; exact e₂
  have n₃ : ‖(((q - p) * v.im : ℝ) : ℂ) * Complex.I‖ ≤ C₂ * ‖v‖ * (4 * α) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hp _ _).trans (mul_le_mul_of_nonneg_left hb hC)) hv (abs_nonneg _)
      (by positivity)
  have n₄ : L * |z.im| * ‖v‖ ≤ L * (2 * α) * ‖v‖ := by gcongr
  calc _ ≤ ‖(conj (dir m) * (A - D) + conj (conj (dir m) * (A' - D'))) / 2‖
        + ‖(((q - p) * v.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ ≤ (L * (2 * α) * ‖v‖ + L * (2 * α) * ‖v‖) / 2 + C₂ * ‖v‖ * (4 * α) := by
        refine add_le_add ?_ n₃
        rw [norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact (norm_add_le _ _).trans (add_le_add (n₁.trans n₄) (n₂.trans n₄))
    _ = _ := by ring

end SymmAux

open SymmAux

theorem prof_facts : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (B ρ H₀ : ℝ), 0 ≤ B → 0 < ρ → 4 * ρ ≤ H₀ → H₀ ≤ 1 →
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (H m : ℝ) (P : ℝ → ℝ), H₀ ≤ H → H ≤ 1 → GoodP B P → 1 / 4 ≤ m → m ≤ 1 / 2 →
      Differentiable ℝ (prof ρ H P m) ∧ prof ρ H P m 0 = 0 ∧
      (∀ r, 2 * ρ ≤ r → prof ρ H P m r = cId H P m * r + cG P m) ∧
      (∀ r, |deriv (prof ρ H P m) r - cId H P m| ≤ C₁ * B / ρ) ∧
      ∀ r s, |deriv (prof ρ H P m) r - deriv (prof ρ H P m) s| ≤ C₂ * |r - s| :=
  prof_facts_aux

/-- In a thin wedge around the ray of slope `m`, the reflection average of `vField` is
`axisField` of the radial displacement, up to a field with small Lipschitz constant. -/
theorem vField_symm (B ρ H₀ : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ) (hρH : 4 * ρ ≤ H₀) (hH₀ : H₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H m α : ℝ) (P : ℝ → ℝ), H₀ ≤ H → H ≤ 1 → GoodP B P → 1 / 4 ≤ m → m ≤ 1 / 2 →
    0 < α → α ≤ 1 / 4 → ∀ a b : ℂ, (a = 0 ∨ (0 < a.re ∧ a.re ≤ 2 ∧ |a.im| ≤ α * a.re)) →
    (b = 0 ∨ (0 < b.re ∧ b.re ≤ 2 ∧ |b.im| ≤ α * b.re)) →
    let s : ℂ → ℂ := fun z => (conj (dir m) * vField ρ H P (dir m * z)
      + conj (conj (dir m) * vField ρ H P (dir m * conj z))) / 2
    ‖(s b - s a) - (axisField (prof ρ H P m) b - axisField (prof ρ H P m) a)‖
      ≤ C * α * ‖b - a‖ := by
  obtain ⟨C₁, _, hprof⟩ := prof_facts_aux
  obtain ⟨C₂, hC₂, hprof⟩ := hprof B ρ H₀ hB hρ hρH hH₀
  obtain ⟨L, hL, hlip⟩ := field_lip B ρ hB hρ (by linarith)
  refine ⟨2 * L + 6 * C₂, by positivity, ?_⟩
  intro H m α P hH hH1 hP hm hm' hα hα' a b ha hb s
  obtain ⟨hdiff, _, _, _, hp⟩ := hprof H m P hH hH1 hP hm hm'
  have hl := hlip H P (by linarith) hP
  have reg (c : ℂ) (hc : c = 0 ∨ (0 < c.re ∧ c.re ≤ 2 ∧ |c.im| ≤ α * c.re)) :
      0 ≤ c.re ∧ c.re ≤ 2 ∧ |c.im| ≤ α * c.re := by
    rcases hc with rfl | h
    · simp
    · exact ⟨h.1.le, h.2⟩
  obtain ⟨a1, a2, a3⟩ := reg a ha
  obtain ⟨b1, b2, b3⟩ := reg b hb
  set v := b - a with hv
  have vre : v.re = b.re - a.re := by rw [hv, Complex.sub_re]
  have vim : v.im = b.im - a.im := by rw [hv, Complex.sub_im]
  have a4 : |a.im| ≤ 2 * α := by nlinarith
  have b4 : |b.im| ≤ 2 * α := by nlinarith
  have hvi : |v.im| ≤ 4 * α := by
    rw [vim, abs_le]
    obtain ⟨h1, h2⟩ := abs_le.1 a4
    obtain ⟨h3, h4⟩ := abs_le.1 b4
    constructor <;> linarith
  set q := deriv (prof ρ H P m) b.re with hq
  let φ : ℝ → ℂ := fun τ => s (a + (τ : ℂ) * v) - ((prof ρ H P m (a.re + τ * v.re) : ℝ) : ℂ)
    + (τ : ℂ) * ((q * v.im : ℝ) * Complex.I)
  have hφ (τ : ℝ) : HasDerivAt φ
      ((conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * (a + (τ : ℂ) * v)) (dir m * v)
        + conj (conj (dir m) * fderiv ℝ (vField ρ H P) (dir m * conj (a + (τ : ℂ) * v))
          (dir m * conj v))) / 2 - (deriv (prof ρ H P m) (a.re + τ * v.re) * v.re : ℝ)
        + (q * v.im : ℝ) * Complex.I) τ := by
    have h1 : HasDerivAt (fun τ : ℝ => a.re + τ * v.re) v.re τ := by
      simpa using ((hasDerivAt_id τ).mul_const v.re).const_add a.re
    have h2 : HasDerivAt (fun τ : ℝ => prof ρ H P m (a.re + τ * v.re))
        (deriv (prof ρ H P m) (a.re + τ * v.re) * v.re) τ :=
      HasDerivAt.comp (h₂ := prof ρ H P m) τ (hdiff _).hasDerivAt h1
    have h3 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * ((q * v.im : ℝ) * Complex.I))
        ((q * v.im : ℝ) * Complex.I) τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const ((q * v.im : ℝ) * Complex.I)
    exact ((hasDerivAt_symm (H := H) (m := m) hρ hP a v τ).sub h2.ofReal_comp).add h3
  have hbound : ‖φ 1 - φ 0‖ ≤ (2 * L + 4 * C₂) * α * ‖v‖ := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun τ _ => (hφ τ).hasDerivWithinAt) (fun τ hτ => ?_)
    obtain ⟨t0, t1⟩ := hτ
    have zre : (a + (τ : ℂ) * v).re = a.re + τ * v.re := by simp
    have zim : (a + (τ : ℂ) * v).im = a.im + τ * v.im := by simp
    have c1 : a.re + τ * v.re = (1 - τ) * a.re + τ * b.re := by rw [vre]; ring
    have c2 : a.im + τ * v.im = (1 - τ) * a.im + τ * b.im := by rw [vim]; ring
    have t1' : 0 ≤ 1 - τ := by linarith
    have := deriv_bound (H := H) (m := m) (b₁ := b.re) (z := a + (τ : ℂ) * v) (v := v) hρ hP hL
      hC₂.le hl hp hm hm' hα hα'
      (by rw [zre, c1]; positivity)
      (by rw [zre, c1]; nlinarith)
      (by
        rw [zre, zim, c1, c2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg t1', abs_of_nonneg t0]
        nlinarith [mul_le_mul_of_nonneg_left a3 t1', mul_le_mul_of_nonneg_left b3 t0])
      hvi
      (by
        rw [zre, show b.re - (a.re + τ * v.re) = (1 - τ) * v.re by rw [vre]; ring, abs_mul,
          abs_of_nonneg t1']
        nlinarith [Complex.abs_re_le_norm v, abs_nonneg v.re])
    rwa [zre] at this
  have hφ1 : φ 1 = s b - ((prof ρ H P m b.re : ℝ) : ℂ) + (q * v.im : ℝ) * Complex.I := by
    have e1 : a + v = b := by rw [hv]; ring
    have e2 : a.re + v.re = b.re := by rw [vre]; ring
    simp only [φ, Complex.ofReal_one, one_mul, e1, e2]
  have hφ0 : φ 0 = s a - ((prof ρ H P m a.re : ℝ) : ℂ) := by
    simp only [φ, Complex.ofReal_zero, zero_mul, add_zero]
  have ax (c : ℂ) : axisField (prof ρ H P m) c = ((prof ρ H P m c.re : ℝ) : ℂ)
      - ((deriv (prof ρ H P m) c.re * c.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [axisField]
  have key : (s b - s a) - (axisField (prof ρ H P m) b - axisField (prof ρ H P m) a)
      = (φ 1 - φ 0) + (((q - deriv (prof ρ H P m) a.re) * a.im : ℝ) : ℂ) * Complex.I := by
    rw [hφ1, hφ0, ax, ax, vim, ← hq]
    push_cast
    ring
  rw [key]
  have n : ‖(((q - deriv (prof ρ H P m) a.re) * a.im : ℝ) : ℂ) * Complex.I‖
      ≤ C₂ * ‖v‖ * (2 * α) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ((hp _ _).trans (mul_le_mul_of_nonneg_left ?_ hC₂.le)) a4 (abs_nonneg _)
      (by positivity)
    rw [← vre]; exact Complex.abs_re_le_norm v
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (2 * L + 4 * C₂) * α * ‖v‖ + C₂ * ‖v‖ * (2 * α) := add_le_add hbound n
    _ = _ := by ring

end AngularPartitionConjectureCounterexample
