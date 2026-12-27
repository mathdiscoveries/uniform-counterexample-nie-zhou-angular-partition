/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Deform
public import AngularPartitionConjectureCounterexample.Symm

/-! # Edge estimate for the deformation in a rotated wedge -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace EdgeEstAux

open SymmAux

/-- Euclidean inner product in coordinates. -/
noncomputable def ip (e f : ℂ) : ℝ := e.re * f.re + e.im * f.im

theorem ip_le (e f : ℂ) : ip e f ≤ ‖e‖ * ‖f‖ := by
  have h := Complex.re_le_norm (conj e * f)
  rw [norm_mul, Complex.norm_conj] at h
  refine le_trans (le_of_eq ?_) h
  simp [ip]

/-- Second order upper bound for the length of a perturbed vector. -/
theorem norm_add_le_quad {e : ℂ} (he : 0 < ‖e‖) (f : ℂ) (t : ℝ) :
    ‖e + (t : ℂ) * f‖ ≤ ‖e‖ + t * (ip e f / ‖e‖) + t ^ 2 * ‖f‖ ^ 2 / (2 * ‖e‖) := by
  have h1 : ‖e + (t : ℂ) * f‖ ^ 2 = ‖e‖ ^ 2 + 2 * t * ip e f + t ^ 2 * ‖f‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, ip, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have h2 : ‖e‖ + t * (ip e f / ‖e‖) + t ^ 2 * ‖f‖ ^ 2 / (2 * ‖e‖)
      = (‖e‖ ^ 2 + ‖e + (t : ℂ) * f‖ ^ 2) / (2 * ‖e‖) := by
    rw [h1]; field_simp; ring
  rw [h2, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖e‖ - ‖e + (t : ℂ) * f‖)]

/-- Length of one deformed edge. -/
theorem edge_bound {d e p Δ : ℂ} {t C K : ℝ} (hd : ‖d‖ = 1) (he : 0 < ‖e‖)
    (h₁ : ‖p - d * e - (t : ℂ) * Δ‖ ≤ C * t ^ 2 * ‖e‖) (h₂ : ‖Δ‖ ≤ K * ‖e‖) :
    ‖p‖ ≤ ‖e‖ + t * (ip e (conj d * Δ) / ‖e‖) + (K ^ 2 / 2 + C) * t ^ 2 * ‖e‖ := by
  have hdd : conj d * d = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]; simp
  have n1 : ‖d * e + (t : ℂ) * Δ‖ = ‖e + (t : ℂ) * (conj d * Δ)‖ := by
    have : e + (t : ℂ) * (conj d * Δ) = conj d * (d * e + (t : ℂ) * Δ) := by
      linear_combination (-e) * hdd
    rw [this, norm_mul, Complex.norm_conj, hd, one_mul]
  have n2 : ‖conj d * Δ‖ ≤ K * ‖e‖ := by rwa [norm_mul, Complex.norm_conj, hd, one_mul]
  have n3 := norm_add_le_quad he (conj d * Δ) t
  have n4 : ‖p‖ ≤ ‖p - d * e - (t : ℂ) * Δ‖ + ‖d * e + (t : ℂ) * Δ‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; ring
  have n5 : t ^ 2 * ‖conj d * Δ‖ ^ 2 / (2 * ‖e‖) ≤ K ^ 2 / 2 * t ^ 2 * ‖e‖ := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (norm_nonneg _) n2 2
    calc t ^ 2 * ‖conj d * Δ‖ ^ 2 ≤ t ^ 2 * (K * ‖e‖) ^ 2 := by gcongr
      _ = _ := by ring
  rw [n1] at n4
  linarith

theorem ip_conj (e f : ℂ) : ip (conj e) f = ip e (conj f) := by simp [ip]

theorem ip_add (e f g : ℂ) : ip e f + ip e g = ip e (f + g) := by simp [ip]; ring

theorem tri_norm_le {H : ℝ} (hH : H ≤ 1) {w : ℂ} (hw : w ∈ tri H) : ‖w‖ ≤ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have h := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos h1, abs_of_pos (by linarith)] at h
  linarith

/-- Average of the two reflected edges. -/
theorem avg_bound {d e p p' Δ Δ' U : ℂ} {t C K c : ℝ} (ht : 0 ≤ t) (hd : ‖d‖ = 1)
    (he : 0 < ‖e‖)
    (h₁ : ‖p - d * e - (t : ℂ) * Δ‖ ≤ C * t ^ 2 * ‖e‖) (h₂ : ‖Δ‖ ≤ K * ‖e‖)
    (h₁' : ‖p' - d * conj e - (t : ℂ) * Δ'‖ ≤ C * t ^ 2 * ‖e‖) (h₂' : ‖Δ'‖ ≤ K * ‖e‖)
    (hU : ‖(conj d * Δ + conj (conj d * Δ')) / 2 - U‖ ≤ c * ‖e‖) :
    (‖p‖ + ‖p'‖) / 2 ≤ ‖e‖ + t * (ip e U / ‖e‖) + (K ^ 2 / 2 + C) * t ^ 2 * ‖e‖
      + t * c * ‖e‖ := by
  have ne : ‖conj e‖ = ‖e‖ := Complex.norm_conj e
  have a := edge_bound hd he h₁ h₂
  have b := edge_bound (e := conj e) hd (by rwa [ne]) (by rwa [ne]) (by rwa [ne])
  rw [ne, ip_conj] at b
  have s : ip e (conj d * Δ) / ‖e‖ + ip e (conj (conj d * Δ')) / ‖e‖
      ≤ 2 * (ip e U / ‖e‖) + 2 * (c * ‖e‖) := by
    set X := conj d * Δ
    set Y := conj (conj d * Δ')
    have h := ip_le e ((X + Y) / 2 - U)
    have e1 : ip e X + ip e Y = 2 * ip e U + 2 * ip e ((X + Y) / 2 - U) := by
      simp [ip]; ring
    have h3 : ip e ((X + Y) / 2 - U) ≤ ‖e‖ * (c * ‖e‖) :=
      h.trans (mul_le_mul_of_nonneg_left hU he.le)
    rw [← add_div, e1, div_le_iff₀ he]
    have : (2 * (ip e U / ‖e‖) + 2 * (c * ‖e‖)) * ‖e‖ = 2 * ip e U + 2 * (‖e‖ * (c * ‖e‖)) := by
      field_simp
    linarith
  have s' := mul_le_mul_of_nonneg_left s ht
  nlinarith [s']

end EdgeEstAux

open EdgeEstAux SymmAux

/-- The deformation together with its averaged effect on an edge in a rotated thin wedge. -/
theorem exists_deformation_edge (B ρ H₀ : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ) (hρH : 4 * ρ ≤ H₀)
    (hH₀ : H₀ ≤ 1) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ (t H : ℝ) (P : ℝ → ℝ), 0 < t → t < t₀ → H₀ ≤ H → H ≤ 1 →
    GoodP B P → ∃ T : ℂ → ℂ, Measurable T ∧ T 0 = 0 ∧ Set.InjOn T (tri H) ∧ T '' tri H = tri H ∧
      (∀ s ⊆ tri H, MeasurableSet s → volume (T '' s) = volume s) ∧
      (∀ a ∈ insert 0 (tri H), ∀ b ∈ insert 0 (tri H), dist (T a) (T b) ≤ 2 * dist a b) ∧
      ∀ m α : ℝ, 1 / 4 ≤ m → m ≤ 1 / 2 → 0 < α → α ≤ 1 / 4 → ∀ a b : ℂ,
        (a = 0 ∨ (0 < a.re ∧ |a.im| ≤ α * a.re ∧ dir m * a ∈ tri H ∧ dir m * conj a ∈ tri H)) →
        (b = 0 ∨ (0 < b.re ∧ |b.im| ≤ α * b.re ∧ dir m * b ∈ tri H ∧ dir m * conj b ∈ tri H)) →
        (dist (T (dir m * a)) (T (dir m * b)) + dist (T (dir m * conj a)) (T (dir m * conj b))) / 2
          ≤ dist a b + t * firstVar (axisField (prof ρ H P m)) a b
            + C * (t ^ 2 + t * α) * dist a b := by
  obtain ⟨C, t₀, hC, ht₀, hT⟩ := exists_deformation B ρ H₀ hB hρ hρH hH₀
  obtain ⟨Cs, hCs, hsym⟩ := vField_symm B ρ H₀ hB hρ hρH hH₀
  set t₁ := t₀ / 2 with ht₁
  have ht₁p : 0 < t₁ := by positivity
  set K := (3 + C * t₁ ^ 2) / t₁ with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨K ^ 2 / 2 + C + Cs, t₀, by positivity, ht₀, fun t H P ht htt hH hH1 hP => ?_⟩
  -- The field is Lipschitz on the triangle.
  have hV : ∀ a ∈ insert 0 (tri H), ∀ b ∈ insert 0 (tri H),
      ‖vField ρ H P b - vField ρ H P a‖ ≤ K * ‖b - a‖ := by
    obtain ⟨T, _, _, _, _, _, h2, h3⟩ := hT t₁ H P ht₁p (by rw [ht₁]; linarith) hH hH1 hP
    intro a ha b hb
    have k2 := h2 a ha b hb
    have k3 := h3 a ha b hb
    rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at k2
    set W := vField ρ H P b - vField ρ H P a
    have k4 : ‖(t₁ : ℂ) * W‖ ≤ ‖T b - T a‖ + ‖b - a‖ + ‖T b - T a - (b - a) - (t₁ : ℂ) * W‖ := by
      have : (t₁ : ℂ) * W = (T b - T a) - (b - a) - (T b - T a - (b - a) - (t₁ : ℂ) * W) := by
        ring
      calc ‖(t₁ : ℂ) * W‖ = _ := congrArg norm this
        _ ≤ ‖(T b - T a) - (b - a)‖ + _ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₁p] at k4
    rw [hKdef, div_mul_eq_mul_div, le_div_iff₀ ht₁p]
    linarith
  obtain ⟨T, t1, t2, t3, t4, t5, t6, t7⟩ := hT t H P ht htt hH hH1 hP
  refine ⟨T, t1, t2, t3, t4, t5, t6, ?_⟩
  intro m α hm hm' hα hα' a b ha hb
  have mem (c : ℂ) (hc : c = 0 ∨ (0 < c.re ∧ |c.im| ≤ α * c.re ∧ dir m * c ∈ tri H ∧
      dir m * conj c ∈ tri H)) : dir m * c ∈ insert 0 (tri H) ∧
        dir m * conj c ∈ insert 0 (tri H) ∧
        (c = 0 ∨ (0 < c.re ∧ c.re ≤ 2 ∧ |c.im| ≤ α * c.re)) := by
    rcases hc with rfl | ⟨h1, h2, h3, h4⟩
    · simp
    · refine ⟨Or.inr h3, Or.inr h4, Or.inr ⟨h1, ?_, h2⟩⟩
      have := tri_norm_le hH1 h3
      rw [norm_mul, norm_dir, one_mul] at this
      exact (Complex.re_le_norm c).trans this
  obtain ⟨a1, a2, a3⟩ := mem a ha
  obtain ⟨b1, b2, b3⟩ := mem b hb
  rcases eq_or_ne a b with rfl | hab
  · simp [firstVar]
  have he : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  have hs := hsym H m α P hH hH1 hP hm hm' hα hα' a b a3 b3
  dsimp only at hs
  have n1 : ‖dir m * b - dir m * a‖ = ‖b - a‖ := by
    rw [← mul_sub, norm_mul, norm_dir, one_mul]
  have n2 : ‖dir m * conj b - dir m * conj a‖ = ‖b - a‖ := by
    rw [← mul_sub, norm_mul, norm_dir, one_mul, ← map_sub, Complex.norm_conj]
  have e1 := t7 _ a1 _ b1
  have e2 := t7 _ a2 _ b2
  have l1 := hV _ a1 _ b1
  have l2 := hV _ a2 _ b2
  rw [n1] at e1 l1
  rw [n2] at e2 l2
  rw [← mul_sub] at e1 e2
  rw [← map_sub] at e2
  have main := avg_bound (U := axisField (prof ρ H P m) b - axisField (prof ρ H P m) a)
    (c := Cs * α) ht.le (norm_dir m) he e1 l1 e2 l2 (by
      refine le_trans (le_of_eq ?_) hs
      congr 1
      simp only [mul_sub, map_sub]
      ring)
  rw [dist_comm (T (dir m * a)), dist_comm (T (dir m * conj a)), dist_eq_norm, dist_eq_norm]
  have fv : firstVar (axisField (prof ρ H P m)) a b
      = ip (b - a) (axisField (prof ρ H P m) b - axisField (prof ρ H P m) a) / ‖b - a‖ := by
    rw [firstVar, dist_comm, dist_eq_norm, ip]
  rw [fv, dist_comm a b, dist_eq_norm]
  refine main.trans ?_
  have p1 : 0 ≤ Cs * t ^ 2 * ‖b - a‖ := by positivity
  have p2 : 0 ≤ (K ^ 2 / 2 + C) * (t * α) * ‖b - a‖ := by positivity
  nlinarith [p1, p2]

end AngularPartitionConjectureCounterexample
