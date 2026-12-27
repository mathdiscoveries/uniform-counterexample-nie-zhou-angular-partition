/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic

/-! # Numerical form of the estimate for one radius index -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

theorem abs_sub_div_le {u S A s : ℝ} (hu : 0 < u) (h : |u * S - A| ≤ s) : |S - A / u| ≤ s / u := by
  rw [show S - A / u = (u * S - A) / u by field_simp, abs_div, abs_of_pos hu]
  exact div_le_div_of_nonneg_right h hu.le

/-- The part of the bound proportional to the number of cells. -/
theorem index_num_cells {k u t n eW eZ vZ ρ b α CE C₂ As β : ℝ}
    (hk : 0 < k) (hu : 0 < u) (ht : 0 < t) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b)
    (hα : 0 ≤ α) (hCE : 0 ≤ CE) (hC₂ : 0 ≤ C₂) (hAs : 0 ≤ As) (hβ : 0 ≤ β)
    (hn : 0 ≤ n) (hn1 : u * n ≤ 1)
    (heW : eW ≤ k * u * As) (heZ : eZ ≤ k * ((β + 8) * vZ + ρ ^ 2 * u))
    (hnZ : n * vZ ≤ 32 * ρ ^ 2) (hk2 : 1 ≤ k * u * ρ) :
    n * (t * (b / ρ) * eZ + t * (b / ρ) * (2 * ρ) * (k * vZ + 1)
        + t * (b / ρ) * α * (k * u + 1) + (CE * (t ^ 2 + t * α) + t * C₂ * α) * eW)
    ≤ t * k * (CE * As * t + ρ * (b * (32 * (β + 8) + 1) + 66 * b)
        + α * (2 * b / ρ + (CE + C₂) * As)) := by
  have hnk : n ≤ k * ρ := by
    have : u * n ≤ u * (k * ρ) := by linarith
    exact le_of_mul_le_mul_left this hu
  have hnk' : n ≤ k := hnk.trans (mul_le_of_le_one_right hk.le hρ1)
  have hbρ : 0 ≤ b / ρ := by positivity
  have p5 : n * (b / ρ * eZ) ≤ k * (b * ρ * (32 * (β + 8) + 1)) := by
    have a1 : n * eZ ≤ k * ((β + 8) * (32 * ρ ^ 2) + ρ ^ 2) := by
      calc n * eZ ≤ n * (k * ((β + 8) * vZ + ρ ^ 2 * u)) := mul_le_mul_of_nonneg_left heZ hn
        _ = k * ((β + 8) * (n * vZ) + ρ ^ 2 * (u * n)) := by ring
        _ ≤ k * ((β + 8) * (32 * ρ ^ 2) + ρ ^ 2 * 1) := by gcongr
        _ = _ := by ring
    calc _ = b / ρ * (n * eZ) := by ring
      _ ≤ b / ρ * (k * ((β + 8) * (32 * ρ ^ 2) + ρ ^ 2)) := mul_le_mul_of_nonneg_left a1 hbρ
      _ = _ := by field_simp
  have p6 : n * (b / ρ * (2 * ρ) * (k * vZ + 1)) ≤ k * (66 * b * ρ) := by
    have a1 : k * (n * vZ) + n ≤ k * (33 * ρ) := by
      have a2 : k * (n * vZ) ≤ k * (32 * ρ ^ 2) := mul_le_mul_of_nonneg_left hnZ hk.le
      have a3 : ρ ^ 2 ≤ ρ := by rw [sq]; exact mul_le_of_le_one_right hρ.le hρ1
      have a4 : k * ρ ^ 2 ≤ k * ρ := mul_le_mul_of_nonneg_left a3 hk.le
      linarith
    calc _ = 2 * b * (k * (n * vZ) + n) := by field_simp
      _ ≤ 2 * b * (k * (33 * ρ)) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by ring
  have p7 : n * (b / ρ * α * (k * u + 1)) ≤ k * (α * (2 * b / ρ)) := by
    have a1 : n * (k * u + 1) ≤ 2 * k := by
      have a2 : k * (u * n) ≤ k * 1 := mul_le_mul_of_nonneg_left hn1 hk.le
      linarith
    calc _ = b / ρ * α * (n * (k * u + 1)) := by ring
      _ ≤ b / ρ * α * (2 * k) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by ring
  have p8 : n * ((CE * (t + α) + C₂ * α) * eW) ≤ k * ((CE * (t + α) + C₂ * α) * As) := by
    have a1 : n * eW ≤ k * As := by
      calc n * eW ≤ n * (k * u * As) := mul_le_mul_of_nonneg_left heW hn
        _ = u * n * (k * As) := by ring
        _ ≤ 1 * (k * As) := mul_le_mul_of_nonneg_right hn1 (by positivity)
        _ = _ := one_mul _
    calc _ = (CE * (t + α) + C₂ * α) * (n * eW) := by ring
      _ ≤ (CE * (t + α) + C₂ * α) * (k * As) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by ring
  have q := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add p5 p6) p7) p8) ht.le
  calc _ = t * (n * (b / ρ * eZ) + n * (b / ρ * (2 * ρ) * (k * vZ + 1))
        + n * (b / ρ * α * (k * u + 1)) + n * ((CE * (t + α) + C₂ * α) * eW)) := by ring
    _ ≤ _ := q
    _ = _ := by ring

/-- The main part of the bound. -/
theorem index_num_main {C₀ k u t A G s S₁ S₂ eW eW' ρ As La : ℝ}
    (hC₀ : 0 < C₀) (hk : 0 < k) (hu : 0 < u) (ht : 0 < t) (hs : 0 ≤ s)
    (hA : 0 ≤ A) (hAL : A ≤ La) (hG : |G| ≤ La)
    (h1 : |u * S₁ - A| ≤ s) (h2 : |u * S₂ - G| ≤ s)
    (heW0 : 0 ≤ eW) (heW : eW ≤ k * u * As) (hk1 : 1 ≤ k * u) (hk3 : La ≤ k * u * ρ) :
    A / u * (eW - eW') + 2 * t * (max (G / u) (2 * (G / u)) * (k * u) + |G / u|)
      + C₀ * t * (|S₁ - A / u| + t * (A / u)) * eW + C₀ * t * |S₂ - G / u| * (k * u + 1)
    ≤ k * (A * (eW / (k * u) - eW' / (k * u)) + 2 * t * max G (2 * G))
      + t * k * (C₀ * s * (As + 2) + C₀ * La * As * t + 2 * ρ) := by
  have hLa : 0 ≤ La := hA.trans hAL
  have p1 : A / u * (eW - eW') = k * (A * (eW / (k * u) - eW' / (k * u))) := by field_simp
  have p2 : max (G / u) (2 * (G / u)) * (k * u) = k * max G (2 * G) := by
    rw [show 2 * (G / u) = 2 * G / u by ring, max_div_div_right hu.le]; field_simp
  have p2' : |G / u| ≤ k * ρ := by
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]; linarith
  have p3 : (|S₁ - A / u| + t * (A / u)) * eW ≤ k * ((s + t * La) * As) := by
    have a1 : |S₁ - A / u| + t * (A / u) ≤ (s + t * La) / u := by
      have := abs_sub_div_le hu h1
      have a2 : A / u ≤ La / u := div_le_div_of_nonneg_right hAL hu.le
      have a3 := mul_le_mul_of_nonneg_left a2 ht.le
      calc _ ≤ s / u + t * (La / u) := add_le_add this a3
        _ = _ := by ring
    calc _ ≤ (s + t * La) / u * (k * u * As) := mul_le_mul a1 heW heW0 (by positivity)
      _ = _ := by field_simp
  have p4 : |S₂ - G / u| * (k * u + 1) ≤ k * (2 * s) := by
    calc _ ≤ s / u * (2 * (k * u)) :=
          mul_le_mul (abs_sub_div_le hu h2) (by linarith) (by positivity) (by positivity)
      _ = _ := by field_simp
  rw [p1, p2]
  have q2 := mul_le_mul_of_nonneg_left p2' (by positivity : 0 ≤ 2 * t)
  have q3 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ C₀ * t)
  have q4 := mul_le_mul_of_nonneg_left p4 (by positivity : 0 ≤ C₀ * t)
  rw [← mul_assoc] at q3 q4
  have e2 : t * k * (C₀ * s * (As + 2) + C₀ * La * As * t + 2 * ρ) =
      2 * t * (k * ρ) + C₀ * t * (k * ((s + t * La) * As)) + C₀ * t * (k * (2 * s)) := by ring
  rw [e2, mul_add (2 * t)]
  linarith

theorem index_num {C₀ k u t A G s S₁ S₂ n eW eW' eZ vZ ρ b α CE C₂ As β La : ℝ}
    (hC₀ : 0 < C₀) (hk : 0 < k) (hu : 0 < u) (ht : 0 < t) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b)
    (hα : 0 ≤ α) (hCE : 0 ≤ CE) (hC₂ : 0 ≤ C₂) (hAs : 0 ≤ As) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hA : 0 ≤ A) (hAL : A ≤ La) (hG : |G| ≤ La)
    (h1 : |u * S₁ - A| ≤ s) (h2 : |u * S₂ - G| ≤ s) (hn : 0 ≤ n) (hn1 : u * n ≤ 1)
    (heW0 : 0 ≤ eW) (heW : eW ≤ k * u * As) (heZ : eZ ≤ k * ((β + 8) * vZ + ρ ^ 2 * u))
    (hnZ : n * vZ ≤ 32 * ρ ^ 2) (hk2 : 1 ≤ k * u * ρ) (hk3 : La ≤ k * u * ρ) :
    A / u * (eW - eW') + 2 * t * (max (G / u) (2 * (G / u)) * (k * u) + |G / u|)
      + C₀ * t * (|S₁ - A / u| + t * (A / u)) * eW + C₀ * t * |S₂ - G / u| * (k * u + 1)
      + C₀ * n * (t * (b / ρ) * eZ + t * (b / ρ) * (2 * ρ) * (k * vZ + 1)
        + t * (b / ρ) * α * (k * u + 1) + (CE * (t ^ 2 + t * α) + t * C₂ * α) * eW)
    ≤ k * (A * (eW / (k * u) - eW' / (k * u)) + 2 * t * max G (2 * G))
      + t * k * (C₀ * s * (As + 2) + ((C₀ * La * As + C₀ * (CE * As)) * t
        + ρ * (2 + C₀ * (b * (32 * (β + 8) + 1) + 66 * b))
        + α * (C₀ * (2 * b / ρ + (CE + C₂) * As)))) := by
  have hk1 : 1 ≤ k * u := hk2.trans (mul_le_of_le_one_right (by positivity) hρ1)
  have m1 := index_num_main (eW' := eW') hC₀ hk hu ht hs hA hAL hG h1 h2 heW0 heW hk1 hk3
  have m2 := mul_le_mul_of_nonneg_left (index_num_cells hk hu ht hρ hρ1 hb hα hCE hC₂ hAs hβ hn hn1
    heW heZ hnZ hk2) hC₀.le
  rw [← mul_assoc] at m2
  refine (add_le_add m1 m2).trans (le_of_eq ?_)
  ring

end AngularPartitionConjectureCounterexample.CoreAux
