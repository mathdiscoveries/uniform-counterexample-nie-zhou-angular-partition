/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Symm
public import AngularPartitionConjectureCounterexample.Core.CellSum
public import AngularPartitionConjectureCounterexample.Core.IndexNum
public import AngularPartitionConjectureCounterexample.Core.Transport

/-! # The estimate for one radius index -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Radius of the wedge placed in the cells with radius index `j`. -/
noncomputable def wrad (t : ℝ) (M j : ℕ) : ℝ := rad t M (j + 2)

/-- Expected change of the cost in one cell under the deformation. -/
noncomputable def cellDiff (T : ℕ → ℂ → ℂ) (t : ℝ) (M k : ℕ) (u : ℝ) (x : Σ _ : ℕ, ℕ) : ℝ :=
  ((∫ V, opt 0 k ((restr V (wedge (wrad t M (cidx t M u x)) u)).map
      fun z => T x.1 (rot (cmid t M u x) z)) ∂(unif amb (16 * k ^ 2)))
    + ∫ V, opt 0 k ((restr V (wedge (wrad t M (cidx t M u x)) u)).map
      fun z => T x.1 (rotc (cmid t M u x) z)) ∂(unif amb (16 * k ^ 2))) / 2
    - eOpt k (wedge (wrad t M (cidx t M u x)) u)

/-- Properties of the deformations used in the cells. -/
def GoodT (Θ χ : ℝ → ℝ) (ρ CE t H : ℝ) (T : ℂ → ℂ) : Prop :=
  Measurable T ∧ T 0 = 0 ∧ (∀ z, ‖T z‖ ≤ 4) ∧
    ∀ m α : ℝ, 1 / 4 ≤ m → m ≤ 1 / 2 → 0 < α → α ≤ 1 / 4 → ∀ a b : ℂ,
      (a = 0 ∨ (0 < a.re ∧ |a.im| ≤ α * a.re ∧ dir m * a ∈ tri H ∧ dir m * conj a ∈ tri H)) →
      (b = 0 ∨ (0 < b.re ∧ |b.im| ≤ α * b.re ∧ dir m * b ∈ tri H ∧ dir m * conj b ∈ tri H)) →
      (dist (T (dir m * a)) (T (dir m * b)) + dist (T (dir m * conj a)) (T (dir m * conj b))) / 2
        ≤ dist a b + t * firstVar (axisField (prof ρ H (Pfam Θ χ H) m)) a b
          + CE * (t ^ 2 + t * α) * dist a b

/-- Properties of the displacement profiles used in the cells. -/
def GoodV (Θ χ : ℝ → ℝ) (ρ b C₂ H : ℝ) : Prop :=
  ∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 →
    Differentiable ℝ (prof ρ H (Pfam Θ χ H) m) ∧ prof ρ H (Pfam Θ χ H) m 0 = 0 ∧
      (∀ r, 2 * ρ ≤ r → prof ρ H (Pfam Θ χ H) m r =
        phiI Θ χ m (H * mu m) * r + phiG Θ χ m (H * mu m)) ∧
      (∀ r, |deriv (prof ρ H (Pfam Θ χ H) m) r - phiI Θ χ m (H * mu m)| ≤ b / ρ) ∧
      ∀ r s, |deriv (prof ρ H (Pfam Θ χ H) m) r - deriv (prof ρ H (Pfam Θ χ H) m) s|
        ≤ C₂ * |r - s|

theorem index_raw : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Θ χ : ℝ → ℝ) (ρ b C₂ CE t u A G : ℝ) (M J j k : ℕ)
    (T : ℕ → ℂ → ℂ), 0 < ρ → 0 ≤ b → 0 ≤ C₂ → 0 ≤ CE → 0 < t → t ≤ 1 / 2 → 0 < M → 0 < u →
    0 ≤ A → 1 ≤ k → (∀ h < J, GoodT Θ χ ρ CE t (scl t M h) (T h)) →
    (∀ h < J, GoodV Θ χ ρ b C₂ (scl t M h)) →
    (∀ x ∈ cells t M J u, ∀ z : ℂ, 0 < z.re → z.re < wrad t M (cidx t M u x) →
      |z.im| ≤ u / wrad t M (cidx t M u x) ^ 2 * z.re →
      dir (cmid t M u x) * z ∈ tri (scl t M x.1)) →
    u / wrad t M j ^ 2 ≤ 1 / 4 → 4 * (u / wrad t M j ^ 2) * wrad t M j ≤ 2 * ρ →
    ∑ x ∈ cellsAt t M J u j, cellDiff T t M k u x ≤
      A * (eOpt k (wedge (wrad t M j) u) - eOpt k (wedge (wrad t M (j + M)) u))
      + 2 * t * (max G (2 * G) * (k * u) + |G|)
      + C₀ * t * (|cellSum t M J j (phiI Θ χ) u - A| + t * A) * eOpt k (wedge (wrad t M j) u)
      + C₀ * t * |cellSum t M J j (phiG Θ χ) u - G| * (k * u + 1)
      + C₀ * (cellsAt t M J u j).card *
        (t * (b / ρ) * eOpt k (wedge (wrad t M j) u ∩ {z | z.re ≤ 2 * (2 * ρ)})
        + t * (b / ρ) * (2 * ρ) *
          (k * volume.real (wedge (wrad t M j) u ∩ {z | z.re ≤ 2 * (2 * ρ)}) + 1)
        + t * (b / ρ) * (u / wrad t M j ^ 2) * (k * u + 1)
        + (CE * (t ^ 2 + t * (u / wrad t M j ^ 2)) + t * C₂ * (u / wrad t M j ^ 2))
          * eOpt k (wedge (wrad t M j) u)) := by
  obtain ⟨C₀, hC₀, hvar⟩ := variation_int
  refine ⟨C₀, hC₀, fun Θ χ ρ b C₂ CE t u A G M J j k T hρ hb hC₂ hCE ht ht2 hM hu hA hk hT hV
    hcell hα hαρ => ?_⟩
  have hR0 : 0 < wrad t M j := rad_pos ht _
  have hR2 : wrad t M j ≤ 2 := (rad_le ht hM _).trans (by norm_num)
  have hα0 : 0 < u / wrad t M j ^ 2 := by positivity
  have hu4 : u ≤ wrad t M j ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)] at hα; linarith
  have hx : ∀ x : {x // x ∈ cellsAt t M J u j}, x.1.1 < J ∧ x.1 ∈ cells t M J u ∧
      cidx t M u x.1 = j ∧ 1 / 4 ≤ cmid t M u x.1 ∧ cmid t M u x.1 ≤ 1 / 2 := by
    intro x
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 x.2
    have h3 := mem_cells.1 h1
    exact ⟨h3.1, h1, h2, mid_ge _ _, mid_le h3.2⟩
  have key := hvar {x // x ∈ cellsAt t M J u j} k hk (wrad t M j) u (2 * ρ) t
    (CE * (t ^ 2 + t * (u / wrad t M j ^ 2))) (b / ρ) C₂ A G hR0 hR2 hu hu4 (by positivity) hαρ
    ht ht2 (by positivity) (by positivity) hC₂ hA
    (fun x z => T x.1.1 (rot (cmid t M u x.1) z)) (fun x z => T x.1.1 (rotc (cmid t M u x.1) z))
    (fun x => prof ρ (scl t M x.1.1) (Pfam Θ χ (scl t M x.1.1)) (cmid t M u x.1))
    (fun x => phiI Θ χ (cmid t M u x.1) (scl t M x.1.1 * mu (cmid t M u x.1)))
    (fun x => phiG Θ χ (cmid t M u x.1) (scl t M x.1.1 * mu (cmid t M u x.1)))
    (fun x => (hT _ (hx x).1).1.comp (rot _).continuous.measurable)
    (fun x => (hT _ (hx x).1).1.comp (rotc _).continuous.measurable)
    (fun x z => (hT _ (hx x).1).2.2.1 _) (fun x z => (hT _ (hx x).1).2.2.1 _)
    (fun x => by simp only [map_zero]; exact (hT _ (hx x).1).2.1)
    (fun x => by simp only [map_zero]; exact (hT _ (hx x).1).2.1)
    (fun x => (hV _ (hx x).1 _ (hx x).2.2.2.1 (hx x).2.2.2.2).1)
    (fun x => (hV _ (hx x).1 _ (hx x).2.2.2.1 (hx x).2.2.2.2).2.1)
    (fun x => (hV _ (hx x).1 _ (hx x).2.2.2.1 (hx x).2.2.2.2).2.2.1)
    (fun x => (hV _ (hx x).1 _ (hx x).2.2.2.1 (hx x).2.2.2.2).2.2.2.1)
    (fun x => (hV _ (hx x).1 _ (hx x).2.2.2.1 (hx x).2.2.2.2).2.2.2.2) ?_
  · have e1 : wrad t M j / (1 + t) = wrad t M (j + M) := by
      unfold wrad
      rw [show j + M + 2 = j + 2 + M by ring, rad_add_M ht hM]
    rw [Finset.sum_coe_sort (cellsAt t M J u j)
        (fun x => phiI Θ χ (cmid t M u x) (scl t M x.1 * mu (cmid t M u x))),
      Finset.sum_coe_sort (cellsAt t M J u j)
        (fun x => phiG Θ χ (cmid t M u x) (scl t M x.1 * mu (cmid t M u x))),
      ← cellSum_eq, ← cellSum_eq, Fintype.card_coe, e1] at key
    refine le_trans (le_of_eq ?_) key
    rw [← Finset.sum_coe_sort (cellsAt t M J u j)]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold cellDiff
    rw [(hx x).2.2.1]
  · intro x a b' ha hb'
    have hc := hcell x.1 (hx x).2.1
    rw [(hx x).2.2.1] at hc
    have conv : ∀ a : ℂ, (a = 0 ∨ (0 < a.re ∧ a.re < wrad t M j ∧
        |a.im| ≤ u / wrad t M j ^ 2 * a.re)) → (a = 0 ∨ (0 < a.re ∧
        |a.im| ≤ u / wrad t M j ^ 2 * a.re ∧ dir (cmid t M u x.1) * a ∈ tri (scl t M x.1.1) ∧
        dir (cmid t M u x.1) * conj a ∈ tri (scl t M x.1.1))) := by
      rintro a (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h3, hc a h1 h2 h3, hc (conj a) (by simpa using h1) (by simpa using h2)
          (by simpa using h3)⟩
    exact (hT _ (hx x).1).2.2.2 _ _ (hx x).2.2.2.1 (hx x).2.2.2.2 hα0 hα a b' (conv a ha)
      (conv b' hb')

/-- The estimate for one radius index with all error terms. -/
theorem index_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Θ χ : ℝ → ℝ) (ρ b C₂ CE t u A G s As β La : ℝ)
    (M J j k : ℕ) (T : ℕ → ℂ → ℂ), 0 < ρ → ρ ≤ 1 → 0 ≤ b → 0 ≤ C₂ → 0 ≤ CE → 0 < t →
    t ≤ 1 / 2 → 0 < M → 0 < u → 0 ≤ As → 0 ≤ β → 0 ≤ s →
    0 ≤ A → A ≤ La → |G| ≤ La → 1 ≤ k → (∀ h < J, GoodT Θ χ ρ CE t (scl t M h) (T h)) →
    (∀ h < J, GoodV Θ χ ρ b C₂ (scl t M h)) →
    (∀ x ∈ cells t M J u, ∀ z : ℂ, 0 < z.re → z.re < wrad t M (cidx t M u x) →
      |z.im| ≤ u / wrad t M (cidx t M u x) ^ 2 * z.re →
      dir (cmid t M u x) * z ∈ tri (scl t M x.1)) →
    u / wrad t M j ^ 2 ≤ 1 / 4 → 4 * (u / wrad t M j ^ 2) * wrad t M j ≤ 2 * ρ →
    |u * cellSum t M J j (phiI Θ χ) u - A| ≤ s → |u * cellSum t M J j (phiG Θ χ) u - G| ≤ s →
    lam t M ^ 4 ≤ 2 → u * (cellsAt t M J u j).card ≤ rad t M j ^ 2 / 4 →
    eOpt k (wedge (wrad t M j) u) ≤ k * u * As →
    eOpt k (wedge (wrad t M j) u ∩ {z | z.re ≤ 2 * (2 * ρ)}) ≤
      k * ((β + 8) * volume.real (wedge (wrad t M j) u ∩ {z | z.re ≤ 2 * (2 * ρ)}) + ρ ^ 2 * u) →
    1 ≤ k * u * ρ → La ≤ k * u * ρ →
    ∑ x ∈ cellsAt t M J u j, cellDiff T t M k u x ≤
      k * (A * (eOpt k (wedge (wrad t M j) u) / (k * u)
          - eOpt k (wedge (wrad t M (j + M)) u) / (k * u)) + 2 * t * max G (2 * G))
      + t * k * (C₀ * s * (As + 2) + ((C₀ * La * As + C₀ * (CE * As)) * t
        + ρ * (2 + C₀ * (b * (32 * (β + 8) + 1) + 66 * b))
        + u / wrad t M j ^ 2 * (C₀ * (2 * b / ρ + (CE + C₂) * As)))) := by
  obtain ⟨C₀, hC₀, hraw⟩ := index_raw
  refine ⟨C₀, hC₀, fun Θ χ ρ b C₂ CE t u A G s As β La M J j k T hρ hρ1 hb hC₂ hCE ht ht2 hM hu
    hAs hβ hs hA hAL hG hk hT hV hcell hα hαρ h1 h2 hl hn heW heZ hk2 hk3 => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hR0 : 0 < wrad t M j := rad_pos ht _
  have hr := rad_le ht hM j
  have hr0 := rad_pos (M := M) ht j
  have hR : rad t M j ^ 2 ≤ 2 * wrad t M j ^ 2 := by
    have hl0 : 0 < lam t M := by linarith [one_lt_lam ht hM]
    have e : rad t M j = wrad t M j * lam t M ^ 2 := by
      unfold wrad; rw [rad_add ht hM]; field_simp
    calc rad t M j ^ 2 = wrad t M j ^ 2 * lam t M ^ 4 := by rw [e]; ring
      _ ≤ wrad t M j ^ 2 * 2 := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hn1 : u * (cellsAt t M J u j).card ≤ 1 := hn.trans (by nlinarith)
  have hvZ : volume.real (wedge (wrad t M j) u ∩ {z | z.re ≤ 2 * (2 * ρ)}) ≤
      u * (8 * ρ) ^ 2 / wrad t M j ^ 2 := by
    have hs := wedge_near_subset (R := wrad t M j) (u := u) (s := 2 * (2 * ρ)) hR0 (by positivity)
    have e := volume_real_wedge (R := 2 * (2 * (2 * ρ)))
      (u := u * (2 * (2 * (2 * ρ))) ^ 2 / wrad t M j ^ 2) (by positivity) (by positivity)
    have e' := volume_wedge (R := 2 * (2 * (2 * ρ)))
      (u := u * (2 * (2 * (2 * ρ))) ^ 2 / wrad t M j ^ 2) (by positivity) (by positivity)
    have := measureReal_mono (μ := volume) hs (by rw [e']; exact ENNReal.ofReal_ne_top)
    rw [e] at this
    refine this.trans (le_of_eq (by ring))
  have hnZ : ((cellsAt t M J u j).card : ℝ) *
      volume.real (wedge (wrad t M j) u ∩ {z | z.re ≤ 2 * (2 * ρ)}) ≤ 32 * ρ ^ 2 := by
    calc _ ≤ ((cellsAt t M J u j).card : ℝ) * (u * (8 * ρ) ^ 2 / wrad t M j ^ 2) :=
          mul_le_mul_of_nonneg_left hvZ (Nat.cast_nonneg _)
      _ = u * (cellsAt t M J u j).card * ((8 * ρ) ^ 2 / wrad t M j ^ 2) := by ring
      _ ≤ (2 * wrad t M j ^ 2 / 4) * ((8 * ρ) ^ 2 / wrad t M j ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp; ring
  refine (hraw Θ χ ρ b C₂ CE t u (A / u) (G / u) M J j k T hρ hb hC₂ hCE ht ht2 hM hu
    (by positivity) hk hT hV hcell hα hαρ).trans ?_
  exact index_num hC₀ hk0 hu ht hρ hρ1 hb (by positivity) hCE hC₂ hAs hβ hs hA hAL hG h1 h2
    (Nat.cast_nonneg _) hn1 (eOpt_nonneg _ _) heW heZ hnZ hk2 hk3

end AngularPartitionConjectureCounterexample.CoreAux
