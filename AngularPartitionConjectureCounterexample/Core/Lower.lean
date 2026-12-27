/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Core.Cells
public import AngularPartitionConjectureCounterexample.Core.PerIndex

/-! # Lower bound for the total change of the cost -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Properties of the deformations used to transport a fan. -/
def FullT (H : ℝ) (T : ℂ → ℂ) : Prop :=
  Set.InjOn T (tri H) ∧ T '' tri H = tri H ∧
    (∀ s ⊆ tri H, MeasurableSet s → volume (T '' s) = volume s) ∧
    ∀ a ∈ insert 0 (tri H), ∀ b ∈ insert 0 (tri H), dist (T a) (T b) ≤ 2 * dist a b

/-- The part of the triangle at scale `h` not covered by the wedges in its cells. -/
noncomputable def rest (t : ℝ) (M : ℕ) (u : ℝ) (h : ℕ) : Set ℂ :=
  tri (scl t M h) \ ⋃ q ∈ Finset.range (ncell (lam t M) (scl t M h) u),
    rot (cmid t M u ⟨h, q⟩) '' wedge (wrad t M (cidx t M u ⟨h, q⟩)) u

theorem cell_in {t : ℝ} {M J JJ : ℕ} (ht : 0 < t) (hM : 0 < M) (hl2 : lam t M ≤ 2) {u : ℝ}
    (hu : 0 < u) (hang : ∀ j < JJ, u / wrad t M j ^ 2 ≤ lam t M - 1)
    (hidx : ∀ x ∈ cells t M J u, cidx t M u x < JJ)
    (hs : ∀ h < J, 1 + 1 / (4 * (ncell (lam t M) (scl t M h) u : ℝ)) ≤ lam t M)
    {h q : ℕ} (hh : h < J) (hN : 0 < ncell (lam t M) (scl t M h) u)
    (hq : q < ncell (lam t M) (scl t M h) u) {z : ℂ} (h1 : 0 < z.re)
    (h2 : z.re < wrad t M (cidx t M u ⟨h, q⟩))
    (h3 : |z.im| ≤ u / wrad t M (cidx t M u ⟨h, q⟩) ^ 2 * z.re) :
    dir (cmid t M u ⟨h, q⟩) * z ∈ (uFan (scl t M h) (ncell (lam t M) (scl t M h) u)
      (scl_pos ht hM h) (scl_le_one ht hM h) hN).cone q ∩ tri (scl t M h) := by
  have hα := hang _ (hidx ⟨h, q⟩ (mem_cells.2 ⟨hh, hq⟩))
  have hc := cell_cond ht hM hu (h := h) rfl hq (hs h hh) hα
  have hR0 : 0 < wrad t M (cidx t M u ⟨h, q⟩) := rad_pos ht _
  exact cell_mem (scl_pos ht hM h) (scl_le_one ht hM h) hN hq (by positivity)
    (hα.trans (by linarith)) hc.1 hc.2 h1 h2 h3

/-- If every fan fails, the total change of the cost cannot be very negative. -/
theorem sum_lower {Θ χ : ℝ → ℝ} {ρ CE t : ℝ} {M J JJ k : ℕ} (ht : 0 < t) (hM : 0 < M)
    (hl2 : lam t M ≤ 2) {u : ℝ} (hu : 0 < u) (hk : 1 ≤ k)
    (hang : ∀ j < JJ, u / wrad t M j ^ 2 ≤ lam t M - 1)
    (hidx : ∀ x ∈ cells t M J u, cidx t M u x < JJ)
    (hs : ∀ h < J, 1 + 1 / (4 * (ncell (lam t M) (scl t M h) u : ℝ)) ≤ lam t M)
    (hN : ∀ h < J, 0 < ncell (lam t M) (scl t M h) u) {T : ℕ → ℂ → ℂ}
    (hT : ∀ h < J, GoodT Θ χ ρ CE t (scl t M h) (T h)) (hT' : ∀ h < J, FullT (scl t M h) (T h))
    {η e : ℝ} (hrest : ∀ h < J, eOpt k (rest t M u h) ≤ k * e)
    (hfail : ∀ (h : ℕ) (hh : h < J), (∑ i ∈ Finset.range (ncell (lam t M) (scl t M h) u),
      eOpt k ((uFan (scl t M h) (ncell (lam t M) (scl t M h) u) (scl_pos ht hM h)
        (scl_le_one ht hM h) (hN h hh)).cone i ∩ tri (scl t M h))) - eOpt k (tri (scl t M h))
          < η * k) :
    -(k * (J * (η + 2 * e))) ≤ ∑ x ∈ cells t M J u, cellDiff T t M k u x := by
  rw [cells, Finset.sum_sigma]
  have h1 : ∀ h ∈ Finset.range J, -(k * (η + 2 * e)) ≤
      ∑ q ∈ Finset.range (ncell (lam t M) (scl t M h) u), cellDiff T t M k u ⟨h, q⟩ := by
    intro h hh
    have hh := Finset.mem_range.1 hh
    obtain ⟨a1, a2, a3, _⟩ := hT h hh
    obtain ⟨b1, b2, b3, b4⟩ := hT' h hh
    have hR0 : ∀ q, 0 < wrad t M (cidx t M u ⟨h, q⟩) := fun q => rad_pos ht _
    have key := fan_transport hk (uFan (scl t M h) (ncell (lam t M) (scl t M h) u)
      (scl_pos ht hM h) (scl_le_one ht hM h) (hN h hh)) (T := T h) a1 a2 a3 b1 b2 b3 b4
      (fun q => cmid t M u ⟨h, q⟩) (fun q => wrad t M (cidx t M u ⟨h, q⟩)) u
      (fun q _ => hR0 q) (fun q _ => (rad_le ht hM _).trans (by norm_num))
      (fun q hq => by
        have hα := hang _ (hidx ⟨h, q⟩ (mem_cells.2 ⟨hh, hq⟩))
        have : u / wrad t M (cidx t M u ⟨h, q⟩) ^ 2 ≤ 1 := by linarith
        rwa [div_le_one (pow_pos (hR0 q) 2)] at this)
      (fun q hq => by
        rintro _ ⟨z, hz, rfl⟩
        rw [rot_apply]
        exact cell_in ht hM hl2 hu hang hidx hs hh (hN h hh) hq hz.1 hz.2.1 hz.2.2.le)
      (hfail h hh)
    have h2 := hrest h hh
    refine le_trans ?_ key
    change _ ≤ -(η * k) - 2 * eOpt k (rest t M u h)
    linarith
  calc _ = ∑ _h ∈ Finset.range J, -(k * (η + 2 * e)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum h1

end AngularPartitionConjectureCounterexample.CoreAux
