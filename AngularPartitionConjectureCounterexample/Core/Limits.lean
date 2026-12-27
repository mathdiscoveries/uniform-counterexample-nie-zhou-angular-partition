/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.TestFn
public import AngularPartitionConjectureCounterexample.Core.Riemann

/-! # Sums over all scales of the coefficients of the displacement -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology

/-- `cId` of the test profiles, as a function of slope and radius. -/
noncomputable def phiI (Θ χ : ℝ → ℝ) (m R : ℝ) : ℝ :=
  -(deriv χ m) * (1 + m ^ 2) * Θ R - χ m * m * R * deriv Θ R

/-- `cG` of the test profiles, as a function of slope and radius. -/
noncomputable def phiG (Θ χ : ℝ → ℝ) (m R : ℝ) : ℝ :=
  R * (deriv χ m * (1 + m ^ 2) * Θ R + m * χ m * (Θ R + R * deriv Θ R))

/-- Weight of a radius at slope `m`. -/
noncomputable def psi (φ : ℝ → ℝ → ℝ) (m R : ℝ) : ℝ := R ^ 2 / (1 + m ^ 2) * φ m R

theorem contDiff_phi {Θ χ : ℝ → ℝ} (hΘ : ContDiff ℝ 4 Θ) (hχ : ContDiff ℝ 4 χ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => phiI Θ χ p.1 p.2) ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ => phiG Θ χ p.1 p.2) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => Θ p.2) := (hΘ.of_le (by norm_num)).comp contDiff_snd
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => χ p.1) := (hχ.of_le (by norm_num)).comp contDiff_fst
  have h3' : ContDiff ℝ 1 (deriv Θ) := ContDiff.iterate_deriv' 1 1 (hΘ.of_le (by norm_num))
  have h4' : ContDiff ℝ 1 (deriv χ) := ContDiff.iterate_deriv' 1 1 (hχ.of_le (by norm_num))
  have h3 : ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv Θ p.2) := h3'.comp contDiff_snd
  have h4 : ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv χ p.1) := h4'.comp contDiff_fst
  have h5 : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have h6 : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.2) := contDiff_snd
  unfold phiI phiG
  constructor
  · exact ((h4.neg.mul (contDiff_const.add (h5.pow 2))).mul h1).sub (((h2.mul h5).mul h6).mul h3)
  · exact h6.mul (((h4.mul (contDiff_const.add (h5.pow 2))).mul h1).add
      ((h5.mul h2).mul (h1.add (h6.mul h3))))

/-- Bounds for `φ` and `psi φ` on the relevant rectangle. -/
theorem exists_phi_bound {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 (fun p : ℝ × ℝ => φ p.1 p.2)) :
    ∃ L : ℝ, 0 < L ∧ ∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 →
      |φ m R| ≤ L ∧ |psi φ m R| ≤ L ∧
        ∀ R', 0 ≤ R' → R' ≤ 2 → |psi φ m R - psi φ m R'| ≤ L * |R - R'| := by
  have hψ : ContDiff ℝ 1 (fun p : ℝ × ℝ => psi φ p.1 p.2) := by
    unfold psi
    refine ContDiff.mul ((contDiff_snd.pow 2).div (contDiff_const.add (contDiff_fst.pow 2)) ?_) hφ
    intro p; positivity
  set K : Set (ℝ × ℝ) := Set.Icc (1 / 4) (1 / 2) ×ˢ Set.Icc 0 2 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₁, h1⟩ := hKc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨C₂, h2⟩ := hKc.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨C₃, h3⟩ := hψ.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := K) hKc
  refine ⟨|C₁| + |C₂| + C₃ + 1, by positivity, fun m hm hm2 R hR hR2 => ?_⟩
  have hmem : ∀ R, 0 ≤ R → R ≤ 2 → (m, R) ∈ K := fun R h h' => ⟨⟨hm, hm2⟩, h, h'⟩
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  have a3 : (0 : ℝ) ≤ C₃ := C₃.2
  refine ⟨?_, ?_, fun R' hR' hR2' => ?_⟩
  · have := h1 _ (hmem R hR hR2)
    rw [Real.norm_eq_abs] at this
    have := le_abs_self C₁
    linarith
  · have := h2 _ (hmem R hR hR2)
    rw [Real.norm_eq_abs] at this
    have := le_abs_self C₂
    linarith
  · have h := h3.dist_le_mul _ (hmem R hR hR2) _ (hmem R' hR' hR2')
    have e : dist (m, R) (m, R') = |R - R'| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_eq_right (abs_nonneg _)
    rw [e, Real.dist_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith

theorem psi_eq (φ : ℝ → ℝ → ℝ) (m H : ℝ) : psi φ m (H * mu m) = H ^ 2 * φ m (H * mu m) := by
  have : (0 : ℝ) < 1 + m ^ 2 := by positivity
  unfold psi
  rw [mul_pow, mu_sq]
  field_simp

theorem integral_psi {Θ χ w : ℝ → ℝ} (hΘ : ContDiff ℝ 4 Θ) (hχ : ContDiff ℝ 4 χ)
    (hs : ∀ m, m ≤ 1 / 4 ∨ 1 / 2 ≤ m → χ m = 0) (hw : ∀ R, 0 < R → R ^ 3 * deriv Θ R = -w R)
    {R : ℝ} (hR : 0 < R) :
    ∫ m in (1 / 4 : ℝ)..(1 / 2), psi (phiI Θ χ) m R =
        (∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) * w R ∧
      ∫ m in (1 / 4 : ℝ)..(1 / 2), psi (phiG Θ χ) m R =
        (∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) * Bc w Θ R := by
  have dΘ : Differentiable ℝ Θ := hΘ.differentiable (by norm_num)
  have dχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hRm : ∀ m, R / mu m * mu m = R := fun m => div_mul_cancel₀ _ (mu_pos m).ne'
  have e1 : ∀ m, psi (phiI Θ χ) m R =
      R ^ 2 * (cId (R / mu m) (Pfam Θ χ (R / mu m)) m / (1 + m ^ 2)) := by
    intro m
    rw [cId_Pfam dΘ dχ (div_pos hR (mu_pos m)), hRm]
    unfold psi phiI; ring
  have e2 : ∀ m, psi (phiG Θ χ) m R =
      R ^ 2 * (cG (Pfam Θ χ (R / mu m)) m / (1 + m ^ 2)) := by
    intro m
    rw [cG_Pfam dΘ dχ (div_pos hR (mu_pos m)), hRm]
    unfold psi phiG; ring
  have h := hw R hR
  constructor
  · simp only [e1]
    rw [intervalIntegral.integral_const_mul, integral_cId_Pfam hΘ hχ hs hR]
    linear_combination (-(∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2))) * h
  · simp only [e2]
    rw [intervalIntegral.integral_const_mul, integral_cG_Pfam hΘ hχ hs hR]
    unfold Bc
    linear_combination (R * ∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)) * h

theorem phi_zero {Θ χ : ℝ → ℝ} (hΘ0 : ∀ R, 9 / 10 ≤ R → Θ R = 0) (m : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    psi (phiI Θ χ) m R = 0 ∧ psi (phiG Θ χ) m R = 0 := by
  have h0 := hΘ0 R (by linarith)
  have h1 : deriv Θ R = 0 := by
    have : Θ =ᶠ[𝓝 R] fun _ => 0 := by
      filter_upwards [lt_mem_nhds (by linarith : (9 / 10 : ℝ) < R)] with x hx using hΘ0 x hx.le
    rw [this.deriv_eq, deriv_const]
  constructor <;> simp [psi, phiI, phiG, h0, h1]

/-! ## Sums over cells with a given radius index -/

/-- Sum over the cells with radius index `j`. -/
noncomputable def cellSum (t : ℝ) (M J j : ℕ) (φ : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ h ∈ Finset.range J, ∑ q ∈ Finset.range (ncell (lam t M) (scl t M h) u),
    if h + idx t M (mid (ncell (lam t M) (scl t M h) u) q) = j then
      φ (mid (ncell (lam t M) (scl t M h) u) q)
        (scl t M h * mu (mid (ncell (lam t M) (scl t M h) u) q)) else 0

/-- The density of the limit of `u * cellSum` before normalization: in `tendsto_cellSum` the limit
is `1 / (2 * lam t M ^ 6)` times the integral of this function over the slopes from `1/4` to
`1/2`. -/
noncomputable def cellDens (t : ℝ) (M J j : ℕ) (φ : ℝ → ℝ → ℝ) (m : ℝ) : ℝ :=
  ∑ h ∈ Finset.range J, if h + idx t M m = j then scl t M h ^ 2 * φ m (scl t M h * mu m) else 0

/-- One summand of the density without its factor `scl t M h ^ 2`, cut off outside the slopes
`[1/4, 1/2]`. -/
noncomputable def cutTerm (t : ℝ) (M j h : ℕ) (φ : ℝ → ℝ → ℝ) (m : ℝ) : ℝ :=
  Set.indicator (Set.Icc (1 / 4) (1 / 2))
    (fun m => if h + idx t M m = j then φ m (scl t M h * mu m) else 0) m

theorem measurable_cutTerm {φ : ℝ → ℝ → ℝ} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2)
    (t : ℝ) (M j h : ℕ) : Measurable (cutTerm t M j h φ) := by
  have h1 : Measurable fun m => φ m (scl t M h * mu m) :=
    (hφ.comp (continuous_id.prodMk (continuous_const.mul continuous_mu))).measurable
  have h2 : MeasurableSet {m | h + idx t M m = j} :=
    (measurable_idx t M) (measurableSet_eq_fun (measurable_const.add measurable_id)
      measurable_const : MeasurableSet {n : ℕ | h + n = j})
  exact (Measurable.ite h2 h1 measurable_const).indicator measurableSet_Icc

theorem cutTerm_bound {φ : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 → |φ m R| ≤ L) {t : ℝ} {M : ℕ}
    (ht : 0 < t) (hM : 0 < M) (j h : ℕ) (m : ℝ) : |cutTerm t M j h φ m| ≤ L := by
  unfold cutTerm
  by_cases hm : m ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)
  · rw [Set.indicator_of_mem hm]
    split_ifs
    · refine hb m hm.1 hm.2 _ (mul_pos (scl_pos ht hM h) (mu_pos m)).le ?_
      have h1 := scl_le_one ht hM h
      have h2 := (mu_le_half (by linarith [hm.1]) hm.2).trans mu_half_le
      have h3 := scl_pos ht hM h
      have h4 := mu_pos m
      nlinarith
    · simpa using hL
  · rw [Set.indicator_of_notMem hm]; simpa using hL

theorem cutTerm_cont {φ : ℝ → ℝ → ℝ} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) {t : ℝ} {M : ℕ}
    (ht : 0 < t) (hM : 0 < M) (j h : ℕ) : ∃ s : Set ℝ, s.Countable ∧
      ∀ m, 1 / 4 < m → m ∉ s → ContinuousAt (cutTerm t M j h φ) m := by
  obtain ⟨s, hs, hloc⟩ := idx_locally_const ht hM
  refine ⟨insert (1 / 2) s, hs.insert _, fun m hm hms => ?_⟩
  have hm1 : m ≠ 1 / 2 := fun h => hms (h ▸ Set.mem_insert _ _)
  have hm2 : m ∉ s := fun h => hms (Set.mem_insert_of_mem _ h)
  rcases lt_or_gt_of_ne hm1 with h1 | h1
  · have hc : ContinuousAt (fun x => if h + idx t M m = j then φ x (scl t M h * mu x) else 0) m := by
      split_ifs
      · exact (hφ.comp (continuous_id.prodMk (continuous_const.mul continuous_mu))).continuousAt
      · exact continuousAt_const
    refine hc.congr ?_
    filter_upwards [hloc m (by linarith) hm2, Ioo_mem_nhds hm h1] with x hx hx2
    rw [cutTerm, Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx2), hx]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [lt_mem_nhds h1] with x hx
    rw [cutTerm, Set.indicator_of_notMem fun hx' => absurd hx'.2 (not_le.2 hx)]

theorem tendsto_cellSum {φ : ℝ → ℝ → ℝ} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) {L : ℝ}
    (hL : 0 ≤ L) (hb : ∀ m, 1 / 4 ≤ m → m ≤ 1 / 2 → ∀ R, 0 ≤ R → R ≤ 2 → |φ m R| ≤ L) {t : ℝ}
    {M : ℕ} (ht : 0 < t) (hM : 0 < M) (J j : ℕ) :
    Tendsto (fun u => u * cellSum t M J j φ u) (𝓝[>] 0)
      (𝓝 (1 / (2 * lam t M ^ 6) * ∫ m in (1 / 4 : ℝ)..(1 / 2), cellDens t M J j φ m)) := by
  have hl : 0 < lam t M := by linarith [one_lt_lam ht hM]
  have h1 : ∀ h ∈ Finset.range J, Tendsto (fun u => u * ∑ q ∈ Finset.range
      (ncell (lam t M) (scl t M h) u), cutTerm t M j h φ (mid (ncell (lam t M) (scl t M h) u) q))
      (𝓝[>] 0) (𝓝 (scl t M h ^ 2 / (2 * lam t M ^ 6) *
        ∫ m in (1 / 4 : ℝ)..(1 / 2), cutTerm t M j h φ m)) := by
    intro h _
    obtain ⟨s, hs, hc⟩ := cutTerm_cont hφ ht hM j h
    exact tendsto_cell_sum (measurable_cutTerm hφ t M j h) (cutTerm_bound hL hb ht hM j h) hs hc hl
      (scl_pos ht hM h)
  have h2 := tendsto_finsetSum _ h1
  have hii : ∀ h ∈ Finset.range J, IntervalIntegrable
      (fun m => scl t M h ^ 2 * cutTerm t M j h φ m) volume (1 / 4 : ℝ) (1 / 2) := by
    intro h _
    refine IntervalIntegrable.const_mul ?_ _
    refine (intervalIntegrable_const (c := L)).mono_fun
      (measurable_cutTerm hφ t M j h).aestronglyMeasurable (ae_of_all _ fun m => ?_)
    change |cutTerm t M j h φ m| ≤ |L|
    rw [abs_of_nonneg hL]
    exact cutTerm_bound hL hb ht hM j h m
  have e1 : ∑ h ∈ Finset.range J, scl t M h ^ 2 / (2 * lam t M ^ 6) *
        ∫ m in (1 / 4 : ℝ)..(1 / 2), cutTerm t M j h φ m =
      1 / (2 * lam t M ^ 6) * ∫ m in (1 / 4 : ℝ)..(1 / 2), cellDens t M J j φ m := by
    have e3 : ∫ m in (1 / 4 : ℝ)..(1 / 2), cellDens t M J j φ m =
        ∫ m in (1 / 4 : ℝ)..(1 / 2), ∑ h ∈ Finset.range J, scl t M h ^ 2 * cutTerm t M j h φ m := by
      refine intervalIntegral.integral_congr fun m hm => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hm
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [cutTerm, Set.indicator_of_mem hm]
      split_ifs <;> simp
    rw [e3, intervalIntegral.integral_finsetSum hii, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [e1] at h2
  refine h2.congr fun u => ?_
  rw [cellSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  have hmem : mid (ncell (lam t M) (scl t M h) u) q ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
    ⟨mid_ge _ q, mid_le (Finset.mem_range.1 hq)⟩
  rw [cutTerm, Set.indicator_of_mem hmem]

end AngularPartitionConjectureCounterexample.CoreAux
