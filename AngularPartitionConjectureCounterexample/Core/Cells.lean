/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Core.Transport
public import AngularPartitionConjectureCounterexample.Core.Riemann

/-! # Cells of a uniform fan and rotated copies of thin wedges -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology

/-- The fan with `N` cones of equal slope width. -/
noncomputable def uFan (H : ℝ) (N : ℕ) (h0 : 0 < H) (h1 : H ≤ 1) (hN : 0 < N) : Fan where
  H := H
  N := N
  m i := 1 / 4 + (min i N : ℕ) / (4 * (N : ℝ))
  H_pos := h0
  H_le := h1
  m_zero := by simp
  m_last := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    rw [min_self]; field_simp; norm_num
  mono := by
    intro i j hij
    have h : ((min i N : ℕ) : ℝ) ≤ (min j N : ℕ) := by exact_mod_cast min_le_min_right N hij
    have := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 4 * N)
    linarith

theorem rot_mem {H c s R α : ℝ} (hc : 1 / 4 ≤ c) (hc2 : c ≤ 1 / 2) (hs : 0 < s) (hα : 0 ≤ α)
    (hα1 : α ≤ 1) (h1 : α * (1 + c ^ 2 + s) < s / 2) (h2 : R * (1 + α) ≤ H * mu c) {b : ℂ}
    (hb : 0 < b.re) (hbR : b.re < R) (hi : |b.im| ≤ α * b.re) :
    0 < (dir c * b).re ∧ (dir c * b).re < H ∧ (c - s / 2) * (dir c * b).re < (dir c * b).im ∧
      (dir c * b).im < (c + s / 2) * (dir c * b).re := by
  have hmu := mu_pos c
  have hre : (dir c * b).re = (b.re - c * b.im) / mu c := by
    simp only [Complex.mul_re, dir]; ring
  have him : (dir c * b).im = (b.im + c * b.re) / mu c := by
    simp only [Complex.mul_im, dir]; ring
  obtain ⟨hy1, hy2⟩ := abs_le.1 hi
  set x := b.re with hx
  set y := b.im with hy
  have hαx : 0 ≤ α * x := by positivity
  have hαx1 : α * x ≤ x := by nlinarith
  have h1x := mul_lt_mul_of_pos_right h1 hb
  have hcy : |c * y| ≤ α * x / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < c)]
    nlinarith [abs_nonneg y]
  obtain ⟨hcy1, hcy2⟩ := abs_le.1 hcy
  have hcs1 : 0 ≤ c * s := by positivity
  have hcs2 : c * s / 2 ≤ s := by nlinarith
  have hc0 := sq_nonneg c
  rw [hre, him]
  refine ⟨div_pos (by linarith) hmu, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hmu]
    have : x * (1 + α) < R * (1 + α) := mul_lt_mul_of_pos_right hbR (by linarith)
    nlinarith
  · rw [mul_div_assoc', div_lt_div_iff_of_pos_right hmu]
    have h3 : |y * (1 + c ^ 2 - c * s / 2)| ≤ α * x * (1 + c ^ 2 + s) := by
      rw [abs_mul]
      refine mul_le_mul hi ?_ (abs_nonneg _) hαx
      rw [abs_le]; constructor <;> nlinarith
    have := (abs_le.1 h3).1
    nlinarith
  · rw [mul_div_assoc', div_lt_div_iff_of_pos_right hmu]
    have h3 : |y * (1 + c ^ 2 + c * s / 2)| ≤ α * x * (1 + c ^ 2 + s) := by
      rw [abs_mul]
      refine mul_le_mul hi ?_ (abs_nonneg _) hαx
      rw [abs_le]; constructor <;> nlinarith
    have := (abs_le.1 h3).2
    nlinarith

/-- The two size conditions for the copy placed in a cell. -/
theorem cell_cond {t : ℝ} {M : ℕ} (ht : 0 < t) (hM : 0 < M) {u : ℝ} (hu : 0 < u) {h q N : ℕ}
    (hN : N = ncell (lam t M) (scl t M h) u) (hq : q < N) (hs : 1 + 1 / (4 * (N : ℝ)) ≤ lam t M)
    (hα : u / rad t M (h + idx t M (mid N q) + 2) ^ 2 ≤ lam t M - 1) :
    u / rad t M (h + idx t M (mid N q) + 2) ^ 2 * (1 + mid N q ^ 2 + 1 / (4 * (N : ℝ)))
        < 1 / (4 * (N : ℝ)) / 2 ∧
      rad t M (h + idx t M (mid N q) + 2) * (1 + u / rad t M (h + idx t M (mid N q) + 2) ^ 2)
        ≤ scl t M h * mu (mid N q) := by
  have hl := one_lt_lam ht hM
  have hN' : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le q).trans_lt hq
  have hc0 : 0 ≤ mid N q := by linarith [mid_ge N q]
  have h1 := scl_mu_le ht hM hc0 (mid_le hq) h
  have h2 := rad_lt_scl_mu ht hM hc0 (mid_le hq) h
  have h3 := ncell_mul_le (l := lam t M) (H := scl t M h) (by linarith) hu
  rw [← hN] at h3
  have hH := scl_pos ht hM h
  have hmu := mu_pos (mid N q)
  have hmu2 := mu_sq (mid N q)
  have hcs := mid_ge N q
  set c := mid N q with hc
  set j := h + idx t M c with hj
  set l := lam t M with hl'
  set H := scl t M h with hH'
  have hRj := rad_pos (M := M) ht j
  have e2 : rad t M (j + 2) = rad t M j / l ^ 2 := rad_add ht hM j 2
  have e1 : rad t M (j + 2) * l = rad t M (j + 1) := by
    rw [rad_add ht hM (j + 1) 1, pow_one]
    exact div_mul_cancel₀ _ (by linarith)
  have hR2 := rad_pos (M := M) ht (j + 2)
  set α := u / rad t M (j + 2) ^ 2 with hα'
  have hα0 : 0 < α := by positivity
  constructor
  · have e3 : α * rad t M j ^ 2 = u * l ^ 4 := by
      rw [hα', e2]; field_simp
    have h4 : (H * mu c) ^ 2 ≤ rad t M j ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h5 : α * (H ^ 2 * (1 + c ^ 2)) ≤ u * l ^ 4 := by
      rw [← e3, ← hmu2, ← mul_pow]
      exact mul_le_mul_of_nonneg_left h4 hα0.le
    have hs0 : 0 < 1 / (4 * (N : ℝ)) := by positivity
    set s := 1 / (4 * (N : ℝ)) with hs'
    have h6 : 1 + c ^ 2 + s ≤ (1 + c ^ 2) * l := by nlinarith [sq_nonneg c]
    have h7 : α * (1 + c ^ 2 + s) * H ^ 2 ≤ u * l ^ 5 := by
      calc α * (1 + c ^ 2 + s) * H ^ 2 ≤ α * ((1 + c ^ 2) * l) * H ^ 2 := by gcongr
        _ = α * (H ^ 2 * (1 + c ^ 2)) * l := by ring
        _ ≤ u * l ^ 4 * l := by gcongr
        _ = u * l ^ 5 := by ring
    have h8 : u * l ^ 5 < u * l ^ 6 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hl (by norm_num)) hu
    have h9 : u * l ^ 6 ≤ s / 2 * H ^ 2 := by
      have : s / 2 * H ^ 2 = H ^ 2 / (8 * N) := by rw [hs']; field_simp; norm_num
      rw [this, le_div_iff₀ (by positivity)]
      linarith
    have h10 := h7.trans_lt (h8.trans_le h9)
    exact lt_of_mul_lt_mul_right h10 (by positivity)
  · calc rad t M (j + 2) * (1 + α) ≤ rad t M (j + 2) * l := by gcongr; linarith
      _ = rad t M (j + 1) := e1
      _ ≤ H * mu c := h2.le

theorem mid_sub {N q : ℕ} (hq : q < N) :
    mid N q - 1 / (4 * (N : ℝ)) / 2 = 1 / 4 + q / (4 * (N : ℝ)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le q).trans_lt hq
  unfold mid; field_simp; ring

theorem mid_add {N q : ℕ} (hq : q < N) :
    mid N q + 1 / (4 * (N : ℝ)) / 2 = 1 / 4 + (q + 1 : ℕ) / (4 * (N : ℝ)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le q).trans_lt hq
  unfold mid; push_cast; field_simp; ring

/-- Under the size conditions `h1` and `h2`, points of the rotated wedge `0 < re < R`, `|im| ≤ α re`
lie in the cone and in the triangle. -/
theorem cell_mem {H : ℝ} {N q : ℕ} (h0 : 0 < H) (hH1 : H ≤ 1) (hN : 0 < N) (hq : q < N)
    {R α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (h1 : α * (1 + mid N q ^ 2 + 1 / (4 * (N : ℝ))) < 1 / (4 * (N : ℝ)) / 2)
    (h2 : R * (1 + α) ≤ H * mu (mid N q)) {b : ℂ}
    (hb : 0 < b.re) (hbR : b.re < R) (hi : |b.im| ≤ α * b.re) :
    dir (mid N q) * b ∈ (uFan H N h0 hH1 hN).cone q ∩ tri H := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨g1, g2, g3, g4⟩ := rot_mem (mid_ge N q) (mid_le hq) (by positivity) hα hα1 h1 h2 hb hbR hi
  rw [mid_sub hq] at g3
  rw [mid_add hq] at g4
  have e1 : (uFan H N h0 hH1 hN).m q = 1 / 4 + q / (4 * (N : ℝ)) := by
    simp only [uFan, min_eq_left hq.le]
  have e2 : (uFan H N h0 hH1 hN).m (q + 1) = 1 / 4 + (q + 1 : ℕ) / (4 * (N : ℝ)) := by
    simp only [uFan, min_eq_left (Nat.succ_le_of_lt hq)]
  have h5 : (0 : ℝ) ≤ q / (4 * (N : ℝ)) := by positivity
  have h6 : ((q + 1 : ℕ) : ℝ) / (4 * (N : ℝ)) ≤ 1 / 4 := by
    have : ((q + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hq
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨⟨g1, by rw [e1]; exact g3, by rw [e2]; exact g4.le⟩, g1, g2, ?_, ?_⟩
  · nlinarith
  · nlinarith

theorem cone_disjoint (F : Fan) {i j : ℕ} (h : i ≠ j) : Disjoint (F.cone i) (F.cone j) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (F.cone i) (F.cone j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    have := mul_le_mul_of_nonneg_right (F.mono (Nat.succ_le_of_lt hij)) h1.le
    simp only [Nat.succ_eq_add_one] at this
    linarith
  rcases lt_or_gt_of_ne h with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem measurableSet_cone (F : Fan) (i : ℕ) : MeasurableSet (F.cone i) := by
  have h1 : MeasurableSet {z : ℂ | 0 < z.re} :=
    measurableSet_lt measurable_const Complex.measurable_re
  have h2 : MeasurableSet {z : ℂ | F.m i * z.re < z.im} :=
    measurableSet_lt (Complex.measurable_re.const_mul _) Complex.measurable_im
  have h3 : MeasurableSet {z : ℂ | z.im ≤ F.m (i + 1) * z.re} :=
    measurableSet_le Complex.measurable_im (Complex.measurable_re.const_mul _)
  exact h1.inter (h2.inter h3)

/-- Area not covered by the copies. -/
theorem volume_leftover {H : ℝ} (h0 : 0 < H) (F : Fan) {N : ℕ} {D : ℕ → Set ℂ}
    (hD : ∀ q < N, D q ⊆ F.cone q ∩ tri H) (hm : ∀ q, MeasurableSet (D q)) {u : ℝ}
    (hv : ∀ q < N, volume.real (D q) = u) :
    volume.real (tri H \ ⋃ q ∈ Finset.range N, D q) = H ^ 2 / 8 - N * u := by
  have hsub : (⋃ q ∈ Finset.range N, D q) ⊆ tri H :=
    Set.iUnion₂_subset fun q hq => (hD q (Finset.mem_range.1 hq)).trans Set.inter_subset_right
  have hfin : volume (tri H) ≠ ⊤ := by rw [volume_tri h0]; exact ENNReal.ofReal_ne_top
  have hmU : MeasurableSet (⋃ q ∈ Finset.range N, D q) :=
    Finset.measurableSet_biUnion _ fun q _ => hm q
  rw [measureReal_sdiff hsub hmU hfin, volume_real_tri h0]
  congr 1
  have hd : Set.PairwiseDisjoint (↑(Finset.range N)) D := by
    intro i hi j hj hij
    exact (cone_disjoint F hij).mono
      ((hD i (Finset.mem_range.1 hi)).trans Set.inter_subset_left)
      ((hD j (Finset.mem_range.1 hj)).trans Set.inter_subset_left)
  rw [measureReal_biUnion_finset hd (fun q _ => hm q) fun q hq => measure_ne_top_of_subset
      ((hD q (Finset.mem_range.1 hq)).trans Set.inter_subset_right) hfin,
    Finset.sum_congr rfl fun q hq => hv q (Finset.mem_range.1 hq)]
  simp

/-- If the loss of the fan is below `η k`, transport lowers the total expected cost of the copies,
averaged over the two reflected placements, by at most `η k` plus twice the expected cost of the
part of the triangle which the copies leave uncovered. -/
theorem fan_transport {k : ℕ} (hk : 1 ≤ k) (F : Fan) {T : ℂ → ℂ}
    (hT : Measurable T) (h0 : T 0 = 0) (h4 : ∀ z, ‖T z‖ ≤ 4) (hinj : Set.InjOn T (tri F.H))
    (him : T '' tri F.H = tri F.H)
    (hvol : ∀ s ⊆ tri F.H, MeasurableSet s → volume (T '' s) = volume s)
    (hlip : ∀ a ∈ insert 0 (tri F.H), ∀ b ∈ insert 0 (tri F.H), dist (T a) (T b) ≤ 2 * dist a b)
    (c R : ℕ → ℝ) (u : ℝ) (hR : ∀ q < F.N, 0 < R q)
    (hR2 : ∀ q < F.N, R q ≤ 2) (hu : ∀ q < F.N, u ≤ R q ^ 2)
    (hsub : ∀ q < F.N, rot (c q) '' wedge (R q) u ⊆ F.cone q ∩ tri F.H) {η : ℝ}
    (hη : (∑ i ∈ Finset.range F.N, eOpt k (F.cone i ∩ tri F.H)) - eOpt k (tri F.H) < η * k) :
    -(η * k) - 2 * eOpt k (tri F.H \ ⋃ q ∈ Finset.range F.N, rot (c q) '' wedge (R q) u) ≤
      ∑ q ∈ Finset.range F.N,
        (((∫ V, opt 0 k ((restr V (wedge (R q) u)).map fun z => T (rot (c q) z))
            ∂(unif amb (16 * k ^ 2)))
          + ∫ V, opt 0 k ((restr V (wedge (R q) u)).map fun z => T (rotc (c q) z))
            ∂(unif amb (16 * k ^ 2))) / 2 - eOpt k (wedge (R q) u)) := by
  have h1 := eOpt_tri_le hk F.H_le hT h0 h4 hinj him hvol hlip (Finset.range F.N) c R u
    (fun q hq => hR q (Finset.mem_range.1 hq)) (fun q hq => hR2 q (Finset.mem_range.1 hq))
    (fun q hq => hu q (Finset.mem_range.1 hq))
    (fun q hq => (hsub q (Finset.mem_range.1 hq)).trans Set.inter_subset_right)
  have h2 : ∑ q ∈ Finset.range F.N, eOpt k (wedge (R q) u) ≤
      ∑ i ∈ Finset.range F.N, eOpt k (F.cone i ∩ tri F.H) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq' := Finset.mem_range.1 hq
    rw [← eOpt_rot_wedge hk (hR q hq') (hR2 q hq') (hu q hq')
      ((hsub q hq').trans (Set.inter_subset_right.trans (tri_subset_amb F.H_le)))]
    exact eOpt_mono hk (measurableSet_rot_image _ _ _)
      ((measurableSet_cone F q).inter (measurableSet_tri _)) (hsub q hq')
  rw [Finset.sum_sub_distrib]
  linarith

end AngularPartitionConjectureCounterexample.CoreAux
