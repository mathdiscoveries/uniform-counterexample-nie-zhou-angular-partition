/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.BHH.Limit

/-! # From squares to measurable subsets of the ambient square -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.BHHAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem unif_amb_prob (n : ℕ) : IsProbabilityMeasure (unif amb n) :=
  unif_isProbabilityMeasure volume_amb_ne_zero volume_amb_ne_top n

theorem integrable_card {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => ((restr V A).card : ℝ)) (unif amb n) := by
  refine integrable_restr (K := 1) (k := 1) card_adm (fun S _ => ?_) hA measurableSet_amb
    amb_subset volume_amb_ne_zero n
  have := Real.sqrt_nonneg (S.card : ℝ)
  rw [Nat.cast_one, div_one]
  linarith

theorem integral_card {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb) (k : ℕ) :
    ∫ V, ((restr V A).card : ℝ) ∂(unif amb (16 * k ^ 2)) = k ^ 2 * volume.real A := by
  rw [integral_card_restr hA measurableSet_amb hAB volume_amb_ne_zero volume_amb_ne_top,
    volume_real_amb]
  push_cast
  ring

theorem norm_le_of_mem_restr {A : Set ℂ} (hAB : A ⊆ amb) {n : ℕ} (V : Fin n → ℂ) :
    ∀ z ∈ restr V A, ‖z‖ ≤ 4 := fun _ hz =>
  mem_closedBall_zero_iff.1 (amb_subset (hAB (mem_restr hz)))

/-- Expected value on a set of small area. -/
theorem Ex_small {K : ℝ} (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k) {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ)
    (hG : Growth K k Φ) {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb) {δ : ℝ} (hδ : 0 < δ)
    (hAδ : volume.real A ≤ δ ^ 2) :
    Ex amb (16 * k ^ 2) Φ A ≤ K * (k * δ + k * δ ^ 2 + 1) := by
  have hp := unif_amb_prob (16 * k ^ 2)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hi := integrable_card hA (16 * k ^ 2)
  have h1 : ∀ V : Fin (16 * k ^ 2) → ℂ, Φ (restr V A) ≤
      K * (1 / (2 * (k * δ)) + 1 / k) * ((restr V A).card : ℝ) + K * (k * δ / 2 + 1) := by
    intro V
    refine (hG _ (norm_le_of_mem_restr hAB V)).trans ?_
    have h2 : √((restr V A).card : ℝ) ≤
        1 / (2 * (k * δ)) * ((restr V A).card : ℝ) + k * δ / 2 := by
      have h3 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (restr V A).card)
      have h4 : 0 < k * δ := by positivity
      rw [← sub_nonneg]
      have h5 : 1 / (2 * (k * δ)) * ((restr V A).card : ℝ) + k * δ / 2
          - √((restr V A).card : ℝ) =
          (√((restr V A).card : ℝ) - k * δ) ^ 2 / (2 * (k * δ)) := by
        rw [sub_sq, h3]
        field_simp
        ring
      rw [h5]
      positivity
    have h6 := mul_le_mul_of_nonneg_left h2 hK
    have h7 : K * (√((restr V A).card : ℝ) + ((restr V A).card : ℝ) / k + 1) =
        K * √((restr V A).card : ℝ) + K * (1 / k) * ((restr V A).card : ℝ) + K := by ring
    rw [h7]
    linarith
  have h2 := integral_mono (integrable_restr hΦ hG hA measurableSet_amb amb_subset
    volume_amb_ne_zero _) ((hi.const_mul _).add (integrable_const _)) h1
  simp only [Pi.add_apply] at h2
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_card hA hAB, integral_const, probReal_univ, one_smul] at h2
  refine h2.trans ?_
  have h3 : K * (1 / (2 * (k * δ)) + 1 / k) * (k ^ 2 * volume.real A) ≤
      K * (1 / (2 * (k * δ)) + 1 / k) * (k ^ 2 * δ ^ 2) := by gcongr
  have h4 : K * (1 / (2 * (k * δ)) + 1 / k) * (k ^ 2 * δ ^ 2) + K * (k * δ / 2 + 1) =
      K * (k * δ + k * δ ^ 2 + 1) := by
    field_simp
    ring
  linarith

theorem eTour_depot (c : ℂ) {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    |Ex amb n (tour 0) A - Ex amb n (tour c) A| ≤ 2 * ‖c‖ := by
  have hp := unif_amb_prob n
  have hi := fun c => integrable_tour c hA measurableSet_amb amb_subset volume_amb_ne_zero n
  unfold Ex
  rw [← integral_sub (hi 0) (hi c), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2 * ‖c‖)
    (Eventually.of_forall fun V => ?_)).trans (le_of_eq ?_)
  · have := abs_tour_sub_le 0 c (restr V A)
    rwa [dist_zero_left] at this
  · rw [probReal_univ, mul_one]

theorem exists_eTour_sq : ∃ K' : ℝ, 0 < K' ∧ ∀ s : ℝ, 0 < s → ∀ c : ℂ, sq s c ⊆ amb →
    ∀ k : ℕ, 1 ≤ k → |eTour k (sq s c) - s * tau ⌊s ^ 2 * (k : ℝ) ^ 2⌋₊| ≤
      s * (K' * √(1 + s)) * √(k : ℝ) + (s * K' + 2 * ‖c‖) := by
  obtain ⟨K', hK', h⟩ := exists_cell
  refine ⟨K', hK', fun s hs c hsub k hk => ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := h s hs c amb measurableSet_amb hsub volume_amb_ne_top (16 * k ^ 2)
    ⌊s ^ 2 * (k : ℝ) ^ 2⌋₊ (s ^ 2 * (k : ℝ) ^ 2) (by rw [volume_real_amb]; push_cast; ring)
  have h2 := eTour_depot c (measurableSet_sq s c) (16 * k ^ 2)
  have h3 : √(s ^ 2 * (k : ℝ) ^ 2) = s * k := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have h4 : |s ^ 2 * (k : ℝ) ^ 2 - ⌊s ^ 2 * (k : ℝ) ^ 2⌋₊| ≤ 1 := by
    have h5 := Nat.floor_le (by positivity : 0 ≤ s ^ 2 * (k : ℝ) ^ 2)
    have h6 := Nat.lt_floor_add_one (s ^ 2 * (k : ℝ) ^ 2)
    rw [abs_le]
    constructor <;> linarith
  have h5 : √(|s ^ 2 * (k : ℝ) ^ 2 - ⌊s ^ 2 * (k : ℝ) ^ 2⌋₊| + √(s ^ 2 * (k : ℝ) ^ 2)) ≤
      √(1 + s) * √(k : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), h3]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ s * K')
  have h7 := abs_sub_le (eTour k (sq s c)) (Ex amb (16 * k ^ 2) (tour c) (sq s c))
    (s * tau ⌊s ^ 2 * (k : ℝ) ^ 2⌋₊)
  unfold eTour at *
  linarith

theorem tendsto_sqrt_div (a b : ℝ) :
    Tendsto (fun k : ℕ => (a * √(k : ℝ) + b) / k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h3 := (h1.inv_tendsto_atTop.const_mul a).add (tendsto_const_div_atTop_nhds_zero_nat b)
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h5 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  simp only [Pi.inv_apply]
  rw [add_div]
  congr 1
  rw [eq_div_iff hn'.ne']
  nth_rw 2 [← h5]
  field_simp

section Limit

variable {β : ℝ}

theorem tendsto_eTour_sq (hβ : Tendsto (fun n : ℕ => tau n / √(n : ℝ)) atTop (𝓝 β)) {s : ℝ}
    (hs : 0 < s) (c : ℂ) (hsub : sq s c ⊆ amb) :
    Tendsto (fun k : ℕ => eTour k (sq s c) / k) atTop (𝓝 (β * s ^ 2)) := by
  obtain ⟨K', hK', h⟩ := exists_eTour_sq
  have hk2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun k : ℕ => ⌊s ^ 2 * (k : ℝ) ^ 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hk2.const_mul_atTop (by positivity))
  have h1 := hβ.comp hj
  have h2 : Tendsto (fun k : ℕ => √((⌊s ^ 2 * (k : ℝ) ^ 2⌋₊ : ℝ) / (k : ℝ) ^ 2)) atTop (𝓝 s) := by
    have := ((tendsto_nat_floor_mul_div_atTop (sq_nonneg s)).comp hk2).sqrt
    rwa [Real.sqrt_sq hs.le] at this
  have h3 := (h1.mul h2).const_mul s
  have h4 : Tendsto (fun k : ℕ => s * tau ⌊s ^ 2 * (k : ℝ) ^ 2⌋₊ / k) atTop (𝓝 (β * s ^ 2)) := by
    rw [show β * s ^ 2 = s * (β * s) by ring]
    refine h3.congr' ?_
    filter_upwards [hj.eventually_ge_atTop 1, eventually_ge_atTop 1] with k hk hk1
    have h5 : (0 : ℝ) < √(⌊s ^ 2 * (k : ℝ) ^ 2⌋₊ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
    have h6 : (0 : ℝ) < k := by exact_mod_cast hk1
    simp only [Function.comp]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq h6.le]
    field_simp
  have h5 : Tendsto (fun k : ℕ => eTour k (sq s c) / k - s * tau ⌊s ^ 2 * (k : ℝ) ^ 2⌋₊ / k)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_div (s * (K' * √(1 + s))) (s * K' + 2 * ‖c‖))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h6 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos h6]
    exact div_le_div_of_nonneg_right (h s hs c hsub k hk) h6.le
  have h6 := h5.add h4
  rw [zero_add] at h6
  exact h6.congr fun k => by ring

end Limit

/-- Cells of the mesh of size `1 / N` of the ambient square. -/
noncomputable def cell (N : ℕ) (p : ℕ × ℕ) : Set ℂ :=
  sq (1 / N) ⟨-2 + (p.1 : ℝ) / N, -2 + (p.2 : ℝ) / N⟩

/-- Indices of the cells of the ambient square. -/
def cells (N : ℕ) : Finset (ℕ × ℕ) := Finset.range (4 * N) ×ˢ Finset.range (4 * N)

/-- The half-open ambient square. -/
noncomputable def hamb : Set ℂ := sq 4 ⟨-2, -2⟩

theorem hamb_subset : hamb ⊆ amb := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  simp only at h1 h2 h3 h4
  exact ⟨abs_le.2 ⟨h1, by linarith⟩, abs_le.2 ⟨h3, by linarith⟩⟩

theorem volume_real_amb_sdiff : volume.real (amb \ hamb) = 0 := by
  rw [measureReal_sdiff hamb_subset (measurableSet_sq _ _) volume_amb_ne_top,
    volume_real_amb, hamb, volume_real_sq (by norm_num)]
  norm_num

theorem exists_index {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (h0 : -2 ≤ x) (h1 : x < 2) :
    ∃ i ∈ Finset.range (4 * N), -2 + (i : ℝ) / N ≤ x ∧ x < -2 + (i : ℝ) / N + 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 0 ≤ N * (x + 2) := mul_nonneg hN'.le (by linarith)
  refine ⟨⌊N * (x + 2)⌋₊, ?_, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.floor_lt h2]
    push_cast
    nlinarith
  · have := Nat.floor_le h2
    rw [← le_sub_iff_add_le', div_le_iff₀ hN']
    linarith
  · have := Nat.lt_floor_add_one (N * (x + 2))
    rw [add_assoc, ← add_div, ← sub_lt_iff_lt_add', lt_div_iff₀ hN']
    linarith

theorem exists_mem_cell {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ hamb) :
    ∃ p ∈ cells N, z ∈ cell N p := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  obtain ⟨i, hi, hi'⟩ := exists_index hN h1 (by linarith)
  obtain ⟨j, hj, hj'⟩ := exists_index hN h3 (by linarith)
  exact ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, hi', hj'⟩

theorem index_unique {N : ℕ} (hN : 1 ≤ N) {x : ℝ} {i j : ℕ}
    (hi : -2 + (i : ℝ) / N ≤ x ∧ x < -2 + (i : ℝ) / N + 1 / N)
    (hj : -2 + (j : ℝ) / N ≤ x ∧ x < -2 + (j : ℝ) / N + 1 / N) : i = j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ a b : ℕ, -2 + (a : ℝ) / N ≤ x → x < -2 + (b : ℝ) / N + 1 / N → a ≤ b := by
    intro a b ha hb
    have h1 : (a : ℝ) / N < (b + 1) / N := by rw [add_div]; linarith
    have h2 := (div_lt_div_iff_of_pos_right hN').1 h1
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h2)
  exact le_antisymm (key i j hi.1 hj.2) (key j i hj.1 hi.2)

theorem cell_disjoint {N : ℕ} (hN : 1 ≤ N) {p q : ℕ × ℕ} (hpq : p ≠ q) :
    Disjoint (cell N p) (cell N q) := by
  rw [Set.disjoint_left]
  rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
  exact hpq (Prod.ext (index_unique hN h1 h3) (index_unique hN h2 h4))

theorem cell_subset {N : ℕ} (hN : 1 ≤ N) {p : ℕ × ℕ} (hp : p ∈ cells N) : cell N p ⊆ amb := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ a ∈ Finset.range (4 * N), 0 ≤ (a : ℝ) / N ∧ (a : ℝ) / N + 1 / N ≤ 4 := by
    intro a ha
    refine ⟨by positivity, ?_⟩
    rw [← add_div, div_le_iff₀ hN']
    exact_mod_cast Finset.mem_range.1 ha
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  obtain ⟨h1, h1'⟩ := key _ h1
  obtain ⟨h2, h2'⟩ := key _ h2
  rintro z ⟨⟨h3, h4⟩, h5, h6⟩
  simp only at h3 h4 h5 h6
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem dist_corner_le {N : ℕ} {p : ℕ × ℕ} {z : ℂ} (hz : z ∈ cell N p) :
    dist z ⟨-2 + (p.1 : ℝ) / N, -2 + (p.2 : ℝ) / N⟩ ≤ 2 / N := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    show (2 : ℝ) / N = 1 / N + 1 / N by ring]
  linarith

/-- Covering of a measurable set by cells of nearly the same area, up to a small set. -/
theorem exists_cover {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ s ⊆ cells N, ∃ D : Set ℂ, MeasurableSet D ∧ D ⊆ amb ∧
      volume.real D ≤ ε ∧ A ⊆ (⋃ p ∈ s, cell N p) ∪ D ∧
      ∑ _p ∈ s, (1 / (N : ℝ)) ^ 2 ≤ volume.real A + ε := by
  classical
  have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top volume_amb_ne_top (measure_mono hAB)
  have hA' : MeasurableSet (A ∩ hamb) := hA.inter (measurableSet_sq _ _)
  have hAt' : volume (A ∩ hamb) ≠ ⊤ :=
    ne_top_of_le_ne_top hAt (measure_mono Set.inter_subset_left)
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  obtain ⟨F, hFA, hFc, hF⟩ := hA'.exists_isCompact_sdiff_lt hAt' hε'
  have hFt : volume F ≠ ⊤ := ne_top_of_le_ne_top hAt' (measure_mono hFA)
  obtain ⟨U, hFU, hUo, hU⟩ := F.exists_isOpen_lt_add hFt hε'
  obtain ⟨δ, hδ, hδU⟩ := hFc.exists_thickening_subset_open hUo hFU
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / δ)
  have hN1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hN' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hNδ : 4 / ((n + 1 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ hN', mul_comm, ← div_lt_iff₀ hδ]
    push_cast
    linarith
  refine ⟨n + 1, hN1, (cells (n + 1)).filter fun p => (cell (n + 1) p ∩ F).Nonempty,
    Finset.filter_subset _ _, A \ F, hA.diff hFc.isClosed.measurableSet,
    Set.sdiff_subset.trans hAB, ?_, ?_, ?_⟩
  · have h1 : A \ F ⊆ ((A ∩ hamb) \ F) ∪ (amb \ hamb) := by
      rintro z ⟨h1, h2⟩
      by_cases h3 : z ∈ hamb
      · exact Or.inl ⟨⟨h1, h3⟩, h2⟩
      · exact Or.inr ⟨hAB h1, h3⟩
    have h2 : volume ((A ∩ hamb) \ F) ≠ ⊤ := hF.ne_top
    have h3 : volume (amb \ hamb) ≠ ⊤ :=
      ne_top_of_le_ne_top volume_amb_ne_top (measure_mono Set.sdiff_subset)
    refine (measureReal_mono h1 (measure_union_ne_top h2 h3)).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [volume_real_amb_sdiff, add_zero]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hF.le
  · intro z hz
    by_cases hzF : z ∈ F
    · obtain ⟨q, hq, hzp⟩ := exists_mem_cell hN1 (hFA hzF).2
      exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2
        (Finset.mem_filter.2 ⟨hq, z, hzp, hzF⟩)) hzp)
    · exact Or.inr ⟨hz, hzF⟩
  · have hUt : volume U ≠ ⊤ := hU.ne_top
    have h1 : ⋃ p ∈ (cells (n + 1)).filter (fun p => (cell (n + 1) p ∩ F).Nonempty),
        cell (n + 1) p ⊆ U := by
      refine Set.iUnion₂_subset fun p hp z hz => ?_
      obtain ⟨-, w, hwp, hwF⟩ := Finset.mem_filter.1 hp
      refine hδU (Metric.mem_thickening_iff.2 ⟨w, hwF, ?_⟩)
      have h2 := dist_corner_le hz
      have h3 := dist_corner_le hwp
      have h4 := dist_triangle_right z w ⟨-2 + (p.1 : ℝ) / (n + 1 : ℕ), -2 + (p.2 : ℝ) / (n + 1 : ℕ)⟩
      have h5 : (4 : ℝ) / ((n + 1 : ℕ) : ℝ) = 2 / ((n + 1 : ℕ) : ℝ) + 2 / ((n + 1 : ℕ) : ℝ) := by ring
      linarith
    have h2 := measureReal_mono h1 hUt
    rw [measureReal_biUnion_finset (fun p _ q _ hpq => cell_disjoint hN1 hpq)
      (fun p _ => measurableSet_sq _ _) (fun p _ => volume_sq_ne_top _ _)] at h2
    have h3 : volume.real U ≤ volume.real F + ε := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hFt, ENNReal.ofReal_ne_top⟩) hU.le
      rwa [ENNReal.toReal_add hFt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at this
    have h4 : volume.real F ≤ volume.real A :=
      measureReal_mono (hFA.trans Set.inter_subset_left) hAt
    have h5 : ∀ p : ℕ × ℕ, volume.real (cell (n + 1) p) = (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 := fun p =>
      volume_real_sq (by positivity) _
    simp only [h5] at h2
    linarith

end AngularPartitionConjectureCounterexample.BHHAux
