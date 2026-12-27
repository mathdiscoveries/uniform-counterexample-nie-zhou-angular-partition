/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.BHH.Sample

/-! # The mean tour length through `m` uniform points of the unit square, divided by `√m`,
converges -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.BHHAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

/-- `Ex_near` for functionals of order `√n`. -/
theorem exists_near (K : ℝ) (hK : 0 ≤ K) : ∃ K' : ℝ, 0 < K' ∧
    ∀ Φ : Multiset ℂ → ℝ, Adm Φ → ∀ A B : Set ℂ, MeasurableSet A → MeasurableSet B →
    A ⊆ B → volume A ≠ 0 → volume B ≠ ⊤ →
    (∀ S : Multiset ℂ, (∀ z ∈ S, z ∈ A) → Φ S ≤ K * (√(S.card : ℝ) + 1)) →
    ∀ n j : ℕ, ∀ m : ℝ, m = n * (volume.real A / volume.real B) →
    |Ex B n Φ A - ∫ W, Φ (customers W) ∂(unif A j)| ≤ K' * (√(|m - j| + √m) + 1) := by
  obtain ⟨K', hK', h⟩ := Ex_near K hK
  refine ⟨K', hK', fun Φ hΦ A B hA hB hAB h0 h1 hS n j m hm => ?_⟩
  have h2 : Tendsto (fun k : ℕ => K' * (√(|m - j| + √m) + (|m - j| + √m) / k + 1)) atTop
      (𝓝 (K' * (√(|m - j| + √m) + 0 + 1))) :=
    ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).add
      tendsto_const_nhds).const_mul _
  rw [add_zero] at h2
  refine ge_of_tendsto h2 (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
  refine h k hk Φ hΦ A B hA hB hAB h0 h1 (fun S hSA => (hS S hSA).trans ?_) n j m hm
  refine mul_le_mul_of_nonneg_left ?_ hK
  have : (0 : ℝ) ≤ (S.card : ℝ) / k := by positivity
  linarith

/-- Mean length of the tour from the corner through `m` uniform points of the unit square. -/
noncomputable def tau (m : ℕ) : ℝ := ∫ W, tour 0 (customers W) ∂(unif (sq 1 0) m)

theorem tau_nonneg (m : ℕ) : 0 ≤ tau m := integral_nonneg fun _ => tour_nonneg _ _

theorem dist_affine (s : ℝ) (hs : 0 < s) (c a b : ℂ) :
    dist ((s : ℂ) * a + c) ((s : ℂ) * b + c) = s * dist a b := by
  rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le]

theorem tour_affine {s : ℝ} (hs : 0 < s) (c : ℂ) (S : Multiset ℂ) :
    tour c (S.map fun z => (s : ℂ) * z + c) = s * tour 0 S := by
  have := tour_map_eq 0 S (fun z => (s : ℂ) * z + c) hs (dist_affine s hs c)
  simpa using this

theorem tour_sq_le {K : ℝ} (hG : ∀ S : Multiset ℂ, (∀ z ∈ S, ‖z‖ ≤ 4) →
    tour 0 S ≤ K * (√(S.card : ℝ) + 1)) {s : ℝ} (hs : 0 < s) (c : ℂ) (S : Multiset ℂ)
    (hS : ∀ z ∈ S, z ∈ sq s c) : s⁻¹ * tour c S ≤ K * (√(S.card : ℝ) + 1) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : S = (S.map fun w => (s : ℂ)⁻¹ * (w - c)).map fun z => (s : ℂ) * z + c := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id S]
    refine Multiset.map_congr rfl fun w _ => ?_
    simp only [id, Function.comp]
    field_simp
    ring
  have h2 := tour_affine hs c (S.map fun w => (s : ℂ)⁻¹ * (w - c))
  rw [← h1] at h2
  rw [h2, inv_mul_cancel_left₀ hs.ne']
  have h3 := hG (S.map fun w => (s : ℂ)⁻¹ * (w - c)) (by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have h4 := hS w hw
    rw [← image_sq hs c] at h4
    obtain ⟨v, hv, rfl⟩ := h4
    have h5 : (s : ℂ)⁻¹ * ((s : ℂ) * v + c - c) = v := by field_simp; ring
    simp only [h5]
    exact mem_closedBall_zero_iff.1 (sq_unit_subset hv))
  rwa [Multiset.card_map] at h3

/-- The mean tour of the sample points in a square of side `s`, compared with `s * tau j`. -/
theorem exists_cell : ∃ K' : ℝ, 0 < K' ∧ ∀ s : ℝ, 0 < s → ∀ (c : ℂ) (B : Set ℂ),
    MeasurableSet B → sq s c ⊆ B → volume B ≠ ⊤ → ∀ (n j : ℕ) (m : ℝ),
    m = n * (s ^ 2 / volume.real B) →
    |Ex B n (tour c) (sq s c) - s * tau j| ≤ s * (K' * (√(|m - j| + √m) + 1)) := by
  obtain ⟨K, hK, hG⟩ := exists_tour_growth
  obtain ⟨K', hK', h⟩ := exists_near K hK.le
  refine ⟨K', hK', fun s hs c B hB hsB hB1 n j m hm => ?_⟩
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hΦ := tour_smul_adm (inv_nonneg.2 hs.le) c
  have h1 := h _ hΦ (sq s c) B (measurableSet_sq s c) hB hsB (volume_sq_ne_zero hs c) hB1
    (tour_sq_le hG hs c) n j m (by rw [volume_real_sq hs.le, hm])
  have h2 : ∫ W, s⁻¹ * tour c (customers W) ∂(unif (sq s c) j) = tau j := by
    have h3 := integral_customers_affine (Φ := fun S => s⁻¹ * tour c S)
      (fun i => (hΦ.cont i).measurable) (measurableSet_sq 1 0)
      (volume_sq_ne_zero one_pos 0) (volume_sq_ne_top 1 0) hs' (b := c) j
    rw [image_sq hs c] at h3
    rw [h3]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    simp only
    rw [tour_affine hs, inv_mul_cancel_left₀ hs.ne']
  have h4 : Ex B n (fun S => s⁻¹ * tour c S) (sq s c) = s⁻¹ * Ex B n (tour c) (sq s c) := by
    unfold Ex
    exact integral_const_mul _ _
  rw [h2, h4] at h1
  have h5 : Ex B n (tour c) (sq s c) - s * tau j
      = s * (s⁻¹ * Ex B n (tour c) (sq s c) - tau j) := by
    field_simp
  rw [h5, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left h1 hs.le

theorem tau_eq_Ex (n : ℕ) : tau n = Ex (sq 1 0) n (tour 0) (sq 1 0) :=
  (Ex_self (measurableSet_sq 1 0) (volume_sq_ne_zero one_pos 0) (volume_sq_ne_top 1 0) n _).symm

theorem exists_tour_Growth (c : ℂ) : ∃ K : ℝ, Growth K 1 (tour c) := by
  obtain ⟨K, hK, h⟩ := exists_tour_growth
  refine ⟨K + 2 * ‖c‖, fun S hS => ?_⟩
  have h1 := h S hS
  have h2 := tour_depot_le c 0 S
  rw [dist_zero_right] at h2
  have h3 : 0 ≤ √(S.card : ℝ) := Real.sqrt_nonneg _
  have h4 : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  have h5 := norm_nonneg c
  rw [Nat.cast_one, div_one]
  nlinarith [mul_nonneg h5 h3, mul_nonneg h5 h4, mul_nonneg hK.le h4]

/-- Corner of the cell `(i, j)` in the mesh of size `1 / M`. -/
noncomputable def corner (M i j : ℕ) : ℂ := ⟨(i : ℝ) / M, (j : ℝ) / M⟩

theorem dist_corner_left (M i j : ℕ) : dist (corner M i j) (corner M (i + 1) j) ≤ 1 / M := by
  rw [Complex.dist_of_im_eq (z := corner M i j) (w := corner M (i + 1) j) rfl, Real.dist_eq]
  simp only [corner]
  rw [abs_sub_comm, abs_of_nonneg]
  · push_cast; exact le_of_eq (by ring)
  · push_cast; ring_nf; positivity

theorem dist_corner_right (M i j : ℕ) : dist (corner M i j) (corner M i (j + 1)) ≤ 1 / M := by
  rw [Complex.dist_of_re_eq (z := corner M i j) (w := corner M i (j + 1)) rfl, Real.dist_eq]
  simp only [corner]
  rw [abs_sub_comm, abs_of_nonneg]
  · push_cast; exact le_of_eq (by ring)
  · push_cast; ring_nf; positivity

theorem exists_cell_mem {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∃ i ∈ Finset.range M, (i : ℝ) / M ≤ x ∧ x < (i : ℝ) / M + 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨⌊M * x⌋₊, ?_, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.floor_lt (by positivity)]
    nlinarith
  · rw [div_le_iff₀ hM', mul_comm x]
    exact Nat.floor_le (by positivity)
  · rw [← add_div, lt_div_iff₀ hM', mul_comm x]
    exact Nat.lt_floor_add_one _

/-- Tours of the cells of the mesh of size `1 / M` are joined at cost `O(M)`. -/
theorem tour_mesh_le {M : ℕ} (hM : 1 ≤ M) {n : ℕ} (V : Fin n → ℂ) :
    tour 0 (restr V (sq 1 0)) ≤ ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M,
      tour (corner M i j) (restr V (sq (1 / M) (corner M i j))) + (2 * M + 2) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : restr V (sq 1 0) ≤ ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M,
      restr V (sq (1 / M) (corner M i j)) := by
    rw [← Finset.sum_product' (f := fun j i => restr V (sq (1 / M) (corner M i j)))]
    refine restr_le_sum V _ _ (fun p : ℕ × ℕ => sq (1 / M) (corner M p.2 p.1)) ?_
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [Complex.zero_re, Complex.zero_im, zero_add] at h1 h2 h3 h4
    obtain ⟨i, hi, hi'⟩ := exists_cell_mem hM h1 h2
    obtain ⟨j, hj, hj'⟩ := exists_cell_mem hM h3 h4
    exact ⟨(j, i), Finset.mem_product.2 ⟨hj, hi⟩, hi', hj'⟩
  have h2 := tour_sum_le (1 / M) M (fun j => corner M 0 j)
    (fun j => ∑ i ∈ Finset.range M, restr V (sq (1 / M) (corner M i j)))
    (dist_corner_right M 0)
  have h3 : ∀ j ∈ Finset.range M,
      tour (corner M 0 j) (∑ i ∈ Finset.range M, restr V (sq (1 / M) (corner M i j))) ≤
      ∑ i ∈ Finset.range M, tour (corner M i j) (restr V (sq (1 / M) (corner M i j))) + 2 := by
    intro j _
    have := tour_sum_le (1 / M) M (fun i => corner M i j)
      (fun i => restr V (sq (1 / M) (corner M i j))) (fun i => dist_corner_left M i j)
    have h4 : 2 * (1 / (M : ℝ)) * M = 2 := by field_simp
    rwa [h4] at this
  have h4 := Finset.sum_le_sum h3
  have h5 : 2 * (1 / (M : ℝ)) * M = 2 := by field_simp
  have h6 : corner M 0 0 = 0 := by apply Complex.ext <;> simp [corner]
  simp only [h6, h5] at h2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  have h7 := (tour_adm 0).mono _ _ h1
  linarith

theorem corner_sq_subset {M i j : ℕ} (hi : i < M) (hj : j < M) :
    sq (1 / M) (corner M i j) ⊆ sq 1 0 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have h : ∀ a : ℕ, a < M → (a : ℝ) / M + 1 / M ≤ 1 := by
    intro a ha
    rw [← add_div, div_le_one hM']
    exact_mod_cast ha
  have h0 : ∀ a : ℕ, (0 : ℝ) ≤ (a : ℝ) / M := fun a => by positivity
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [corner] at h1 h2 h3 h4
  simp only [sq, Set.mem_ofPred_eq, Complex.zero_re, Complex.zero_im, zero_add]
  exact ⟨⟨(h0 i).trans h1, h2.trans_le (h i hi)⟩, (h0 j).trans h3, h4.trans_le (h j hj)⟩

theorem integrable_tour (c : ℂ) {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hB4 : B ⊆ Metric.closedBall 0 4) (h0 : volume B ≠ 0) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => tour c (restr V A)) (unif B n) := by
  obtain ⟨K, hK⟩ := exists_tour_Growth c
  exact integrable_restr (tour_adm c) hK hA hB hB4 h0 n

theorem Ex_mesh_le {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    tau n ≤ ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M,
      Ex (sq 1 0) n (tour (corner M i j)) (sq (1 / M) (corner M i j)) + (2 * M + 2) := by
  have hp := unif_isProbabilityMeasure (volume_sq_ne_zero one_pos 0) (volume_sq_ne_top 1 0) n
  have hi : ∀ i j : ℕ, Integrable (fun V : Fin n → ℂ =>
      tour (corner M i j) (restr V (sq (1 / M) (corner M i j)))) (unif (sq 1 0) n) := fun i j =>
    integrable_tour _ (measurableSet_sq _ _) (measurableSet_sq 1 0) sq_unit_subset
      (volume_sq_ne_zero one_pos 0) n
  have hi2 : ∀ j : ℕ, Integrable (fun V : Fin n → ℂ => ∑ i ∈ Finset.range M,
      tour (corner M i j) (restr V (sq (1 / M) (corner M i j)))) (unif (sq 1 0) n) := fun j =>
    integrable_finsetSum _ fun i _ => hi i j
  have hi3 := integrable_finsetSum (Finset.range M) fun j _ => hi2 j
  rw [tau_eq_Ex]
  refine (integral_mono (integrable_tour 0 (measurableSet_sq 1 0) (measurableSet_sq 1 0)
    sq_unit_subset (volume_sq_ne_zero one_pos 0) n) (hi3.add (integrable_const _))
    (tour_mesh_le hM)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add hi3 (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun j _ => hi2 j]
  congr 1
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ => hi i j

/-- Subdivision of the unit square into `M²` cells. -/
theorem exists_tau_mesh : ∃ K' : ℝ, 0 < K' ∧
    (∀ M m : ℕ, 1 ≤ M → tau (M ^ 2 * m) ≤ M * (tau m + (K' * (√(√(m : ℝ)) + 1) + 4))) ∧
    ∀ n j : ℕ, |tau n - tau j| ≤ K' * (√(|(n : ℝ) - j| + √(n : ℝ)) + 1) := by
  obtain ⟨K', hK', h⟩ := exists_cell
  refine ⟨K', hK', fun M m hM => ?_, fun n j => ?_⟩
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    refine (Ex_mesh_le hM _).trans ?_
    have h1 : ∀ j ∈ Finset.range M, ∀ i ∈ Finset.range M,
        Ex (sq 1 0) (M ^ 2 * m) (tour (corner M i j)) (sq (1 / M) (corner M i j)) ≤
        1 / M * (tau m + K' * (√(√(m : ℝ)) + 1)) := by
      intro j hj i hi
      have h2 := h (1 / M) (by positivity) (corner M i j) (sq 1 0) (measurableSet_sq 1 0)
        (corner_sq_subset (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)) (volume_sq_ne_top 1 0)
        (M ^ 2 * m) m m (by
          rw [volume_real_sq zero_le_one]; push_cast; field_simp)
      rw [sub_self, abs_zero, zero_add] at h2
      have h3 := (abs_le.1 h2).2
      linarith
    have h2 := Finset.sum_le_sum fun j hj => Finset.sum_le_sum (h1 j hj)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (M : ℝ) * (M * (1 / M * (tau m + K' * (√(√(m : ℝ)) + 1)))) =
        M * (tau m + K' * (√(√(m : ℝ)) + 1)) := by field_simp
    rw [h3] at h2
    linarith
  · have h2 := h 1 one_pos 0 (sq 1 0) (measurableSet_sq 1 0) subset_rfl (volume_sq_ne_top 1 0)
      n j n (by rw [volume_real_sq zero_le_one]; norm_num)
    rwa [← tau_eq_Ex, one_mul, one_mul] at h2

theorem tendsto_fourth (a b : ℝ) :
    Tendsto (fun n : ℕ => (a * √(√(n : ℝ)) + b) / √(n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => √(√(n : ℝ))) atTop atTop := Real.tendsto_sqrt_atTop.comp h1
  have h3 := (h2.inv_tendsto_atTop.const_mul a).add (h1.inv_tendsto_atTop.const_mul b)
  rw [mul_zero, mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h4 : 0 < √(√(n : ℝ)) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have h5 : √(n : ℝ) = √(√(n : ℝ)) * √(√(n : ℝ)) := (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
  simp only [Pi.inv_apply]
  rw [h5, Real.sqrt_mul_self (Real.sqrt_nonneg _)]
  field_simp

/-- Interpolation from `m` points to a large number `n` of points. -/
theorem tau_le_of_mesh {K' C : ℝ} (hK' : 0 < K') {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) (hC : 0 ≤ C)
    (h1 : ∀ M : ℕ, 1 ≤ M → tau (M ^ 2 * m) ≤ M * (C * √(m : ℝ)))
    (h2 : ∀ n j : ℕ, |tau n - tau j| ≤ K' * (√(|(n : ℝ) - j| + √(n : ℝ)) + 1)) :
    tau n ≤ C * √(n : ℝ) + (K' * √(3 * √(m : ℝ) + 1) * √(√(n : ℝ)) + K') := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (1 : ℝ) ≤ √((n : ℝ) / m) := by
    rw [Real.one_le_sqrt, one_le_div (by linarith)]; exact hn'
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊√((n : ℝ) / m)⌋₊ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.le_floor (by simpa using hq)
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMle : (M : ℝ) ≤ √((n : ℝ) / m) := by rw [hM]; exact Nat.floor_le (by positivity)
  have hMlt : √((n : ℝ) / m) < M + 1 := by rw [hM]; exact Nat.lt_floor_add_one _
  have hs : √((n : ℝ) / m) * √(m : ℝ) = √(n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hsm : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt (by linarith)
  have hsn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by linarith)
  have hsm0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hle : (M : ℝ) * √(m : ℝ) ≤ √(n : ℝ) := by
    rw [← hs]; exact mul_le_mul_of_nonneg_right hMle hsm0.le
  have hlt : √(n : ℝ) ≤ (M + 1) * √(m : ℝ) := by
    rw [← hs]; exact mul_le_mul_of_nonneg_right hMlt.le hsm0.le
  have hj1 : ((M : ℝ) ^ 2 * m) ≤ n := by
    have := mul_self_le_mul_self (by positivity) hle
    nlinarith
  have hj2 : (n : ℝ) - (M : ℝ) ^ 2 * m ≤ 3 * √(m : ℝ) * √(n : ℝ) := by
    have h3 := mul_self_le_mul_self (Real.sqrt_nonneg _) hlt
    have h4 : (n : ℝ) ≤ (M : ℝ) ^ 2 * m + (2 * M + 1) * m := by nlinarith
    have h5 : (2 * (M : ℝ) + 1) * m ≤ 3 * √(m : ℝ) * (M * √(m : ℝ)) := by
      have : 3 * √(m : ℝ) * (M * √(m : ℝ)) = 3 * M * m := by
        rw [show 3 * √(m : ℝ) * (M * √(m : ℝ)) = 3 * M * (√(m : ℝ) * √(m : ℝ)) by ring, hsm]
      rw [this]; nlinarith
    have h6 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 3 * √(m : ℝ))
    linarith
  have h3 := h2 n (M ^ 2 * m)
  push_cast at h3
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ n - M ^ 2 * m)] at h3
  have h4 : √((n : ℝ) - M ^ 2 * m + √(n : ℝ)) ≤ √(3 * √(m : ℝ) + 1) * √(√(n : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 hK'.le
  have h6 := (abs_le.1 h3).2
  have h7 := h1 M hM1
  have h8 := mul_le_mul_of_nonneg_left hle hC
  nlinarith

theorem exists_tau_limit : ∃ β : ℝ, Tendsto (fun n : ℕ => tau n / √(n : ℝ)) atTop (𝓝 β) := by
  obtain ⟨K', hK', h1, h2⟩ := exists_tau_mesh
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ m, g m = (tau m + (K' * (√(√(m : ℝ)) + 1) + 4)) / √(m : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hg0 : ∀ m, 0 ≤ g m := by
    intro m
    have := tau_nonneg m
    rw [hg]
    positivity
  have hb : BddBelow (Set.range fun m : ℕ => g (m + 1)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact hg0 _⟩
  refine ⟨⨅ m : ℕ, g (m + 1), tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · have h3 := tendsto_fourth K' (K' + 4)
    filter_upwards [h3.eventually_lt_const (sub_pos.2 ha), eventually_ge_atTop 1] with n hn hn1
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    have h4 := ciInf_le hb i
    have h5 : g (i + 1) = tau (i + 1) / √((i + 1 : ℕ) : ℝ) +
        (K' * √(√((i + 1 : ℕ) : ℝ)) + (K' + 4)) / √((i + 1 : ℕ) : ℝ) := by
      rw [hg, ← add_div]; congr 1; ring
    linarith
  · obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt ha
    have hm : (0 : ℝ) < √((i + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have h3 := tendsto_fourth (K' * √(3 * √((i + 1 : ℕ) : ℝ) + 1)) K'
    filter_upwards [h3.eventually_lt_const (sub_pos.2 hi), eventually_ge_atTop (i + 1)] with n hn hn1
    have hn0 : (0 : ℝ) < √(n : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast (Nat.succ_pos i).trans_le hn1)
    have h4 := tau_le_of_mesh hK' (Nat.succ_pos i) hn1 (hg0 (i + 1)) (fun M hM => by
      refine (h1 M _ hM).trans (le_of_eq ?_)
      rw [hg, div_mul_cancel₀ _ hm.ne']) h2
    have h5 : tau n / √(n : ℝ) ≤ g (i + 1) +
        (K' * √(3 * √((i + 1 : ℕ) : ℝ) + 1) * √(√(n : ℝ)) + K') / √(n : ℝ) := by
      rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
      exact h4
    linarith

end AngularPartitionConjectureCounterexample.BHHAux
