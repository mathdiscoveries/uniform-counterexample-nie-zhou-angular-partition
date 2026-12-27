/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Main.Transfer

/-! # The expected loss of a fan at a depot near the square -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.MainAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

/-- The reflected cone `cn m m'` with apex `O`. -/
def gset (σ τ : ℝ) (O : ℂ) (m m' : ℝ) : Set ℂ := {z | flip σ τ (z - O) ∈ cn m m'}

theorem measurableSet_gset (σ τ : ℝ) (O : ℂ) (m m' : ℝ) : MeasurableSet (gset σ τ O m m') :=
  measurable_loc σ τ O (measurableSet_cn m m')

/-- Size of the error made when the depot moves by `s ^ 2`. -/
theorem depot_error {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) {k n : ℕ}
    (hk : 1 ≤ k) (hn : (n : ℝ) ≤ 4 * k ^ 2) :
    2 * s ^ 2 * (2 * n / k + 1) + K * (√(48 * k ^ 2 * s ^ 2) + 48 * k ^ 2 * s ^ 2 / k + 2)
      ≤ (55 * K + 20) * s * k + 2 * K := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hsk : 0 ≤ s * k := by positivity
  have h1 : 2 * (n : ℝ) / k ≤ 8 * k := by
    rw [div_le_iff₀ hk0]; nlinarith
  have h2 : √(48 * k ^ 2 * s ^ 2) ≤ 7 * (s * k) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (s * k)]
  have hs2 : s ^ 2 ≤ s / 2 := by nlinarith
  have h3 : 48 * (k : ℝ) ^ 2 * s ^ 2 / k ≤ 24 * (s * k) := by
    rw [div_le_iff₀ hk0]
    nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg (k : ℝ))]
  have h4 : 2 * s ^ 2 * (2 * (n : ℝ) / k + 1) ≤ 20 * (s * k) := by
    calc _ ≤ 2 * (s / 2) * (9 * k) := by
          apply mul_le_mul <;> first | linarith | positivity
      _ ≤ _ := by nlinarith
  have h5 : K * (√(48 * k ^ 2 * s ^ 2) + 48 * k ^ 2 * s ^ 2 / k + 2) ≤ K * (31 * (s * k) + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  nlinarith [mul_nonneg hK hsk]

theorem count_le {H h : ℝ} (hH : 0 < H) (hH1 : H ≤ 1) (hh : 1 / 2 ≤ h) (k : ℕ) :
    (⌊(H / h) ^ 2 * (k : ℝ) ^ 2⌋₊ : ℝ) ≤ 4 * k ^ 2 := by
  have h0 : 0 < h := by linarith
  have h1 : H / h ≤ 2 := by rw [div_le_iff₀ h0]; linarith
  have h2 : 0 ≤ H / h := by positivity
  refine (Nat.floor_le (by positivity)).trans ?_
  have : (H / h) ^ 2 ≤ 4 := by nlinarith
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

theorem strip_count {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (p : ℂ)
    (h m m' s : ℝ) {k n : ℕ} (hn : (n : ℝ) ≤ 4 * k ^ 2) :
    n * (volume.real (strip σ τ p h m m' (s ^ 2)) / volume.real unitSquare)
      ≤ 48 * k ^ 2 * s ^ 2 := by
  obtain ⟨-, -, hQr⟩ := square_facts
  rw [hQr, div_one]
  calc _ ≤ 4 * (k : ℝ) ^ 2 * (12 * s ^ 2) :=
        mul_le_mul hn (volume_strip_le hσ hτ p h m m' (sq_nonneg s)) measureReal_nonneg
          (by positivity)
    _ = _ := by ring

section
variable {K : ℝ} (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k)
  (hG : ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1)
  (hτ : τ = 1 ∨ τ = -1) {O p : ℂ} (hO : ‖O‖ ≤ 4) (hp : ‖p‖ ≤ 4) {s : ℝ} (hs : 0 ≤ s)
  (hs1 : s ≤ 1 / 2) (hr : dist O p ≤ s ^ 2) {m m' : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
  (hm0' : 0 ≤ m') (hm1' : m' ≤ 1) (h : ℝ) {n : ℕ} (hn : (n : ℝ) ≤ 4 * k ^ 2)
include hK hk hG hσ hτ hO hp hs hs1 hr hm0 hm1 hm0' hm1' hn

theorem piece_le_gset :
    Ex unitSquare n (opt p k) (piece σ τ p h m m')
      ≤ Ex unitSquare n (opt O k) (gset σ τ O m m') + ((55 * K + 20) * s * k + 2 * K) := by
  have h1 := Ex_compare hK hk hG hp hO (measurableSet_piece σ τ p h m m')
    (measurableSet_gset σ τ O m m') (measurableSet_strip σ τ p h m m' (s ^ 2))
    measurableSet_unitSquare (strip_subset _ _ _ _ _ _ _) unitSquare_subset_ball square_facts.2.1
    (fun z hz hzp => piece_near hσ hτ hr hm0 hm1 hm0' hm1' hz hzp) n
    (strip_count hσ hτ p h m m' s hn) (r := s ^ 2) (by rw [dist_comm]; exact hr)
  linarith [depot_error hK hs hs1 hk hn]

theorem gset_le_piece (hh : ∀ z ∈ unitSquare, (flip σ τ (z - p)).re ≤ h) :
    Ex unitSquare n (opt O k) (gset σ τ O m m')
      ≤ Ex unitSquare n (opt p k) (piece σ τ p h m m') + ((55 * K + 20) * s * k + 2 * K) := by
  have h1 := Ex_compare hK hk hG hO hp (measurableSet_gset σ τ O m m')
    (measurableSet_piece σ τ p h m m') (measurableSet_strip σ τ p h m m' (s ^ 2))
    measurableSet_unitSquare (strip_subset _ _ _ _ _ _ _) unitSquare_subset_ball square_facts.2.1
    (fun z hz hzp => near_piece hσ hτ hr hm0 hm1 hm0' hm1' hz (hh z hz) hzp) n
    (strip_count hσ hτ p h m m' s hn) hr
  linarith [depot_error hK hs hs1 hk hn]

end

theorem fan_bounds (F : Fan) {i : ℕ} (hi : i ≤ F.N) : 1 / 4 ≤ F.m i ∧ F.m i ≤ 1 / 2 := by
  rw [← F.m_zero, ← F.m_last]
  exact ⟨F.mono (Nat.zero_le _), F.mono hi⟩

theorem cn_mono {m m' l l' : ℝ} (h1 : l ≤ m) (h2 : m' ≤ l') : cn m m' ⊆ cn l l' := by
  rintro z ⟨a, b, c⟩
  exact ⟨a, by nlinarith, by nlinarith⟩

theorem tri_eq (H : ℝ) : tri H = cnH H (1 / 4) (1 / 2) := by
  ext z
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, by linarith, by linarith⟩, b⟩
  · rintro ⟨⟨a, c, d⟩, b⟩; exact ⟨a, b, by linarith, by linarith⟩

theorem cone_eq (F : Fan) {i : ℕ} (hi : i < F.N) :
    F.cone i ∩ tri F.H = cnH F.H (F.m i) (F.m (i + 1)) := by
  rw [tri_eq]
  ext z
  constructor
  · rintro ⟨a, -, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    exact ⟨a, cn_mono (fan_bounds F hi.le).1 (fan_bounds F hi).2 a, b⟩

/-- The expected loss of the fan `F`, seen from a depot at distance at most `s ^ 2` from `p`. -/
theorem mean_gain {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ k : ℕ, 1 ≤ k → ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) (F : Fan) {p : ℂ}
    (hp : p ∈ unitSquare) {σ τ h : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hh : 1 / 2 ≤ h) (hh2 : ∀ z ∈ unitSquare, (flip σ τ (z - p)).re ≤ h)
    (hh3 : ∀ m m' : ℝ, 0 ≤ m → m' ≤ 1 / 2 → piece σ τ p h m m' ⊆ unitSquare)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) {η : ℝ} (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ O : ℂ, ‖O‖ ≤ 4 → dist O p ≤ s ^ 2 →
      η * k ≤ (∑ i ∈ Finset.range F.N, eOpt k (F.cone i ∩ tri F.H)) - eOpt k (tri F.H) →
      η / 2 * k - (F.N + 1) * ((55 * K + 20) * s) * k - C * √k ≤
        (∑ i ∈ Finset.range F.N, Ex unitSquare ⌊(F.H / h) ^ 2 * (k : ℝ) ^ 2⌋₊ (opt O k)
          (gset σ τ O (F.m i) (F.m (i + 1))))
        - Ex unitSquare ⌊(F.H / h) ^ 2 * (k : ℝ) ^ 2⌋₊ (opt O k) (gset σ τ O (1 / 4) (1 / 2)) := by
  have hh0 : 0 < h := by linarith
  have hp4 : ‖p‖ ≤ 4 := (norm_le_of_mem_square hp).trans (by norm_num)
  obtain ⟨C, hC, hT⟩ := piece_transfer hK hG F.H_pos F.H_le hh0 hσ hτ
  refine ⟨(F.N + 1) * (C + 2 * K), by positivity, fun k hk O hO hr hmain => ?_⟩
  have hsq : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk)
  have hn := count_le F.H_pos F.H_le hh k
  set n : ℕ := ⌊(F.H / h) ^ 2 * (k : ℝ) ^ 2⌋₊
  set e : ℝ := (55 * K + 20) * s * k + 2 * K with he
  have hterm : ∀ i ∈ Finset.range F.N, h / F.H * eOpt k (F.cone i ∩ tri F.H) - (C * √k + e)
      ≤ Ex unitSquare n (opt O k) (gset σ τ O (F.m i) (F.m (i + 1))) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    obtain ⟨b1, b2⟩ := fan_bounds F hi.le
    obtain ⟨b3, b4⟩ := fan_bounds F (Nat.succ_le_of_lt hi)
    change 1 / 4 ≤ F.m (i + 1) at b3
    change F.m (i + 1) ≤ 1 / 2 at b4
    have h1 := piece_le_gset hK hk (hG k hk) hσ hτ hO hp4 hs hs1 hr (m := F.m i)
      (m' := F.m (i + 1)) (by linarith) (by linarith) (by linarith) (by linarith) h hn
    have h2 := (abs_le.1 (hT p hp4 (F.m i) (F.m (i + 1)) (by linarith) (by linarith)
      (hh3 _ _ (by linarith) b4) k hk)).1
    rw [cone_eq F hi]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have h1 := gset_le_piece hK hk (hG k hk) hσ hτ hO hp4 hs hs1 hr (m := 1 / 4) (m' := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h hn hh2
  have h2 := (abs_le.1 (hT p hp4 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    (hh3 _ _ (by norm_num) le_rfl) k hk)).2
  rw [← tri_eq] at h2
  have ha : 1 / 2 ≤ h / F.H := by
    rw [le_div_iff₀ F.H_pos]; linarith [F.H_le]
  have hηk : 0 ≤ η * k := by positivity
  have h3 : η / 2 * k ≤ h / F.H * ((∑ i ∈ Finset.range F.N, eOpt k (F.cone i ∩ tri F.H))
      - eOpt k (tri F.H)) :=
    calc η / 2 * k = 1 / 2 * (η * k) := by ring
      _ ≤ h / F.H * (η * k) := mul_le_mul_of_nonneg_right ha hηk
      _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)
  rw [mul_sub] at h3
  have h4 : ((F.N : ℝ) + 1) * (C * √k + e) ≤ (F.N + 1) * ((55 * K + 20) * s) * k
      + (F.N + 1) * (C + 2 * K) * √k := by
    have : 2 * K ≤ 2 * K * √k := le_mul_of_one_le_right (by positivity) hsq
    calc ((F.N : ℝ) + 1) * (C * √k + e)
        ≤ (F.N + 1) * (C * √k + ((55 * K + 20) * s * k + 2 * K * √k)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  linarith

end AngularPartitionConjectureCounterexample.MainAux
