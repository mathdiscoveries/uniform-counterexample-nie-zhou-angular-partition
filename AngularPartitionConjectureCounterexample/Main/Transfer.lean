/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Main.Sample
public import AngularPartitionConjectureCounterexample.Main.Geom
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # From the ambient sample to the sample of the square -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.MainAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate Pointwise

/-- The cone `cn m m'` cut at abscissa `H`. -/
def cnH (H m m' : ℝ) : Set ℂ := {z | z ∈ cn m m' ∧ z.re < H}

/-- The error term of `Ex_near` when the counts are close. -/
theorem near_error {k : ℕ} (hk : 1 ≤ k) {m j : ℝ} (hmj : |m - j| ≤ 1)
    (hm1 : m ≤ 16 * k ^ 2) :
    √(|m - j| + √m) + (|m - j| + √m) / k + 1 ≤ 9 * √k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : √m ≤ 4 * k := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h2 : |m - j| + √m ≤ 5 * k := by linarith
  have hs : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 hk1
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
  have h3 : √(|m - j| + √m) ≤ 3 * √k := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h4 : (|m - j| + √m) / k ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]; exact h2
  linarith

theorem image_flip {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (A : Set ℂ) :
    flip σ τ '' A = flip σ τ ⁻¹' A :=
  congrFun (Set.image_eq_preimage_of_inverse (flip_flip hσ hτ) (flip_flip hσ hτ)) A

theorem flip_subset_amb {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {A : Set ℂ}
    (hAB : A ⊆ amb) : flip σ τ '' A ⊆ amb := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := hAB hz
  refine ⟨?_, ?_⟩
  · change |σ * z.re| ≤ 2
    rw [abs_sign_mul hσ]; exact h1
  · change |τ * z.im| ≤ 2
    rw [abs_sign_mul hτ]; exact h2

theorem eOpt_flip {K : ℝ} (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k) (hG : Growth K k (opt 0 k))
    {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {A : Set ℂ} (hA : MeasurableSet A)
    (hAB : A ⊆ amb) : eOpt k (flip σ τ '' A) = eOpt k A := by
  have hb : ∃ C : ℝ, ∀ S : Multiset ℂ, (∀ z ∈ S, ‖z‖ ≤ 4) → S.card ≤ 16 * k ^ 2 →
      |opt 0 k S| ≤ C := by
    refine ⟨K * (√((16 * k ^ 2 : ℕ) : ℝ) + ((16 * k ^ 2 : ℕ) : ℝ) / k + 1), fun S hS hc => ?_⟩
    rw [abs_of_nonneg (opt_nonneg _ _ _)]
    refine (hG S hS).trans ?_
    have : (S.card : ℝ) ≤ ((16 * k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    gcongr
  have hinj : Set.InjOn (flip σ τ) A := fun x _ y _ h => by
    rw [← flip_flip hσ hτ x, h, flip_flip hσ hτ]
  have hvol : ∀ s ⊆ A, MeasurableSet s → volume (flip σ τ '' s) = volume s := fun s _ hs => by
    rw [image_flip hσ hτ, (measurePreserving_flip hσ hτ).measure_preimage hs.nullMeasurableSet]
  have key := integral_restr_image (Ψ := opt 0 k) (n := 16 * k ^ 2)
    (fun j => ((opt_adm 0 hk).cont j).measurable) hb
    (continuous_flip σ τ).measurable hA measurableSet_amb amb_subset_ball
    (by rw [volume_amb]; norm_num) hinj hvol hAB (flip_subset_amb hσ hτ hAB)
  unfold eOpt Ex
  rw [key]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  have := opt_map_eq 0 hk (restr V A) (flip σ τ) one_pos fun a b => by
    rw [one_mul, dist_flip hσ hτ]
  simpa [flip_zero] using this

theorem volume_affine {a : ℝ} (ha : 0 < a) (p : ℂ) (A : Set ℂ) :
    volume.real ((fun z : ℂ => (a : ℂ) * z + p) '' A) = a ^ 2 * volume.real A := by
  have h1 : (fun z : ℂ => (a : ℂ) * z + p) '' A
      = (fun z : ℂ => z + -p) ⁻¹' (a • A) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set, Complex.real_smul]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by ring⟩
    · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by rw [h]; ring⟩
  rw [h1, measureReal_def, measure_preimage_add_right, Measure.addHaar_smul,
    Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (by positivity), measureReal_def]

theorem ambient_facts : volume amb ≠ ⊤ ∧ volume amb ≠ 0 ∧ volume.real amb = 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [volume_amb]; norm_num
  · rw [volume_amb]; norm_num
  · rw [measureReal_def, volume_amb]; norm_num

theorem square_facts :
    volume unitSquare ≠ ⊤ ∧ volume unitSquare ≠ 0 ∧ volume.real unitSquare = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [volume_unitSquare]; norm_num
  · rw [volume_unitSquare]; norm_num
  · rw [measureReal_def, volume_unitSquare]; norm_num

theorem growth_on {K : ℝ} {k : ℕ} {O : ℂ} (hO : Growth K k (opt O k)) {T : Set ℂ}
    (hT : T ⊆ Metric.closedBall 0 4) (S : Multiset ℂ) (hS : ∀ z ∈ S, z ∈ T) :
    opt O k S ≤ K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1) :=
  hO S fun z hz => by simpa using hT (hS z hz)

/-- The case of a set of area zero. -/
theorem transfer_null {K : ℝ} (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k)
    (hG : ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) {a : ℝ} (ha : 0 < a) {p : ℂ} (hp : ‖p‖ ≤ 4)
    {A D : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb) (hD : MeasurableSet D)
    (hDQ : D ⊆ unitSquare) (hAr : volume.real A = 0) (hDr : volume.real D = 0) (n : ℕ) :
    |Ex unitSquare n (opt p k) D - a * eOpt k A| ≤ 2 * K * (1 + a) := by
  obtain ⟨-, hamb0, -⟩ := ambient_facts
  obtain ⟨-, hQ0, -⟩ := square_facts
  have h1 := Ex_small (opt_adm p hk) hK (hG p hp) hD measurableSet_unitSquare hDQ
    unitSquare_subset_ball hQ0 n (a := 0) (by rw [hDr]; simp)
  have h2 := Ex_small (opt_adm 0 hk) hK (hG 0 (by simp)) hA measurableSet_amb hAB
    amb_subset_ball hamb0 (16 * k ^ 2) (a := 0) (by rw [hAr]; simp)
  simp only [Real.sqrt_zero, zero_div, zero_add] at h1 h2
  have h3 : 0 ≤ Ex unitSquare n (opt p k) D := integral_nonneg fun V => opt_nonneg _ _ _
  have h4 : 0 ≤ eOpt k A := integral_nonneg fun V => opt_nonneg _ _ _
  change eOpt k A ≤ _ at h2
  have h5 := mul_le_mul_of_nonneg_left h2 ha.le
  have h6 : 0 ≤ a * eOpt k A := by positivity
  have h7 : 0 ≤ a * K := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The case of a set of positive area. -/
theorem transfer_pos {K K' : ℝ} (hK' : 0 < K') {k : ℕ} (hk : 1 ≤ k)
    (hnear : ∀ Φ : Multiset ℂ → ℝ, Adm Φ → ∀ A B : Set ℂ, MeasurableSet A → MeasurableSet B →
      A ⊆ B → volume A ≠ 0 → volume B ≠ ⊤ →
      (∀ S : Multiset ℂ, (∀ z ∈ S, z ∈ A) → Φ S ≤ K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1)) →
      ∀ n j : ℕ, ∀ m : ℝ, m = n * (volume.real A / volume.real B) →
      |Ex B n Φ A - ∫ W, Φ (customers W) ∂(unif A j)| ≤
        K' * (√(|m - j| + √m) + (|m - j| + √m) / k + 1))
    (hG : ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) {a L : ℝ} (ha : 0 < a) (haL : a * L = 1)
    {p : ℂ} (hp : ‖p‖ ≤ 4) {A D : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb)
    (hD : MeasurableSet D) (hDQ : D ⊆ unitSquare)
    (hDA : D = (fun z : ℂ => (a : ℂ) * z + p) '' A) (h0 : volume A ≠ 0) :
    |Ex unitSquare ⌊L ^ 2 * (k : ℝ) ^ 2⌋₊ (opt p k) D - a * eOpt k A|
      ≤ 9 * K' * (1 + a) * √k := by
  obtain ⟨hambt, hamb0, hambr⟩ := ambient_facts
  obtain ⟨hQt, hQ0, hQr⟩ := square_facts
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hvD : volume.real D = a ^ 2 * volume.real A := by rw [hDA]; exact volume_affine ha p A
  have hAt : volume A ≠ ⊤ := ((measure_mono hAB).trans_lt hambt.lt_top).ne
  have hA16 : volume.real A ≤ 16 := by rw [← hambr]; exact measureReal_mono hAB hambt
  have hD1 : volume.real D ≤ 1 := by rw [← hQr]; exact measureReal_mono hDQ hQt
  have hA0 : 0 < volume.real A := ENNReal.toReal_pos h0 hAt
  have hD0 : 0 < volume.real D := by rw [hvD]; positivity
  set n : ℕ := ⌊L ^ 2 * (k : ℝ) ^ 2⌋₊ with hn
  have hn1 : (n : ℝ) ≤ L ^ 2 * (k : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hn2 : L ^ 2 * (k : ℝ) ^ 2 < n + 1 := Nat.lt_floor_add_one _
  set j : ℕ := ⌊(k : ℝ) ^ 2 * volume.real A⌋₊ with hj
  have hj1 : (j : ℝ) ≤ (k : ℝ) ^ 2 * volume.real A := Nat.floor_le (by positivity)
  have hj2 : (k : ℝ) ^ 2 * volume.real A < j + 1 := Nat.lt_floor_add_one _
  have hvD0 : volume D ≠ 0 := by
    intro h
    rw [measureReal_def, h] at hD0
    simp at hD0
  have e1 := hnear (opt 0 k) (opt_adm 0 hk) A amb hA measurableSet_amb hAB h0 hambt
    (growth_on (hG 0 (by simp)) (hAB.trans amb_subset_ball)) (16 * k ^ 2) j
    ((k : ℝ) ^ 2 * volume.real A) (by rw [hambr]; push_cast; ring)
  have e2 := hnear (opt p k) (opt_adm p hk) D unitSquare hD measurableSet_unitSquare hDQ
    hvD0 hQt (growth_on (hG p hp) (hDQ.trans unitSquare_subset_ball)) n j (n * volume.real D)
    (by rw [hQr]; ring)
  have hscale : ∫ W, opt p k (customers W) ∂(unif D j)
      = a * ∫ W, opt 0 k (customers W) ∂(unif A j) := by
    rw [hDA, integral_customers_affine (Φ := opt p k)
      (fun j => ((opt_adm p hk).cont j).measurable) hA h0 hAt hac j, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    have := opt_map_eq 0 hk (customers W) (fun z : ℂ => (a : ℂ) * z + p) ha fun x y => by
      rw [dist_add_right, Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ha.le]
    simpa using this
  have hkA : L ^ 2 * (k : ℝ) ^ 2 * volume.real D = (k : ℝ) ^ 2 * volume.real A := by
    rw [hvD]
    calc _ = (a * L) ^ 2 * ((k : ℝ) ^ 2 * volume.real A) := by ring
      _ = _ := by rw [haL]; ring
  have m1 : (n : ℝ) * volume.real D ≤ (k : ℝ) ^ 2 * volume.real A := by
    rw [← hkA]; exact mul_le_mul_of_nonneg_right hn1 hD0.le
  have m2 : (k : ℝ) ^ 2 * volume.real A ≤ n * volume.real D + 1 := by
    rw [← hkA]
    nlinarith [mul_le_mul_of_nonneg_right hn2.le hD0.le]
  have m3 : (k : ℝ) ^ 2 * volume.real A ≤ 16 * k ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
  have f1 := near_error (j := j) hk (m := (k : ℝ) ^ 2 * volume.real A)
    (abs_le.2 ⟨by linarith, by linarith⟩) m3
  have f2 := near_error (j := j) hk (m := n * volume.real D)
    (abs_le.2 ⟨by linarith, by linarith⟩) (m1.trans m3)
  have g1 := e1.trans (mul_le_mul_of_nonneg_left f1 hK'.le)
  have g2 := e2.trans (mul_le_mul_of_nonneg_left f2 hK'.le)
  rw [hscale] at g2
  change |eOpt k A - _| ≤ _ at g1
  have g3 : |a * eOpt k A - a * ∫ W, opt 0 k (customers W) ∂(unif A j)|
      ≤ a * (K' * (9 * √k)) := by
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left g1 ha.le
  have g4 := abs_sub_le (Ex unitSquare n (opt p k) D)
    (a * ∫ W, opt 0 k (customers W) ∂(unif A j)) (a * eOpt k A)
  rw [abs_sub_comm (a * ∫ W, opt 0 k (customers W) ∂(unif A j))] at g4
  linarith

/-- After rescaling by `a`, expected costs in the unit square and in the ambient square differ by at
most `C * √k`. -/
theorem transfer {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ k : ℕ, 1 ≤ k → ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) {a L : ℝ} (ha : 0 < a)
    (haL : a * L = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℂ, ‖p‖ ≤ 4 →
      ∀ A : Set ℂ, MeasurableSet A → A ⊆ amb → ∀ D : Set ℂ, MeasurableSet D → D ⊆ unitSquare →
      D = (fun z : ℂ => (a : ℂ) * z + p) '' A → ∀ k : ℕ, 1 ≤ k →
      |Ex unitSquare ⌊L ^ 2 * (k : ℝ) ^ 2⌋₊ (opt p k) D - a * eOpt k A| ≤ C * √k := by
  obtain ⟨K', hK', hnear⟩ := Ex_near K hK
  refine ⟨2 * K * (1 + a) + 9 * K' * (1 + a), by positivity, ?_⟩
  intro p hp A hA hAB D hD hDQ hDA k hk
  have hs : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk)
  have hKa : 0 ≤ 2 * K * (1 + a) := by positivity
  have hKb : 0 ≤ 9 * K' * (1 + a) := by positivity
  rw [add_mul]
  by_cases h0 : volume A = 0
  · have hAr : volume.real A = 0 := by simp [measureReal_def, h0]
    have hDr : volume.real D = 0 := by rw [hDA, volume_affine ha, hAr, mul_zero]
    have h1 := transfer_null hK hk (hG k hk) ha hp hA hAB hD hDQ hAr hDr ⌊L ^ 2 * (k : ℝ) ^ 2⌋₊
    have h2 : 2 * K * (1 + a) ≤ 2 * K * (1 + a) * √k := le_mul_of_one_le_right hKa hs
    have h3 : 0 ≤ 9 * K' * (1 + a) * √k := by positivity
    linarith
  · have h1 := transfer_pos hK' hk (hnear k hk) (hG k hk) ha haL hp hA hAB hD hDQ hDA h0
    have h3 : 0 ≤ 2 * K * (1 + a) * √k := by positivity
    linarith

theorem flip_mul (σ τ c : ℝ) (z : ℂ) : flip σ τ ((c : ℂ) * z) = (c : ℂ) * flip σ τ z := by
  apply Complex.ext <;> simp [flip] <;> ring

theorem mul_mem_cn {c : ℝ} (hc : 0 < c) {m m' : ℝ} {w : ℂ} (hw : w ∈ cn m m') :
    (c : ℂ) * w ∈ cn m m' := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hre : ((c : ℂ) * w).re = c * w.re := by simp
  have him : ((c : ℂ) * w).im = c * w.im := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; positivity
  · rw [hre, him]; nlinarith [mul_lt_mul_of_pos_left h2 hc]
  · rw [hre, him]; nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]

theorem piece_eq {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (p : ℂ) {h H : ℝ}
    (hh : 0 < h) (hH : 0 < H) (m m' : ℝ) :
    piece σ τ p h m m'
      = (fun z : ℂ => ((h / H : ℝ) : ℂ) * z + p) '' (flip σ τ '' cnH H m m') := by
  have ha : 0 < h / H := div_pos hh hH
  ext z
  constructor
  · rintro ⟨h1, h4⟩
    refine ⟨flip σ τ (((h / H)⁻¹ : ℝ) * flip σ τ (z - p)),
      ⟨_, ⟨mul_mem_cn (inv_pos.2 ha) h1, ?_⟩, rfl⟩, ?_⟩
    · rw [Complex.re_ofReal_mul, inv_mul_lt_iff₀ ha, div_mul_cancel₀ _ hH.ne']; exact h4
    · simp only
      rw [flip_mul, flip_flip hσ hτ, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne']
      simp
  · rintro ⟨_, ⟨w, ⟨h1, h4⟩, rfl⟩, rfl⟩
    have e : flip σ τ (((h / H : ℝ) : ℂ) * flip σ τ w + p - p) = ((h / H : ℝ) : ℂ) * w := by
      rw [add_sub_cancel_right, flip_mul, flip_flip hσ hτ]
    refine ⟨?_, ?_⟩
    · rw [e]; exact mul_mem_cn ha h1
    · rw [e, Complex.re_ofReal_mul]
      calc h / H * w.re < h / H * H := mul_lt_mul_of_pos_left h4 ha
        _ = h := div_mul_cancel₀ _ hH.ne'

theorem measurableSet_cnH (H m m' : ℝ) : MeasurableSet (cnH H m m') :=
  (measurableSet_cn m m').inter (measurableSet_lt Complex.measurable_re measurable_const)

theorem cnH_subset_amb {H m m' : ℝ} (hH : H ≤ 1) (hm : 0 ≤ m) (hm' : m' ≤ 1) :
    cnH H m m' ⊆ amb := by
  rintro z ⟨⟨h1, h2, h3⟩, h4⟩
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- Expected costs of the cut cones at `p`, compared with the cones at the origin. -/
theorem piece_transfer {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ k : ℕ, 1 ≤ k → ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) {H h : ℝ} (hH : 0 < H)
    (hH1 : H ≤ 1) (hh : 0 < h) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℂ, ‖p‖ ≤ 4 →
      ∀ m m' : ℝ, 0 ≤ m → m' ≤ 1 → piece σ τ p h m m' ⊆ unitSquare → ∀ k : ℕ, 1 ≤ k →
      |Ex unitSquare ⌊(H / h) ^ 2 * (k : ℝ) ^ 2⌋₊ (opt p k) (piece σ τ p h m m')
        - h / H * eOpt k (cnH H m m')| ≤ C * √k := by
  obtain ⟨C, hC, hT⟩ := transfer hK hG (a := h / H) (L := H / h) (div_pos hh hH)
    (by field_simp)
  refine ⟨C, hC, fun p hp m m' hm hm' hQ k hk => ?_⟩
  have hA := measurableSet_cnH H m m'
  have hAB := cnH_subset_amb (m := m) hH1 hm hm'
  have hA' : MeasurableSet (flip σ τ '' cnH H m m') := by
    rw [image_flip hσ hτ]; exact (continuous_flip σ τ).measurable hA
  have := hT p hp _ hA' (flip_subset_amb hσ hτ hAB) _ (measurableSet_piece σ τ p h m m') hQ
    (piece_eq hσ hτ p hh hH m m') k hk
  rwa [eOpt_flip hK hk (hG k hk 0 (by simp)) hσ hτ hA hAB] at this

end AngularPartitionConjectureCounterexample.MainAux
