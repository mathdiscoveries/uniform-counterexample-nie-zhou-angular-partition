/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Prob
public import AngularPartitionConjectureCounterexample.BHH.Tour

/-! # Half-open squares, and expected values of subadditive functionals on parts of a sample -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.BHHAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

/-- Half-open square of side `s` with lower left corner `c`. -/
def sq (s : ℝ) (c : ℂ) : Set ℂ :=
  {z | (c.re ≤ z.re ∧ z.re < c.re + s) ∧ (c.im ≤ z.im ∧ z.im < c.im + s)}

theorem sq_eq_preimage (s : ℝ) (c : ℂ) : sq s c = Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico c.re (c.re + s) ×ˢ Set.Ico c.im (c.im + s)) := rfl

theorem amb_eq_preimage : amb = Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) := by
  ext z
  simp only [amb, abs_le, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
    Complex.measurableEquivRealProd_apply]

theorem measurableSet_sq (s : ℝ) (c : ℂ) : MeasurableSet (sq s c) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem measurableSet_amb : MeasurableSet amb := by
  rw [amb_eq_preimage]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_sq (s : ℝ) (c : ℂ) : volume (sq s c) = ENNReal.ofReal s * ENNReal.ofReal s := by
  rw [sq_eq_preimage, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volume_real_sq {s : ℝ} (hs : 0 ≤ s) (c : ℂ) : volume.real (sq s c) = s ^ 2 := by
  rw [measureReal_def, volume_sq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs, pow_two]

theorem volume_sq_ne_zero {s : ℝ} (hs : 0 < s) (c : ℂ) : volume (sq s c) ≠ 0 := by
  rw [volume_sq]
  simp [hs]

theorem volume_sq_ne_top (s : ℝ) (c : ℂ) : volume (sq s c) ≠ ⊤ := by
  rw [volume_sq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem volume_amb : volume amb = ENNReal.ofReal 16 := by
  rw [amb_eq_preimage, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem volume_real_amb : volume.real amb = 16 := by
  rw [measureReal_def, volume_amb, ENNReal.toReal_ofReal (by norm_num)]

theorem volume_amb_ne_zero : volume amb ≠ 0 := by rw [volume_amb]; simp

theorem volume_amb_ne_top : volume amb ≠ ⊤ := by rw [volume_amb]; exact ENNReal.ofReal_ne_top

theorem amb_subset : amb ⊆ Metric.closedBall 0 4 := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  have := Complex.norm_le_abs_re_add_abs_im z
  linarith [hz.1, hz.2]

theorem sq_unit_subset : sq 1 0 ⊆ Metric.closedBall 0 4 := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [Complex.zero_re, Complex.zero_im, zero_add] at h1 h2 h3 h4
  rw [mem_closedBall_zero_iff]
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg h1, abs_of_nonneg h3] at this
  linarith

theorem image_sq {s : ℝ} (hs : 0 < s) (c : ℂ) :
    (fun z : ℂ => (s : ℂ) * z + c) '' sq 1 0 = sq s c := by
  ext w
  constructor
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    simp only [Complex.zero_re, Complex.zero_im, zero_add] at h1 h2 h3 h4
    simp only [sq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨((s⁻¹ : ℝ) : ℂ) * (w - c), ?_, ?_⟩
    · simp only [sq, Set.mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im, zero_add]
      rw [inv_mul_lt_iff₀ hs, inv_mul_lt_iff₀ hs]
      refine ⟨⟨?_, by linarith⟩, ?_, by linarith⟩ <;>
        exact mul_nonneg (inv_nonneg.2 hs.le) (by linarith)
    · have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast
      field_simp
      ring

theorem mem_restr {n : ℕ} {V : Fin n → ℂ} {A : Set ℂ} {z : ℂ} (h : z ∈ restr V A) : z ∈ A := by
  classical
  exact (Multiset.mem_filter.1 h).2

theorem restr_le_sum {ι : Type*} {n : ℕ} (V : Fin n → ℂ) (s : Finset ι) (A : Set ℂ)
    (D : ι → Set ℂ) (h : ∀ z ∈ A, ∃ i ∈ s, z ∈ D i) :
    restr V A ≤ ∑ i ∈ s, restr V (D i) := by
  classical
  rw [Multiset.le_iff_count]
  intro z
  rw [Multiset.count_sum']
  by_cases hz : z ∈ A
  · obtain ⟨i, hi, hzi⟩ := h z hz
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun i => Multiset.count z (restr V (D i))) (fun _ _ => Nat.zero_le _) hi)
    simp only [restr]
    rw [Multiset.count_filter_of_pos hz, Multiset.count_filter_of_pos hzi]
  · simp only [restr]
    rw [Multiset.count_filter_of_neg hz]
    exact Nat.zero_le _

theorem Adm.sum_le {ι : Type*} {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) (s : Finset ι)
    (S : ι → Multiset ℂ) : Φ (∑ i ∈ s, S i) ≤ ∑ i ∈ s, Φ (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hΦ.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [hΦ.subadd (S a) (∑ i ∈ s, S i)]

section Expect

variable {Φ : Multiset ℂ → ℝ} {K : ℝ} {k : ℕ} {B : Set ℂ}

theorem Ex_le_sum (hΦ : Adm Φ) (hG : Growth K k Φ) (hB : MeasurableSet B)
    (hB4 : B ⊆ Metric.closedBall 0 4) (h0 : volume B ≠ 0) (n : ℕ) {ι : Type*} (s : Finset ι)
    {A : Set ℂ} (hA : MeasurableSet A) {D : ι → Set ℂ} (hD : ∀ i ∈ s, MeasurableSet (D i))
    (h : ∀ z ∈ A, ∃ i ∈ s, z ∈ D i) : Ex B n Φ A ≤ ∑ i ∈ s, Ex B n Φ (D i) := by
  unfold Ex
  have hi : ∀ i ∈ s, Integrable (fun V : Fin n → ℂ => Φ (restr V (D i))) (unif B n) :=
    fun i hi => integrable_restr hΦ hG (hD i hi) hB hB4 h0 n
  rw [← integral_finsetSum s hi]
  refine integral_mono (integrable_restr hΦ hG hA hB hB4 h0 n) (integrable_finsetSum s hi) ?_
  intro V
  exact (hΦ.mono _ _ (restr_le_sum V s A D h)).trans (Adm.sum_le hΦ s _)

theorem Ex_le_add (hΦ : Adm Φ) (hG : Growth K k Φ) (hB : MeasurableSet B)
    (hB4 : B ⊆ Metric.closedBall 0 4) (h0 : volume B ≠ 0) (n : ℕ)
    {A A₁ A₂ : Set ℂ} (hA : MeasurableSet A) (h₁ : MeasurableSet A₁) (h₂ : MeasurableSet A₂)
    (h : A ⊆ A₁ ∪ A₂) : Ex B n Φ A ≤ Ex B n Φ A₁ + Ex B n Φ A₂ := by
  have := Ex_le_sum hΦ hG hB hB4 h0 n Finset.univ hA (D := fun b : Bool => if b then A₁ else A₂)
    (by intro b _; cases b <;> simpa) (by
      intro z hz
      rcases h hz with h | h
      · exact ⟨true, Finset.mem_univ _, by simpa using h⟩
      · exact ⟨false, Finset.mem_univ _, by simpa using h⟩)
  simpa using this

theorem Ex_mono (hΦ : Adm Φ) (hG : Growth K k Φ) (hB : MeasurableSet B)
    (hB4 : B ⊆ Metric.closedBall 0 4) (h0 : volume B ≠ 0) (n : ℕ)
    {A A₁ : Set ℂ} (hA : MeasurableSet A) (h₁ : MeasurableSet A₁)
    (h : A ⊆ A₁) : Ex B n Φ A ≤ Ex B n Φ A₁ := by
  have := Ex_le_sum hΦ hG hB hB4 h0 n Finset.univ hA (D := fun _ : Unit => A₁)
    (fun _ _ => h₁) (fun z hz => ⟨(), Finset.mem_univ _, h hz⟩)
  simpa using this

end Expect

theorem ae_mem_unif {B : Set ℂ} (hB : MeasurableSet B) (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤)
    (n : ℕ) : ∀ᵐ V ∂(unif B n), ∀ i, V i ∈ B := by
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1
  refine eventually_all.2 fun i => Measure.tendsto_eval_ae_ae.eventually (p := fun z => z ∈ B) ?_
  exact ProbabilityTheory.ae_cond_mem hB

theorem Ex_self {B : Set ℂ} (hB : MeasurableSet B) (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤)
    (n : ℕ) (Φ : Multiset ℂ → ℝ) : Ex B n Φ B = ∫ V, Φ (customers V) ∂(unif B n) := by
  classical
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unif hB h0 h1 n] with V hV
  rw [restr, Multiset.filter_eq_self.2]
  intro z hz
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  exact hV i

end AngularPartitionConjectureCounterexample.BHHAux
