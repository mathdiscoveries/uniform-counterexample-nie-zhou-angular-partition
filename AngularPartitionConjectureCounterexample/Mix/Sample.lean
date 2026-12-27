/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Mix.Routes

/-! # Expected cost of mixed routes; volumes of boxes and wedges -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace MixAux

/-! ### Boxes and wedges -/

theorem volume_reProdIm (s t : Set ℝ) : volume (s ×ℂ t) = volume s * volume t := by
  have h : s ×ℂ t = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) := by
    ext z; simp [Complex.mem_reProdIm]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod]

theorem measurableSet_reProdIm {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ×ℂ t) :=
  (Complex.measurable_re hs).inter (Complex.measurable_im ht)

/-- The box `[a, b) × [0, d]`. -/
def box (a b d : ℝ) : Set ℂ := Set.Ico a b ×ℂ Set.Icc 0 d

theorem mem_box {a b d : ℝ} {z : ℂ} :
    z ∈ box a b d ↔ (a ≤ z.re ∧ z.re < b) ∧ 0 ≤ z.im ∧ z.im ≤ d := Iff.rfl

theorem measurableSet_box (a b d : ℝ) : MeasurableSet (box a b d) :=
  measurableSet_reProdIm measurableSet_Ico measurableSet_Icc

theorem volume_box {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    volume.real (box a b d) = (b - a) * d := by
  rw [Measure.real, box, volume_reProdIm, Real.volume_Ico, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith), sub_zero]

theorem amb_eq : amb = Set.Icc (-2 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 := by
  ext z; simp [amb, Complex.mem_reProdIm, abs_le]

theorem measurableSet_amb : MeasurableSet amb := by
  rw [amb_eq]; exact measurableSet_reProdIm measurableSet_Icc measurableSet_Icc

theorem volume_amb : volume amb = 16 := by
  rw [amb_eq, volume_reProdIm, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem volume_amb_real : volume.real amb = 16 := by
  rw [Measure.real, volume_amb]; norm_num

theorem amb_subset : amb ⊆ Metric.closedBall 0 4 := by
  rintro z ⟨h1, h2⟩
  rw [mem_closedBall_zero_iff]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

theorem measurableSet_wedge (R u : ℝ) : MeasurableSet (wedge R u) := by
  have h1 : MeasurableSet {z : ℂ | 0 < z.re} :=
    measurableSet_lt measurable_const Complex.measurable_re
  have h2 : MeasurableSet {z : ℂ | z.re < R} :=
    measurableSet_lt Complex.measurable_re measurable_const
  have h3 : MeasurableSet {z : ℂ | |z.im| < u / R ^ 2 * z.re} :=
    measurableSet_lt (continuous_abs.measurable.comp Complex.measurable_im)
      (Complex.measurable_re.const_mul _)
  exact h1.inter (h2.inter h3)

theorem wedge_slope_le {R u : ℝ} (hR : 1 / 2 ≤ R) (hu : 0 ≤ u) : u / R ^ 2 ≤ 4 * u := by
  rw [div_le_iff₀ (by positivity)]
  have : 1 / 4 ≤ R ^ 2 := by nlinarith
  nlinarith

theorem wedge_subset_amb {R u : ℝ} (hR : 1 / 2 ≤ R) (hR1 : R ≤ 1) (hu : 0 ≤ u)
    (hu1 : u ≤ 1 / 4) : wedge R u ⊆ amb := by
  rintro z ⟨h1, h2, h3⟩
  have h4 := wedge_slope_le hR hu
  have h5 : 0 ≤ u / R ^ 2 := by positivity
  refine ⟨by rw [abs_of_pos h1]; linarith, ?_⟩
  have : u / R ^ 2 * z.re ≤ 1 * 1 := by gcongr <;> linarith
  linarith

theorem integrableOn_of_continuous {f : ℂ → ℝ} (hf : Continuous f) {A : Set ℂ} (hA : A ⊆ amb) :
    IntegrableOn f A :=
  ((hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 4)).mono_set
    amb_subset).mono_set hA

theorem integral_wedge_re {R α : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hi : IntegrableOn (fun z : ℂ => f z.re) {z | 0 < z.re ∧ z.re < R ∧ |z.im| < α * z.re})
    (hm : MeasurableSet {z : ℂ | 0 < z.re ∧ z.re < R ∧ |z.im| < α * z.re}) :
    ∫ z in {z : ℂ | 0 < z.re ∧ z.re < R ∧ |z.im| < α * z.re}, f z.re
      = ∫ x in (0 : ℝ)..R, f x * (2 * (α * x)) := by
  set A : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < R ∧ |z.im| < α * z.re} with hA
  set F : ℝ × ℝ → ℝ := (Set.Ioo 0 R).indicator (fun x => f x) ∘ Prod.fst *
    {p : ℝ × ℝ | |p.2| < α * p.1}.indicator 1 with hF
  have e : A.indicator (fun z : ℂ => f z.re)
      = fun z => F (Complex.measurableEquivRealProd z) := by
    funext z
    by_cases h1 : 0 < z.re ∧ z.re < R <;> by_cases h2 : |z.im| < α * z.re <;>
      simp [hF, hA, Set.indicator, h1, h2]
  have mp := Complex.volume_preserving_equiv_real_prod
  have hFi : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← mp.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    have := (integrable_indicator_iff hm).2 hi
    rw [e] at this
    exact this
  rw [← integral_indicator hm, e, mp.integral_comp', Measure.volume_eq_prod,
    integral_prod _ hFi, intervalIntegral.integral_of_le hR, ← integral_Ioc_eq_integral_Ioo.symm,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Ioo 0 R
  · have h0 : 0 ≤ α * x := mul_nonneg hα hx.1.le
    have h1 : (fun y => F (x, y)) = (Set.Ioo (-(α * x)) (α * x)).indicator fun _ => f x := by
      funext y
      by_cases h2 : |y| < α * x
      · have h3 := abs_lt.1 h2
        simp [hF, hx.1, hx.2, h2, h3.1, h3.2]
      · have h3 : y ∉ Set.Ioo (-(α * x)) (α * x) := fun h => h2 (abs_lt.2 h)
        rw [Set.indicator_of_notMem h3]
        simp [hF, h2]
    simp only [h1, Set.indicator_of_mem hx]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  · have h1 : (fun y => F (x, y)) = fun _ => 0 := by
      funext y
      simp only [hF, Pi.mul_apply, Function.comp, Set.indicator_of_notMem hx, zero_mul]
    simp only [h1, Set.indicator_of_notMem hx, integral_zero]

/-- The reference cost of a wedge, up to second order in its area. -/
theorem integral_wedge_le {β R u : ℝ} (hR : 1 / 2 ≤ R) (hR1 : R ≤ 1) (hu : 0 ≤ u)
    (hu1 : u ≤ 1 / 4) :
    ∫ z in wedge R u, (β + 2 * ‖z‖) ≤ u * (β + 4 / 3 * R) + 6 * u ^ 2 := by
  have hA := wedge_subset_amb hR hR1 hu hu1
  have hm := measurableSet_wedge R u
  have hα := wedge_slope_le hR hu
  have hα0 : 0 ≤ u / R ^ 2 := by positivity
  have hαR : u / R ^ 2 * R ^ 2 = u := div_mul_cancel₀ _ (by positivity)
  have hi : IntegrableOn (fun z : ℂ => β + 2 * (1 + u / R ^ 2) * z.re) (wedge R u) :=
    integrableOn_of_continuous (by fun_prop) hA
  have h1 : ∫ z in wedge R u, (β + 2 * ‖z‖)
      ≤ ∫ z in wedge R u, (β + 2 * (1 + u / R ^ 2) * z.re) := by
    refine setIntegral_mono_on (integrableOn_of_continuous (by fun_prop) hA) hi hm ?_
    rintro z ⟨h1, h2, h3⟩
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos h1] at this
    linarith
  have h2 := integral_wedge_re (α := u / R ^ 2) (by linarith) hα0
    (f := fun x => β + 2 * (1 + u / R ^ 2) * x) hi hm
  have h3 : ∫ x in (0 : ℝ)..R, (β + 2 * (1 + u / R ^ 2) * x) * (2 * (u / R ^ 2 * x))
      = u * β + 4 / 3 * (1 + u / R ^ 2) * R * u := by
    have e : (fun x : ℝ => (β + 2 * (1 + u / R ^ 2) * x) * (2 * (u / R ^ 2 * x)))
        = fun x => (2 * β * (u / R ^ 2)) * x
          + (4 * (1 + u / R ^ 2) * (u / R ^ 2)) * x ^ 2 := by
      funext x; ring
    rw [e, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
    linear_combination (β + 4 / 3 * (1 + u / R ^ 2) * R) * hαR
  have h4 : ∫ z in wedge R u, (β + 2 * (1 + u / R ^ 2) * z.re)
      = u * β + 4 / 3 * (1 + u / R ^ 2) * R * u := h2.trans h3
  have h5 : u / R ^ 2 * R * u ≤ 4 * u * 1 * u := by gcongr
  rw [h4] at h1
  nlinarith

/-! ### Expectations -/

theorem restr_union {n : ℕ} (V : Fin n → ℂ) {A B : Set ℂ} (h : Disjoint A B) :
    restr V (A ∪ B) = restr V A + restr V B := by
  classical
  unfold restr
  rw [Multiset.filter_add_filter]
  have : (customers V).filter (fun z => z ∈ A ∧ z ∈ B) = 0 :=
    Multiset.filter_eq_nil.2 fun z _ hz => Set.disjoint_left.1 h hz.1 hz.2
  rw [this, add_zero]
  congr!

theorem mem_of_mem_restr {n : ℕ} {V : Fin n → ℂ} {A : Set ℂ} {z : ℂ} (h : z ∈ restr V A) :
    z ∈ A := by
  classical
  exact (Multiset.mem_filter.1 h).2

theorem card_restr_le {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) : (restr V A).card ≤ n := by
  classical
  refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
  simp [customers]

theorem measurable_card_restr {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    Measurable fun V : Fin n → ℂ => ((restr V A).card : ℝ) :=
  measurable_restr (Φ := fun S => (S.card : ℝ))
    ⟨by simp, fun S T h => by exact_mod_cast Multiset.card_le_card h, fun S T => by simp,
      fun n => by simpa [customers] using continuous_const⟩ hA n

theorem unif_amb_prob (n : ℕ) : IsProbabilityMeasure (unif amb n) :=
  unif_isProbabilityMeasure (by rw [volume_amb]; norm_num) (by rw [volume_amb]; norm_num) n

theorem integrable_card_sq {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) (c : ℝ) :
    Integrable (fun V : Fin n → ℂ => (((restr V A).card : ℝ) - c) ^ 2) (unif amb n) := by
  have := unif_amb_prob n
  refine Integrable.of_bound (((measurable_card_restr hA n).sub_const c).pow_const 2
    ).aestronglyMeasurable ((n + |c|) ^ 2) (Eventually.of_forall fun V => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h1 : ((restr V A).card : ℝ) ≤ n := by exact_mod_cast card_restr_le V A
  have h2 := abs_sub ((restr V A).card : ℝ) c
  rw [Nat.abs_cast] at h2
  gcongr
  linarith

theorem integrable_opt {k : ℕ} (hk : 1 ≤ k) {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => opt 0 k (restr V A)) (unif amb n) := by
  obtain ⟨K, -, hK, -⟩ := exists_growth
  exact integrable_restr (opt_adm 0 hk) (hK k hk 0 (by simp)) hA measurableSet_amb amb_subset
    (by rw [volume_amb]; norm_num) n

theorem integrable_tour {k : ℕ} (hk : 1 ≤ k) {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => tour 0 (restr V A)) (unif amb n) := by
  obtain ⟨K, -, -, hK⟩ := exists_growth
  exact integrable_restr (tour_adm 0) (hK k hk) hA measurableSet_amb amb_subset
    (by rw [volume_amb]; norm_num) n

theorem eOpt_union_le {k : ℕ} (hk : 1 ≤ k) {A B : Set ℂ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : Disjoint A B) : eOpt k (A ∪ B) ≤ eOpt k A + eOpt k B := by
  unfold eOpt Ex
  rw [← integral_add (integrable_opt hk hA _) (integrable_opt hk hB _)]
  refine integral_mono (integrable_opt hk (hA.union hB) _)
    ((integrable_opt hk hA _).add (integrable_opt hk hB _)) fun V => ?_
  simp only [restr_union V h]
  exact (opt_adm 0 hk).subadd _ _

theorem integral_card_sq_le {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb) (k : ℕ) :
    ∫ V, (((restr V A).card : ℝ) - k ^ 2 * volume.real A) ^ 2 ∂(unif amb (16 * k ^ 2))
      ≤ k ^ 2 * volume.real A := by
  have h := integral_card_restr_sq hA measurableSet_amb hAB (by rw [volume_amb]; norm_num)
    (by rw [volume_amb]; norm_num) (16 * k ^ 2)
  have e : ((16 * k ^ 2 : ℕ) : ℝ) * (volume.real A / volume.real amb)
      = k ^ 2 * volume.real A := by
    rw [volume_amb_real]; push_cast; ring
  rwa [e] at h

theorem le_of_sq {k : ℝ} (hk : 0 < k) (x c : ℝ) : x ≤ c + ((x - c) ^ 2 / k + k) / 2 := by
  have h : (x - c) ^ 2 / k + k - 2 * (x - c) = (x - c - k) ^ 2 / k := by
    field_simp
    ring
  have : 0 ≤ (x - c - k) ^ 2 / k := by positivity
  linarith

/-- Expected cost of mixed routes. The near points come in groups of `g ≥ p k`, the far points
in groups of `f ≥ q k`. The number `ν k` is the scale of the number of routes for each of the two;
the bound contains additive slack for the fluctuations and the rounding. -/
theorem eOpt_mix_le {k g f : ℕ} (hk1 : 1 ≤ k) (hk : g + f ≤ k) {W X₀ X ω p q ν : ℝ} (hω : 0 ≤ ω)
    (hW : ω ≤ W) (hX₀ : 0 ≤ X₀) (hX : X₀ ≤ X) (hp : 0 < p) (hq : 0 < q) (hν : 0 ≤ ν)
    (hg : p * k ≤ g) (hf : q * k ≤ f) {N F : Set ℂ} (hNm : MeasurableSet N)
    (hFm : MeasurableSet F) (hNF : Disjoint N F) (hNa : N ⊆ amb) (hFa : F ⊆ amb)
    (hN : ∀ z ∈ N, 0 ≤ z.re ∧ z.re ≤ X₀ ∧ 0 ≤ z.im ∧ z.im ≤ ω)
    (hF : ∀ z ∈ F, X₀ ≤ z.re ∧ z.re ≤ X ∧ 0 ≤ z.im ∧ z.im ≤ W)
    (hNv : volume.real N = p * ν) (hFv : volume.real F = q * ν) :
    eOpt k (N ∪ F) ≤ eTour k F
      + (2 * X + 3 * W) * (ν * k + (1 + (ν + 1 / p) / 2 + (ν + 1 / q) / 2)) + g * ω := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have := unif_amb_prob (16 * k ^ 2)
  set a : (Fin (16 * k ^ 2) → ℂ) → ℝ :=
    fun V => (((restr V N).card : ℝ) - k ^ 2 * volume.real N) ^ 2 with ha
  set b : (Fin (16 * k ^ 2) → ℂ) → ℝ :=
    fun V => (((restr V F).card : ℝ) - k ^ 2 * volume.real F) ^ 2 with hb
  have hai : Integrable a (unif amb (16 * k ^ 2)) := integrable_card_sq hNm _ _
  have hbi : Integrable b (unif amb (16 * k ^ 2)) := integrable_card_sq hFm _ _
  have hL : 0 ≤ 2 * X + 3 * W := by linarith
  have hti := integrable_tour hk1 hFm (16 * k ^ 2)
  -- the pointwise bound
  have key : ∀ V : Fin (16 * k ^ 2) → ℂ, opt 0 k (restr V (N ∪ F)) ≤
      tour 0 (restr V F) + ((2 * X + 3 * W) / (2 * p * k ^ 2) * a V
        + (2 * X + 3 * W) / (2 * q * k ^ 2) * b V)
      + ((2 * X + 3 * W) * (ν * k + 1 + 1 / p / 2 + 1 / q / 2) + g * ω) := by
    intro V
    have ha0 : 0 ≤ a V := sq_nonneg _
    have hb0 : 0 ≤ b V := sq_nonneg _
    set r : ℝ := ν * k + (a V / (2 * p * k ^ 2) + 1 / p / 2)
      + (b V / (2 * q * k ^ 2) + 1 / q / 2) with hr
    have hr0 : 0 ≤ r := by positivity
    have hm1 : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    have hm2 : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
    have hcN : (restr V N).card ≤ ⌈r⌉₊ * g := by
      have h1 := le_of_sq hk0 ((restr V N).card : ℝ) (k ^ 2 * volume.real N)
      have h2 : k ^ 2 * volume.real N + (a V / k + k) / 2
          = (ν * k + (a V / (2 * p * k ^ 2) + 1 / p / 2)) * (p * k) := by
        rw [hNv]; field_simp
      have h3 : ν * k + (a V / (2 * p * k ^ 2) + 1 / p / 2) ≤ r := by
        have : 0 ≤ b V / (2 * q * k ^ 2) + 1 / q / 2 := by positivity
        linarith
      have h4 : ((restr V N).card : ℝ) ≤ ⌈r⌉₊ * g := by
        calc ((restr V N).card : ℝ) ≤ _ := h1
          _ = _ := h2
          _ ≤ ⌈r⌉₊ * g := by
            apply mul_le_mul (h3.trans hm1) hg (by positivity) (by positivity)
      exact_mod_cast h4
    have hcF : (restr V F).card ≤ ⌈r⌉₊ * f := by
      have h1 := le_of_sq hk0 ((restr V F).card : ℝ) (k ^ 2 * volume.real F)
      have h2 : k ^ 2 * volume.real F + (b V / k + k) / 2
          = (ν * k + (b V / (2 * q * k ^ 2) + 1 / q / 2)) * (q * k) := by
        rw [hFv]; field_simp
      have h3 : ν * k + (b V / (2 * q * k ^ 2) + 1 / q / 2) ≤ r := by
        have : 0 ≤ a V / (2 * p * k ^ 2) + 1 / p / 2 := by positivity
        linarith
      have h4 : ((restr V F).card : ℝ) ≤ ⌈r⌉₊ * f := by
        calc ((restr V F).card : ℝ) ≤ _ := h1
          _ = _ := h2
          _ ≤ ⌈r⌉₊ * f := by
            apply mul_le_mul (h3.trans hm1) hf (by positivity) (by positivity)
      exact_mod_cast h4
    have h5 := opt_mix_le hk hω hW hX₀ hX (fun z hz => hN z (mem_of_mem_restr hz))
      (fun z hz => hF z (mem_of_mem_restr hz)) hcN hcF
    rw [restr_union V hNF]
    have h6 : (⌈r⌉₊ : ℝ) * (2 * X + 3 * W) ≤ (r + 1) * (2 * X + 3 * W) :=
      mul_le_mul_of_nonneg_right hm2 hL
    have h7 : (r + 1) * (2 * X + 3 * W) = ((2 * X + 3 * W) / (2 * p * k ^ 2) * a V
        + (2 * X + 3 * W) / (2 * q * k ^ 2) * b V)
        + (2 * X + 3 * W) * (ν * k + 1 + 1 / p / 2 + 1 / q / 2) := by
      rw [hr]; ring
    linarith
  -- integrate it
  have hab := (hai.const_mul ((2 * X + 3 * W) / (2 * p * k ^ 2))).add
    (hbi.const_mul ((2 * X + 3 * W) / (2 * q * k ^ 2)))
  have h1 := integral_mono (integrable_opt hk1 (hNm.union hFm) _)
    ((hti.add hab).add (integrable_const _)) key
  have h2 : ∫ V, a V ∂(unif amb (16 * k ^ 2)) ≤ k ^ 2 * (p * ν) :=
    hNv ▸ integral_card_sq_le hNm hNa k
  have h3 : ∫ V, b V ∂(unif amb (16 * k ^ 2)) ≤ k ^ 2 * (q * ν) :=
    hFv ▸ integral_card_sq_le hFm hFa k
  have h4 : (2 * X + 3 * W) / (2 * p * k ^ 2) * ∫ V, a V ∂(unif amb (16 * k ^ 2))
      ≤ (2 * X + 3 * W) * (ν / 2) := by
    calc _ ≤ (2 * X + 3 * W) / (2 * p * k ^ 2) * (k ^ 2 * (p * ν)) := by gcongr
      _ = _ := by field_simp
  have h5 : (2 * X + 3 * W) / (2 * q * k ^ 2) * ∫ V, b V ∂(unif amb (16 * k ^ 2))
      ≤ (2 * X + 3 * W) * (ν / 2) := by
    calc _ ≤ (2 * X + 3 * W) / (2 * q * k ^ 2) * (k ^ 2 * (q * ν)) := by gcongr
      _ = _ := by field_simp
  have h6 : eOpt k (N ∪ F) ≤ eTour k F
      + ((2 * X + 3 * W) / (2 * p * k ^ 2) * (∫ V, a V ∂(unif amb (16 * k ^ 2)))
        + (2 * X + 3 * W) / (2 * q * k ^ 2) * ∫ V, b V ∂(unif amb (16 * k ^ 2)))
      + ((2 * X + 3 * W) * (ν * k + 1 + 1 / p / 2 + 1 / q / 2) + g * ω) := by
    refine h1.trans (le_of_eq ?_)
    rw [integral_add' (hti.add hab) (integrable_const _), integral_add' hti hab,
      integral_add' (hai.const_mul _) (hbi.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    rfl
  linarith

end MixAux

end AngularPartitionConjectureCounterexample
