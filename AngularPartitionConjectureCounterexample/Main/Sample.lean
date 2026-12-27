/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Cost
public import AngularPartitionConjectureCounterexample.Prob

/-! # Restricted samples: small sets and changes of the depot -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.MainAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem ae_mem {B : Set ℂ} (hB : MeasurableSet B) (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤)
    (n : ℕ) : ∀ᵐ V ∂(unif B n), ∀ i, V i ∈ B := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume B) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1
  have hc : ∀ᵐ z ∂(ProbabilityTheory.cond volume B), z ∈ B := by
    unfold ProbabilityTheory.cond
    exact Measure.ae_smul_measure (ae_restrict_mem hB) _
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => ProbabilityTheory.cond volume B)
    i).quasiMeasurePreserving.ae hc

theorem mem_customers {n : ℕ} {V : Fin n → ℂ} {z : ℂ} :
    z ∈ customers V ↔ ∃ i, V i = z := by
  simp [customers]

theorem card_customers {n : ℕ} (V : Fin n → ℂ) : (customers V).card = n := by
  simp [customers]

theorem card_restr_le {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) : (restr V A).card ≤ n := by
  classical
  calc (restr V A).card ≤ (customers V).card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ = n := card_customers V

theorem mem_restr {n : ℕ} {V : Fin n → ℂ} {A : Set ℂ} {z : ℂ} (h : z ∈ restr V A) :
    z ∈ A ∧ ∃ i, V i = z := by
  classical
  unfold restr at h
  rw [Multiset.mem_filter] at h
  exact ⟨h.2, mem_customers.1 h.1⟩

theorem restr_congr {n : ℕ} {V : Fin n → ℂ} {A A' : Set ℂ} (h : ∀ i, V i ∈ A ↔ V i ∈ A') :
    restr V A = restr V A' := by
  classical
  unfold restr
  refine Multiset.filter_congr fun z hz => ?_
  obtain ⟨i, rfl⟩ := mem_customers.1 hz
  exact h i

theorem restr_le_add {n : ℕ} {V : Fin n → ℂ} {A A' E : Set ℂ}
    (h : ∀ i, V i ∈ A → V i ∈ A' ∨ V i ∈ E) : restr V A ≤ restr V A' + restr V E := by
  classical
  have h1 : restr V A = (customers V).filter fun z => z ∈ A ∧ (z ∈ A' ∨ z ∈ E) := by
    unfold restr
    refine Multiset.filter_congr fun z hz => ?_
    obtain ⟨i, rfl⟩ := mem_customers.1 hz
    exact ⟨fun hA => ⟨hA, h i hA⟩, fun hA => hA.1⟩
  rw [h1]
  unfold restr
  rw [Multiset.filter_add_filter]
  exact (Multiset.monotone_filter_right _ fun z hz => hz.2).trans (Multiset.le_add_right _ _)

theorem Ex_congr {B : Set ℂ} (hB : MeasurableSet B) (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤)
    (n : ℕ) (Φ : Multiset ℂ → ℝ) {A A' : Set ℂ} (h : ∀ z ∈ B, z ∈ A ↔ z ∈ A') :
    Ex B n Φ A = Ex B n Φ A' := by
  unfold Ex
  refine integral_congr_ae ?_
  filter_upwards [ae_mem hB h0 h1 n] with V hV
  rw [restr_congr fun i => h _ (hV i)]

theorem card_adm : Adm fun S : Multiset ℂ => (S.card : ℝ) where
  zero := by simp
  mono := fun S T h => by exact_mod_cast Multiset.card_le_card h
  subadd := fun S T => by simp
  cont := fun n => by simp only [card_customers]; exact continuous_const

theorem card_growth : Growth 1 1 fun S : Multiset ℂ => (S.card : ℝ) := by
  intro S _
  have := Real.sqrt_nonneg (S.card : ℝ)
  simp only [Nat.cast_one, div_one, one_mul]
  linarith

theorem vol_ne_top {B : Set ℂ} (hB4 : B ⊆ Metric.closedBall 0 4) : volume B ≠ ⊤ :=
  ((measure_mono hB4).trans_lt measure_closedBall_lt_top).ne

theorem sqrt_le_aux {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) : √x ≤ x / (2 * q) + q / 2 := by
  have h1 : 0 ≤ (√x - q) ^ 2 := sq_nonneg _
  have h2 := Real.sq_sqrt hx
  have h3 : x / (2 * q) + q / 2 = (x + q ^ 2) / (2 * q) := by field_simp
  rw [h3, le_div_iff₀ (by positivity)]
  nlinarith

/-- Expected cost of the points in a set, from the growth bound. -/
theorem Ex_small {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {K : ℝ} (hK : 0 ≤ K) {k : ℕ}
    (hG : Growth K k Φ) {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (hB4 : B ⊆ Metric.closedBall 0 4) (h0 : volume B ≠ 0) (n : ℕ) {a : ℝ}
    (ha : n * (volume.real A / volume.real B) ≤ a) :
    Ex B n Φ A ≤ K * (√a + a / k + 2) := by
  have h1 := vol_ne_top hB4
  have := unif_isProbabilityMeasure h0 h1 n
  have hN : 0 ≤ (n : ℝ) * (volume.real A / volume.real B) := by positivity
  have ha0 : 0 ≤ a := hN.trans ha
  set q : ℝ := √a + 1 with hq
  have hq0 : 0 < q := by positivity
  have hcard := integral_card_restr hA hB hAB h0 h1 n
  have hint : Integrable (fun V : Fin n → ℂ => ((restr V A).card : ℝ)) (unif B n) :=
    integrable_restr card_adm card_growth hA hB hB4 h0 n
  have hle : Ex B n Φ A ≤ ∫ V, (K * (1 / (2 * q) + 1 / k) * ((restr V A).card : ℝ)
      + K * (q / 2 + 1)) ∂(unif B n) := by
    unfold Ex
    refine integral_mono_ae (integrable_restr hΦ hG hA hB hB4 h0 n)
      ((hint.const_mul _).add (integrable_const _)) ?_
    filter_upwards [ae_mem hB h0 h1 n] with V hV
    have h2 := hG (restr V A) fun z hz => by
      obtain ⟨_, i, rfl⟩ := mem_restr hz
      simpa using hB4 (hV i)
    refine h2.trans ?_
    have h3 := sqrt_le_aux (Nat.cast_nonneg (α := ℝ) (restr V A).card) hq0
    have h4 := mul_le_mul_of_nonneg_left h3 hK
    have h5 : K * (1 / (2 * q) + 1 / k) * ((restr V A).card : ℝ) + K * (q / 2 + 1)
        = K * (((restr V A).card : ℝ) / (2 * q) + q / 2)
          + K * (((restr V A).card : ℝ) / k + 1) := by ring
    rw [h5]
    linarith
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, hcard] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have h6 : (1 / (2 * q) + 1 / k) * (n * (volume.real A / volume.real B))
      ≤ (1 / (2 * q) + 1 / k) * a := mul_le_mul_of_nonneg_left ha (by positivity)
  have h7 : 1 / (2 * q) * a ≤ √a / 2 := by
    have h8 : a ≤ √a * q := by rw [hq]; nlinarith [Real.sq_sqrt ha0, Real.sqrt_nonneg a]
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith
  have h9 : (1 / (2 * q) + 1 / k) * (n * (volume.real A / volume.real B)) + (q / 2 + 1)
      ≤ √a + a / k + 2 := by
    have : (1 / (2 * q) + 1 / (k : ℝ)) * a = 1 / (2 * q) * a + a / k := by ring
    rw [this] at h6
    linarith
  calc Ex B n Φ A ≤ _ := hle
    _ = K * ((1 / (2 * q) + 1 / k) * (n * (volume.real A / volume.real B)) + (q / 2 + 1)) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h9 hK

/-- Change of the depot and of the set. -/
theorem Ex_compare {K : ℝ} (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k)
    (hG : ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) {O O' : ℂ} (hO : ‖O‖ ≤ 4) (hO' : ‖O'‖ ≤ 4)
    {A A' E B : Set ℂ} (hA : MeasurableSet A) (hA' : MeasurableSet A') (hE : MeasurableSet E)
    (hB : MeasurableSet B) (hEB : E ⊆ B) (hB4 : B ⊆ Metric.closedBall 0 4) (h0 : volume B ≠ 0)
    (h : ∀ z ∈ B, z ∈ A → z ∈ A' ∨ z ∈ E) (n : ℕ) {a r : ℝ}
    (ha : n * (volume.real E / volume.real B) ≤ a) (hr : dist O O' ≤ r) :
    Ex B n (opt O k) A ≤ Ex B n (opt O' k) A' + 2 * r * (2 * n / k + 1)
      + K * (√a + a / k + 2) := by
  have h1 := vol_ne_top hB4
  have := unif_isProbabilityMeasure h0 h1 n
  have hs := Ex_small (opt_adm O hk) hK (hG O hO) hE hB hEB hB4 h0 n ha
  have hi := integrable_restr (opt_adm O' hk) (hG O' hO') hA' hB hB4 h0 n
  have hi2 := integrable_restr (opt_adm O hk) (hG O hO) hE hB hB4 h0 n
  have hr0 : 0 ≤ r := dist_nonneg.trans hr
  have hle : Ex B n (opt O k) A ≤ ∫ V, ((opt O' k (restr V A') + 2 * r * (2 * n / k + 1))
      + opt O k (restr V E)) ∂(unif B n) := by
    unfold Ex
    refine integral_mono_ae (integrable_restr (opt_adm O hk) (hG O hO) hA hB hB4 h0 n)
      ((hi.add (integrable_const _)).add hi2) ?_
    filter_upwards [ae_mem hB h0 h1 n] with V hV
    have h2 : opt O k (restr V A) ≤ opt O k (restr V A') + opt O k (restr V E) :=
      ((opt_adm O hk).mono _ _ (restr_le_add fun i => h _ (hV i))).trans
        ((opt_adm O hk).subadd _ _)
    have h3 := opt_depot_le O O' hk (restr V A')
    have h4 : 2 * dist O O' * (2 * ((restr V A').card : ℝ) / k + 1)
        ≤ 2 * r * (2 * n / k + 1) := by
      have : ((restr V A').card : ℝ) ≤ n := by exact_mod_cast card_restr_le V A'
      gcongr
    linarith
  have e1 := integral_add (hi.add (integrable_const (2 * r * (2 * (n : ℝ) / k + 1)))) hi2
  have e2 := integral_add hi (integrable_const (2 * r * (2 * (n : ℝ) / k + 1)))
  simp only [Pi.add_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] at e1 e2
  unfold Ex at hs hle ⊢
  linarith

end AngularPartitionConjectureCounterexample.MainAux
