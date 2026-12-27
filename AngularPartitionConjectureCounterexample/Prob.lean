/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integrable

/-! # Uniform samples: transport, counts and concentration -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace ProbAux

/-! ### Selections of coordinates -/

theorem customers_comp {n : ℕ} (h : ℂ → ℂ) (V : Fin n → ℂ) :
    customers (fun i => h (V i)) = (customers V).map h := by
  simp [customers, Multiset.map_map, Function.comp_def]

theorem card_customers {n : ℕ} (V : Fin n → ℂ) : (customers V).card = n := by
  simp [customers]

open Classical in
theorem restr_eq {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) :
    restr V A = (Finset.univ.filter (V · ∈ A)).val.map V := by
  simp only [restr, customers, Multiset.filter_map, Finset.filter_val]; rfl

theorem card_restr_le {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) : (restr V A).card ≤ n := by
  classical
  unfold restr
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_customers V).le

theorem mem_restr {n : ℕ} {V : Fin n → ℂ} {A : Set ℂ} {z : ℂ} (hz : z ∈ restr V A) :
    (∃ i, V i = z) ∧ z ∈ A := by
  classical
  unfold restr customers at hz
  simpa using hz

theorem restr_comp {n : ℕ} {A C : Set ℂ} {h : ℂ → ℂ} (H : ∀ z, h z ∈ C ↔ z ∈ A)
    (V : Fin n → ℂ) : restr (fun i => h (V i)) C = (restr V A).map h := by
  classical
  unfold restr
  rw [customers_comp, Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr fun z _ => H z

theorem sel_eq_customers {n c : ℕ} (S : Finset (Fin n)) (hS : S.card = c) (V : Fin n → ℂ) :
    S.val.map V = customers (fun j : Fin c => V (S.orderEmbOfFin hS j)) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S hS]
  simp only [customers, Finset.map_val, Multiset.map_map]; rfl

theorem measurable_sel {Ψ : Multiset ℂ → ℝ}
    (hΨ : ∀ j : ℕ, Measurable fun V : Fin j → ℂ => Ψ (customers V)) {n : ℕ}
    (S : Finset (Fin n)) : Measurable fun V : Fin n → ℂ => Ψ (S.val.map V) := by
  simp_rw [sel_eq_customers S rfl]
  exact (hΨ _).comp (Measurable.of_eval fun j => measurable_pi_apply _)

open Classical in
theorem sel_filter {n : ℕ} (S : Finset (Fin n)) (V : Fin n → ℂ) (A : Set ℂ) :
    (S.val.map V).filter (· ∈ A) = (S.filter (V · ∈ A)).val.map V := by
  simp [Multiset.filter_map, Finset.filter_val]

open Classical in
theorem measurableSet_filter_eq {n : ℕ} (S T : Finset (Fin n)) {A : Set ℂ}
    (hA : MeasurableSet A) : MeasurableSet {V : Fin n → ℂ | S.filter (V · ∈ A) = T} := by
  have : {V : Fin n → ℂ | S.filter (V · ∈ A) = T} =
      ⋂ i, {V : Fin n → ℂ | (i ∈ S ∧ V i ∈ A) ↔ i ∈ T} := by
    ext V
    simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have hi : MeasurableSet {V : Fin n → ℂ | V i ∈ A} := measurable_pi_apply i hA
  exact ((MeasurableSet.const _).inter hi).iff (MeasurableSet.const _)

open Classical in
theorem measurable_sel_filter {Ψ : Multiset ℂ → ℝ}
    (hΨ : ∀ j : ℕ, Measurable fun V : Fin j → ℂ => Ψ (customers V)) {n : ℕ}
    (S : Finset (Fin n)) {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable fun V : Fin n → ℂ => Ψ ((S.val.map V).filter (· ∈ A)) := by
  have : (fun V : Fin n → ℂ => Ψ ((S.val.map V).filter (· ∈ A))) = fun V =>
      ∑ T : Finset (Fin n), Set.indicator {V : Fin n → ℂ | S.filter (V · ∈ A) = T}
        (fun V => Ψ (T.val.map V)) V := by
    ext V
    rw [sel_filter]
    simp [Set.indicator_apply]
  rw [this]
  exact Finset.measurable_sum _ fun T _ =>
    (measurable_sel hΨ T).indicator (measurableSet_filter_eq S T hA)

theorem measurable_restr' {Ψ : Multiset ℂ → ℝ}
    (hΨ : ∀ j : ℕ, Measurable fun V : Fin j → ℂ => Ψ (customers V)) {A : Set ℂ}
    (hA : MeasurableSet A) (n : ℕ) : Measurable fun V : Fin n → ℂ => Ψ (restr V A) := by
  classical
  have := measurable_sel_filter hΨ (Finset.univ : Finset (Fin n)) hA
  unfold restr customers
  convert this

theorem measurable_card (g : ℕ → ℝ) {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    Measurable fun V : Fin n → ℂ => g (restr V A).card :=
  measurable_restr' (Ψ := fun S => g S.card) (fun j => by simp [card_customers]) hA n

/-! ### Marginals and almost sure statements -/

theorem mp_precomp (μ : Measure ℂ) [IsProbabilityMeasure μ] {c n : ℕ} {g : Fin c → Fin n}
    (hg : Function.Injective g) :
    MeasurePreserving (fun (V : Fin n → ℂ) (i : Fin c) => V (g i))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  refine ⟨Measurable.of_eval fun j => measurable_pi_apply _, ?_⟩
  have h1 : ProbabilityTheory.iIndepFun (fun (i : Fin n) (V : Fin n → ℂ) => V i)
      (Measure.pi fun _ => μ) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (g i)).aemeasurable)).1 (h1.precomp hg)
  rw [h2]
  congr 1
  ext1 i
  exact (measurePreserving_eval (fun _ : Fin n => μ) (g i)).map_eq

theorem integral_sel (μ : Measure ℂ) [IsProbabilityMeasure μ] {Ψ : Multiset ℂ → ℝ}
    (hΨ : ∀ j : ℕ, Measurable fun V : Fin j → ℂ => Ψ (customers V)) {n c : ℕ}
    (S : Finset (Fin n)) (hS : S.card = c) :
    ∫ V, Ψ (S.val.map V) ∂(Measure.pi fun _ : Fin n => μ) =
      ∫ W, Ψ (customers W) ∂(Measure.pi fun _ : Fin c => μ) := by
  have mp := mp_precomp μ (S.orderEmbOfFin hS).injective
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (hΨ c).aestronglyMeasurable]
  simp_rw [sel_eq_customers S hS]

theorem isFiniteMeasure_unif (B : Set ℂ) (n : ℕ) : IsFiniteMeasure (unif B n) := by
  unfold unif; infer_instance

theorem ae_mem_unif {B : Set ℂ} (hB : MeasurableSet B) (n : ℕ) :
    ∀ᵐ V ∂(unif B n), ∀ i, V i ∈ B := by
  unfold unif
  exact ae_all_iff.2 fun i =>
    Measure.tendsto_eval_ae_ae.eventually (ProbabilityTheory.ae_cond_mem hB)

theorem adm_meas {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) (j : ℕ) :
    Measurable fun V : Fin j → ℂ => Φ (customers V) := (hΦ.cont j).measurable

theorem adm_nonneg {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) (S : Multiset ℂ) : 0 ≤ Φ S :=
  hΦ.zero.symm.le.trans (hΦ.mono 0 S (Multiset.zero_le _))

theorem growth_le (K : ℝ) (k : ℕ) {c n : ℕ} (h : c ≤ n) :
    K * (√(c : ℝ) + (c : ℝ) / k + 1) ≤ |K| * (√(n : ℝ) + n + 1) := by
  have hc : (c : ℝ) ≤ n := by exact_mod_cast h
  have h1 : (c : ℝ) / k ≤ c := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk)
  have h2 := Real.sqrt_le_sqrt hc
  have h3 : 0 ≤ √(c : ℝ) + (c : ℝ) / k + 1 := by positivity
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) h3).trans
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K))

/-- Integrability when `Φ` grows at most linearly on configurations inside `P`. -/
theorem integrable_restr_of_growth {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {K : ℝ} {k : ℕ}
    {A B P : Set ℂ} (hG : ∀ S : Multiset ℂ, (∀ z ∈ S, z ∈ P) →
      Φ S ≤ K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hP : A ∩ B ⊆ P) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => Φ (restr V A)) (unif B n) := by
  have := isFiniteMeasure_unif B n
  refine Integrable.of_bound (measurable_restr' (adm_meas hΦ) hA n).aestronglyMeasurable
    (|K| * (√(n : ℝ) + n + 1)) ?_
  filter_upwards [ae_mem_unif hB n] with V hV
  rw [Real.norm_eq_abs, abs_of_nonneg (adm_nonneg hΦ _)]
  refine (hG _ fun z hz => ?_).trans (growth_le K k (card_restr_le V A))
  obtain ⟨⟨i, rfl⟩, hz⟩ := mem_restr hz
  exact hP ⟨hz, hV i⟩

theorem volume_ne_top {B : Set ℂ} (hB4 : B ⊆ Metric.closedBall 0 4) : volume B ≠ ⊤ :=
  ((measure_mono hB4).trans_lt measure_closedBall_lt_top).ne

/-! ### Transport -/

theorem unif_map_eq {B B' : Set ℂ} {f g : ℂ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (h : (ProbabilityTheory.cond volume B).map f = (ProbabilityTheory.cond volume B').map g)
    (n : ℕ) : (unif B n).map (fun V i => f (V i)) = (unif B' n).map (fun V i => g (V i)) := by
  unfold unif
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable), Measure.pi_map_pi (fun _ => hg.aemeasurable),
    h]

theorem integral_unif_map {B : Set ℂ} {f : ℂ → ℂ} (hf : Measurable f) {n : ℕ}
    {F : (Fin n → ℂ) → ℝ} (hF : Measurable F) :
    ∫ W, F W ∂((unif B n).map fun V i => f (V i)) = ∫ V, F (fun i => f (V i)) ∂(unif B n) :=
  integral_map (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)).aemeasurable
    hF.aestronglyMeasurable

open Classical in
theorem volume_piecewise {A B E : Set ℂ} {h : ℂ → ℂ} {p : ℂ} (hh : Measurable h)
    (hA : MeasurableSet A) (hAB : A ⊆ B) (h1 : volume A ≠ ⊤) (hE : MeasurableSet E) :
    volume (B ∩ (fun z => if z ∈ A then h z else p) ⁻¹' E) =
      volume (A ∩ h ⁻¹' E) + if p ∈ E then volume B - volume A else 0 := by
  by_cases hp : p ∈ E
  · have : B ∩ (fun z => if z ∈ A then h z else p) ⁻¹' E = (B \ A) ∪ (A ∩ h ⁻¹' E) := by
      ext z
      by_cases hz : z ∈ A
      · simp [hz, hAB hz]
      · simp [hz, hp]
    rw [this, measure_union (Set.disjoint_sdiff_left.mono_right Set.inter_subset_left)
      (hA.inter (hh hE)), measure_sdiff hAB hA.nullMeasurableSet h1, ite_eq_left hp, add_comm]
  · have : B ∩ (fun z => if z ∈ A then h z else p) ⁻¹' E = A ∩ h ⁻¹' E := by
      ext z
      by_cases hz : z ∈ A
      · simp [hz, hAB hz]
      · simp [hz, hp]
    rw [this, ite_eq_right hp, add_zero]

open Classical in
theorem cond_map_piecewise {A B : Set ℂ} {T : ℂ → ℂ} (hT : Measurable T) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hB1 : volume B ≠ ⊤) (hinj : Set.InjOn T A)
    (hvol : ∀ s ⊆ A, MeasurableSet s → volume (T '' s) = volume s) (hAB : A ⊆ B)
    (hTB : T '' A ⊆ B) (p : ℂ) :
    (ProbabilityTheory.cond volume B).map (fun z => if z ∈ T '' A then z else p) =
      (ProbabilityTheory.cond volume B).map (fun z => if z ∈ A then T z else p) := by
  have hTA : MeasurableSet (T '' A) := hA.image_of_measurable_injOn hT hinj
  have hf : Measurable fun z : ℂ => if z ∈ T '' A then z else p :=
    Measurable.ite hTA measurable_id measurable_const
  have hg : Measurable fun z : ℂ => if z ∈ A then T z else p :=
    Measurable.ite hA hT measurable_const
  ext E hE
  rw [Measure.map_apply hf hE, Measure.map_apply hg hE,
    ProbabilityTheory.cond_apply hB, ProbabilityTheory.cond_apply hB]
  congr 1
  rw [volume_piecewise (h := fun z => z) measurable_id hTA hTB (measure_ne_top_of_subset hTB hB1) hE,
    volume_piecewise hT hA hAB (measure_ne_top_of_subset hAB hB1) hE, hvol A subset_rfl hA,
    ← hvol (A ∩ T ⁻¹' E) Set.inter_subset_left (hA.inter (hT hE)), Set.image_inter_preimage]
  rfl

theorem volume_affine {a b : ℂ} (ha : a ≠ 0) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ s : Set ℂ, volume ((fun z => a * z + b) '' s) = c * volume s := by
  let e : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ a ha).restrictScalars ℝ
  refine ⟨ENNReal.ofReal |LinearMap.det (e : ℂ →ₗ[ℝ] ℂ)|, ?_, ENNReal.ofReal_ne_top, fun s => ?_⟩
  · have : LinearMap.det (e : ℂ →ₗ[ℝ] ℂ) ≠ 0 := e.isUnit_det'.ne_zero
    simpa using this
  · rw [← Measure.addHaar_image_linearMap]
    have : (fun z => a * z + b) '' s = (fun z => z + b) '' ((e : ℂ →ₗ[ℝ] ℂ) '' s) := by
      rw [Set.image_image]; rfl
    rw [this, Set.image_add_right, measure_preimage_add_right]

theorem cond_map_affine {A : Set ℂ} (hA : MeasurableSet A) {a b : ℂ} (ha : a ≠ 0) :
    (ProbabilityTheory.cond volume A).map (fun z => a * z + b) =
      ProbabilityTheory.cond volume ((fun z => a * z + b) '' A) := by
  obtain ⟨c, hc0, hc1, hc⟩ := volume_affine (b := b) ha
  have hm : Measurable fun z : ℂ => a * z + b := by fun_prop
  ext E hE
  rw [Measure.map_apply hm hE, ProbabilityTheory.cond_apply hA, ProbabilityTheory.cond_apply' hE,
    ← Set.image_inter_preimage, hc, hc, ENNReal.mul_inv (Or.inl hc0) (Or.inl hc1),
    mul_mul_mul_comm, ENNReal.inv_mul_cancel hc0 hc1, one_mul]

/-! ### The number of points in a set -/

theorem card_restr_eq_sum {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) :
    ((restr V A).card : ℝ) = ∑ i, A.indicator (fun _ => (1 : ℝ)) (V i) := by
  classical
  rw [restr_eq, Multiset.card_map, Finset.card_val]
  simp [Set.indicator_apply]

theorem integral_indicator_cond {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂(ProbabilityTheory.cond volume B) =
      volume.real A / volume.real B := by
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    ProbabilityTheory.cond_apply hB, Set.inter_eq_self_of_subset_right hAB, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def]

theorem memLp_card (g : ℕ → ℝ) {A : Set ℂ} (hA : MeasurableSet A) (B : Set ℂ) (n : ℕ) :
    MemLp (fun V : Fin n → ℂ => g (restr V A).card) 2 (unif B n) := by
  have := isFiniteMeasure_unif B n
  refine MemLp.of_bound (measurable_card g hA n).aestronglyMeasurable
    (∑ i ∈ Finset.range (n + 1), |g i|) (ae_of_all _ fun V => ?_)
  exact Finset.single_le_sum (f := fun i => |g i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (card_restr_le V A)))

theorem integral_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) : ∫ ω, X ω ∂μ ≤ √(∫ ω, X ω ^ 2 ∂μ) := by
  have h1 := ProbabilityTheory.variance_eq_sub hX
  have h2 := ProbabilityTheory.variance_nonneg X μ
  refine Real.le_sqrt_of_sq_le ?_
  simp only [Pi.pow_apply] at h1
  linarith

theorem variance_indicator_le {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤) :
    ProbabilityTheory.variance (A.indicator fun _ => (1 : ℝ)) (ProbabilityTheory.cond volume B) ≤
      volume.real A / volume.real B := by
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1
  have hm : MemLp (A.indicator fun _ => (1 : ℝ)) 2 (ProbabilityTheory.cond volume B) :=
    (memLp_const 1).indicator hA.nullMeasurableSet
  rw [ProbabilityTheory.variance_eq_sub hm]
  have h2 : (A.indicator fun _ => (1 : ℝ)) ^ 2 = A.indicator fun _ => (1 : ℝ) := by
    ext z
    by_cases hz : z ∈ A <;> simp [hz]
  rw [h2, integral_indicator_cond hA hB hAB]
  linarith [sq_nonneg (volume.real A / volume.real B)]

/-! ### Fixing the number of points -/

open Classical in
theorem mp_mix {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (h0 : volume A ≠ 0) (h1 : volume B ≠ ⊤) :
    MeasurePreserving (fun q : ℂ × ℂ => if q.1 ∈ A then q.2 else q.1)
      ((ProbabilityTheory.cond volume B).prod (ProbabilityTheory.cond volume A))
      (ProbabilityTheory.cond volume B) := by
  have hA1 : volume A ≠ ⊤ := measure_ne_top_of_subset hAB h1
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 hA1
  have hm : Measurable fun q : ℂ × ℂ => if q.1 ∈ A then q.2 else q.1 :=
    Measurable.ite (measurable_fst hA) measurable_snd measurable_fst
  refine ⟨hm, ?_⟩
  ext E hE
  have hs : (fun q : ℂ × ℂ => if q.1 ∈ A then q.2 else q.1) ⁻¹' E =
      A ×ˢ E ∪ (E \ A) ×ˢ Set.univ := by
    ext ⟨u, w⟩
    by_cases hu : u ∈ A <;> simp [hu]
  have hd : Disjoint (A ×ˢ E) ((E \ A) ×ˢ (Set.univ : Set ℂ)) := by
    rw [Set.disjoint_left]
    rintro ⟨u, w⟩ hu hv
    exact hv.1.2 hu.1
  have hBE : volume (B ∩ E) = volume (A ∩ E) + volume (B ∩ (E \ A)) := by
    rw [← measure_union _ (hB.inter (hE.diff hA))]
    · congr 1
      ext z
      have := @hAB z
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]
      tauto
    · rw [Set.disjoint_left]
      exact fun z hz hz' => hz'.2.2 hz.1
  rw [Measure.map_apply hm hE, hs, measure_union hd ((hE.diff hA).prod MeasurableSet.univ),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, ProbabilityTheory.cond_apply hB,
    ProbabilityTheory.cond_apply hB, ProbabilityTheory.cond_apply hB,
    ProbabilityTheory.cond_apply hA, Set.inter_eq_self_of_subset_right hAB, hBE, mul_add]
  congr 1
  rw [mul_assoc, ← mul_assoc (volume A), ENNReal.mul_inv_cancel h0 hA1, one_mul]

open Classical in
theorem mp_mix_pi {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (h0 : volume A ≠ 0) (h1 : volume B ≠ ⊤) (n : ℕ) :
    MeasurePreserving (fun (q : (Fin n → ℂ) × (Fin n → ℂ)) (i : Fin n) =>
      if q.1 i ∈ A then q.2 i else q.1 i) ((unif B n).prod (unif A n)) (unif B n) := by
  have h2 := measurePreserving_pi (ι := Fin n) (fun _ => (ProbabilityTheory.cond volume B).prod
    (ProbabilityTheory.cond volume A)) (fun _ => ProbabilityTheory.cond volume B)
    (fun _ => mp_mix hA hB hAB h0 h1)
  have h3 := (measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin n)
    (fun _ => ProbabilityTheory.cond volume B) (fun _ => ProbabilityTheory.cond volume A)).symm
  exact h2.comp h3

/-- The expectation over the points in `A` is the mixture, over the number of points in `A`, of
expectations over that many independent uniform points of `A`. -/
theorem Ex_eq_mix {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {A B : Set ℂ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (h0 : volume A ≠ 0) (h1 : volume B ≠ ⊤) (n : ℕ)
    (hi : Integrable (fun V : Fin n → ℂ => Φ (restr V A)) (unif B n)) :
    Ex B n Φ A = ∫ U, (∫ W, Φ (customers W) ∂(unif A (restr U A).card)) ∂(unif B n) := by
  classical
  have hA1 : volume A ≠ ⊤ := measure_ne_top_of_subset hAB h1
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 hA1
  have := isFiniteMeasure_unif B n
  have := isFiniteMeasure_unif A n
  have mp := mp_mix_pi hA hB hAB h0 h1 n
  have e1 : Ex B n Φ A = ∫ q, Φ (restr (fun i => if q.1 i ∈ A then q.2 i else q.1 i) A)
      ∂((unif B n).prod (unif A n)) := by
    have := integral_map (μ := (unif B n).prod (unif A n)) mp.measurable.aemeasurable (f := fun V : Fin n → ℂ => Φ (restr V A))
      (measurable_restr' (adm_meas hΦ) hA n).aestronglyMeasurable
    rw [mp.map_eq] at this
    exact this
  rw [e1, integral_prod (fun q : (Fin n → ℂ) × (Fin n → ℂ) =>
    Φ (restr (fun i => if q.1 i ∈ A then q.2 i else q.1 i) A))
    (mp.integrable_comp_of_integrable hi)]
  congr 1
  ext U
  have hc : (Finset.univ.filter (U · ∈ A)).card = (restr U A).card := by
    rw [restr_eq, Multiset.card_map, Finset.card_val]
  have e2 := integral_sel (ProbabilityTheory.cond volume A) (adm_meas hΦ) _ hc
  unfold unif
  rw [← e2]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unif hA n] with W hW
  congr 1
  rw [restr_eq]
  have hf : (Finset.univ.filter fun i => (if U i ∈ A then W i else U i) ∈ A) =
      Finset.univ.filter (U · ∈ A) := by
    refine Finset.filter_congr fun i _ => ?_
    by_cases hU : U i ∈ A <;> simp [hU, hW i]
  simp only [hf]
  refine Multiset.map_congr rfl fun i hi => ?_
  have : U i ∈ A := by simpa using hi
  simp [this]

theorem integrable_sel {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {K : ℝ} {k : ℕ} {A : Set ℂ}
    (hG : ∀ S : Multiset ℂ, (∀ z ∈ S, z ∈ A) →
      Φ S ≤ K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1))
    (hA : MeasurableSet A) {n : ℕ} (S : Finset (Fin n)) :
    Integrable (fun V : Fin n → ℂ => Φ (S.val.map V)) (unif A n) := by
  have := isFiniteMeasure_unif A n
  refine Integrable.of_bound (measurable_sel (adm_meas hΦ) S).aestronglyMeasurable
    (|K| * (√(n : ℝ) + n + 1)) ?_
  filter_upwards [ae_mem_unif hA n] with V hV
  rw [Real.norm_eq_abs, abs_of_nonneg (adm_nonneg hΦ _)]
  refine (hG _ fun z hz => ?_).trans (growth_le K k ?_)
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hV i
  · simpa using Finset.card_le_univ S

theorem mean_add {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {K : ℝ} {k : ℕ} {A : Set ℂ}
    (hG : ∀ S : Multiset ℂ, (∀ z ∈ S, z ∈ A) →
      Φ S ≤ K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1))
    (hA : MeasurableSet A) (h0 : volume A ≠ 0) (h1 : volume A ≠ ⊤) (l d : ℕ) :
    ∫ W, Φ (customers W) ∂(unif A l) ≤ ∫ W, Φ (customers W) ∂(unif A (l + d)) ∧
    ∫ W, Φ (customers W) ∂(unif A (l + d)) ≤
      ∫ W, Φ (customers W) ∂(unif A l) + K * (√(d : ℝ) + (d : ℝ) / k + 1) := by
  classical
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1
  have hP : IsProbabilityMeasure (unif A (l + d)) := by unfold unif; infer_instance
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (l + d)))) (n := l) (by simp)
  have hS' : Sᶜ.card = d := by rw [Finset.card_compl, hS]; simp
  have e : ∫ W, Φ (customers W) ∂(unif A l) = ∫ V, Φ (S.val.map V) ∂(unif A (l + d)) :=
    (integral_sel (ProbabilityTheory.cond volume A) (adm_meas hΦ) S hS).symm
  have i1 := integrable_sel hΦ hG hA S
  have i2 : Integrable (fun V : Fin (l + d) → ℂ => Φ (customers V)) (unif A (l + d)) :=
    integrable_sel hΦ hG hA Finset.univ
  have hsplit : ∀ V : Fin (l + d) → ℂ, customers V = S.val.map V + Sᶜ.val.map V := fun V => by
    rw [← Multiset.map_add]
    congr 1
    rw [← Finset.disjUnion_val S Sᶜ disjoint_compl_right, Finset.disjUnion_eq_union,
      Finset.union_compl]
    rfl
  rw [e]
  refine ⟨integral_mono i1 i2 fun V => ?_, ?_⟩
  · exact hΦ.mono _ _ (by rw [hsplit V]; exact Multiset.le_add_right _ _)
  · have : ∫ V, Φ (S.val.map V) ∂(unif A (l + d)) + K * (√(d : ℝ) + (d : ℝ) / k + 1) =
        ∫ V, (Φ (S.val.map V) + K * (√(d : ℝ) + (d : ℝ) / k + 1)) ∂(unif A (l + d)) := by
      rw [integral_add i1 (integrable_const _)]
      simp
    rw [this]
    refine integral_mono_ae i2 (i1.add (integrable_const _)) ?_
    filter_upwards [ae_mem_unif hA (l + d)] with V hV
    have hc : (Sᶜ.val.map V).card = d := by rw [Multiset.card_map, Finset.card_val, hS']
    have h3 := hG (Sᶜ.val.map V) fun z hz => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
      exact hV i
    rw [hc] at h3
    rw [hsplit V]
    exact (hΦ.subadd _ _).trans (by simpa using h3)

theorem mean_sub {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {K : ℝ} (hK : 0 ≤ K) {k : ℕ} {A : Set ℂ}
    (hG : ∀ S : Multiset ℂ, (∀ z ∈ S, z ∈ A) →
      Φ S ≤ K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1))
    (hA : MeasurableSet A) (h0 : volume A ≠ 0) (h1 : volume A ≠ ⊤) (l j : ℕ) :
    |∫ W, Φ (customers W) ∂(unif A l) - ∫ W, Φ (customers W) ∂(unif A j)| ≤
      K * (√|(l : ℝ) - j| + |(l : ℝ) - j| / k + 1) := by
  have hpos : ∀ d : ℕ, 0 ≤ K * (√(d : ℝ) + (d : ℝ) / k + 1) := fun d => by positivity
  rcases le_total l j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h2 := mean_add hΦ hG hA h0 h1 l d
    have e : |(l : ℝ) - ((l + d : ℕ) : ℝ)| = d := by
      push_cast
      rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [e, abs_le]
    constructor <;> linarith [h2.1, h2.2, hpos d]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h2 := mean_add hΦ hG hA h0 h1 j d
    have e : |((j + d : ℕ) : ℝ) - (j : ℝ)| = d := by
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [e, abs_le]
    constructor <;> linarith [h2.1, h2.2, hpos d]

/-! ### Functions with bounded differences -/

theorem mp_cons (μ : Measure ℂ) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun q : ℂ × (Fin n → ℂ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℂ))
      (μ.prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have e : (fun q : ℂ × (Fin n → ℂ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℂ)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) (0 : Fin (n + 1))).symm := by
    ext1 q
    exact (Fin.insertNth_zero' q.1 q.2).symm
  rw [e]
  exact h

/-- Changing one coordinate changes `g` by at most `c`. -/
def BddDiff {n : ℕ} (c : ℝ) (g : (Fin n → ℂ) → ℝ) : Prop :=
  ∀ V i z, |g (Function.update V i z) - g V| ≤ c

theorem BddDiff.tail {n : ℕ} {c : ℝ} {g : (Fin (n + 1) → ℂ) → ℝ} (h : BddDiff c g) (x : ℂ) :
    BddDiff c fun y : Fin n → ℂ => g (Fin.cons x y) := fun V i z => by
  simp only [Fin.cons_update]
  exact h _ _ _

theorem BddDiff.head {n : ℕ} {c : ℝ} {g : (Fin (n + 1) → ℂ) → ℝ} (h : BddDiff c g) (x x' : ℂ)
    (y : Fin n → ℂ) : |g (Fin.cons x y) - g (Fin.cons x' y)| ≤ c := by
  have := h (Fin.cons x' y) 0 x
  rwa [Fin.update_cons_zero] at this

theorem BddDiff.bounded {c : ℝ} : ∀ {n : ℕ} {g : (Fin n → ℂ) → ℝ}, BddDiff c g →
    ∃ C, ∀ V, |g V| ≤ C
  | 0, g, _ => ⟨|g default|, fun V => by rw [Subsingleton.elim V default]⟩
  | n + 1, g, h => by
    obtain ⟨C, hC⟩ := (h.tail 0).bounded
    refine ⟨C + c, fun V => ?_⟩
    have h1 := h.head (V 0) 0 (Fin.tail V)
    rw [Fin.cons_self_tail] at h1
    have h2 := hC (Fin.tail V)
    have h3 := abs_sub_abs_le_abs_sub (g V) (g (Fin.cons 0 (Fin.tail V)))
    linarith

theorem BddDiff.memLp {c : ℝ} {n : ℕ} {g : (Fin n → ℂ) → ℝ} (h : BddDiff c g)
    (hg : Measurable g) (μ : Measure (Fin n → ℂ)) [IsFiniteMeasure μ] : MemLp g 2 μ := by
  obtain ⟨C, hC⟩ := h.bounded
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

theorem integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (a : ℝ) :
    ∫ ω, (X ω - a) ^ 2 ∂μ = ProbabilityTheory.variance X μ + (∫ ω, X ω ∂μ - a) ^ 2 := by
  have h1 := ProbabilityTheory.variance_eq_sub (hX.sub (memLp_const a))
  have h2 := ProbabilityTheory.variance_sub_const hX.aestronglyMeasurable a
  have h3 : ∫ ω, (X ω - a) ∂μ = ∫ ω, X ω ∂μ - a := by
    rw [integral_sub (hX.integrable one_le_two) (integrable_const a)]
    simp
  have h4 : (X - fun _ => a) = fun ω => X ω - a := rfl
  rw [h4, h2, h3] at h1
  simp only [Pi.pow_apply] at h1
  linarith

theorem BddDiff.mean_sub {c : ℝ} {n : ℕ} {g : (Fin (n + 1) → ℂ) → ℝ} (h : BddDiff c g)
    (hg : Measurable g) (μ : Measure ℂ) [IsProbabilityMeasure μ] (x : ℂ) :
    |∫ y, g (Fin.cons x y) ∂(Measure.pi fun _ => μ) - ∫ V, g V ∂(Measure.pi fun _ => μ)| ≤ c := by
  have mp := mp_cons μ n
  have hi : Integrable (fun q : ℂ × (Fin n → ℂ) => g (Fin.cons q.1 q.2))
      (μ.prod (Measure.pi fun _ => μ)) :=
    mp.integrable_comp_of_integrable ((h.memLp hg _).integrable one_le_two)
  have e : ∫ V, g V ∂(Measure.pi fun _ => μ) =
      ∫ x', ∫ y, g (Fin.cons x' y) ∂(Measure.pi fun _ => μ) ∂μ := by
    rw [← integral_prod _ hi, ← mp.map_eq, integral_map mp.measurable.aemeasurable
      hg.aestronglyMeasurable]
  have hy : ∀ x' : ℂ, Integrable (fun y : Fin n → ℂ => g (Fin.cons x' y))
      (Measure.pi fun _ => μ) := fun x' =>
    ((h.tail x').memLp (hg.comp (mp.measurable.comp measurable_prodMk_left)) _).integrable
      one_le_two
  have hd : ∀ x' : ℂ, ‖∫ y, g (Fin.cons x y) ∂(Measure.pi fun _ : Fin n => μ) -
      ∫ y, g (Fin.cons x' y) ∂(Measure.pi fun _ => μ)‖ ≤ c := fun x' => by
    rw [← integral_sub (hy x) (hy x')]
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => μ)
      (f := fun y => g (Fin.cons x y) - g (Fin.cons x' y)) (ae_of_all _ fun y => h.head x x' y)
    simpa using this
  have e2 : ∫ y, g (Fin.cons x y) ∂(Measure.pi fun _ : Fin n => μ) -
      ∫ V, g V ∂(Measure.pi fun _ => μ) =
      ∫ x', (∫ y, g (Fin.cons x y) ∂(Measure.pi fun _ : Fin n => μ) -
        ∫ y, g (Fin.cons x' y) ∂(Measure.pi fun _ => μ)) ∂μ := by
    rw [integral_sub (integrable_const _) hi.integral_prod_left, e]
    simp
  rw [e2]
  have := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hd)
  simpa using this

/-- Variance bound for functions with bounded differences. -/
theorem BddDiff.variance_le {c : ℝ} (hc : 0 ≤ c) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ {n : ℕ} {g : (Fin n → ℂ) → ℝ}, BddDiff c g → Measurable g →
      ProbabilityTheory.variance g (Measure.pi fun _ => μ) ≤ n * c ^ 2
  | 0, g, _, _ => by
    have : g = fun _ => g default := by
      ext V; rw [Subsingleton.elim V default]
    rw [this, ProbabilityTheory.variance_eq_integral aemeasurable_const]
    simp
  | n + 1, g, h, hg => by
    have mp := mp_cons μ n
    set a := ∫ V, g V ∂(Measure.pi fun _ => μ) with ha
    have hL : MemLp (fun V => g V - a) 2 (Measure.pi fun _ => μ) :=
      (h.memLp hg _).sub (memLp_const a)
    have hi : Integrable (fun q : ℂ × (Fin n → ℂ) => (g (Fin.cons q.1 q.2) - a) ^ 2)
        (μ.prod (Measure.pi fun _ => μ)) := mp.integrable_comp_of_integrable hL.integrable_sq
    rw [ProbabilityTheory.variance_eq_integral hg.aemeasurable, ← ha]
    have e : ∫ V, (g V - a) ^ 2 ∂(Measure.pi fun _ => μ) =
        ∫ x, ∫ y, (g (Fin.cons x y) - a) ^ 2 ∂(Measure.pi fun _ => μ) ∂μ := by
      rw [← integral_prod _ hi, ← mp.map_eq, integral_map mp.measurable.aemeasurable
        ((hg.sub_const a).pow_const 2).aestronglyMeasurable]
    have hx : ∀ x : ℂ, ∫ y, (g (Fin.cons x y) - a) ^ 2 ∂(Measure.pi fun _ => μ) ≤
        ((n + 1 : ℕ) : ℝ) * c ^ 2 := fun x => by
      have hgx : Measurable fun y : Fin n → ℂ => g (Fin.cons x y) :=
        hg.comp (mp.measurable.comp measurable_prodMk_left)
      rw [integral_sub_sq ((h.tail x).memLp hgx _) a]
      have h1 := (h.tail x).variance_le hc μ hgx
      have h2 := sq_le_sq' (by linarith [(abs_le.1 (h.mean_sub hg μ x)).1])
        (abs_le.1 (h.mean_sub hg μ x)).2
      push_cast
      linarith
    rw [e]
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun y => sq_nonneg _)
      (integrable_const _) (ae_of_all _ hx)).trans ?_
    simp

/-! ### Regularization of a functional of the sample -/

open Classical in
/-- Greatest minorant obtained by removing labels at price `c` each. -/
noncomputable def soft {n : ℕ} (Φ : Multiset ℂ → ℝ) (A : Set ℂ) (c : ℝ) (V : Fin n → ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : Finset (Fin n) =>
    Φ ((S.val.map V).filter (· ∈ A)) + c * (Sᶜ.card : ℝ)

theorem measurable_soft {n : ℕ} {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {A : Set ℂ}
    (hA : MeasurableSet A) (c : ℝ) : Measurable fun V : Fin n → ℂ => soft Φ A c V := by
  classical
  have h := Finset.inf'_induction (p := fun f : (Fin n → ℂ) → ℝ => Measurable f)
    (Finset.univ_nonempty (α := Finset (Fin n)))
    (fun S V => Φ ((S.val.map V).filter (· ∈ A)) + c * (Sᶜ.card : ℝ))
    (fun f hf g hg => hf.inf hg)
    (fun S _ => (measurable_sel_filter (adm_meas hΦ) S hA).add_const _)
  convert h using 1
  ext V
  rw [Finset.inf'_apply]
  rfl

theorem soft_le {n : ℕ} (Φ : Multiset ℂ → ℝ) (A : Set ℂ) (c : ℝ) (V : Fin n → ℂ) :
    soft Φ A c V ≤ Φ (restr V A) := by
  classical
  refine (Finset.inf'_le _ (Finset.mem_univ Finset.univ)).trans ?_
  simp [restr, customers]

theorem soft_update_le {n : ℕ} {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) (A : Set ℂ) {c : ℝ}
    (hc : 0 ≤ c) (V : Fin n → ℂ) (i : Fin n) (z : ℂ) :
    soft Φ A c (Function.update V i z) ≤ soft Φ A c V + c := by
  classical
  rw [← sub_le_iff_le_add]
  refine Finset.le_inf' _ _ fun S _ => ?_
  rw [sub_le_iff_le_add]
  refine (Finset.inf'_le _ (Finset.mem_univ (S.erase i))).trans ?_
  have h1 : (S.erase i).val.map (Function.update V i z) = (S.erase i).val.map V := by
    refine Multiset.map_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : Φ (((S.erase i).val.map V).filter (· ∈ A)) ≤ Φ ((S.val.map V).filter (· ∈ A)) :=
    hΦ.mono _ _ (Multiset.filter_le_filter _
      (Multiset.map_le_map (Finset.val_le_iff.2 (Finset.erase_subset i S))))
  have h3 : ((S.erase i)ᶜ.card : ℝ) ≤ Sᶜ.card + 1 := by
    rw [Finset.compl_erase]
    exact_mod_cast Finset.card_insert_le i Sᶜ
  rw [h1]
  nlinarith

theorem soft_bddDiff {n : ℕ} {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) (A : Set ℂ) {c : ℝ}
    (hc : 0 ≤ c) : BddDiff c fun V : Fin n → ℂ => soft Φ A c V := fun V i z => by
  have h1 := soft_update_le hΦ A hc V i z
  have h2 := soft_update_le hΦ A hc (Function.update V i z) i (V i)
  rw [Function.update_idem, Function.update_eq_self] at h2
  rw [abs_le]
  constructor <;> linarith

theorem le_soft {n : ℕ} {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {K : ℝ} {k : ℕ} (hG : Growth K k Φ)
    (A : Set ℂ) {c δ : ℝ} (hc : 0 ≤ c)
    (hδ : ∀ s : ℕ, K * (√(s : ℝ) + (s : ℝ) / k + 1) ≤ c * s + δ)
    (V : Fin n → ℂ) (hV : ∀ i, ‖V i‖ ≤ 4) : Φ (restr V A) ≤ soft Φ A c V + δ := by
  classical
  rw [← sub_le_iff_le_add]
  refine Finset.le_inf' _ _ fun S _ => ?_
  rw [sub_le_iff_le_add]
  have h1 : restr V A = (S.val.map V).filter (· ∈ A) + (Sᶜ.val.map V).filter (· ∈ A) := by
    rw [← Multiset.filter_add, ← Multiset.map_add, ← Finset.disjUnion_val S Sᶜ disjoint_compl_right,
      Finset.disjUnion_eq_union, Finset.union_compl]
    rfl
  have h2 : ((Sᶜ.val.map V).filter (· ∈ A)).card ≤ Sᶜ.card :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)
  have h3 := hG ((Sᶜ.val.map V).filter (· ∈ A)) fun z hz => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_filter.1 hz).1
    exact hV i
  have h4 := hδ ((Sᶜ.val.map V).filter (· ∈ A)).card
  have h5 : c * (((Sᶜ.val.map V).filter (· ∈ A)).card : ℝ) ≤ c * Sᶜ.card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hc
  rw [h1]
  linarith [hΦ.subadd ((S.val.map V).filter (· ∈ A)) ((Sᶜ.val.map V).filter (· ∈ A))]

theorem growth_le_linear {K q : ℝ} (hK : 0 ≤ K) (hq : 1 ≤ q) (hq2 : 2 * K ≤ q) {k : ℕ}
    (hk : (k : ℝ) = q ^ 2) (s : ℕ) :
    K * (√(s : ℝ) + (s : ℝ) / k + 1) ≤ 1 / q * s + (K ^ 2 * q / 2 + K) := by
  have hq0 : 0 < q := by linarith
  have hs : (√(s : ℝ)) ^ 2 = s := Real.sq_sqrt (Nat.cast_nonneg s)
  have h1 : K * √(s : ℝ) ≤ s / (2 * q) + K ^ 2 * q / 2 := by
    have : s / (2 * q) + K ^ 2 * q / 2 - K * √(s : ℝ) = (√(s : ℝ) - K * q) ^ 2 / (2 * q) := by
      rw [← hs, Real.sqrt_sq (Real.sqrt_nonneg _)]
      field_simp
      ring
    have h2 : 0 ≤ (√(s : ℝ) - K * q) ^ 2 / (2 * q) := by positivity
    linarith
  have h2 : K * ((s : ℝ) / k) ≤ s / (2 * q) := by
    rw [hk]
    have : s / (2 * q) - K * ((s : ℝ) / q ^ 2) = s * (q - 2 * K) / (2 * q ^ 2) := by
      field_simp
    have h3 : 0 ≤ s * (q - 2 * K) / (2 * q ^ 2) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg s) (by linarith)) (by positivity)
    linarith
  have h3 : 1 / q * (s : ℝ) = s / (2 * q) + s / (2 * q) := by field_simp; ring
  rw [h3]
  linarith

/-- Deviation bound for one value of the capacity. -/
theorem deviation {K D η q : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hq : 1 ≤ q) (hq2 : 2 * K ≤ q)
    (hq3 : 2 * (K ^ 2 + 2 * K) ≤ η * q) {k n : ℕ} (hk : (k : ℝ) = q ^ 2)
    (hn : (n : ℝ) ≤ D * k ^ 2) {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) (hG : Growth K k Φ)
    {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hB4 : B ⊆ Metric.closedBall 0 4) (h0 : volume B ≠ 0) :
    (unif B n) {V | η * k ≤ |Φ (restr V A) - Ex B n Φ A|} ≤
      ENNReal.ofReal (4 * D / (η ^ 2 * k)) := by
  have hp := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 (volume_ne_top hB4)
  have hP : IsProbabilityMeasure (unif B n) := by unfold unif; infer_instance
  have hq0 : 0 < q := by linarith
  have hc : 0 ≤ 1 / q := by positivity
  set δ := K ^ 2 * q / 2 + K with hδ
  have hbd := soft_bddDiff (n := n) hΦ A hc
  have hm := measurable_soft (n := n) hΦ hA (1 / q)
  have hL := hbd.memLp hm (unif B n)
  have hi := hL.integrable one_le_two
  have hif : Integrable (fun V : Fin n → ℂ => Φ (restr V A)) (unif B n) :=
    integrable_restr_of_growth hΦ (P := Metric.closedBall 0 4)
      (fun S hS => hG S fun z hz => by simpa using hS z hz) hA hB
      (Set.inter_subset_right.trans hB4) n
  have hclose : ∀ᵐ V ∂(unif B n), Φ (restr V A) ≤ soft Φ A (1 / q) V + δ := by
    filter_upwards [ae_mem_unif hB n] with V hV
    exact le_soft hΦ hG A hc (growth_le_linear hK hq hq2 hk) V fun i => by simpa using hB4 (hV i)
  have hm1 : ∫ V, soft Φ A (1 / q) V ∂(unif B n) ≤ Ex B n Φ A :=
    integral_mono hi hif fun V => soft_le Φ A _ V
  have hm2 : Ex B n Φ A ≤ ∫ V, soft Φ A (1 / q) V ∂(unif B n) + δ := by
    have := integral_mono_ae hif (hi.add (integrable_const δ)) hclose
    rw [integral_add' hi (integrable_const δ)] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    exact this
  have hsmall : 2 * δ ≤ η * k / 2 := by
    have : K * 2 ≤ K * 2 * q := le_mul_of_one_le_right (by positivity) hq
    have h2 := mul_le_mul_of_nonneg_right hq3 hq0.le
    rw [hk, hδ]
    nlinarith
  have hkpos : 0 < (k : ℝ) := by rw [hk]; positivity
  have hsub : (unif B n) {V | η * k ≤ |Φ (restr V A) - Ex B n Φ A|} ≤
      (unif B n) {V | η * k / 2 ≤ |soft Φ A (1 / q) V - ∫ V, soft Φ A (1 / q) V ∂(unif B n)|} := by
    refine measure_mono_ae ?_
    filter_upwards [hclose] with V hV hV'
    have h1 := soft_le Φ A (1 / q) V
    change η * k ≤ |Φ (restr V A) - Ex B n Φ A| at hV'
    change η * k / 2 ≤ |soft Φ A (1 / q) V - ∫ V, soft Φ A (1 / q) V ∂(unif B n)|
    have h2 : |Φ (restr V A) - Ex B n Φ A| ≤
        |soft Φ A (1 / q) V - ∫ V, soft Φ A (1 / q) V ∂(unif B n)| + δ := by
      have a1 := neg_abs_le (soft Φ A (1 / q) V - ∫ V, soft Φ A (1 / q) V ∂(unif B n))
      have a2 := le_abs_self (soft Φ A (1 / q) V - ∫ V, soft Φ A (1 / q) V ∂(unif B n))
      rw [abs_le]
      constructor <;> linarith
    have h3 : 0 ≤ δ := by positivity
    linarith
  refine hsub.trans ((ProbabilityTheory.meas_ge_le_variance_div_sq hL (by positivity)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have hv : ProbabilityTheory.variance (fun V : Fin n → ℂ => soft Φ A (1 / q) V) (unif B n) ≤
      n * (1 / q) ^ 2 := hbd.variance_le hc (ProbabilityTheory.cond volume B) hm
  have hv2 : (n : ℝ) * (1 / q) ^ 2 ≤ D * k := by
    calc (n : ℝ) * (1 / q) ^ 2 ≤ D * k ^ 2 * (1 / q) ^ 2 :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = D * k := by rw [hk]; field_simp
  calc _ ≤ D * k / (η * k / 2) ^ 2 := div_le_div_of_nonneg_right (hv.trans hv2) (by positivity)
    _ = 4 * D / (η ^ 2 * k) := by field_simp; ring

end ProbAux

open ProbAux

theorem unif_isProbabilityMeasure {B : Set ℂ} (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤) (n : ℕ) :
    IsProbabilityMeasure (unif B n) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1
  unfold unif; infer_instance

theorem sampleLaw_eq_unif (n : ℕ) : sampleLaw n = unif unitSquare n := by
  have h : volume unitSquare = 1 := by
    have : unitSquare = Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 := by
      ext z; simp [unitSquare, Complex.mem_reProdIm]
    rw [this, ← Complex.preimage_equivRealProd_prod]
    change volume (Complex.measurableEquivRealProd ⁻¹' _) = 1
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
      Measure.prod_prod]
    simp
  simp [sampleLaw, unif, ProbabilityTheory.cond, h]

theorem measurable_restr {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {A : Set ℂ} (hA : MeasurableSet A)
    (n : ℕ) : Measurable fun V : Fin n → ℂ => Φ (restr V A) :=
  measurable_restr' (adm_meas hΦ) hA n

theorem integrable_restr {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {K : ℝ} {k : ℕ} (hG : Growth K k Φ)
    {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hB4 : B ⊆ Metric.closedBall 0 4)
    (h0 : volume B ≠ 0) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => Φ (restr V A)) (unif B n) :=
  integrable_restr_of_growth hΦ (P := Metric.closedBall 0 4)
    (fun S hS => hG S fun z hz => by simpa using hS z hz) hA hB
    (Set.inter_subset_right.trans hB4) n

/-- Transport of the part of the sample in `A` by a measure preserving injective map. -/
theorem integral_restr_image {Ψ : Multiset ℂ → ℝ} {n : ℕ}
    (hΨ : ∀ j : ℕ, Measurable fun V : Fin j → ℂ => Ψ (customers V))
    (hb : ∃ C : ℝ, ∀ S : Multiset ℂ, (∀ z ∈ S, ‖z‖ ≤ 4) → S.card ≤ n → |Ψ S| ≤ C)
    {A B : Set ℂ} {T : ℂ → ℂ} (hT : Measurable T) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hB4 : B ⊆ Metric.closedBall 0 4) (h0 : volume B ≠ 0) (hinj : Set.InjOn T A)
    (hvol : ∀ s ⊆ A, MeasurableSet s → volume (T '' s) = volume s) (hAB : A ⊆ B)
    (hTB : T '' A ⊆ B) :
    ∫ V, Ψ (restr V (T '' A)) ∂(unif B n) = ∫ V, Ψ ((restr V A).map T) ∂(unif B n) := by
  classical
  have hTA : MeasurableSet (T '' A) := hA.image_of_measurable_injOn hT hinj
  have hp : ∀ z ∈ T '' A, z ≠ 5 := by
    rintro z hz rfl
    have := hB4 (hTB hz)
    norm_num at this
  have hC : MeasurableSet ({5}ᶜ : Set ℂ) := (measurableSet_singleton _).compl
  have hf : Measurable fun z : ℂ => if z ∈ T '' A then z else 5 :=
    Measurable.ite hTA measurable_id measurable_const
  have hg : Measurable fun z : ℂ => if z ∈ A then T z else 5 :=
    Measurable.ite hA hT measurable_const
  have key := unif_map_eq hf hg
    (cond_map_piecewise hT hA hB (volume_ne_top hB4) hinj hvol hAB hTB 5) n
  have hF := measurable_restr' hΨ hC n
  have h1 : ∀ V : Fin n → ℂ, Ψ (restr V (T '' A)) =
      Ψ (restr (fun i => if V i ∈ T '' A then V i else 5) {5}ᶜ) := fun V => by
    rw [restr_comp (A := T '' A) (h := fun z => if z ∈ T '' A then z else 5)]
    · congr 1
      conv_lhs => rw [← Multiset.map_id (restr V (T '' A))]
      exact Multiset.map_congr rfl fun z hz => by rw [ite_eq_left (mem_restr hz).2]; rfl
    · intro z
      by_cases hz : z ∈ T '' A
      · simpa [hz] using hp z hz
      · simp [hz]
  have h2 : ∀ V : Fin n → ℂ, Ψ ((restr V A).map T) =
      Ψ (restr (fun i => if V i ∈ A then T (V i) else 5) {5}ᶜ) := fun V => by
    rw [restr_comp (A := A) (h := fun z => if z ∈ A then T z else 5)]
    · congr 1
      exact Multiset.map_congr rfl fun z hz => by rw [ite_eq_left (mem_restr hz).2]
    · intro z
      by_cases hz : z ∈ A
      · have := hp (T z) ⟨z, hz, rfl⟩
        simpa [hz] using this
      · simp [hz]
  simp_rw [h1, h2]
  rw [← integral_unif_map hf hF, key, integral_unif_map hg hF]

theorem integral_customers_affine {Φ : Multiset ℂ → ℝ}
    (hΦ : ∀ j : ℕ, Measurable fun V : Fin j → ℂ => Φ (customers V))
    {A : Set ℂ} (hA : MeasurableSet A) (h0 : volume A ≠ 0)
    (h1 : volume A ≠ ⊤) {a b : ℂ} (ha : a ≠ 0) (j : ℕ) :
    ∫ W, Φ (customers W) ∂(unif ((fun z => a * z + b) '' A) j) =
      ∫ W, Φ ((customers W).map fun z => a * z + b) ∂(unif A j) := by
  have hm : Measurable fun z : ℂ => a * z + b := by fun_prop
  have key := unif_map_eq (B := (fun z => a * z + b) '' A) (B' := A) measurable_id hm
    (by rw [Measure.map_id, cond_map_affine hA ha]) j
  have h2 : (unif ((fun z => a * z + b) '' A) j).map (fun V i => id (V i)) =
      unif ((fun z => a * z + b) '' A) j := Measure.map_id
  rw [h2] at key
  rw [key, integral_unif_map hm (hΦ j)]
  simp_rw [← customers_comp]

theorem integral_card_restr {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤) (n : ℕ) :
    ∫ V, ((restr V A).card : ℝ) ∂(unif B n) = n * (volume.real A / volume.real B) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1
  have hm : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hi : Integrable (A.indicator fun _ => (1 : ℝ)) (ProbabilityTheory.cond volume B) :=
    (integrable_const 1).indicator hA
  simp_rw [card_restr_eq_sum]
  unfold unif
  rw [integral_finsetSum _ fun i _ => integrable_comp_eval hi]
  simp_rw [integral_comp_eval (μ := fun _ : Fin n => ProbabilityTheory.cond volume B)
    hm.aestronglyMeasurable, integral_indicator_cond hA hB hAB]
  simp

theorem integral_card_restr_sq {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (h0 : volume B ≠ 0) (h1 : volume B ≠ ⊤) (n : ℕ) :
    ∫ V, (((restr V A).card : ℝ) - n * (volume.real A / volume.real B)) ^ 2 ∂(unif B n)
      ≤ n * (volume.real A / volume.real B) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1
  have hm : MemLp (A.indicator fun _ => (1 : ℝ)) 2 (ProbabilityTheory.cond volume B) :=
    (memLp_const 1).indicator hA.nullMeasurableSet
  have h2 := ProbabilityTheory.variance_sum_pi (ι := Fin n)
    (μ := fun _ => ProbabilityTheory.cond volume B) (X := fun _ => A.indicator fun _ => (1 : ℝ))
    fun _ => hm
  have h3 : (∑ i : Fin n, fun V : Fin n → ℂ => A.indicator (fun _ => (1 : ℝ)) (V i)) =
      fun V => ((restr V A).card : ℝ) := by
    ext V; simp only [Finset.sum_apply, card_restr_eq_sum]
  rw [h3, ProbabilityTheory.variance_eq_integral
    (measurable_card (fun m => (m : ℝ)) hA n).aemeasurable] at h2
  have h4 := integral_card_restr hA hB hAB h0 h1 n
  unfold unif at h4 ⊢
  rw [h4] at h2
  rw [h2]
  refine (Finset.sum_le_sum fun i _ => variance_indicator_le hA hB hAB h0 h1).trans ?_
  simp

/-- Replacing the random number of points in `A` by a fixed number `j`. -/
theorem Ex_near (K : ℝ) (hK : 0 ≤ K) : ∃ K' : ℝ, 0 < K' ∧ ∀ (k : ℕ), 1 ≤ k →
    ∀ Φ : Multiset ℂ → ℝ, Adm Φ → ∀ A B : Set ℂ, MeasurableSet A → MeasurableSet B →
    A ⊆ B → volume A ≠ 0 → volume B ≠ ⊤ →
    (∀ S : Multiset ℂ, (∀ z ∈ S, z ∈ A) → Φ S ≤ K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1)) →
    ∀ n j : ℕ, ∀ m : ℝ,
    m = n * (volume.real A / volume.real B) →
    |Ex B n Φ A - ∫ W, Φ (customers W) ∂(unif A j)| ≤
      K' * (√(|m - j| + √m) + (|m - j| + √m) / k + 1) := by
  refine ⟨K + 1, by linarith, ?_⟩
  intro k hk Φ hΦ A B hA hB hAB h0 h1 hG n j m hm
  have hA1 : volume A ≠ ⊤ := measure_ne_top_of_subset hAB h1
  have hB0 : volume B ≠ 0 := fun h => h0 (measure_mono_null hAB h)
  have hP := unif_isProbabilityMeasure hB0 h1 n
  have hint : ∀ g : ℕ → ℝ, Integrable (fun V : Fin n → ℂ => g (restr V A).card) (unif B n) :=
    fun g => (memLp_card g hA B n).integrable one_le_two
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- mean deviations of the number of points
  have d1 : ∫ V, |((restr V A).card : ℝ) - m| ∂(unif B n) ≤ √m := by
    refine (integral_le_sqrt (memLp_card (fun i => |(i : ℝ) - m|) hA B n)).trans ?_
    refine Real.sqrt_le_sqrt ?_
    simp_rw [sq_abs]
    rw [hm]
    exact integral_card_restr_sq hA hB hAB hB0 h1 n
  have d2 : ∫ V, |((restr V A).card : ℝ) - j| ∂(unif B n) ≤ |m - j| + √m := by
    have : ∫ V, |((restr V A).card : ℝ) - j| ∂(unif B n) ≤
        ∫ V, (|((restr V A).card : ℝ) - m| + |m - j|) ∂(unif B n) :=
      integral_mono (hint fun i => |(i : ℝ) - j|) (hint fun i => |(i : ℝ) - m| + |m - j|)
        fun V => abs_sub_le _ _ _
    rw [integral_add (hint fun i => |(i : ℝ) - m|) (integrable_const _)] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    linarith
  have d3 : ∫ V, √|((restr V A).card : ℝ) - j| ∂(unif B n) ≤ √(|m - j| + √m) := by
    refine (integral_le_sqrt (memLp_card (fun i => √|(i : ℝ) - j|) hA B n)).trans ?_
    refine Real.sqrt_le_sqrt ?_
    simp_rw [Real.sq_sqrt (abs_nonneg _)]
    exact d2
  -- comparison
  set f : ℕ → ℝ := fun l => ∫ W, Φ (customers W) ∂(unif A l) with hf
  have e1 : Ex B n Φ A - f j = ∫ V, (f (restr V A).card - f j) ∂(unif B n) := by
    rw [integral_sub (hint f) (integrable_const _), Ex_eq_mix hΦ hA hB hAB h0 h1 n
      (integrable_restr_of_growth hΦ hG hA hB Set.inter_subset_left n)]
    simp [hf]
  have e2 : |Ex B n Φ A - f j| ≤ ∫ V, K * (√|((restr V A).card : ℝ) - j| +
      |((restr V A).card : ℝ) - j| / k + 1) ∂(unif B n) := by
    rw [e1]
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono (hint fun i => |f i - f j|)
      (hint fun i => K * (√|(i : ℝ) - j| + |(i : ℝ) - j| / k + 1))
      fun V => mean_sub hΦ hK hG hA h0 hA1 _ j
  have e3 : ∫ V, K * (√|((restr V A).card : ℝ) - j| +
      |((restr V A).card : ℝ) - j| / k + 1) ∂(unif B n) =
      K * (∫ V, √|((restr V A).card : ℝ) - j| ∂(unif B n) +
        (∫ V, |((restr V A).card : ℝ) - j| ∂(unif B n)) / k + 1) := by
    rw [integral_const_mul, integral_add (hint fun i => √|(i : ℝ) - j| + |(i : ℝ) - j| / k)
      (integrable_const _), integral_add (hint fun i => √|(i : ℝ) - j|)
      (hint fun i => |(i : ℝ) - j| / k), integral_div]
    simp
  have e4 := div_le_div_of_nonneg_right d2 hk0
  have e5 : 0 ≤ √(|m - j| + √m) + (|m - j| + √m) / k + 1 := by positivity
  calc |Ex B n Φ A - f j| ≤ _ := e2
    _ = _ := e3
    _ ≤ K * (√(|m - j| + √m) + (|m - j| + √m) / k + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
    _ ≤ (K + 1) * (√(|m - j| + √m) + (|m - j| + √m) / k + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) e5

/-- Concentration around the mean. -/
theorem restr_concentration (K D η ε : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) (hη : 0 < η) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, (n : ℝ) ≤ D * k ^ 2 → ∀ Φ : Multiset ℂ → ℝ, Adm Φ →
    Growth K k Φ → ∀ A B : Set ℂ, MeasurableSet A → MeasurableSet B →
    B ⊆ Metric.closedBall 0 4 → volume B ≠ 0 →
    (unif B n) {V | η * k ≤ |Φ (restr V A) - Ex B n Φ A|} ≤ ENNReal.ofReal ε := by
  have t1 : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun k : ℕ => √(k : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp t1
  refine eventually_atTop.1 ?_
  filter_upwards [t2.eventually_ge_atTop 1, t2.eventually_ge_atTop (2 * K),
    t2.eventually_ge_atTop (2 * (K ^ 2 + 2 * K) / η), t1.eventually_ge_atTop (4 * D / (η ^ 2 * ε)),
    t1.eventually_gt_atTop 0] with k h1 h2 h3 h4 h5
  intro n hn Φ hΦ hG A B hA hB hB4 h0
  refine (deviation hK hη h1 h2 ?_ (Real.sq_sqrt h5.le).symm hn hΦ hG hA hB hB4 h0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [div_le_iff₀ hη] at h3
    linarith
  · rw [div_le_iff₀ (by positivity)] at h4 ⊢
    linarith

end AngularPartitionConjectureCounterexample
