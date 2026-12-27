/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Cost
public import AngularPartitionConjectureCounterexample.Prob
public import AngularPartitionConjectureCounterexample.Core.Wedge
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Complex.Determinant

/-! # Expected costs and transport by plane maps -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem isProb (n : ℕ) : IsProbabilityMeasure (unif amb n) :=
  unif_isProbabilityMeasure volume_amb_ne_zero volume_amb_ne_top n

theorem card_customers {n : ℕ} (V : Fin n → ℂ) : (customers V).card = n := by
  simp [customers]

theorem card_restr_le {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) : (restr V A).card ≤ n := by
  classical
  unfold restr
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_customers V).le

theorem mem_restr {n : ℕ} {V : Fin n → ℂ} {A : Set ℂ} {z : ℂ} (h : z ∈ restr V A) : z ∈ A := by
  classical
  unfold restr at h
  exact (Multiset.mem_filter.1 h).2

theorem opt_bounded {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Multiset ℂ, (∀ z ∈ S, ‖z‖ ≤ 4) → S.card ≤ n → |opt 0 k S| ≤ C := by
  obtain ⟨K, hK, hG, -⟩ := exists_growth
  refine ⟨K * (√(n : ℝ) + (n : ℝ) / k + 1), by positivity, fun S hS hn => ?_⟩
  rw [abs_of_nonneg (opt_nonneg _ _ _)]
  refine (hG k hk 0 (by simp) S hS).trans ?_
  have h1 : (S.card : ℝ) ≤ n := by exact_mod_cast hn
  gcongr

theorem integrable_opt {k : ℕ} (hk : 1 ≤ k) {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => opt 0 k (restr V A)) (unif amb n) := by
  obtain ⟨K, hK, hG, -⟩ := exists_growth
  exact integrable_restr (opt_adm 0 hk) (hG k hk 0 (by simp)) hA measurableSet_amb amb_subset_ball
    volume_amb_ne_zero n

theorem restr_map_eq {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) (f : ℂ → ℂ) (hf : ∀ z ∈ A, ‖f z‖ ≤ 4)
    [DecidablePred (· ∈ A)] :
    (restr V A).map f = restr (fun i => if V i ∈ A then f (V i) else 5) {z | ‖z‖ ≤ 4} := by
  classical
  have h1 : customers (fun i => if V i ∈ A then f (V i) else (5 : ℂ)) =
      (customers V).map fun z => if z ∈ A then f z else 5 := by
    simp [customers, Function.comp_def]
  unfold restr
  rw [h1, Multiset.filter_map]
  have h2 : ∀ z, (((· ∈ {z : ℂ | ‖z‖ ≤ 4}) ∘ fun z => if z ∈ A then f z else 5) z) ↔ z ∈ A := by
    intro z
    by_cases hz : z ∈ A
    · simp [hz, hf z hz]
    · simp only [Function.comp, hz, ite_false, iff_false]
      norm_num
  rw [Multiset.filter_congr (fun z _ => h2 z)]
  refine Multiset.map_congr (by congr!) fun z hz => ?_
  exact (ite_eq_left (Multiset.mem_filter.1 hz).2).symm

theorem measurable_opt_map {k : ℕ} (hk : 1 ≤ k) {A : Set ℂ} (hA : MeasurableSet A) {f : ℂ → ℂ}
    (hf : Measurable f) (hf4 : ∀ z ∈ A, ‖f z‖ ≤ 4) (n : ℕ) :
    Measurable fun V : Fin n → ℂ => opt 0 k ((restr V A).map f) := by
  classical
  have h1 := measurable_restr (opt_adm 0 hk) (A := {z : ℂ | ‖z‖ ≤ 4})
    (measurableSet_le measurable_norm measurable_const) n
  have h2 : Measurable fun V : Fin n → ℂ => fun i => if V i ∈ A then f (V i) else (5 : ℂ) := by
    refine Measurable.of_eval fun i => ?_
    have h : Measurable fun z => if z ∈ A then f z else (5 : ℂ) :=
      Measurable.ite hA hf measurable_const
    exact h.comp (measurable_pi_apply i)
  have h3 := h1.comp h2
  convert h3 using 2 with V
  rw [restr_map_eq V A f hf4]
  rfl

theorem norm_le_of_mem_map {n : ℕ} {V : Fin n → ℂ} {A : Set ℂ} {f : ℂ → ℂ}
    (hf4 : ∀ z ∈ A, ‖f z‖ ≤ 4) : ∀ z ∈ (restr V A).map f, ‖z‖ ≤ 4 := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  exact hf4 w (mem_restr hw)

theorem integrable_opt_map {k : ℕ} (hk : 1 ≤ k) {A : Set ℂ} (hA : MeasurableSet A) {f : ℂ → ℂ}
    (hf : Measurable f) (hf4 : ∀ z ∈ A, ‖f z‖ ≤ 4) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => opt 0 k ((restr V A).map f)) (unif amb n) := by
  have := isProb n
  obtain ⟨C, -, hC⟩ := opt_bounded hk n
  refine Integrable.of_bound (measurable_opt_map hk hA hf hf4 n).aestronglyMeasurable C
    (ae_of_all _ fun V => ?_)
  exact hC _ (norm_le_of_mem_map hf4) (by simpa using card_restr_le V A)

theorem eOpt_nonneg (k : ℕ) (A : Set ℂ) : 0 ≤ eOpt k A :=
  integral_nonneg fun _ => opt_nonneg _ _ _

theorem restr_mono {n : ℕ} (V : Fin n → ℂ) {A B : Set ℂ} (h : A ⊆ B) : restr V A ≤ restr V B := by
  classical
  unfold restr
  exact Multiset.monotone_filter_right _ fun z hz => h hz

theorem eOpt_mono {k : ℕ} (hk : 1 ≤ k) {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A ⊆ B) : eOpt k A ≤ eOpt k B :=
  integral_mono (integrable_opt hk hA _) (integrable_opt hk hB _)
    fun V => (opt_adm 0 hk).mono _ _ (restr_mono V h)

theorem restr_le_sum {n : ℕ} (V : Fin n → ℂ) {σ : Type*} (s : Finset σ) (D : σ → Set ℂ)
    {A L : Set ℂ} (h : A ⊆ L ∪ ⋃ q ∈ s, D q) :
    restr V A ≤ restr V L + ∑ q ∈ s, restr V (D q) := by
  classical
  refine Multiset.le_iff_count.2 fun a => ?_
  rw [Multiset.count_add, Multiset.count_sum']
  unfold restr
  simp only [Multiset.count_filter]
  by_cases ha : a ∈ A
  · rw [ite_eq_left ha]
    rcases h ha with h1 | h1
    · rw [ite_eq_left h1]
      exact Nat.le_add_right _ _
    · obtain ⟨q, hq, h2⟩ := Set.mem_iUnion₂.1 h1
      refine le_trans ?_ (Nat.le_add_left _ _)
      have h3 := Finset.single_le_sum (f := fun q => if a ∈ D q then (customers V).count a else 0)
        (fun _ _ => Nat.zero_le _) hq
      simpa [h2] using h3
  · rw [ite_eq_right ha]
    exact Nat.zero_le _

theorem opt_sum_le {k : ℕ} (hk : 1 ≤ k) {σ : Type*} (s : Finset σ) (S : σ → Multiset ℂ) :
    opt 0 k (∑ q ∈ s, S q) ≤ ∑ q ∈ s, opt 0 k (S q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(opt_adm 0 hk).zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((opt_adm 0 hk).subadd _ _).trans (by linarith)

theorem opt_map_restr_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (V : Fin n → ℂ) {σ : Type*} (s : Finset σ)
    (D : σ → Set ℂ) {A L : Set ℂ} (h : A ⊆ L ∪ ⋃ q ∈ s, D q) (f : ℂ → ℂ) :
    opt 0 k ((restr V A).map f) ≤
      opt 0 k ((restr V L).map f) + ∑ q ∈ s, opt 0 k ((restr V (D q)).map f) := by
  classical
  have h1 := Multiset.map_le_map (f := f) (restr_le_sum V s D h)
  have h2 : (restr V L + ∑ q ∈ s, restr V (D q)).map f =
      (restr V L).map f + ∑ q ∈ s, (restr V (D q)).map f := by
    rw [Multiset.map_add]
    congr 1
    exact map_sum (Multiset.mapAddMonoidHom f) _ _
  rw [h2] at h1
  refine ((opt_adm 0 hk).mono _ _ h1).trans (((opt_adm 0 hk).subadd _ _).trans ?_)
  have := opt_sum_le hk s fun q => (restr V (D q)).map f
  linarith

/-- Transport of the expected cost, followed by a bounded measurable map. -/
theorem integral_opt_image {k : ℕ} (hk : 1 ≤ k) {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb)
    {e : ℂ → ℂ} (he : Measurable e) (hinj : Set.InjOn e A)
    (hvol : ∀ s ⊆ A, MeasurableSet s → volume (e '' s) = volume s) (heB : e '' A ⊆ amb)
    {f : ℂ → ℂ} (hf : Measurable f) (hf4 : ∀ z, ‖z‖ ≤ 4 → ‖f z‖ ≤ 4) (n : ℕ) :
    ∫ V, opt 0 k ((restr V (e '' A)).map f) ∂(unif amb n) =
      ∫ V, opt 0 k ((restr V A).map fun z => f (e z)) ∂(unif amb n) := by
  classical
  have h := integral_restr_image (Ψ := fun S => opt 0 k (S.map f)) (n := n) (A := A) (B := amb)
    (T := e) ?_ ?_ he hA measurableSet_amb amb_subset_ball volume_amb_ne_zero hinj hvol hAB heB
  · simp only [h, Multiset.map_map, Function.comp_def]
  · intro j
    have h1 : ∀ V : Fin j → ℂ, (customers V).map f = customers fun i => f (V i) := by
      intro V; simp [customers, Function.comp_def]
    simp only [h1]
    exact ((opt_adm 0 hk).cont j).measurable.comp
      (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i))
  · obtain ⟨C, -, hC⟩ := opt_bounded hk n
    refine ⟨C, fun S hS hn => hC _ (fun z hz => ?_) (by simpa using hn)⟩
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact hf4 w (hS w hw)

theorem eOpt_image {k : ℕ} (hk : 1 ≤ k) {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb)
    {e : ℂ → ℂ} (he : Measurable e) (hinj : Set.InjOn e A)
    (hvol : ∀ s ⊆ A, MeasurableSet s → volume (e '' s) = volume s) (heB : e '' A ⊆ amb) :
    eOpt k (e '' A) = ∫ V, opt 0 k ((restr V A).map e) ∂(unif amb (16 * k ^ 2)) := by
  have h := integral_opt_image hk hA hAB he hinj hvol heB (f := id) measurable_id (fun z hz => hz)
    (16 * k ^ 2)
  simp only [id_eq, Multiset.map_id'] at h
  exact h

/-! ## Isometries -/

theorem volume_isometry_image (e : ℂ ≃ₗᵢ[ℝ] ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    volume (e '' s) = volume s := by
  have h : e '' s = e.symm ⁻¹' s := e.toEquiv.image_eq_preimage_symm s
  rw [h]
  exact (e.symm.measurePreserving).measure_preimage hs.nullMeasurableSet

theorem eOpt_isometry {k : ℕ} (hk : 1 ≤ k) (e : ℂ ≃ₗᵢ[ℝ] ℂ) {A : Set ℂ} (hA : MeasurableSet A)
    (hAB : A ⊆ amb) (heB : e '' A ⊆ amb) : eOpt k (e '' A) = eOpt k A := by
  rw [eOpt_image hk hA hAB e.continuous.measurable e.injective.injOn
    (fun s _ hs => volume_isometry_image e hs) heB]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  have h := opt_map_eq 0 hk (restr V A) e one_pos fun a b => by rw [one_mul, e.dist_map]
  simpa using h

theorem mu_pos (m : ℝ) : 0 < mu m := by unfold mu; positivity

theorem mu_sq (m : ℝ) : mu m ^ 2 = 1 + m ^ 2 := by
  unfold mu; exact Real.sq_sqrt (by positivity)

theorem norm_dir (m : ℝ) : ‖dir m‖ = 1 := by
  have h := mu_pos m
  have h2 : ‖dir m‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [dir]
    field_simp
    rw [mu_sq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- Rotation by the direction of slope `m`. -/
noncomputable def rot (m : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation ⟨dir m, mem_sphere_zero_iff_norm.2 (norm_dir m)⟩

theorem rot_apply (m : ℝ) (z : ℂ) : rot m z = dir m * z := rfl

/-- Reflection in the real axis followed by the rotation by the direction of slope `m`. -/
noncomputable def rotc (m : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (rot m)

theorem rotc_apply (m : ℝ) (z : ℂ) : rotc m z = dir m * conj z := rfl

theorem conj_mem_wedge {R u : ℝ} {z : ℂ} : conj z ∈ wedge R u ↔ z ∈ wedge R u := by
  simp [wedge]

theorem rotc_image_wedge (m R u : ℝ) : rotc m '' wedge R u = rot m '' wedge R u := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨conj w, conj_mem_wedge.2 hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨conj w, conj_mem_wedge.2 hw, ?_⟩
    rw [rotc_apply, rot_apply, Complex.conj_conj]

/-! ## The number of points -/

theorem card_adm : Adm fun S : Multiset ℂ => (S.card : ℝ) where
  zero := by simp
  mono S T h := by exact_mod_cast Multiset.card_le_card h
  subadd S T := by simp
  cont n := by simp only [card_customers]; exact continuous_const

theorem integrable_card {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    Integrable (fun V : Fin n → ℂ => ((restr V A).card : ℝ)) (unif amb n) := by
  refine integrable_restr (K := 1) (k := 1) card_adm (fun S _ => ?_) hA measurableSet_amb
    amb_subset_ball volume_amb_ne_zero n
  have := Real.sqrt_nonneg (S.card : ℝ)
  simp only [Nat.cast_one, div_one, one_mul]
  linarith

theorem integral_card {A : Set ℂ} (hA : MeasurableSet A) (hAB : A ⊆ amb) (k : ℕ) :
    ∫ V, ((restr V A).card : ℝ) ∂(unif amb (16 * k ^ 2)) = k ^ 2 * volume.real A := by
  rw [integral_card_restr hA measurableSet_amb hAB volume_amb_ne_zero volume_amb_ne_top,
    volume_real_amb]
  push_cast
  ring

/-! ## The diagonal map -/

theorem measurable_diagC (t : ℝ) : Measurable (diagC t) := by
  have h : diagC t = fun z => Complex.measurableEquivRealProd.symm (z.re / (1 + t), (1 + t) * z.im) :=
    rfl
  rw [h]
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    ((Complex.measurable_re.div_const _).prodMk (Complex.measurable_im.const_mul _))

theorem volume_diagC_image {t : ℝ} (ht : 0 < t) (s : Set ℂ) :
    volume (diagC t '' s) = volume s := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![1 / (1 + t), 0; 0, 1 + t]
  set L := Matrix.toLin Complex.basisOneI Complex.basisOneI M
  have hL : ∀ z, L z = diagC t z := by
    intro z
    simp only [L, Matrix.toLin_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
      Fin.sum_univ_two, M]
    apply Complex.ext
    · simp only [diagC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.add_re,
        Complex.smul_re, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Complex.one_re, Complex.I_re,
        Matrix.cons_val_fin_one]
      ring
    · simp only [diagC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.add_im,
        Complex.smul_im, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Complex.one_im, Complex.I_im,
        Matrix.cons_val_fin_one]
      ring
  have hd : LinearMap.det L = 1 := by
    rw [LinearMap.det_toLin, Matrix.det_fin_two]
    have : (1 + t) ≠ 0 := by positivity
    simp [M, this]
  have h := Measure.addHaar_image_linearMap (volume : Measure ℂ) L s
  rw [hd] at h
  have h2 : L '' s = diagC t '' s := Set.image_congr fun z _ => hL z
  rw [h2] at h
  simpa using h

theorem diagC_injective {t : ℝ} (ht : 0 < t) : Function.Injective (diagC t) := by
  intro a b h
  have h1 : (1 + t) ≠ 0 := by positivity
  have h2 := congrArg Complex.re h
  have h3 := congrArg Complex.im h
  simp only [diagC] at h2 h3
  exact Complex.ext ((div_left_inj' h1).1 h2) (mul_left_cancel₀ h1 h3)

theorem norm_diagC_le {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) {R u : ℝ} (hR : 0 < R) (hR2 : R ≤ 2)
    (hu : u ≤ R ^ 2 / 4) : ∀ z ∈ wedge R u, ‖diagC t z‖ ≤ 4 := by
  rintro z ⟨hz1, hz2, hz3⟩
  have h := norm_le_abs_add_abs (diagC t z)
  have hα : u / R ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : |(diagC t z).re| ≤ 1 * |z.re| := by
    simp only [diagC, abs_div]
    rw [abs_of_pos (by linarith : 0 < 1 + t), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) (abs_nonneg _)
  have h2 : |(diagC t z).im| ≤ 2 * |z.im| := by
    simp only [diagC, abs_mul]
    rw [abs_of_pos (by linarith : 0 < 1 + t)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h3 : u / R ^ 2 * z.re ≤ 1 / 4 * z.re := mul_le_mul_of_nonneg_right hα hz1.le
  rw [abs_of_pos hz1] at h1
  linarith

theorem eOpt_diagC {k : ℕ} (hk : 1 ≤ k) {R u t : ℝ} (hR : 0 < R) (hR2 : R ≤ 2)
    (hu : u ≤ R ^ 2 / 4) (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ∫ V, opt 0 k ((restr V (wedge R u)).map (diagC t)) ∂(unif amb (16 * k ^ 2)) =
      eOpt k (wedge (R / (1 + t)) u) := by
  have hR' : 0 < R / (1 + t) := by positivity
  have h1 : R / (1 + t) ≤ 2 := (div_le_self hR.le (by linarith)).trans hR2
  have h2 : R / 2 ≤ R / (1 + t) := by gcongr; linarith
  have h3 : u ≤ (R / (1 + t)) ^ 2 := by nlinarith
  rw [← diagC_image_wedge hR ht]
  refine (eOpt_image hk (measurableSet_wedge R u) (wedge_subset_amb hR hR2 (by nlinarith))
    (measurable_diagC t) (diagC_injective ht).injOn (fun s _ _ => volume_diagC_image ht s) ?_).symm
  rw [diagC_image_wedge hR ht]
  exact wedge_subset_amb hR' h1 h3

end AngularPartitionConjectureCounterexample.CoreAux
