/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Cost
public import AngularPartitionConjectureCounterexample.Sweep.Chunks

/-! # The sweep against a fixed angular partition -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace SweepAux

/-! ## Half-planes -/

theorem exists_zeros {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : Finset ℝ, ∀ θ : ℝ, 0 ≤ θ → θ < 2 * Real.pi →
      a * Real.cos θ + b * Real.sin θ = 0 → θ ∈ c := by
  classical
  by_cases h0 : ∃ θ₀ : ℝ, 0 ≤ θ₀ ∧ θ₀ < 2 * Real.pi ∧ a * Real.cos θ₀ + b * Real.sin θ₀ = 0
  · obtain ⟨θ₀, h1, h2, h3⟩ := h0
    refine ⟨(Finset.Icc (-2 : ℤ) 2).image fun n : ℤ => θ₀ + n * Real.pi, fun θ hθ hθ' hz => ?_⟩
    have hs : Real.sin (θ - θ₀) = 0 := by
      rw [Real.sin_sub]
      rcases h with h | h
      · refine (mul_eq_zero.1 (?_ : a * _ = 0)).resolve_left h
        linear_combination Real.sin θ * h3 - Real.sin θ₀ * hz
      · refine (mul_eq_zero.1 (?_ : b * _ = 0)).resolve_left h
        linear_combination Real.cos θ₀ * hz - Real.cos θ * h3
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    have hpi := Real.pi_pos
    have hn1 : (n : ℝ) < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hpi.le
      linarith
    have hn2 : (-2 : ℝ) < n := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hpi.le
      linarith
    refine Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨?_, ?_⟩, by linarith⟩
    · exact_mod_cast hn2.le
    · exact_mod_cast hn1.le
  · exact ⟨∅, fun θ hθ hθ' hz => (h0 ⟨θ, hθ, hθ', hz⟩).elim⟩

theorem sign_const {f : ℝ → ℝ} (hf : Continuous f) {c : Finset ℝ}
    (hc : ∀ θ : ℝ, 0 ≤ θ → θ < 2 * Real.pi → f θ = 0 → θ ∈ c) {θ θ' : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) (h0' : 0 ≤ θ') (h1' : θ' < 2 * Real.pi)
    (h : ∀ x ∈ c, (x ≤ θ ↔ x ≤ θ') ∧ (x < θ ↔ x < θ')) :
    (0 < f θ ↔ 0 < f θ') ∧ (0 ≤ f θ ↔ 0 ≤ f θ') := by
  by_cases he : θ = θ'
  · subst he; simp
  have hz : ∀ ξ ∈ Set.uIcc θ θ', f ξ ≠ 0 := by
    intro ξ hξ hfξ
    rcases lt_or_gt_of_ne he with hl | hl
    · rw [Set.uIcc_of_le hl.le] at hξ
      obtain ⟨h2, h3⟩ := h ξ (hc ξ (h0.trans hξ.1) (hξ.2.trans_lt h1') hfξ)
      have h4 := h2.2 hξ.2
      exact absurd (h3.2 (h4.trans_lt hl)) (not_lt.2 hξ.1)
    · rw [Set.uIcc_of_ge hl.le] at hξ
      obtain ⟨h2, h3⟩ := h ξ (hc ξ (h0'.trans hξ.1) (hξ.2.trans_lt h1) hfξ)
      have h4 := h2.1 hξ.2
      exact absurd (h3.1 (h4.trans_lt hl)) (not_lt.2 hξ.1)
  have hn : (0 : ℝ) ∉ Set.uIcc (f θ) (f θ') := fun hm => by
    obtain ⟨ξ, hξ, hfξ⟩ := intermediate_value_uIcc hf.continuousOn hm
    exact hz ξ hξ hfξ
  rw [Set.mem_uIcc, not_or, not_and_or, not_and_or] at hn
  constructor <;> constructor <;> intro hp <;> by_contra hc' <;>
    rcases hn with ⟨hn1 | hn1, hn2 | hn2⟩ <;> linarith

/-! ## Membership of a point through its angle -/

theorem mem_iff_exp {K : Set ℂ} (hK : IsAngular K) {O z : ℂ} (hz : z ≠ O) :
    z - O ∈ K ↔ Complex.exp (polarAngle O z * Complex.I) ∈ K := by
  have hne : z - O ≠ 0 := sub_ne_zero.2 hz
  have hpos : 0 < ‖z - O‖ := norm_pos_iff.2 hne
  have he : Complex.exp (polarAngle O z * Complex.I)
      = Complex.exp (Complex.arg (z - O) * Complex.I) := by
    have h := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (Complex.arg (z - O))
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (z - O)), ?_⟩
    have h' : (Complex.arg (z - O) : ℂ) = (polarAngle O z : ℂ)
        + (toIcoDiv Real.two_pi_pos 0 (Complex.arg (z - O)) : ℂ) * (2 * Real.pi) := by
      unfold polarAngle
      exact_mod_cast h.symm
    rw [h']
    push_cast
    ring
  have hx := Complex.norm_mul_exp_arg_mul_I (z - O)
  rw [he]
  constructor
  · intro h
    have h1 := hK.smul_mem _ h ‖z - O‖⁻¹ (inv_pos.2 hpos)
    have h2 : ((‖z - O‖⁻¹ : ℝ) : ℂ) * (z - O)
        = Complex.exp (Complex.arg (z - O) * Complex.I) := by
      have h3 : (‖z - O‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀ h3]
      exact hx.symm
    rwa [h2] at h1
  · intro h
    have h1 := hK.smul_mem _ h ‖z - O‖ hpos
    rwa [hx] at h1

theorem polarAngle_mem (O z : ℂ) : 0 ≤ polarAngle O z ∧ polarAngle O z < 2 * Real.pi :=
  toIcoMod_mem_Ico' Real.two_pi_pos _

/-- Position of an angle relative to the finite set `c`. -/
noncomputable def idx (c : Finset ℝ) (θ : ℝ) : ℕ :=
  (c.filter (· ≤ θ)).card + (c.filter (· < θ)).card

theorem filter_le_mono (c : Finset ℝ) {θ θ' : ℝ} (h : θ ≤ θ') :
    c.filter (· ≤ θ) ⊆ c.filter (· ≤ θ') ∧ c.filter (· < θ) ⊆ c.filter (· < θ') :=
  ⟨Finset.monotone_filter_right c fun _ _ hx => le_trans hx h,
    Finset.monotone_filter_right c fun _ _ hx => lt_of_lt_of_le hx h⟩

theorem idx_mono (c : Finset ℝ) {θ θ' : ℝ} (h : θ ≤ θ') : idx c θ ≤ idx c θ' :=
  add_le_add (Finset.card_le_card (filter_le_mono c h).1)
    (Finset.card_le_card (filter_le_mono c h).2)

theorem idx_le (c : Finset ℝ) (θ : ℝ) : idx c θ ≤ 2 * c.card := by
  have h1 := Finset.card_filter_le c (· ≤ θ)
  have h2 := Finset.card_filter_le c (· < θ)
  unfold idx
  omega

theorem same_side_of_le {c : Finset ℝ} {θ θ' : ℝ} (hl : θ ≤ θ') (h : idx c θ = idx c θ') :
    ∀ x ∈ c, (x ≤ θ ↔ x ≤ θ') ∧ (x < θ ↔ x < θ') := by
  obtain ⟨h1, h2⟩ := filter_le_mono c hl
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  unfold idx at h
  have e1 := Finset.eq_of_subset_of_card_le h1 (by omega)
  have e2 := Finset.eq_of_subset_of_card_le h2 (by omega)
  intro x hx
  have m1 := Finset.ext_iff.1 e1 x
  have m2 := Finset.ext_iff.1 e2 x
  simp only [Finset.mem_filter, hx, true_and] at m1 m2
  exact ⟨m1, m2⟩

theorem same_side {c : Finset ℝ} {θ θ' : ℝ} (h : idx c θ = idx c θ') :
    ∀ x ∈ c, (x ≤ θ ↔ x ≤ θ') ∧ (x < θ ↔ x < θ') := by
  rcases le_total θ θ' with hl | hl
  · exact same_side_of_le hl h
  · intro x hx
    have := same_side_of_le hl h.symm x hx
    exact ⟨this.1.symm, this.2.symm⟩

/-- A common finite set of cuts for finitely many angular sets. -/
theorem exists_common_cuts {r : ℕ} (K : Fin r → Set ℂ) (hK : ∀ i, IsAngular (K i)) :
    ∃ c : Finset ℝ, ∀ (O z z' : ℂ) (i : Fin r), z ≠ O → z' ≠ O →
      idx c (polarAngle O z) = idx c (polarAngle O z') → (z - O ∈ K i ↔ z' - O ∈ K i) := by
  classical
  choose c hc using fun i => (hK i).finite_cuts
  refine ⟨Finset.univ.biUnion c, fun O z z' i hz hz' h => ?_⟩
  rw [mem_iff_exp (hK i) hz, mem_iff_exp (hK i) hz']
  obtain ⟨h1, h2⟩ := polarAngle_mem O z
  obtain ⟨h1', h2'⟩ := polarAngle_mem O z'
  exact hc i _ _ h1 h2 h1' h2' fun x hx =>
    same_side h x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)

/-! ## The sorted list and its blocks -/

theorem sweepOrder_perm (O : ℂ) {n : ℕ} (V : Fin n → ℂ) :
    (sweepOrder O V).Perm (List.finRange n) := by
  classical
  exact List.perm_insertionSort _ _

theorem sweepOrder_pairwise (O : ℂ) {n : ℕ} (V : Fin n → ℂ) :
    (sweepOrder O V).Pairwise fun i j => polarAngle O (V i) ≤ polarAngle O (V j) := by
  classical
  have : Std.Total (SweepLE O V) := ⟨fun i j => by
    unfold SweepLE
    rcases lt_trichotomy (polarAngle O (V i)) (polarAngle O (V j)) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total i j with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)⟩
  have : IsTrans (Fin n) (SweepLE O V) := ⟨fun i j l h h' => by
    unfold SweepLE at *
    rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl (h' ▸ h)
    · exact Or.inl (h ▸ h')
    · exact Or.inr ⟨h.trans h', h2.trans h2'⟩⟩
  have h := List.pairwise_insertionSort (SweepLE O V) (List.finRange n)
  refine List.Pairwise.imp (fun {i j} hij => ?_) h
  rcases hij with hij | hij
  · exact hij.le
  · exact hij.1.le

theorem sweepBlocks_flatten (O : ℂ) (k M : ℕ) {n : ℕ} (V : Fin n → ℂ) :
    (sweepBlocks O k M V).flatten = sweepOrder O V := toChunks_flatten _ _

theorem customers_eq (O : ℂ) (k M : ℕ) {n : ℕ} (V : Fin n → ℂ) :
    customers V = (((sweepBlocks O k M V).flatten.map V : List ℂ) : Multiset ℂ) := by
  rw [sweepBlocks_flatten, Multiset.coe_eq_coe.2 ((sweepOrder_perm O V).map V)]
  rfl

/-- An admissible functional of a union of blocks, read through an additive map. -/
theorem adm_flatten_le {Φ : Multiset ℂ → ℝ} (hΦ : Adm Φ) {α : Type*} (g : List α → Multiset ℂ)
    (h0 : g [] = 0) (ha : ∀ a b, g (a ++ b) = g a + g b) (L : List (List α)) :
    Φ (g L.flatten) ≤ (L.map fun b => Φ (g b)).sum := by
  induction L with
  | nil => simp [h0, hΦ.zero]
  | cons b L ih =>
    rw [List.flatten_cons, ha, List.map_cons, List.sum_cons]
    exact (hΦ.subadd _ _).trans (by linarith)

open Classical in
/-- The part in `A` of the points with labels in `b`. -/
noncomputable def part {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) (b : List (Fin n)) : Multiset ℂ :=
  ((b.map V : List ℂ) : Multiset ℂ).filter (· ∈ A)

theorem part_nil {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) : part V A [] = 0 := by simp [part]

theorem part_append {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) (a b : List (Fin n)) :
    part V A (a ++ b) = part V A a + part V A b := by
  classical
  simp only [part, List.map_append, ← Multiset.coe_add, Multiset.filter_add]

theorem part_le {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) (b : List (Fin n)) :
    part V A b ≤ ((b.map V : List ℂ) : Multiset ℂ) := by
  classical
  exact Multiset.filter_le _ _

theorem part_eq_zero {n : ℕ} {V : Fin n → ℂ} {A : Set ℂ} {b : List (Fin n)}
    (h : ∀ x ∈ b, V x ∉ A) : part V A b = 0 := by
  classical
  rw [part, Multiset.filter_eq_nil]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hz)
  exact h x hx

/-- On a block where membership does not change, the parts cost at most the block. -/
theorem sum_part_le_of_const {O : ℂ} {k : ℕ} (hk : 1 ≤ k) {r n : ℕ} {V : Fin n → ℂ}
    {A : Fin r → Set ℂ} (hd : ∀ i j, ∀ z ∈ A i, z ∈ A j → i = j) {b : List (Fin n)}
    (hb : ∀ x ∈ b, ∀ y ∈ b, ∀ i j, V x ∈ A i → V y ∈ A j → V x ∈ A j) :
    ∑ i, opt O k (part V (A i) b) ≤ opt O k ((b.map V : List ℂ) : Multiset ℂ) := by
  have hz : ∀ i, (∀ x ∈ b, V x ∉ A i) → opt O k (part V (A i) b) = 0 := fun i h => by
    rw [part_eq_zero h, (opt_adm O hk).zero]
  by_cases h : ∃ i, ∃ x ∈ b, V x ∈ A i
  · obtain ⟨i, x, hx, hxi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact (opt_adm O hk).mono _ _ (part_le V (A i) b)
    · intro j _ hj
      exact hz j fun y hy hyj => hj (hd j i (V x) (hb x hx y hy i j hxi hyj) hxi)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => hz i (h i)]
    exact opt_nonneg _ _ _

/-- Growth bound for the parts of one block. -/
theorem opt_part_le {C : ℝ} (hC : 0 < C) {O : ℂ} {k M : ℕ} (hk : 1 ≤ k)
    (hg : Growth C k (opt O k)) {n : ℕ} {V : Fin n → ℂ} (hV : ∀ i, ‖V i‖ ≤ 2)
    (A : Set ℂ) {b : List (Fin n)} (hb : b.length ≤ M * k) :
    opt O k (part V A b) ≤ C * (√((M : ℝ) * k) + M + 1) := by
  have hc : (part V A b).card ≤ M * k := by
    refine (Multiset.card_le_card (part_le V A b)).trans ?_
    simpa using hb
  have hc' : ((part V A b).card : ℝ) ≤ (M : ℝ) * k := by exact_mod_cast hc
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (hg _ fun z hz => ?_).trans ?_
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 (Multiset.mem_of_le (part_le V A b) hz))
    exact (hV x).trans (by norm_num)
  · have h1 := Real.sqrt_le_sqrt hc'
    have h2 : ((part V A b).card : ℝ) / k ≤ M := (div_le_iff₀ hk').2 hc'
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le

theorem sum_map_add_ite {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ) (E : ℝ)
    (L : List α) : (L.map fun b => f b + if p b then E else 0).sum
      = (L.map f).sum + (L.countP fun b => decide (p b)) * E := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.map_cons, List.sum_cons]
    by_cases h : p b <;> simp [h] <;> ring

end SweepAux

open SweepAux

theorem angular_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    IsAngular {z : ℂ | 0 < a * z.re + b * z.im} := by
  refine ⟨by simp, fun z hz s hs => ?_, ?_⟩
  · have := mul_pos hs hz
    simp only [Set.mem_ofPred_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linarith
  · obtain ⟨c, hc⟩ := exists_zeros h
    refine ⟨c, fun θ θ' h0 h1 h0' h1' hs => ?_⟩
    simp only [Set.mem_ofPred_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact (sign_const (f := fun θ => a * Real.cos θ + b * Real.sin θ) (by fun_prop) hc
      h0 h1 h0' h1' hs).1

theorem angular_nonneg {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    IsAngular {z : ℂ | z ≠ 0 ∧ 0 ≤ a * z.re + b * z.im} := by
  refine ⟨by simp, fun z hz s hs => ⟨?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hs.ne') hz.1
  · have := mul_nonneg hs.le hz.2
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linarith
  · obtain ⟨c, hc⟩ := exists_zeros h
    refine ⟨c, fun θ θ' h0 h1 h0' h1' hs => ?_⟩
    simp only [Set.mem_ofPred_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ne_eq, Complex.exp_ne_zero, not_false_eq_true, true_and]
    exact (sign_const (f := fun θ => a * Real.cos θ + b * Real.sin θ) (by fun_prop) hc
      h0 h1 h0' h1' hs).2

theorem IsAngular.inter {K L : Set ℂ} (hK : IsAngular K) (hL : IsAngular L) :
    IsAngular (K ∩ L) := by
  classical
  refine ⟨fun h => hK.zero_notMem h.1,
    fun z hz s hs => ⟨hK.smul_mem z hz.1 s hs, hL.smul_mem z hz.2 s hs⟩, ?_⟩
  obtain ⟨c, hc⟩ := hK.finite_cuts
  obtain ⟨d, hd⟩ := hL.finite_cuts
  refine ⟨c ∪ d, fun θ θ' h0 h1 h0' h1' h => ?_⟩
  exact and_congr (hc θ θ' h0 h1 h0' h1' fun x hx => h x (Finset.mem_union_left _ hx))
    (hd θ θ' h0 h1 h0' h1' fun x hx => h x (Finset.mem_union_right _ hx))

theorem IsAngular.compl {K : Set ℂ} (hK : IsAngular K) : IsAngular {z | z ≠ 0 ∧ z ∉ K} := by
  refine ⟨fun h => h.1 rfl, fun z hz s hs => ⟨?_, fun h => hz.2 ?_⟩, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hs.ne') hz.1
  · have h2 := hK.smul_mem _ h s⁻¹ (inv_pos.2 hs)
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rwa [Complex.ofReal_inv, inv_mul_cancel_left₀ hs'] at h2
  · obtain ⟨c, hc⟩ := hK.finite_cuts
    refine ⟨c, fun θ θ' h0 h1 h0' h1' h => ?_⟩
    exact and_congr (by simp [Complex.exp_ne_zero]) (not_congr (hc θ θ' h0 h1 h0' h1' h))

theorem sweep_lower {r : ℕ} (K : Fin r → Set ℂ) (hK : ∀ i, IsAngular (K i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ B : ℝ, 0 < B ∧ ∀ O : ℂ, ‖O‖ ≤ 2 → ∀ (k M n : ℕ) (V : Fin n → ℂ), 1 ≤ k → 1 ≤ M →
      (∀ i, ‖V i‖ ≤ 2) →
      ∑ i, opt O k (restr V {z | z - O ∈ K i}) ≤ sweepCost O k M V + B * (√((M : ℝ) * k) + M + 1) := by
  classical
  obtain ⟨C, hC, hgr, -⟩ := exists_growth
  obtain ⟨c, hc⟩ := exists_common_cuts K hK
  refine ⟨2 * c.card * (r * C) + 1, by positivity, fun O hO k M n V hk hM hV => ?_⟩
  set A : Fin r → Set ℂ := fun i => {z | z - O ∈ K i} with hA
  set E : ℝ := √((M : ℝ) * k) + M + 1 with hE
  have hE0 : 0 ≤ E := by positivity
  set f : Fin n → ℕ := fun x => idx c (polarAngle O (V x)) with hf
  let p : List (Fin n) → Prop := fun b => ∃ x ∈ b, ∃ y ∈ b, f x < f y
  have hne : ∀ i, ∀ z ∈ A i, z ≠ O := by
    rintro i z hz rfl
    exact (hK i).zero_notMem (by simpa [hA] using hz)
  have hdA : ∀ i j, ∀ z ∈ A i, z ∈ A j → i = j := fun i j z hi hj => by
    by_contra hij
    exact Set.disjoint_left.1 (hd hij) hi hj
  -- one block
  have hblock : ∀ b ∈ sweepBlocks O k M V, ∑ i, opt O k (part V (A i) b)
      ≤ opt O k ((b.map V : List ℂ) : Multiset ℂ) + if p b then r * C * E else 0 := by
    intro b hb
    by_cases hp : p b
    · have hlen : b.length ≤ M * k :=
        length_le_of_mem_toChunks (Nat.mul_pos hM hk) _ b hb
      have h1 : ∑ i, opt O k (part V (A i) b) ≤ ∑ _i : Fin r, C * E :=
        Finset.sum_le_sum fun i _ =>
          opt_part_le hC hk (hgr k hk O (hO.trans (by norm_num))) hV (A i) hlen
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rw [ite_eq_left hp]
      have := opt_nonneg O k ((b.map V : List ℂ) : Multiset ℂ)
      linarith
    · rw [ite_eq_right hp, add_zero]
      refine sum_part_le_of_const hk hdA fun x hx y hy i j hi hj => ?_
      have hxy : f x = f y := by
        by_contra hxy
        rcases lt_or_gt_of_ne hxy with h | h
        · exact hp ⟨x, hx, y, hy, h⟩
        · exact hp ⟨y, hy, x, hx, h⟩
      exact (hc O (V x) (V y) j (hne i _ hi) (hne j _ hj) hxy).2 hj
  -- the number of exceptional blocks
  have hcount : (sweepBlocks O k M V).countP (fun b => decide (p b)) ≤ 2 * c.card := by
    have h := count_nonconstant f (2 * c.card) (p := p) (fun _ => Iff.rfl) (sweepBlocks O k M V) 0 (Nat.zero_le _)
      (by
        rw [sweepBlocks_flatten]
        exact (sweepOrder_pairwise O V).imp fun h => idx_mono c h)
      fun a _ => ⟨Nat.zero_le _, idx_le c _⟩
    simpa using h
  have hcount' : ((sweepBlocks O k M V).countP (fun b => decide (p b)) : ℝ) ≤ 2 * c.card := by
    exact_mod_cast hcount
  calc ∑ i, opt O k (restr V (A i))
      ≤ ∑ i, ((sweepBlocks O k M V).map fun b => opt O k (part V (A i) b)).sum := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := adm_flatten_le (opt_adm O hk) (part V (A i)) (part_nil V _) (part_append V _)
          (sweepBlocks O k M V)
        have he : restr V (A i) = part V (A i) (sweepBlocks O k M V).flatten := by
          rw [restr, customers_eq O k M V, part]
        rwa [he]
    _ = ((sweepBlocks O k M V).map fun b => ∑ i, opt O k (part V (A i) b)).sum := by
        generalize sweepBlocks O k M V = L
        induction L with
        | nil => simp
        | cons b L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    _ ≤ ((sweepBlocks O k M V).map fun b => opt O k ((b.map V : List ℂ) : Multiset ℂ)
          + if p b then r * C * E else 0).sum := List.sum_le_sum hblock
    _ = sweepCost O k M V
          + (sweepBlocks O k M V).countP (fun b => decide (p b)) * (r * C * E) :=
        sum_map_add_ite p _ _ _
    _ ≤ sweepCost O k M V + (2 * c.card * (r * C) + 1) * E := by
        have := mul_le_mul_of_nonneg_right hcount' (by positivity : 0 ≤ r * C * E)
        linarith

/-- Any feasible output which serves every block separately costs at least `sweepCost`. -/
theorem sweepCost_le_of_blockwise {O : ℂ} {k M n : ℕ} {V : Fin n → ℂ}
    {Rs : List (List (List ℂ))}
    (h : List.Forall₂ (fun b R => IsPlan k (b.map V : List ℂ) R) (sweepBlocks O k M V) Rs) :
    sweepCost O k M V ≤ (Rs.map (planCost O)).sum := by
  unfold sweepCost
  generalize sweepBlocks O k M V = L at h ⊢
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (opt_le_of_plan h) ih

theorem opt_le_sweepCost (O : ℂ) {k M n : ℕ} (hk : 1 ≤ k) (V : Fin n → ℂ) :
    opt O k (customers V) ≤ sweepCost O k M V := by
  rw [customers_eq O k M V]
  exact adm_flatten_le (opt_adm O hk) (fun b => ((b.map V : List ℂ) : Multiset ℂ)) (by simp)
    (fun a b => by simp) (sweepBlocks O k M V)

end AngularPartitionConjectureCounterexample
