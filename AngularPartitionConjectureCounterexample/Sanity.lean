/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Results
public import AngularPartitionConjectureCounterexample.Sweep.Chunks
public import AngularPartitionConjectureCounterexample.TransferLemma

/-! # Checks of the definitions and satisfiability of the hypotheses -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology

/-- Every customer multiset has a feasible plan when `k ≥ 1`. -/
theorem sanity_exists_plan {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) : ∃ R, IsPlan k S R := by
  refine ⟨S.toList.map fun x => [x], ?_, ?_⟩
  · intro r hr
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    simpa using hk
  · have : (S.toList.map fun x => [x]).flatten = S.toList := by
      induction S.toList with
      | nil => rfl
      | cons a l ih => simpa using ih
    rw [this, Multiset.coe_toList]

/-- The empty customer set costs nothing. -/
theorem sanity_opt_zero (O : ℂ) (k : ℕ) : opt O k 0 = 0 := by
  refine le_antisymm ?_ (opt_nonneg O k 0)
  have : IsPlan k 0 [] := ⟨by simp, by simp⟩
  simpa [planCost] using opt_le_of_plan (O := O) this

theorem sanity_pathLen_nonneg (a : ℂ) (l : List ℂ) (b : ℂ) : 0 ≤ pathLen a l b := by
  induction l generalizing a with
  | nil => exact dist_nonneg
  | cons x l ih => exact add_nonneg dist_nonneg (ih x)

theorem sanity_dist_le_pathLen (a : ℂ) (l : List ℂ) (b : ℂ) : dist a b ≤ pathLen a l b := by
  induction l generalizing a with
  | nil => exact le_refl _
  | cons x l ih =>
    change _ ≤ dist a x + pathLen x l b
    linarith [ih x, dist_triangle a x b]

theorem sanity_through (a x : ℂ) (l : List ℂ) (b : ℂ) (hx : x ∈ l) :
    dist a x + dist x b ≤ pathLen a l b := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    change _ ≤ dist a y + pathLen y l b
    rcases List.mem_cons.mp hx with rfl | h
    · linarith [sanity_dist_le_pathLen x l b]
    · linarith [ih y h, dist_triangle a y x]

theorem sanity_round_trip (O x : ℂ) (r : List ℂ) (hx : x ∈ r) :
    2 * dist O x ≤ routeLen O r := by
  have := sanity_through O x r O hx
  rw [dist_comm x O] at this
  unfold routeLen
  linarith

/-- One customer costs a round trip. -/
theorem sanity_opt_singleton (O x : ℂ) {k : ℕ} (hk : 1 ≤ k) : opt O k {x} = 2 * dist O x := by
  apply le_antisymm
  · have h : IsPlan k ({x} : Multiset ℂ) [[x]] := ⟨by simpa using hk, by simp⟩
    refine (opt_le_of_plan (O := O) h).trans (le_of_eq ?_)
    simp [planCost, routeLen, pathLen, dist_comm x O]
    ring
  · unfold opt
    refine le_csInf ?_ ?_
    · obtain ⟨R, hR⟩ := sanity_exists_plan hk {x}
      exact ⟨_, R, hR, rfl⟩
    · rintro c ⟨R, ⟨-, hR⟩, rfl⟩
      have hx : x ∈ R.flatten := by
        rw [← Multiset.mem_coe, hR]; exact Multiset.mem_singleton_self x
      obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hx
      have h1 : routeLen O r ≤ planCost O R := by
        refine List.single_le_sum ?_ _ (List.mem_map_of_mem hr)
        intro y hy
        obtain ⟨r', -, rfl⟩ := List.mem_map.mp hy
        exact sanity_pathLen_nonneg _ _ _
      exact (sanity_round_trip O x r hxr).trans h1

/-- The customers of a labelled sample are counted with multiplicity. -/
theorem sanity_customers_card {n : ℕ} (V : Fin n → ℂ) : (customers V).card = n := by
  simp [customers]

/-- The blocks together contain every label exactly once. -/
theorem sanity_blocks_perm (O : ℂ) (k M : ℕ) {n : ℕ} (V : Fin n → ℂ) :
    (sweepBlocks O k M V).flatten.Perm (List.finRange n) := by
  classical
  unfold sweepBlocks sweepOrder
  rw [SweepAux.toChunks_flatten]
  exact List.perm_insertionSort _ _

/-- Every block has at most `M * k` customers. -/
theorem sanity_blocks_length (O : ℂ) {k M : ℕ} (h : 0 < M * k) {n : ℕ} (V : Fin n → ℂ) :
    ∀ b ∈ sweepBlocks O k M V, b.length ≤ M * k := by
  intro b hb
  exact SweepAux.length_le_of_mem_toChunks h _ b hb

/-- The angle at the depot itself is zero. -/
theorem sanity_polarAngle_self (O : ℂ) : polarAngle O O = 0 := by
  unfold polarAngle
  rw [sub_self, Complex.arg_zero]
  exact (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨le_refl _, by simpa using Real.two_pi_pos⟩

/-- Angles lie in `[0, 2π)`. -/
theorem sanity_polarAngle_mem (O x : ℂ) : polarAngle O x ∈ Set.Ico 0 (2 * Real.pi) := by
  simpa [polarAngle] using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (x - O))

/-- The sample law is a probability measure. -/
theorem sanity_sampleLaw (n : ℕ) : sampleLaw n Set.univ = 1 := by
  have := isProbabilityMeasure_sampleLaw n
  exact measure_univ

/-- For every `ρ > 0` the neighbourhood contains depots outside the closed square. -/
theorem nieZhouConjecture_fails_near_unitSquare_witness {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ O : ℂ, 0 < Metric.infDist O unitSquare ∧ Metric.infDist O unitSquare ≤ ρ := by
  have h0 : (0 : ℂ) ∈ unitSquare := by simp [unitSquare]
  refine ⟨((-ρ : ℝ) : ℂ), ?_, ?_⟩
  · refine lt_of_lt_of_le hρ ((Metric.le_infDist ⟨0, h0⟩).mpr fun y hy => ?_)
    have h1 := Complex.abs_re_le_norm (((-ρ : ℝ) : ℂ) - y)
    rw [dist_eq_norm]
    refine le_trans ?_ h1
    rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm]
    have := hy.1.1
    rw [abs_of_nonneg (by linarith)]
    linarith
  · refine (Metric.infDist_le_dist_of_mem h0).trans (le_of_eq ?_)
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hρ]

/-- The hypotheses of the uniform loss theorem are satisfiable for every `ρ > 0`, with a depot
outside the square. -/
theorem uniform_gap_near_unitSquare_witness {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ O : ℂ, O ∉ unitSquare ∧ Metric.infDist O unitSquare ≤ ρ ∧
      ∃ M : ℕ → ℕ, (∀ k, 1 ≤ M k) ∧ Tendsto (fun k => (M k : ℝ) / k) atTop (𝓝 0) := by
  obtain ⟨O, h1, h2⟩ := nieZhouConjecture_fails_near_unitSquare_witness hρ
  refine ⟨O, fun h => ?_, h2, fun _ => 1, fun _ => le_refl _, ?_⟩
  · rw [Metric.infDist_zero_of_mem h] at h1
    exact lt_irrefl _ h1
  · simpa using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Feasible blockwise outputs exist, so the second compared theorem is not vacuous. -/
theorem uniform_gap_feasible_outputs_witness (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (M : ℕ) {n : ℕ}
    (V : Fin n → ℂ) :
    ∃ Rs : List (List (List ℂ)),
      List.Forall₂ (fun b R => IsPlan k (b.map V : List ℂ) R) (sweepBlocks O k M V) Rs := by
  induction sweepBlocks O k M V with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons b l ih =>
    obtain ⟨Rs, h⟩ := ih
    obtain ⟨R, hR⟩ := sanity_exists_plan hk (b.map V : List ℂ)
    exact ⟨R :: Rs, List.Forall₂.cons hR h⟩

/-- A route with two customers is not feasible at capacity one. -/
theorem sanity_not_isPlan_capacity (x y : ℂ) : ¬ IsPlan 1 ({x, y} : Multiset ℂ) [[x, y]] := by
  intro h
  have := h.1 [x, y] (by simp)
  simp at this

/-- A plan may not leave out a customer. -/
theorem sanity_not_isPlan_missing (k : ℕ) (x : ℂ) : ¬ IsPlan k ({x} : Multiset ℂ) [] := by
  intro h
  have := congrArg Multiset.card h.2
  simp at this

/-- A plan may not serve a customer twice. -/
theorem sanity_not_isPlan_twice (k : ℕ) (x : ℂ) : ¬ IsPlan k ({x} : Multiset ℂ) [[x], [x]] := by
  intro h
  have := congrArg Multiset.card h.2
  simp at this

/-- A customer away from the depot has positive cost. -/
theorem sanity_opt_singleton_ne_zero {O x : ℂ} (h : O ≠ x) {k : ℕ} (hk : 1 ≤ k) :
    opt O k {x} ≠ 0 := by
  rw [sanity_opt_singleton O x hk]
  have := dist_pos.mpr h
  positivity

/-- The point `2` is outside the unit square. -/
theorem sanity_two_notMem_unitSquare : (2 : ℂ) ∉ unitSquare := by
  intro h
  have := h.1.2
  norm_num at this

/-- Ties in angle are broken by label: the larger label does not come first. -/
theorem sanity_not_sweepLE_tie (O : ℂ) {n : ℕ} (V : Fin n → ℂ) {i j : Fin n}
    (h : polarAngle O (V i) = polarAngle O (V j)) (hij : j < i) : ¬ SweepLE O V i j := by
  rintro (h' | h')
  · exact absurd h (ne_of_lt h')
  · exact absurd h'.2 (not_le.mpr hij)

/-- A detour is counted: going from `0` to `1` through `2` is not the direct
distance. -/
theorem sanity_pathLen_detour_ne : pathLen 0 [2] 1 ≠ dist (0 : ℂ) 1 := by
  have h : dist (2 : ℂ) 1 = 1 := by rw [dist_eq_norm]; norm_num
  simp only [pathLen, h, dist_zero_left]
  norm_num

/-- The route to one customer away from the depot has nonzero length. -/
theorem sanity_routeLen_singleton_ne_zero {O x : ℂ} (h : O ≠ x) : routeLen O [x] ≠ 0 := by
  have h1 := sanity_round_trip O x [x] (by simp)
  have h2 := dist_pos.mpr h
  intro h0
  linarith

/-- Costs of plans add up over concatenation. -/
theorem sanity_planCost_append (O : ℂ) (R R' : List (List ℂ)) :
    planCost O (R ++ R') = planCost O R + planCost O R' := by
  simp [planCost]

/-- Serving two customers at the same place on separate routes does not cost the same as
serving them together. -/
theorem sanity_planCost_split_ne {O x : ℂ} (h : O ≠ x) :
    planCost O [[x], [x]] ≠ planCost O [[x, x]] := by
  have h2 := dist_pos.mpr h
  simp only [planCost, routeLen, pathLen, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, dist_self, dist_comm x O]
  intro h0
  linarith

/-- Two customers at the same place are two customers. -/
theorem sanity_customers_ne_singleton (x : ℂ) : customers (fun _ : Fin 2 => x) ≠ {x} := by
  intro h
  have := congrArg Multiset.card h
  rw [sanity_customers_card, Multiset.card_singleton] at this
  omega

/-- The negative real direction does not have angle zero. -/
theorem sanity_polarAngle_neg_one_ne_zero : polarAngle 0 (-1) ≠ 0 := by
  have h : polarAngle 0 (-1) = Real.pi := by
    unfold polarAngle
    rw [sub_zero, Complex.arg_neg_one]
    exact (toIcoMod_eq_self Real.two_pi_pos).mpr
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  rw [h]
  exact Real.pi_ne_zero

/-- Any two labels are comparable in the sweep order. -/
theorem sanity_sweepLE_total (O : ℂ) {n : ℕ} (V : Fin n → ℂ) (i j : Fin n) :
    SweepLE O V i j ∨ SweepLE O V j i := by
  unfold SweepLE
  rcases lt_trichotomy (polarAngle O (V i)) (polarAngle O (V j)) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total i j with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- The sweep visits the labels by nondecreasing polar angle. -/
theorem sanity_sweepOrder_sorted (O : ℂ) {n : ℕ} (V : Fin n → ℂ) :
    (sweepOrder O V).Pairwise fun i j => polarAngle O (V i) ≤ polarAngle O (V j) :=
  SweepAux.sweepOrder_pairwise O V

/-- The sweep does not keep the label order when the second label has the smaller angle. -/
theorem sanity_sweepOrder_ne (O : ℂ) (V : Fin 2 → ℂ)
    (h : polarAngle O (V 1) < polarAngle O (V 0)) : sweepOrder O V ≠ [0, 1] := by
  intro h0
  have h1 := SweepAux.sweepOrder_pairwise O V
  rw [h0] at h1
  have h2 := (List.pairwise_cons.mp h1).1 1 (by simp)
  linarith

/-- A nonempty sample has at least one block. -/
theorem sanity_sweepBlocks_ne_nil (O : ℂ) (k M : ℕ) {n : ℕ} (hn : 1 ≤ n) (V : Fin n → ℂ) :
    sweepBlocks O k M V ≠ [] := by
  intro h
  have h1 := (sanity_blocks_perm O k M V).length_eq
  rw [h, List.length_finRange] at h1
  simp at h1
  omega

/-- The sweep with exactly solved blocks never beats the optimum. -/
theorem sanity_opt_le_sweepCost (O : ℂ) {k M n : ℕ} (hk : 1 ≤ k) (V : Fin n → ℂ) :
    opt O k (customers V) ≤ sweepCost O k M V :=
  opt_le_sweepCost O hk V

/-- The sweep pays for a single customer away from the depot. -/
theorem sanity_sweepCost_ne_zero {O x : ℂ} (h : O ≠ x) {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    sweepCost O k M (fun _ : Fin 1 => x) ≠ 0 := by
  have h1 := opt_le_sweepCost O (M := M) hk (fun _ : Fin 1 => x)
  have h2 : customers (fun _ : Fin 1 => x) = {x} := by simp [customers]
  rw [h2, sanity_opt_singleton O x hk] at h1
  have h3 := dist_pos.mpr h
  intro h0
  linarith

/-- No sampled customer lies outside the unit square with positive probability. -/
theorem sanity_not_sampleLaw_outside {n : ℕ} (i : Fin n) :
    ¬ 0 < sampleLaw n {V | V i ∉ unitSquare} := by
  have hm : MeasurableSet unitSquare := by
    have e : unitSquare = Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 := by
      ext z; simp [unitSquare, Complex.mem_reProdIm]
    rw [e]
    exact (measurableSet_Icc.preimage Complex.measurable_re).inter
      (measurableSet_Icc.preimage Complex.measurable_im)
  have h : ∀ᵐ V ∂(sampleLaw n), V i ∈ unitSquare :=
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem hm)
  rw [not_lt]
  exact le_of_eq (ae_iff.mp h)

/-- Only small `ε` matter in Conjecture 2: it is enough to have it for `ε ≤ 1`. -/
theorem sanity_nieZhouConjecture_iff_le_one (O : ℂ) :
    NieZhouConjecture O ↔
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ M : ℕ, 1 ≤ M ∧
        ∀ k : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ k n ∧ k n ≤ n) →
          Tendsto (fun n => sampleLaw n
            {V | sweepCost O (k n) M V ≤ (1 + ε) * opt O (k n) (customers V)}) atTop (𝓝 1) := by
  refine ⟨fun h ε h0 _ => h ε h0, fun h ε h0 => ?_⟩
  obtain ⟨M, hM, hk⟩ := h (min ε 1) (lt_min h0 one_pos) (min_le_right _ _)
  refine ⟨M, hM, fun k hkn => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hk k hkn) tendsto_const_nhds
    (fun n => measure_mono fun V hV => ?_) (fun n => ?_)
  · exact le_trans hV (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1])
      (opt_nonneg O (k n) (customers V)))
  · have := isProbabilityMeasure_sampleLaw n
    exact prob_le_one

/-- Conjecture 2 fails for the depot at a corner of the square. -/
theorem sanity_not_nieZhouConjecture_zero : ¬ NieZhouConjecture 0 := by
  obtain ⟨ρ, hρ, h⟩ := nieZhouConjecture_fails_near_unitSquare
  refine h 0 ?_
  rw [Metric.infDist_zero_of_mem (by simp [unitSquare])]
  exact hρ.le

/-- The partition of the circle into one arc. -/
noncomputable def oneArc : ArcPartition where
  J := 1
  left _ := 0
  right _ := 2 * Real.pi
  left_nonneg _ := le_rfl
  left_lt _ := Real.two_pi_pos
  left_lt_right _ := Real.two_pi_pos
  right_le _ := by simp
  existsUnique_mem θ h0 h1 := ⟨0, ⟨⟨h0, h1⟩, Or.inl ⟨h0, h1⟩⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- The partition into one arc loses nothing. -/
theorem sanity_oneArc_sectorCost (q : ℂ) (k : ℕ) {n : ℕ} (V : Fin n → ℂ) :
    oneArc.sectorCost q k V = opt q k (customers V) := by
  have h : ∀ i, oneArc.sector q i = Set.univ := fun i => by
    ext z
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (z - q))
    rw [zero_add] at h1
    simp only [Set.mem_univ, iff_true]
    exact ⟨⟨h1.1, h1.2⟩, Or.inl ⟨h1.1, h1.2⟩⟩
  have h2 : ∀ i, restr V (oneArc.sector q i) = customers V := fun i => by
    rw [h i]; simp [restr, customers]
  unfold ArcPartition.sectorCost
  simp only [h2]
  change ∑ _i : Fin 1, opt q k (customers V) = _
  simp

end AngularPartitionConjectureCounterexample
