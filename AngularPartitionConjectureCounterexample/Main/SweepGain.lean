/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Sweep
public import AngularPartitionConjectureCounterexample.Main.Gain

/-! # The sweep against the cones of a fan -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.MainAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem angular_cone {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (m m' : ℝ) :
    IsAngular {w : ℂ | flip σ τ w ∈ cn m m'} := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have h1 := angular_pos (a := σ) (b := 0) (Or.inl hσ0)
  have h2 := angular_pos (a := -(m * σ)) (b := τ) (Or.inr hτ0)
  have h3 := angular_nonneg (a := m' * σ) (b := -τ) (Or.inr (neg_ne_zero.2 hτ0))
  convert (h1.inter h2).inter h3 using 1
  ext w
  constructor
  · rintro ⟨a, b, c⟩
    simp only [flip] at a b c
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · change 0 < σ * w.re + 0 * w.im
      linarith
    · change 0 < -(m * σ) * w.re + τ * w.im
      linarith
    · rintro rfl
      simp at a
    · linarith
  · rintro ⟨⟨a, b⟩, -, c⟩
    change 0 < σ * w.re + 0 * w.im at a
    change 0 < -(m * σ) * w.re + τ * w.im at b
    change 0 ≤ m' * σ * w.re + -τ * w.im at c
    refine ⟨?_, ?_, ?_⟩ <;> simp only [flip] <;> linarith

/-- The cones of the fan, followed by the complement of their union without the origin. -/
def fanSet (F : Fan) (σ τ : ℝ) (i : Fin (F.N + 1)) : Set ℂ :=
  {w | ((i : ℕ) < F.N ∧ flip σ τ w ∈ cn (F.m i) (F.m (i + 1))) ∨
    (¬ (i : ℕ) < F.N ∧ w ≠ 0 ∧ ¬ flip σ τ w ∈ cn (1 / 4) (1 / 2))}

theorem fanSet_lt (F : Fan) (σ τ : ℝ) {i : Fin (F.N + 1)} (hi : (i : ℕ) < F.N) :
    fanSet F σ τ i = {w | flip σ τ w ∈ cn (F.m i) (F.m (i + 1))} := by
  ext w
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd hi h
  · exact fun h => Or.inl ⟨hi, h⟩

theorem fanSet_not_lt (F : Fan) (σ τ : ℝ) {i : Fin (F.N + 1)} (hi : ¬ (i : ℕ) < F.N) :
    fanSet F σ τ i = {w | w ≠ 0 ∧ w ∉ {w : ℂ | flip σ τ w ∈ cn (1 / 4) (1 / 2)}} := by
  ext w
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h hi
    · exact h
  · exact fun h => Or.inr ⟨hi, h⟩

theorem angular_fanSet (F : Fan) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (i : Fin (F.N + 1)) : IsAngular (fanSet F σ τ i) := by
  by_cases hi : (i : ℕ) < F.N
  · rw [fanSet_lt F σ τ hi]; exact angular_cone hσ hτ _ _
  · rw [fanSet_not_lt F σ τ hi]; exact (angular_cone hσ hτ _ _).compl

theorem fanSet_disjoint_aux (F : Fan) (σ τ : ℝ) {i j : Fin (F.N + 1)} (hij : i < j) :
    Disjoint (fanSet F σ τ i) (fanSet F σ τ j) := by
  rw [Set.disjoint_left]
  have hij' : (i : ℕ) < j := hij
  have hi : (i : ℕ) < F.N := by have := j.2; omega
  rintro w hwi hwj
  rw [fanSet_lt F σ τ hi] at hwi
  by_cases hj : (j : ℕ) < F.N
  · rw [fanSet_lt F σ τ hj] at hwj
    obtain ⟨a, -, b⟩ := hwi
    obtain ⟨-, c, -⟩ := hwj
    have : F.m (i + 1) ≤ F.m j := F.mono hij'
    nlinarith
  · rw [fanSet_not_lt F σ τ hj] at hwj
    exact hwj.2 (cn_mono (fan_bounds F hi.le).1 (fan_bounds F hi).2 hwi)

theorem fanSet_disjoint (F : Fan) (σ τ : ℝ) :
    Pairwise fun i j => Disjoint (fanSet F σ τ i) (fanSet F σ τ j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact fanSet_disjoint_aux F σ τ h
  · exact (fanSet_disjoint_aux F σ τ h).symm

theorem restr_of_all {n : ℕ} {V : Fin n → ℂ} {A : Set ℂ} (h : ∀ i, V i ∈ A) :
    restr V A = customers V := by
  classical
  unfold restr
  refine Multiset.filter_eq_self.2 fun z hz => ?_
  obtain ⟨i, rfl⟩ := mem_customers.1 hz
  exact h i

/-- Points at the depot cost nothing. -/
theorem opt_at_depot (O : ℂ) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (V : Fin n → ℂ) :
    opt O k (restr V {O}) ≤ 0 := by
  have h := opt_map_le (O := O) hk (S := restr V {O}) (fun _ => O) le_rfl
    fun a b _ _ => by simp
  have h1 : (restr V {O}).map (fun _ => O) = restr V {O} := by
    conv_rhs => rw [← Multiset.map_id' (restr V {O})]
    exact Multiset.map_congr rfl fun z hz => (mem_restr hz).1.symm
  rwa [h1, zero_mul] at h

theorem opt_split (O : ℂ) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (V : Fin n → ℂ) (G : Set ℂ) :
    opt O k (customers V) ≤ opt O k (restr V {z | z - O ∈ G})
      + opt O k (restr V {z | z - O ∈ {w : ℂ | w ≠ 0 ∧ w ∉ G}}) := by
  have hA := opt_adm O hk
  have h0 : customers V = restr V Set.univ :=
    (restr_of_all fun _ => Set.mem_univ _).symm
  have h1 : restr V Set.univ ≤ restr V {z | z - O ∈ G} + restr V {z | z - O ∉ G} :=
    restr_le_add fun i _ => em (V i - O ∈ G)
  have h2 : restr V {z | z - O ∉ G}
      ≤ restr V {z | z - O ∈ {w : ℂ | w ≠ 0 ∧ w ∉ G}} + restr V {O} := by
    refine restr_le_add fun i hi => ?_
    by_cases h : V i = O
    · exact Or.inr h
    · exact Or.inl ⟨sub_ne_zero.2 h, hi⟩
  have h3 := (hA.mono _ _ h1).trans (hA.subadd _ _)
  have h4 := (hA.mono _ _ h2).trans (hA.subadd _ _)
  rw [h0]
  linarith [opt_at_depot O hk V]

/-- The excess of the sweep is at least the loss of the fan, up to a small error. -/
theorem sweep_gain (F : Fan) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ B : ℝ, 0 < B ∧ ∀ O : ℂ, ‖O‖ ≤ 2 → ∀ (k M n : ℕ) (V : Fin n → ℂ), 1 ≤ k → 1 ≤ M →
      (∀ i, ‖V i‖ ≤ 2) →
      (∑ i ∈ Finset.range F.N, opt O k (restr V (gset σ τ O (F.m i) (F.m (i + 1)))))
        - opt O k (restr V (gset σ τ O (1 / 4) (1 / 2))) - B * (√((M : ℝ) * k) + M + 1)
      ≤ sweepCost O k M V - opt O k (customers V) := by
  obtain ⟨B, hB, h⟩ := sweep_lower (fanSet F σ τ) (angular_fanSet F hσ hτ) (fanSet_disjoint F σ τ)
  refine ⟨B, hB, fun O hO k M n V hk hM hV => ?_⟩
  have h1 := h O hO k M n V hk hM hV
  have h2 := opt_split O hk V {w : ℂ | flip σ τ w ∈ cn (1 / 4) (1 / 2)}
  have h3 : ∀ i : Fin F.N, fanSet F σ τ (Fin.castSucc i)
      = {w | flip σ τ w ∈ cn (F.m i) (F.m (i + 1))} := fun i => fanSet_lt F σ τ i.2
  have h4 := fanSet_not_lt F σ τ (i := Fin.last F.N) (by simp)
  rw [Fin.sum_univ_castSucc] at h1
  simp only [h3, h4] at h1
  rw [Finset.sum_range]
  have h5 : ∀ m m' : ℝ, {z : ℂ | z - O ∈ {w : ℂ | flip σ τ w ∈ cn m m'}} = gset σ τ O m m' :=
    fun _ _ => rfl
  simp only [h5] at h1 h2
  linarith

end AngularPartitionConjectureCounterexample.MainAux
