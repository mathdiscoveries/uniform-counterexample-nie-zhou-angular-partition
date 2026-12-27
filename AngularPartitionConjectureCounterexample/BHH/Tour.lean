/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Cost

/-! # Tours: change of depot, gluing, and the nearest neighbour lower bound -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.BHHAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem pathLen_nonneg (l : List ℂ) : ∀ a b : ℂ, 0 ≤ pathLen a l b := by
  induction l with
  | nil => intro a b; exact dist_nonneg
  | cons x l ih => intro a b; exact add_nonneg dist_nonneg (ih x b)

theorem pathLen_le (l : List ℂ) : ∀ a a' b b' : ℂ,
    pathLen a l b ≤ dist a a' + pathLen a' l b' + dist b' b := by
  induction l with
  | nil =>
    intro a a' b b'
    exact dist_triangle4 a a' b' b
  | cons x l ih =>
    intro a a' b b'
    have h := ih x x b b'
    have h2 := dist_triangle a a' x
    simp only [pathLen, dist_self] at *
    linarith

theorem tour_le {O : ℂ} {S : Multiset ℂ} {l : List ℂ} (h : (l : Multiset ℂ) = S) :
    tour O S ≤ routeLen O l :=
  csInf_le ⟨0, by rintro _ ⟨l, -, rfl⟩; exact pathLen_nonneg _ _ _⟩ ⟨l, h, rfl⟩

theorem le_tour {O : ℂ} {S : Multiset ℂ} {c : ℝ}
    (h : ∀ l : List ℂ, (l : Multiset ℂ) = S → c ≤ routeLen O l) : c ≤ tour O S := by
  refine le_csInf ⟨_, S.toList, S.coe_toList, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem tour_nonneg (O : ℂ) (S : Multiset ℂ) : 0 ≤ tour O S :=
  le_tour fun _ _ => pathLen_nonneg _ _ _

theorem tour_depot_le (O O' : ℂ) (S : Multiset ℂ) :
    tour O S ≤ tour O' S + 2 * dist O O' := by
  rw [← sub_le_iff_le_add]
  refine le_tour fun l hl => ?_
  have h1 := tour_le (O := O) hl
  have h2 := pathLen_le l O O' O O'
  rw [dist_comm O' O] at h2
  unfold routeLen at *
  linarith

theorem abs_tour_sub_le (O O' : ℂ) (S : Multiset ℂ) :
    |tour O S - tour O' S| ≤ 2 * dist O O' := by
  have h1 := tour_depot_le O O' S
  have h2 := tour_depot_le O' O S
  rw [dist_comm O' O] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Tours anchored along a path of step at most `d` are joined at cost `2 d` each. -/
theorem tour_sum_le (d : ℝ) (M : ℕ) : ∀ (p : ℕ → ℂ) (S : ℕ → Multiset ℂ),
    (∀ i, dist (p i) (p (i + 1)) ≤ d) →
    tour (p 0) (∑ i ∈ Finset.range M, S i) ≤
      ∑ i ∈ Finset.range M, tour (p i) (S i) + 2 * d * M := by
  induction M with
  | zero => intro p S _; simp [(tour_adm (p 0)).zero]
  | succ M ih =>
    intro p S hp
    have h1 := ih (fun i => p (i + 1)) (fun i => S (i + 1)) fun i => hp (i + 1)
    have h2 := tour_depot_le (p 0) (p 1) (∑ i ∈ Finset.range M, S (i + 1))
    have h3 := (tour_adm (p 0)).subadd (S 0) (∑ i ∈ Finset.range M, S (i + 1))
    have h4 := hp 0
    rw [Finset.sum_range_succ', Finset.sum_range_succ', add_comm (∑ i ∈ Finset.range M, S (i + 1))]
    push_cast
    simp only [zero_add] at *
    linarith

/-- Number of entries of `S` within distance `r` of `a`. -/
noncomputable def near (r : ℝ) (a : ℂ) (S : Multiset ℂ) : ℝ :=
  (S.map fun x => if dist a x ≤ r then (1 : ℝ) else 0).sum

/-- Number of ordered pairs of entries within distance `r`. -/
noncomputable def pairs (r : ℝ) (S : Multiset ℂ) : ℝ := (S.map fun x => near r x S).sum

theorem near_cons (r : ℝ) (a x : ℂ) (S : Multiset ℂ) :
    near r a (x ::ₘ S) = (if dist a x ≤ r then (1 : ℝ) else 0) + near r a S := by
  simp [near]

theorem pairs_cons {r : ℝ} (hr : 0 ≤ r) (x : ℂ) (S : Multiset ℂ) :
    pairs r (x ::ₘ S) = 1 + 2 * near r x S + pairs r S := by
  have h : (S.map fun y => near r y (x ::ₘ S)).sum = near r x S + pairs r S := by
    simp only [near_cons, Multiset.sum_map_add]
    congr 1
    simp [near, dist_comm]
  rw [pairs, Multiset.map_cons, Multiset.sum_cons, h, near_cons]
  simp [hr]
  ring

theorem pathLen_ge {r : ℝ} (hr : 0 ≤ r) (l : List ℂ) : ∀ a b : ℂ,
    r * (1 + l.length - near r a l - (if dist a b ≤ r then (1 : ℝ) else 0)
      - (pairs r l - l.length) / 2 - near r b l) ≤ pathLen a l b := by
  induction l with
  | nil =>
    intro a b
    simp only [near, pairs, pathLen, Multiset.coe_nil, Multiset.map_zero, Multiset.sum_zero,
      List.length_nil]
    split_ifs with h
    · simp
    · push Not at h; simpa using h.le
  | cons x l ih =>
    intro a b
    have h0 : 0 ≤ dist a x := dist_nonneg
    have h1 := ih x b
    rw [← Multiset.cons_coe, pairs_cons hr, near_cons, near_cons, pathLen, List.length_cons,
      dist_comm b x]
    have h2 : r * (1 - (if dist a x ≤ r then (1 : ℝ) else 0)) ≤ dist a x := by
      split_ifs with h
      · simp
      · push Not at h; simpa using h.le
    have h3 : 0 ≤ r * (if dist a b ≤ r then (1 : ℝ) else 0) := by
      split_ifs <;> simp [hr]
    have h4 : 0 ≤ r * near r a l := mul_nonneg hr
      (Multiset.sum_nonneg (by simp only [Multiset.mem_map]; rintro _ ⟨y, -, rfl⟩; positivity))
    push_cast
    linarith

theorem tour_ge {r : ℝ} (hr : 0 ≤ r) (S : Multiset ℂ) :
    r * (S.card - (pairs r S - S.card) / 2 - 2 * near r 0 S) ≤ tour 0 S := by
  refine le_tour fun l hl => ?_
  have h := pathLen_ge hr l 0 0
  subst hl
  simp only [dist_self, hr, ite_true] at h
  unfold routeLen
  rw [Multiset.coe_card]
  linarith

theorem tour_smul_adm {s : ℝ} (hs : 0 ≤ s) (c : ℂ) : Adm fun S => s * tour c S where
  zero := by simp [(tour_adm c).zero]
  mono S T h := mul_le_mul_of_nonneg_left ((tour_adm c).mono S T h) hs
  subadd S T := by
    have := mul_le_mul_of_nonneg_left ((tour_adm c).subadd S T) hs
    linarith
  cont n := continuous_const.mul ((tour_adm c).cont n)

theorem card_adm : Adm fun S => (S.card : ℝ) where
  zero := by simp
  mono S T h := by exact_mod_cast Multiset.card_le_card h
  subadd S T := by simp
  cont n := by simpa [customers] using continuous_const

/-- A form of the growth bound without capacity. -/
theorem exists_tour_growth : ∃ K : ℝ, 0 < K ∧ ∀ S : Multiset ℂ, (∀ z ∈ S, ‖z‖ ≤ 4) →
    tour 0 S ≤ K * (√(S.card : ℝ) + 1) := by
  obtain ⟨K, hK, -, h⟩ := exists_growth
  refine ⟨K, hK, fun S hS => ?_⟩
  have h1 : Tendsto (fun k : ℕ => K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1)) atTop
      (𝓝 (K * (√(S.card : ℝ) + 0 + 1))) :=
    ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).add
      tendsto_const_nhds).const_mul _
  rw [add_zero] at h1
  exact ge_of_tendsto h1 (eventually_atTop.2 ⟨1, fun k hk => h k hk S hS⟩)

end AngularPartitionConjectureCounterexample.BHHAux
