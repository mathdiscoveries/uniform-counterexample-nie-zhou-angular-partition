/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Deterministic facts about route costs -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace CostAux

/-! ### Path lengths -/

theorem pathLen_nonneg (l : List ℂ) (a b : ℂ) : 0 ≤ pathLen a l b := by
  induction l generalizing a with
  | nil => exact dist_nonneg
  | cons x l ih => exact add_nonneg dist_nonneg (ih x)

theorem routeLen_nonneg (O : ℂ) (l : List ℂ) : 0 ≤ routeLen O l := pathLen_nonneg l O O

theorem pathLen_append (l₁ l₂ : List ℂ) (y a b : ℂ) :
    pathLen a (l₁ ++ y :: l₂) b = pathLen a l₁ y + pathLen y l₂ b := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, pathLen, ih x, add_assoc]

theorem pathLen_start (l : List ℂ) (a a' b : ℂ) :
    pathLen a l b ≤ dist a a' + pathLen a' l b := by
  cases l with
  | nil => exact dist_triangle a a' b
  | cons x l =>
    have := dist_triangle a a' x
    simp only [pathLen]
    linarith

theorem pathLen_end (l : List ℂ) (a b b' : ℂ) :
    pathLen a l b ≤ pathLen a l b' + dist b' b := by
  induction l generalizing a with
  | nil => exact dist_triangle a b' b
  | cons x l ih =>
    have := ih x
    simp only [pathLen]
    linarith

theorem pathLen_append_le (l₁ l₂ : List ℂ) (a b c : ℂ) :
    pathLen a (l₁ ++ l₂) b ≤ pathLen a l₁ c + pathLen c l₂ b := by
  induction l₁ generalizing a with
  | nil => exact pathLen_start l₂ a c b
  | cons x l ih =>
    have := ih x
    simp only [List.cons_append, pathLen]
    linarith

theorem pathLen_delete (l₁ l₂ : List ℂ) (x a b : ℂ) :
    pathLen a (l₁ ++ l₂) b ≤ pathLen a (l₁ ++ x :: l₂) b := by
  rw [pathLen_append]
  exact pathLen_append_le l₁ l₂ a b x

theorem pathLen_insert (l₁ l₂ : List ℂ) (x y a b : ℂ) :
    pathLen a (l₁ ++ y :: x :: l₂) b ≤ pathLen a (l₁ ++ y :: l₂) b + 2 * dist x y := by
  rw [pathLen_append, pathLen_append]
  have h := pathLen_start l₂ x y b
  have := dist_comm x y
  simp only [pathLen]
  linarith

theorem pathLen_map_le (f : ℂ → ℂ) (c : ℝ) (P : ℂ → Prop)
    (h : ∀ a b, P a → P b → dist (f a) (f b) ≤ c * dist a b) (l : List ℂ) (a b : ℂ)
    (ha : P a) (hb : P b) (hl : ∀ x ∈ l, P x) :
    pathLen (f a) (l.map f) (f b) ≤ c * pathLen a l b := by
  induction l generalizing a with
  | nil => exact h a b ha hb
  | cons x l ih =>
    have hx := hl x (by simp)
    have h1 := ih x hx fun y hy => hl y (by simp [hy])
    have h2 := h a x ha hx
    simp only [List.map_cons, pathLen]
    linarith

theorem pathLen_perturb {ι : Type*} (V W : ι → ℂ) (l : List ι) (a a' b : ℂ) :
    pathLen a (l.map V) b ≤
      dist a a' + pathLen a' (l.map W) b + 2 * (l.map fun i => dist (V i) (W i)).sum := by
  induction l generalizing a a' with
  | nil =>
    have := dist_triangle a a' b
    simp only [List.map_nil, pathLen, List.sum_nil]
    linarith
  | cons i l ih =>
    have h1 := ih (V i) (W i)
    have h2 := dist_triangle4 a a' (W i) (V i)
    have h3 := dist_comm (W i) (V i)
    simp only [List.map_cons, pathLen, List.sum_cons]
    linarith

theorem pathLen_eq_edgeSum (l : List ℂ) (a b : ℂ) : pathLen a l b = edgeSum dist a l b := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp only [pathLen, edgeSum, ih x]

/-! ### Plans -/

theorem planCost_cons (O : ℂ) (r : List ℂ) (R : List (List ℂ)) :
    planCost O (r :: R) = routeLen O r + planCost O R := by
  simp [planCost]

theorem planCost_append (O : ℂ) (R R' : List (List ℂ)) :
    planCost O (R ++ R') = planCost O R + planCost O R' := by
  simp [planCost]

theorem planCost_nonneg (O : ℂ) (R : List (List ℂ)) : 0 ≤ planCost O R := by
  induction R with
  | nil => simp [planCost]
  | cons r R ih =>
    rw [planCost_cons]
    exact add_nonneg (routeLen_nonneg O r) ih

theorem planCost_perm (O : ℂ) {R R' : List (List ℂ)} (h : R.Perm R') :
    planCost O R = planCost O R' := (h.map _).sum_eq

theorem isPlan_perm {k : ℕ} {S : Multiset ℂ} {R R' : List (List ℂ)} (h : R.Perm R')
    (hR : IsPlan k S R) : IsPlan k S R' :=
  ⟨fun r hr => hR.1 r (h.mem_iff.2 hr),
    (Multiset.coe_eq_coe.2 h.flatten.symm).trans hR.2⟩

theorem isPlan_append {k : ℕ} {S T : Multiset ℂ} {R R' : List (List ℂ)}
    (h : IsPlan k S R) (h' : IsPlan k T R') : IsPlan k (S + T) (R ++ R') := by
  refine ⟨fun r hr => ?_, ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact h.1 r hr
    · exact h'.1 r hr
  · rw [List.flatten_append, ← Multiset.coe_add, h.2, h'.2]

theorem isPlan_single {k : ℕ} (l : List ℂ) (h : l.length ≤ k) :
    IsPlan k (l : Multiset ℂ) [l] := by
  refine ⟨fun r hr => ?_, by simp⟩
  rw [List.mem_singleton.1 hr]
  exact h

theorem isPlan_mem {k : ℕ} {S : Multiset ℂ} {R : List (List ℂ)} (h : IsPlan k S R)
    {r : List ℂ} (hr : r ∈ R) {x : ℂ} (hx : x ∈ r) : x ∈ S := by
  rw [← h.2]
  exact Multiset.mem_coe.2 (List.mem_flatten.2 ⟨r, hr, hx⟩)

theorem isPlan_card {k : ℕ} {S : Multiset ℂ} {R : List (List ℂ)} (h : IsPlan k S R) :
    S.card = (R.map List.length).sum := by
  rw [← h.2, Multiset.coe_card, List.length_flatten]

theorem exists_isPlan {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) : ∃ R, IsPlan k S R := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨[], by simp [IsPlan]⟩
  | cons x S ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨[[x]] ++ R, ?_⟩
    have := isPlan_append (isPlan_single (k := k) [x] (by simpa using hk)) hR
    simpa using this

theorem bddBelow_plan (O : ℂ) (k : ℕ) (S : Multiset ℂ) :
    BddBelow {c : ℝ | ∃ R : List (List ℂ), IsPlan k S R ∧ planCost O R = c} := by
  refine ⟨0, ?_⟩
  rintro c ⟨R, -, rfl⟩
  exact planCost_nonneg O R

theorem exists_plan_lt (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, IsPlan k S R ∧ planCost O R < opt O k S + ε := by
  obtain ⟨R₀, hR₀⟩ := exists_isPlan hk S
  have hne : {c : ℝ | ∃ R : List (List ℂ), IsPlan k S R ∧ planCost O R = c}.Nonempty :=
    ⟨_, R₀, hR₀, rfl⟩
  obtain ⟨c, ⟨R, hR, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨R, hR, hc⟩

theorem le_opt (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) {c : ℝ}
    (h : ∀ R, IsPlan k S R → c ≤ planCost O R) : c ≤ opt O k S := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R, hR, hc⟩ := exists_plan_lt O hk S hε
  exact (h R hR).trans hc.le

/-- Lists over `ι` can be cut in the same way as their images. -/
theorem exists_lift_flatten {ι : Type*} (f : ι → ℂ) (R : List (List ℂ)) (l : List ι)
    (h : l.map f = R.flatten) :
    ∃ L : List (List ι), L.flatten = l ∧ L.map (List.map f) = R := by
  induction R generalizing l with
  | nil =>
    refine ⟨[], ?_, rfl⟩
    simpa using h.symm
  | cons r R ih =>
    rw [List.flatten_cons, List.map_eq_append_iff] at h
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := h
    obtain ⟨L, hL, hL'⟩ := ih l₂ h₂
    exact ⟨l₁ :: L, by simp [hL], by simp [h₁, hL']⟩

theorem planCost_perturb {ι : Type*} (O : ℂ) (V W : ι → ℂ) (L : List (List ι)) :
    planCost O (L.map (List.map V)) ≤ planCost O (L.map (List.map W)) +
      2 * (L.flatten.map fun i => dist (V i) (W i)).sum := by
  induction L with
  | nil => simp [planCost]
  | cons l L ih =>
    have h := pathLen_perturb V W l O O O
    rw [dist_self] at h
    simp only [List.map_cons, planCost_cons, List.flatten_cons, List.map_append,
      List.sum_append, routeLen]
    linarith

end CostAux

open CostAux

theorem planCost_eq_planSum (R : List (List ℂ)) : planCost 0 R = planSum dist R := by
  have h : routeLen 0 = fun r => edgeSum dist 0 r 0 :=
    funext fun r => pathLen_eq_edgeSum r 0 0
  rw [planCost, planSum, h]

theorem opt_nonneg (O : ℂ) (k : ℕ) (S : Multiset ℂ) : 0 ≤ opt O k S := by
  refine Real.sInf_nonneg ?_
  rintro c ⟨R, -, rfl⟩
  exact planCost_nonneg O R

theorem opt_le_of_plan {O : ℂ} {k : ℕ} {S : Multiset ℂ} {R : List (List ℂ)}
    (h : IsPlan k S R) : opt O k S ≤ planCost O R :=
  csInf_le (bddBelow_plan O k S) ⟨R, h, rfl⟩

theorem exists_merged_plan (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, IsPlan k S R ∧ Merged k R ∧ planCost O R < opt O k S + ε := by
  classical
  have hex : ∃ n, ∃ R, IsPlan k S R ∧ planCost O R < opt O k S + ε ∧ R.length = n := by
    obtain ⟨R, hR, hc⟩ := exists_plan_lt O hk S hε
    exact ⟨_, R, hR, hc, rfl⟩
  obtain ⟨R, hR, hc, hl⟩ := Nat.find_spec hex
  have hmin : ∀ R', IsPlan k S R' → planCost O R' < opt O k S + ε → R.length ≤ R'.length :=
    fun R' h1 h2 => hl.trans_le (Nat.find_min' hex ⟨R', h1, h2, rfl⟩)
  refine ⟨R, hR, ⟨?_, ?_⟩, hc⟩
  · rintro r hr rfl
    obtain ⟨s, t, hst⟩ := List.append_of_mem hr
    have hp : R.Perm ([] :: (s ++ t)) := hst ▸ List.perm_middle
    have h1 := isPlan_perm hp hR
    have h2 := planCost_perm O hp
    have h3 := hmin (s ++ t) ⟨fun r hr => h1.1 r (List.mem_cons_of_mem _ hr), by simpa using h1.2⟩
      (by
        rw [planCost_cons] at h2
        have := routeLen_nonneg O []
        linarith)
    have h4 := hp.length_eq
    simp only [List.length_cons] at h4
    omega
  · rw [List.pairwise_iff_forall_sublist]
    intro a b hab
    by_contra hlt
    obtain ⟨L, hL⟩ := hab.exists_perm_append
    have hp : R.Perm (a :: b :: L) := hL
    have h1 := isPlan_perm hp hR
    have h2 := planCost_perm O hp
    have h3 := hmin ((a ++ b) :: L) ⟨fun r hr => ?_, by simpa using h1.2⟩ (by
      rw [planCost_cons, planCost_cons] at h2
      rw [planCost_cons]
      have := pathLen_append_le a b O O O
      simp only [routeLen] at *
      linarith)
    · have h4 := hp.length_eq
      simp only [List.length_cons] at h4 h3
      omega
    · rcases List.mem_cons.1 hr with rfl | hr
      · rw [List.length_append]
        omega
      · exact h1.1 r (by simp [hr])

namespace CostAux

theorem sum_length_cons (k : ℕ) (a : List ℂ) (L : List (List ℂ))
    (h : ∀ b ∈ L, k < a.length + b.length) :
    (k : ℝ) * L.length ≤ L.length * a.length + ((L.map List.length).sum : ℕ) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have h4 := ih fun b hb => h b (by simp [hb])
    have h5 : (k : ℝ) ≤ a.length + b.length := by
      exact_mod_cast (h b (by simp)).le
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast at h4 ⊢
    linarith

theorem pairwise_sum (k : ℕ) (L : List (List ℂ))
    (h : L.Pairwise fun a b => k < a.length + b.length) :
    (k : ℝ) * (L.length * (L.length - 1)) ≤
      2 * ((L.length - 1) * ((L.map List.length).sum : ℕ)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    have h1 := ih h.2
    have h2 := sum_length_cons k a L h.1
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast at h1 h2 ⊢
    linarith

end CostAux

theorem Merged.length_le {k : ℕ} (hk : 1 ≤ k) {S : Multiset ℂ} {R : List (List ℂ)}
    (hR : IsPlan k S R) (hM : Merged k R) : (R.length : ℝ) ≤ 2 * (S.card : ℝ) / k + 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ 2 * (S.card : ℝ) / k := by positivity
  rcases Nat.lt_or_ge R.length 2 with h | h
  · have : (R.length : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ h
    linarith
  · have h1 := pairwise_sum k R hM.2
    rw [← isPlan_card hR] at h1
    have h2 : (2 : ℝ) ≤ R.length := by exact_mod_cast h
    have h3 : (k : ℝ) * R.length ≤ 2 * S.card := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < R.length - 1 by linarith)
      linarith
    have h4 : (R.length : ℝ) ≤ 2 * (S.card : ℝ) / k := by
      rw [le_div_iff₀ hk']
      linarith
    linarith

theorem IsPlan.card_div_le {k : ℕ} (hk : 1 ≤ k) {S : Multiset ℂ} {R : List (List ℂ)}
    (hR : IsPlan k S R) : (S.card : ℝ) / k ≤ R.length := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hk', isPlan_card hR]
  have h : (R.map List.length).sum ≤ (R.map List.length).length • k := by
    refine List.sum_le_length_nsmul _ _ fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact hR.1 r hr
  rw [List.length_map, smul_eq_mul] at h
  exact_mod_cast h

namespace CostAux

theorem opt_zero (O : ℂ) (k : ℕ) : opt O k 0 = 0 := by
  refine le_antisymm ?_ (opt_nonneg O k 0)
  have h : IsPlan k 0 [] := by simp [IsPlan]
  simpa [planCost] using opt_le_of_plan (O := O) h

theorem opt_le_cons (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (x : ℂ) (S : Multiset ℂ) :
    opt O k S ≤ opt O k (x ::ₘ S) := by
  refine le_opt O hk _ fun R hR => ?_
  have hx : x ∈ (R.flatten : Multiset ℂ) := by rw [hR.2]; simp
  obtain ⟨r, hr, hxr⟩ := List.mem_flatten.1 (Multiset.mem_coe.1 hx)
  obtain ⟨s, t, hst⟩ := List.append_of_mem hr
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hxr
  have hp : R.Perm ((u ++ x :: v) :: (s ++ t)) := hst ▸ List.perm_middle
  have h1 := isPlan_perm hp hR
  rw [planCost_perm O hp, planCost_cons]
  have h2 : IsPlan k S ((u ++ v) :: (s ++ t)) := by
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · have := h1.1 (u ++ x :: v) (by simp)
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      · exact h1.1 r (List.mem_cons_of_mem _ hr)
    · have h3 := h1.2
      have h4 : (((u ++ x :: v) :: (s ++ t)).flatten).Perm
          (x :: ((u ++ v) :: (s ++ t)).flatten) := by
        simp only [List.flatten_cons, List.append_assoc, List.cons_append]
        exact List.perm_middle
      rw [Multiset.coe_eq_coe.2 h4, ← Multiset.cons_coe] at h3
      exact (Multiset.cons_inj_right x).1 h3
  refine (opt_le_of_plan h2).trans ?_
  rw [planCost_cons]
  exact add_le_add (pathLen_delete u v x O O) le_rfl

theorem opt_mono (O : ℂ) {k : ℕ} (hk : 1 ≤ k) {S T : Multiset ℂ} (h : S ≤ T) :
    opt O k S ≤ opt O k T := by
  obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.1 h
  clear h
  induction U using Multiset.induction_on with
  | empty => simp
  | cons x U ih =>
    rw [Multiset.add_cons]
    exact ih.trans (opt_le_cons O hk x _)

theorem opt_add_le (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (S T : Multiset ℂ) :
    opt O k (S + T) ≤ opt O k S + opt O k T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R, hR, hc⟩ := exists_plan_lt O hk S (half_pos hε)
  obtain ⟨R', hR', hc'⟩ := exists_plan_lt O hk T (half_pos hε)
  have := opt_le_of_plan (O := O) (isPlan_append hR hR')
  rw [planCost_append] at this
  linarith

theorem opt_customers_le (O : ℂ) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (V W : Fin n → ℂ) :
    opt O k (customers V) ≤ opt O k (customers W) + 2 * ∑ i, dist (V i) (W i) := by
  rw [← sub_le_iff_le_add]
  refine le_opt O hk _ fun R hR => ?_
  have hp : R.flatten.Perm ((List.finRange n).map W) := by
    refine Multiset.coe_eq_coe.1 (hR.2.trans ?_)
    simp [customers, Fin.univ_def]
  have hc : Relation.Comp (· = List.map W ·) List.Perm R.flatten (List.finRange n) := by
    rw [List.eq_map_comp_perm]
    exact hp
  obtain ⟨l, hl, hln⟩ := hc
  obtain ⟨L, hL, hLR⟩ := exists_lift_flatten W R l hl.symm
  have h1 : IsPlan k (customers V) (L.map (List.map V)) := by
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      have := hR.1 (s.map W) (hLR ▸ List.mem_map_of_mem hs)
      simpa using this
    · rw [← List.map_flatten, hL, Multiset.coe_eq_coe.2 (hln.map V)]
      simp [customers, Fin.univ_def]
  have h2 := opt_le_of_plan (O := O) h1
  have h3 := planCost_perturb O V W L
  rw [hLR, hL, (hln.map _).sum_eq] at h3
  have h4 : ((List.finRange n).map fun i => dist (V i) (W i)).sum = ∑ i, dist (V i) (W i) := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [h4] at h3
  linarith

theorem opt_continuous (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Continuous fun V : Fin n → ℂ => opt O k (customers V) := by
  refine (LipschitzWith.of_le_add_mul (2 * n : NNReal) fun V W => ?_).continuous
  refine (opt_customers_le O hk V W).trans ?_
  have h : ∑ i, dist (V i) (W i) ≤ ∑ _i : Fin n, dist V W :=
    Finset.sum_le_sum fun i _ => dist_le_pi_dist V W i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast
  linarith

end CostAux

theorem opt_adm (O : ℂ) {k : ℕ} (hk : 1 ≤ k) : Adm (opt O k) where
  zero := opt_zero O k
  mono _ _ h := opt_mono O hk h
  subadd := opt_add_le O hk
  cont := opt_continuous O hk

namespace CostAux

theorem tour_le_of_list (O : ℂ) (l : List ℂ) : tour O (l : Multiset ℂ) ≤ routeLen O l := by
  refine csInf_le ⟨0, ?_⟩ ⟨l, rfl, rfl⟩
  rintro c ⟨l, -, rfl⟩
  exact routeLen_nonneg O l

theorem le_tour (O : ℂ) (S : Multiset ℂ) {c : ℝ}
    (h : ∀ l : List ℂ, (l : Multiset ℂ) = S → c ≤ routeLen O l) : c ≤ tour O S := by
  refine le_csInf ⟨_, S.toList, S.coe_toList, rfl⟩ ?_
  rintro d ⟨l, hl, rfl⟩
  exact h l hl

theorem routeLen_flatten_le (O : ℂ) (R : List (List ℂ)) :
    routeLen O R.flatten ≤ planCost O R := by
  induction R with
  | nil => simp [planCost, routeLen, pathLen]
  | cons r R ih =>
    rw [planCost_cons, List.flatten_cons]
    exact (pathLen_append_le r R.flatten O O O).trans (add_le_add le_rfl ih)

end CostAux

theorem tour_le_opt (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) :
    tour O S ≤ opt O k S := by
  refine le_opt O hk S fun R hR => ?_
  rw [← hR.2]
  exact (tour_le_of_list O _).trans (routeLen_flatten_le O R)

namespace CostAux

/-- A tour is an optimal plan for a large capacity. -/
theorem tour_eq_opt (O : ℂ) {k : ℕ} (hk : 1 ≤ k) {S : Multiset ℂ} (h : S.card ≤ k) :
    tour O S = opt O k S := by
  refine le_antisymm (tour_le_opt O hk S) (le_tour O S ?_)
  rintro l rfl
  have := opt_le_of_plan (O := O) (isPlan_single l (by simpa using h))
  simpa [planCost] using this

end CostAux

theorem tour_adm (O : ℂ) : Adm (tour O) where
  zero := by rw [tour_eq_opt O le_rfl (by simp), opt_zero]
  mono S T h := by
    have hk : 1 ≤ T.card + 1 := by omega
    rw [tour_eq_opt O hk ((Multiset.card_le_card h).trans (Nat.le_succ _)),
      tour_eq_opt O hk (Nat.le_succ _)]
    exact opt_mono O hk h
  subadd S T := by
    have hk : 1 ≤ S.card + T.card + 1 := by omega
    rw [tour_eq_opt O hk (S := S + T) (by simp), tour_eq_opt O hk (S := S) (by omega),
      tour_eq_opt O hk (S := T) (by omega)]
    exact opt_add_le O hk S T
  cont n := by
    have h : (fun V : Fin n → ℂ => tour O (customers V)) =
        fun V => opt O (n + 1) (customers V) := by
      funext V
      exact tour_eq_opt O (by omega) (by simp [customers])
    rw [h]
    exact opt_continuous O (by omega) n

theorem opt_depot_le (O O' : ℂ) {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) :
    opt O k S ≤ opt O' k S + 2 * dist O O' * (2 * (S.card : ℝ) / k + 1) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R, hR, hM, hc⟩ := exists_merged_plan O' hk S hε
  have h1 : ∀ L : List (List ℂ), planCost O L ≤ planCost O' L + 2 * dist O O' * L.length := by
    intro L
    induction L with
    | nil => simp [planCost]
    | cons r L ih =>
      have h2 := pathLen_start r O O' O
      have h3 := pathLen_end r O' O O'
      have h4 := dist_comm O O'
      simp only [planCost_cons, routeLen, List.length_cons]
      push_cast
      linarith
  have h2 := mul_le_mul_of_nonneg_left (Merged.length_le hk hR hM)
    (show 0 ≤ 2 * dist O O' by positivity)
  have h3 := opt_le_of_plan (O := O) hR
  have h4 := h1 R
  linarith

theorem opt_map_le {O : ℂ} {k : ℕ} (hk : 1 ≤ k) {S : Multiset ℂ} (f : ℂ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b : ℂ, (a = O ∨ a ∈ S) → (b = O ∨ b ∈ S) → dist (f a) (f b) ≤ c * dist a b) :
    opt (f O) k (S.map f) ≤ c * opt O k S := by
  have key : ∀ R, IsPlan k S R → opt (f O) k (S.map f) ≤ c * planCost O R := by
    intro R hR
    have h1 : IsPlan k (S.map f) (R.map (List.map f)) := by
      refine ⟨fun r hr => ?_, ?_⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
        simpa using hR.1 s hs
      · rw [← List.map_flatten, ← hR.2, Multiset.map_coe]
    refine (opt_le_of_plan h1).trans ?_
    have h2 : ∀ L : List (List ℂ), (∀ r ∈ L, ∀ x ∈ r, x ∈ S) →
        planCost (f O) (L.map (List.map f)) ≤ c * planCost O L := by
      intro L
      induction L with
      | nil => simp [planCost]
      | cons r L ih =>
        intro hL
        have h3 := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
        have h4 := pathLen_map_le f c (fun a => a = O ∨ a ∈ S) h r O O (Or.inl rfl) (Or.inl rfl)
          fun x hx => Or.inr (hL r (by simp) x hx)
        simp only [List.map_cons, planCost_cons, routeLen]
        linarith
    exact h2 R fun r hr x hx => isPlan_mem hR hr hx
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨R, hR⟩ := exists_isPlan hk S
    simpa using key R hR
  · rw [← div_le_iff₀' hc]
    refine le_opt O hk S fun R hR => ?_
    rw [div_le_iff₀' hc]
    exact key R hR

theorem tour_map_le {O : ℂ} {S : Multiset ℂ} (f : ℂ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b : ℂ, (a = O ∨ a ∈ S) → (b = O ∨ b ∈ S) → dist (f a) (f b) ≤ c * dist a b) :
    tour (f O) (S.map f) ≤ c * tour O S := by
  have hk : 1 ≤ S.card + 1 := by omega
  rw [tour_eq_opt (f O) hk (by simp), tour_eq_opt O hk (Nat.le_succ _)]
  exact opt_map_le hk f hc h

theorem opt_map_eq (O : ℂ) {k : ℕ} (hk : 1 ≤ k) (S : Multiset ℂ) (f : ℂ → ℂ) {c : ℝ} (hc : 0 < c)
    (h : ∀ a b : ℂ, dist (f a) (f b) = c * dist a b) :
    opt (f O) k (S.map f) = c * opt O k S := by
  refine le_antisymm (opt_map_le hk f hc.le fun a b _ _ => (h a b).le) ?_
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := h a b
    rw [hab, dist_self] at h1
    exact dist_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hc.ne')
  have hg : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hf
  have h2 := opt_map_le (O := f O) (S := S.map f) hk (Function.invFun f) (inv_nonneg.2 hc.le) (by
    have h3 : ∀ a, (a = f O ∨ a ∈ S.map f) → ∃ x, f x = a := by
      rintro a (rfl | ha)
      · exact ⟨O, rfl⟩
      · obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 ha
        exact ⟨x, hx⟩
    intro a b ha hb
    obtain ⟨x, rfl⟩ := h3 a ha
    obtain ⟨y, rfl⟩ := h3 b hb
    rw [hg, hg, h x y, inv_mul_cancel_left₀ hc.ne'])
  have h4 : (S.map f).map (Function.invFun f) = S := by
    rw [Multiset.map_map]
    simp [hg]
  rw [hg, h4] at h2
  have h5 := mul_le_mul_of_nonneg_left h2 hc.le
  rwa [mul_inv_cancel_left₀ hc.ne'] at h5

theorem tour_map_eq (O : ℂ) (S : Multiset ℂ) (f : ℂ → ℂ) {c : ℝ} (hc : 0 < c)
    (h : ∀ a b : ℂ, dist (f a) (f b) = c * dist a b) :
    tour (f O) (S.map f) = c * tour O S := by
  have hk : 1 ≤ S.card + 1 := by omega
  rw [tour_eq_opt (f O) hk (by simp), tour_eq_opt O hk (Nat.le_succ _)]
  exact opt_map_eq O hk S f hc h

namespace CostAux

/-- Cutting a path into pieces of `k` customers, each closed through the depot. -/
theorem opt_le_pathLen_add {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ∀ l : List ℂ, l.length ≤ n → (∀ z ∈ l, ‖z‖ ≤ r) → ∀ a : ℂ, ‖a‖ ≤ r →
      opt 0 k (l : Multiset ℂ) ≤ pathLen a l 0 + 2 * r * ((l.length : ℝ) / k + 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  induction n with
  | zero =>
    intro l hl _ a _
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    have h1 := pathLen_nonneg [] a 0
    have h2 := opt_zero 0 k
    have h3 : (0 : ℝ) ≤ 2 * r * ((([] : List ℂ).length : ℝ) / k + 1) := by positivity
    rw [Multiset.coe_nil, h2]
    linarith
  | succ n ih =>
    intro l hl hlr a ha
    rcases Nat.lt_or_ge l.length (k + 1) with h | h
    · have h1 := opt_le_of_plan (O := 0) (isPlan_single l (Nat.le_of_lt_succ h))
      have h2 := pathLen_start l 0 a 0
      have h3 : 0 ≤ 2 * r * ((l.length : ℝ) / k) := by positivity
      rw [dist_zero_left] at h2
      simp only [planCost, routeLen, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at h1
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : j < l.length := by omega
      have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
        rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
      obtain ⟨u, y, v, hu, rfl⟩ : ∃ u y v, u.length = j ∧ l = u ++ y :: v :=
        ⟨_, _, _, by rw [List.length_take]; omega, hsplit⟩
      have hy : ‖y‖ ≤ r := hlr y (by simp)
      have hlen : (u ++ y :: v).length = v.length + (j + 1) := by
        simp only [List.length_append, List.length_cons]
        omega
      have h1 := ih v (by omega) (fun z hz => hlr z (by simp [hz])) y hy
      have h2 : opt 0 (j + 1) ((u ++ [y] : List ℂ) : Multiset ℂ) ≤ routeLen 0 (u ++ [y]) := by
        have := opt_le_of_plan (O := 0) (isPlan_single (k := j + 1) (u ++ [y]) (by simp [hu]))
        simpa [planCost] using this
      have h3 : routeLen 0 (u ++ [y]) ≤ 2 * r + pathLen a u y := by
        have h4 := pathLen_start u 0 a y
        rw [dist_zero_left] at h4
        rw [routeLen, pathLen_append, pathLen, dist_zero_right]
        linarith
      have h5 := opt_add_le 0 hk ((u ++ [y] : List ℂ) : Multiset ℂ) (v : Multiset ℂ)
      have h6 : ((u ++ [y] : List ℂ) : Multiset ℂ) + (v : Multiset ℂ) =
          ((u ++ y :: v : List ℂ) : Multiset ℂ) := by
        rw [Multiset.coe_add]
        simp
      rw [h6] at h5
      have h7 : ((v.length + (j + 1) : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) =
          (v.length : ℝ) / ((j + 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_add, add_div, div_self hk'.ne']
      rw [hlen, h7, pathLen_append]
      linarith

/-! ### Growth of the tour length -/

theorem tour_insert_le (O x y : ℂ) (S : Multiset ℂ) :
    tour O (x ::ₘ y ::ₘ S) ≤ tour O (y ::ₘ S) + 2 * dist x y := by
  rw [← sub_le_iff_le_add]
  refine le_tour O _ fun l hl => ?_
  have hy : y ∈ l := by
    rw [← Multiset.mem_coe, hl]
    simp
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
  have h1 : ((u ++ y :: x :: v : List ℂ) : Multiset ℂ) = x ::ₘ y ::ₘ S := by
    rw [← hl, Multiset.cons_coe, Multiset.coe_eq_coe]
    have h2 : (u ++ y :: x :: v) = (u ++ [y]) ++ x :: v := by simp
    have h3 : x :: (u ++ y :: v) = x :: ((u ++ [y]) ++ v) := by simp
    rw [h2, h3]
    exact List.perm_middle
  rw [← h1, sub_le_iff_le_add]
  exact (tour_le_of_list O _).trans (pathLen_insert u v x y O O)

theorem floor_close {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : ⌊s⌋₊ = ⌊t⌋₊) : |s - t| ≤ 1 := by
  have h1 := Nat.floor_le hs
  have h2 := Nat.floor_le ht
  have h3 := Nat.lt_floor_add_one s
  have h4 := Nat.lt_floor_add_one t
  rw [h] at h1 h3
  rw [abs_le]
  constructor <;> linarith

/-- Index of the cell of side `9 / m` which contains `z`. -/
noncomputable def cell (m : ℕ) (z : ℂ) : ℕ × ℕ :=
  (⌊(z.re + 4) * ((m : ℝ) / 9)⌋₊, ⌊(z.im + 4) * ((m : ℝ) / 9)⌋₊)

theorem coord_floor_lt {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (h : |s| ≤ 4) :
    0 ≤ (s + 4) * ((m : ℝ) / 9) ∧ ⌊(s + 4) * ((m : ℝ) / 9)⌋₊ < m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h3 : 0 ≤ (s + 4) * ((m : ℝ) / 9) := mul_nonneg (by linarith) (by positivity)
  refine ⟨h3, (Nat.floor_lt h3).2 ?_⟩
  nlinarith

theorem dist_of_cell {m : ℕ} (hm : 1 ≤ m) {x y : ℂ} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4)
    (h : cell m x = cell m y) : dist x y * m ≤ 18 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hre := floor_close (coord_floor_lt hm ((Complex.abs_re_le_norm x).trans hx)).1
    (coord_floor_lt hm ((Complex.abs_re_le_norm y).trans hy)).1 (congrArg Prod.fst h)
  have him := floor_close (coord_floor_lt hm ((Complex.abs_im_le_norm x).trans hx)).1
    (coord_floor_lt hm ((Complex.abs_im_le_norm y).trans hy)).1 (congrArg Prod.snd h)
  have key : ∀ s t : ℝ, |(s + 4) * ((m : ℝ) / 9) - (t + 4) * ((m : ℝ) / 9)| ≤ 1 →
      |s - t| * m ≤ 9 := by
    intro s t hst
    have h1 : (s + 4) * ((m : ℝ) / 9) - (t + 4) * ((m : ℝ) / 9) = (s - t) * (m / 9) := by ring
    rw [h1, abs_mul, abs_of_pos (show (0 : ℝ) < m / 9 by positivity)] at hst
    linarith
  have h1 := key _ _ hre
  have h2 := key _ _ him
  have h3 := Complex.norm_le_abs_re_add_abs_im (x - y)
  rw [Complex.sub_re, Complex.sub_im, ← dist_eq_norm] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 hm'.le
  linarith

theorem exists_same_cell {m : ℕ} (hm : 1 ≤ m) (S : Multiset ℂ) (hS : ∀ z ∈ S, ‖z‖ ≤ 4)
    (hc : m * m < S.card) :
    ∃ (x y : ℂ) (T : Multiset ℂ), S = x ::ₘ y ::ₘ T ∧ cell m x = cell m y := by
  classical
  have h1 : ¬ (S.map (cell m)).Nodup := by
    intro hn
    have h2 : (⟨S.map (cell m), hn⟩ : Finset (ℕ × ℕ)) ⊆ Finset.range m ×ˢ Finset.range m := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 (Finset.mem_mk.1 hp)
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(coord_floor_lt hm ((Complex.abs_re_le_norm z).trans (hS z hz))).2,
        (coord_floor_lt hm ((Complex.abs_im_le_norm z).trans (hS z hz))).2⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_mk, Multiset.card_map, Finset.card_product, Finset.card_range] at h3
    omega
  rw [Multiset.nodup_iff_ne_cons_cons] at h1
  push Not at h1
  obtain ⟨p, t, hp⟩ := h1
  obtain ⟨x, hx, hxp, hx'⟩ := (Multiset.map_eq_cons _ _ _ _).2 hp
  obtain ⟨y, hy, hyp, -⟩ := (Multiset.map_eq_cons _ _ _ _).2 hx'
  exact ⟨x, y, (S.erase x).erase y, by rw [Multiset.cons_erase hy, Multiset.cons_erase hx],
    hxp.trans hyp.symm⟩

theorem exists_close_pair (n : ℕ) (S : Multiset ℂ) (hS : ∀ z ∈ S, ‖z‖ ≤ 4)
    (hc : S.card = n + 2) :
    ∃ (x y : ℂ) (T : Multiset ℂ), S = x ::ₘ y ::ₘ T ∧ dist x y * √((n + 2 : ℕ) : ℝ) ≤ 36 := by
  have hm : 1 ≤ Nat.sqrt (n + 1) := Nat.sqrt_pos.2 (Nat.succ_pos n)
  have h1 := Nat.sqrt_le (n + 1)
  have h2 := Nat.lt_succ_sqrt (n + 1)
  generalize Nat.sqrt (n + 1) = m at hm h1 h2
  obtain ⟨x, y, T, hT, hxy⟩ := exists_same_cell hm S hS (by omega)
  refine ⟨x, y, T, hT, ?_⟩
  have h3 := dist_of_cell hm (hS x (by simp [hT])) (hS y (by simp [hT])) hxy
  have h4 : √((n + 2 : ℕ) : ℝ) ≤ 2 * m := by
    rw [Real.sqrt_le_left (by positivity)]
    have h5 : n + 2 ≤ (2 * m) ^ 2 := by
      have : n + 2 ≤ (m + 1) * (m + 1) := h2
      nlinarith
    exact_mod_cast h5
  have h6 := mul_le_mul_of_nonneg_left h4 (dist_nonneg (x := x) (y := y))
  linarith

theorem sqrt_step {n : ℕ} {d : ℝ} (hd : d * √((n + 2 : ℕ) : ℝ) ≤ 36) :
    144 * √((n + 1 : ℕ) : ℝ) + 2 * d ≤ 144 * √((n + 2 : ℕ) : ℝ) := by
  have ha : √((n + 1 : ℕ) : ℝ) ^ 2 = n + 1 := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hb : √((n + 2 : ℕ) : ℝ) ^ 2 = n + 2 := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hb0 : 0 < √((n + 2 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  generalize √((n + 1 : ℕ) : ℝ) = a at *
  generalize √((n + 2 : ℕ) : ℝ) = b at *
  have h : d * b ≤ (72 * (b - a)) * b := by nlinarith [sq_nonneg (b - a)]
  have := le_of_mul_le_mul_right h hb0
  linarith

theorem tour_growth (n : ℕ) : ∀ S : Multiset ℂ, S.card = n → (∀ z ∈ S, ‖z‖ ≤ 4) →
    tour 0 S ≤ 144 * √(n : ℝ) + 8 := by
  induction n with
  | zero =>
    intro S hS _
    rw [Multiset.card_eq_zero.1 hS, (tour_adm 0).zero]
    positivity
  | succ n ih =>
    intro S hS hS4
    cases n with
    | zero =>
      obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 hS
      have h1 := tour_le_of_list 0 [x]
      have h2 := hS4 x (by simp)
      rw [routeLen, pathLen, pathLen, dist_zero_left, dist_zero_right,
        Multiset.coe_singleton] at h1
      have h3 : (0 : ℝ) ≤ 144 * √((0 + 1 : ℕ) : ℝ) := by positivity
      linarith
    | succ n =>
      obtain ⟨x, y, T, rfl, hd⟩ := exists_close_pair n S hS4 hS
      have h1 := ih (y ::ₘ T) (by simpa using hS)
        fun z hz => hS4 z (Multiset.mem_cons_of_mem hz)
      have h2 := tour_insert_le 0 x y T
      have h3 := sqrt_step hd
      have h4 : n + 1 + 1 = n + 2 := rfl
      rw [h4]
      linarith

/-- The bound `opt_le_tour_add`, used for the growth estimate. -/
theorem opt_le_tour_add_aux {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (S : Multiset ℂ)
    (hS : ∀ z ∈ S, ‖z‖ ≤ r) :
    opt 0 k S ≤ tour 0 S + 2 * r * ((S.card : ℝ) / k + 1) := by
  rw [← sub_le_iff_le_add]
  refine le_tour 0 S ?_
  rintro l rfl
  have h := opt_le_pathLen_add hk hr l.length l le_rfl (fun z hz => hS z (by simpa using hz)) 0
    (by simpa using hr)
  rw [sub_le_iff_le_add, Multiset.coe_card]
  exact h

end CostAux

theorem exists_growth : ∃ K : ℝ, 0 < K ∧ (∀ k : ℕ, 1 ≤ k → ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) ∧
    ∀ k : ℕ, 1 ≤ k → Growth K k (tour 0) := by
  refine ⟨144, by norm_num, fun k hk O hO S hS => ?_, fun k hk S hS => ?_⟩
  · have h1 := tour_growth _ S rfl hS
    have h2 := opt_le_tour_add_aux hk (by norm_num : (0 : ℝ) ≤ 4) S hS
    have h3 := opt_depot_le O 0 hk S
    rw [dist_zero_right, mul_div_assoc] at h3
    have h4 : 0 ≤ (S.card : ℝ) / k := by positivity
    have h5 := mul_le_mul_of_nonneg_right hO (show 0 ≤ 2 * ((S.card : ℝ) / k) + 1 by positivity)
    linarith
  · have h1 := tour_growth _ S rfl hS
    have h4 : 0 ≤ (S.card : ℝ) / k := by positivity
    linarith

theorem opt_le_tour_add {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (S : Multiset ℂ)
    (hS : ∀ z ∈ S, ‖z‖ ≤ r) :
    opt 0 k S ≤ tour 0 S + 2 * r * ((S.card : ℝ) / k + 1) :=
  opt_le_tour_add_aux hk hr S hS

end AngularPartitionConjectureCounterexample
