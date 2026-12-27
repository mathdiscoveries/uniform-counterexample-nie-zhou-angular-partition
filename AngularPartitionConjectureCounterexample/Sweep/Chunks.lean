/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Defs
import all Batteries.Data.List.Basic

/-! # Chunks of a list, and chunks met by a monotone label -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.SweepAux

theorem toChunks_spec {α : Type*} {n : ℕ} (hn : 1 ≤ n) (l : List α) :
    (l.toChunks n).flatten = l ∧ ∀ b ∈ l.toChunks n, b.length ≤ n := by
  have key : ∀ (l : List α) (a : Array α) (A : Array (List α)), a.size ≤ n →
      (∀ b ∈ A.toList, b.length ≤ n) →
      (List.toChunks.go n l a A).flatten = A.toList.flatten ++ a.toList ++ l ∧
        ∀ b ∈ List.toChunks.go n l a A, b.length ≤ n := by
    intro l
    induction l with
    | nil =>
      intro a A ha hA
      refine ⟨by simp [List.toChunks.go], ?_⟩
      intro b hb
      simp only [List.toChunks.go, Array.toList_push, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hA b hb
      · simpa using ha
    | cons x l ih =>
      intro a A ha hA
      rw [List.toChunks.go]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := ih ((Array.mkEmpty n).push x) (A.push a.toList) (by simpa using hn) (by
          intro b hb
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hA b hb
          · simpa using ha)
        exact ⟨by rw [h1]; simp, h2⟩
      · have h' : a.size ≠ n := by simpa using h
        obtain ⟨h1, h2⟩ := ih (a.push x) A (by simp only [Array.size_push]; omega) hA
        exact ⟨by rw [h1]; simp, h2⟩
  match n, l with
  | n, [] => simp [List.toChunks]
  | 0, x :: l => omega
  | n + 1, x :: l =>
    have h := key l #[x] #[] (by simp) (by simp)
    simpa [List.toChunks] using h

theorem toChunks_flatten {α : Type*} (n : ℕ) (l : List α) : (l.toChunks n).flatten = l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases l <;> simp [List.toChunks]
  · exact (toChunks_spec hn l).1

theorem length_le_of_mem_toChunks {α : Type*} {n : ℕ} (hn : 1 ≤ n) (l : List α) :
    ∀ b ∈ l.toChunks n, b.length ≤ n := (toChunks_spec hn l).2

/-- Along a list on which `f` is monotone, few blocks contain two values of `f`. -/
theorem count_nonconstant {α : Type*} (f : α → ℕ) (N : ℕ) {p : List α → Prop} [DecidablePred p]
    (hp : ∀ b, p b ↔ ∃ x ∈ b, ∃ y ∈ b, f x < f y) (L : List (List α)) :
    ∀ m : ℕ, m ≤ N → L.flatten.Pairwise (fun a b => f a ≤ f b) →
      (∀ a ∈ L.flatten, m ≤ f a ∧ f a ≤ N) →
      L.countP (fun b => decide (p b)) + m ≤ N := by
  induction L with
  | nil => intro m hm _ _; simpa using hm
  | cons b L ih =>
    intro m hm hs hb
    rw [List.flatten_cons, List.pairwise_append] at hs
    obtain ⟨-, hs2, hs3⟩ := hs
    simp only [List.flatten_cons, List.mem_append] at hb
    rw [List.countP_cons]
    by_cases h : p b
    · obtain ⟨x, hx, y, hy, hxy⟩ := (hp b).1 h
      have h1 := hb x (Or.inl hx)
      have h2 := hb y (Or.inl hy)
      have := ih (m + 1) (by omega) hs2 fun a ha =>
        ⟨by have := hs3 y hy a ha; omega, (hb a (Or.inr ha)).2⟩
      split_ifs <;> omega
    · have := ih m hm hs2 fun a ha => hb a (Or.inr ha)
      simp only [h, decide_false, Bool.false_eq_true, ite_false]
      omega

end AngularPartitionConjectureCounterexample.SweepAux
