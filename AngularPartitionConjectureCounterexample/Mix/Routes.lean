/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.BHH

/-! # Routes through a group of near points and a group of far points -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace MixAux

/-- Length of the open polygonal path through a list of points. -/
noncomputable def plen : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: l => dist x y + plen (y :: l)

theorem plen_append : ∀ l l' : List ℂ, plen l + plen l' ≤ plen (l ++ l')
  | [], l' => by simp [plen]
  | [x], [] => by simp [plen]
  | [x], y :: l' => by
    have := dist_nonneg (x := x) (y := y)
    simp only [plen, List.cons_append, List.nil_append]
    linarith
  | x :: y :: l, l' => by
    have := plen_append (y :: l) l'
    simp only [plen, List.cons_append] at this ⊢
    linarith

theorem pathLen_append (x b : ℂ) (l' : List ℂ) : ∀ (l : List ℂ) (a : ℂ),
    pathLen a (l ++ x :: l') b = pathLen a l x + pathLen x l' b
  | [], a => by simp [pathLen]
  | y :: l, a => by
    simp only [List.cons_append, pathLen]
    rw [pathLen_append x b l' l y]
    ring

theorem plen_cons_le (b : ℂ) : ∀ (l : List ℂ) (x : ℂ), plen (x :: l) ≤ pathLen x l b
  | [], x => by simp [plen, pathLen]
  | y :: l, x => by
    have := plen_cons_le b l y
    simp only [plen, pathLen]
    linarith

theorem plen_le_pathLen (a b : ℂ) : ∀ l : List ℂ, plen l ≤ pathLen a l b
  | [] => by simp [plen, pathLen]
  | x :: l => by
    have := plen_cons_le b l x
    have := dist_nonneg (x := a) (y := x)
    simp only [pathLen]
    linarith

theorem pathLen_cons_le (b : ℂ) (r : ℝ) : ∀ (l : List ℂ) (x : ℂ),
    (∀ z ∈ x :: l, dist z b ≤ r) → pathLen x l b ≤ plen (x :: l) + r
  | [], x, h => by simpa [plen, pathLen] using h x (by simp)
  | y :: l, x, h => by
    have := pathLen_cons_le b r l y fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [plen, pathLen]
    linarith

theorem dist_le_re_im (z w : ℂ) : dist z w ≤ |w.re - z.re| + |w.im - z.im| := by
  rw [dist_comm, dist_eq_norm]
  simpa using Complex.norm_le_abs_re_add_abs_im (w - z)

theorem path_strip (q : ℂ) (y y' W : ℝ) : ∀ (G : List ℂ) (p : ℂ),
    (p :: G).Pairwise (fun a b => a.re ≤ b.re) →
    (∀ z ∈ p :: G, z.re ≤ q.re ∧ y ≤ z.im ∧ z.im ≤ y' ∧ |q.im - z.im| ≤ W) →
    pathLen p G q ≤ q.re - p.re + G.length * (y' - y) + W
  | [], p, _, h => by
    obtain ⟨h1, -, -, h4⟩ := h p (by simp)
    have := dist_le_re_im p q
    rw [abs_of_nonneg (by linarith : 0 ≤ q.re - p.re)] at this
    simp only [pathLen, List.length_nil, Nat.cast_zero, zero_mul]
    linarith
  | x :: G, p, hs, h => by
    have ih := path_strip q y y' W G x (List.pairwise_cons.1 hs).2
      fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨-, h2, h3, -⟩ := h p (by simp)
    obtain ⟨-, h2', h3', -⟩ := h x (by simp)
    have hr := (List.pairwise_cons.1 hs).1 x (by simp)
    have := dist_le_re_im p x
    rw [abs_of_nonneg (by linarith : 0 ≤ x.re - p.re)] at this
    have h5 : |x.im - p.im| ≤ y' - y := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [pathLen, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem near_path {q : ℂ} {y y' W : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') (hW : y' ≤ W)
    (hq : 0 ≤ q.im ∧ q.im ≤ W) (hq0 : 0 ≤ q.re) (G : List ℂ)
    (hs : G.Pairwise (fun a b => a.re ≤ b.re))
    (h : ∀ z ∈ G, 0 ≤ z.re ∧ z.re ≤ q.re ∧ y ≤ z.im ∧ z.im ≤ y') :
    pathLen 0 G q ≤ q.re + G.length * (y' - y) + 2 * W := by
  cases G with
  | nil =>
    have := dist_le_re_im 0 q
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, abs_of_nonneg hq0,
      abs_of_nonneg hq.1] at this
    simp only [pathLen, List.length_nil, Nat.cast_zero, zero_mul]
    linarith
  | cons p G =>
    obtain ⟨h1, -, h3, h4⟩ := h p (by simp)
    have h5 := path_strip q y y' W G p hs fun z hz => by
      obtain ⟨-, h2, h3, h4⟩ := h z hz
      exact ⟨h2, h3, h4, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have := dist_le_re_im 0 p
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, abs_of_nonneg h1,
      abs_of_nonneg (hy.trans h3)] at this
    simp only [pathLen, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem route_le {y y' W X₀ X : ℝ} {g : ℕ} (hy : 0 ≤ y) (hyy : y ≤ y') (hW : y' ≤ W)
    (hX₀ : 0 ≤ X₀) (hX : X₀ ≤ X) (G c : List ℂ) (hg : G.length ≤ g)
    (hs : G.Pairwise (fun a b => a.re ≤ b.re))
    (hG : ∀ z ∈ G, 0 ≤ z.re ∧ z.re ≤ X₀ ∧ y ≤ z.im ∧ z.im ≤ y')
    (hc : ∀ z ∈ c, X₀ ≤ z.re ∧ z.re ≤ X ∧ 0 ≤ z.im ∧ z.im ≤ W) :
    routeLen 0 (G ++ c) ≤ 2 * X + 3 * W + g * (y' - y) + plen c := by
  have hgg : (G.length : ℝ) * (y' - y) ≤ g * (y' - y) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by linarith)
  cases c with
  | nil =>
    -- compare with the detour through the corner `(X, 0)`
    have h1 := near_path (q := ⟨X, 0⟩) hy hyy hW ⟨le_rfl, by simp; linarith⟩
      (by simp; linarith) G hs fun z hz => by
        obtain ⟨h1, h2, h3, h4⟩ := hG z hz
        exact ⟨h1, h2.trans hX, h3, h4⟩
    have h2 : ∀ (G : List ℂ) (a : ℂ), pathLen a G 0 ≤ pathLen a G ⟨X, 0⟩ + X := by
      intro G
      induction G with
      | nil =>
        intro a
        have h3 := dist_triangle a ⟨X, 0⟩ 0
        have h4 := dist_le_re_im ⟨X, 0⟩ 0
        simp only [Complex.zero_re, Complex.zero_im, sub_zero, zero_sub, abs_neg, abs_zero,
          abs_of_nonneg (hX₀.trans hX), add_zero] at h4
        simp only [pathLen]
        linarith
      | cons x G ih =>
        intro a
        have := ih x
        simp only [pathLen]
        linarith
    have h3 := h2 G 0
    simp only [routeLen, List.append_nil, plen]
    simp only at h1
    linarith
  | cons x c =>
    obtain ⟨h1, h2, h3, h4⟩ := hc x (by simp)
    have h5 := near_path (q := x) hy hyy hW ⟨h3, h4⟩ (hX₀.trans h1) G hs fun z hz => by
      obtain ⟨h1', h2', h3', h4'⟩ := hG z hz
      exact ⟨h1', h2'.trans h1, h3', h4'⟩
    have h6 := pathLen_cons_le 0 (X + W) c x fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hc z hz
      have := dist_le_re_im z 0
      simp only [Complex.zero_re, Complex.zero_im, zero_sub, abs_neg,
        abs_of_nonneg (hX₀.trans h1), abs_of_nonneg h3] at this
      linarith
    rw [routeLen, pathLen_append]
    linarith

theorem exists_sorted (f : ℂ → ℝ) (l : List ℂ) :
    ∃ l' : List ℂ, l'.Perm l ∧ l'.Pairwise (fun a b => f a ≤ f b) := by
  classical
  refine ⟨l.mergeSort (fun a b => decide (f a ≤ f b)), List.mergeSort_perm _ _, ?_⟩
  have := List.pairwise_mergeSort (le := fun a b : ℂ => decide (f a ≤ f b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
    (fun a b => by simpa using le_total (f a) (f b)) l
  simpa using this

theorem exists_cut_height (g : ℕ) (l : List ℂ) {y y₁ : ℝ} (hy : y ≤ y₁)
    (hs : l.Pairwise (fun a b => a.im ≤ b.im)) (h : ∀ z ∈ l, y ≤ z.im ∧ z.im ≤ y₁) :
    ∃ y', y ≤ y' ∧ y' ≤ y₁ ∧ (∀ z ∈ l.take g, z.im ≤ y') ∧ ∀ z ∈ l.drop g, y' ≤ z.im := by
  have hs' := hs
  rw [← List.take_append_drop g l, List.pairwise_append] at hs'
  obtain ⟨-, h2, h3⟩ := hs'
  cases hd : l.drop g with
  | nil =>
    exact ⟨y₁, hy, le_rfl, fun z hz => (h z (List.mem_of_mem_take hz)).2, by simp⟩
  | cons x t =>
    rw [hd] at h2 h3
    have hx : x ∈ l := List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
    refine ⟨x.im, (h x hx).1, (h x hx).2, fun z hz => h3 z hz x (by simp), fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact le_rfl
    · exact (List.pairwise_cons.1 h2).1 z hz

theorem exists_mixed_plan {k g f : ℕ} (hk : g + f ≤ k) {W X₀ X y₁ : ℝ} (hW : y₁ ≤ W)
    (hX₀ : 0 ≤ X₀) (hX : X₀ ≤ X) : ∀ (m : ℕ) (y : ℝ) (LN LF : List ℂ), 0 ≤ y → y ≤ y₁ →
    LN.Pairwise (fun a b => a.im ≤ b.im) →
    (∀ z ∈ LN, 0 ≤ z.re ∧ z.re ≤ X₀ ∧ y ≤ z.im ∧ z.im ≤ y₁) →
    (∀ z ∈ LF, X₀ ≤ z.re ∧ z.re ≤ X ∧ 0 ≤ z.im ∧ z.im ≤ W) →
    LN.length ≤ m * g → LF.length ≤ m * f →
    ∃ R, IsPlan k ((LN : Multiset ℂ) + (LF : Multiset ℂ)) R ∧
      planCost 0 R ≤ m * (2 * X + 3 * W) + g * (y₁ - y) + plen LF := by
  intro m
  induction m with
  | zero =>
    intro y LN LF hy hyy _ _ _ h1 h2
    obtain rfl : LN = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : LF = [] := List.length_eq_zero_iff.1 (by omega)
    refine ⟨[], ⟨by simp, by simp⟩, ?_⟩
    have : 0 ≤ (g : ℝ) * (y₁ - y) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    simpa [planCost, plen] using this
  | succ m ih =>
    intro y LN LF hy hyy hs hN hF h1 h2
    obtain ⟨y', hy1, hy2, hy3, hy4⟩ := exists_cut_height g LN hyy hs fun z hz => (hN z hz).2.2
    obtain ⟨R, ⟨hR1, hR2⟩, hR3⟩ := ih y' (LN.drop g) (LF.drop f) (hy.trans hy1) hy2
      (hs.sublist (List.drop_sublist _ _))
      (fun z hz => by
        obtain ⟨a1, a2, -, a4⟩ := hN z (List.mem_of_mem_drop hz)
        exact ⟨a1, a2, hy4 z hz, a4⟩)
      (fun z hz => hF z (List.mem_of_mem_drop hz))
      (by rw [List.length_drop]; rw [Nat.succ_mul] at h1; omega)
      (by rw [List.length_drop]; rw [Nat.succ_mul] at h2; omega)
    obtain ⟨G, hGp, hGs⟩ := exists_sorted Complex.re (LN.take g)
    have hGl : G.length ≤ g := by rw [hGp.length_eq, List.length_take]; exact min_le_left _ _
    have hfl : (LF.take f).length ≤ f := by rw [List.length_take]; exact min_le_left _ _
    refine ⟨(G ++ LF.take f) :: R, ⟨?_, ?_⟩, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rw [List.length_append]; omega
      · exact hR1 r hr
    · have e1 : (G : Multiset ℂ) = (LN.take g : List ℂ) := Multiset.coe_eq_coe.2 hGp
      have e2 : (LN : Multiset ℂ) = (LN.take g : List ℂ) + (LN.drop g : List ℂ) := by
        rw [Multiset.coe_add, List.take_append_drop]
      have e3 : (LF : Multiset ℂ) = (LF.take f : List ℂ) + (LF.drop f : List ℂ) := by
        rw [Multiset.coe_add, List.take_append_drop]
      rw [List.flatten_cons, ← Multiset.coe_add, ← Multiset.coe_add, hR2, e1]
      conv_rhs => rw [e2, e3]
      abel
    · have h3 := route_le hy hy1 (hy2.trans hW) hX₀ hX G (LF.take f) hGl hGs
        (fun z hz => by
          have hz' := hGp.mem_iff.1 hz
          obtain ⟨a1, a2, a3, -⟩ := hN z (List.mem_of_mem_take hz')
          exact ⟨a1, a2, a3, hy3 z hz'⟩)
        (fun z hz => hF z (List.mem_of_mem_take hz))
      have h4 := plen_append (LF.take f) (LF.drop f)
      rw [List.take_append_drop] at h4
      have h5 : planCost 0 ((G ++ LF.take f) :: R)
          = routeLen 0 (G ++ LF.take f) + planCost 0 R := by simp [planCost]
      rw [h5]
      push_cast
      linarith

/-- Mixed routes: `m` routes serve near points in groups of `g` and far points in groups
of `f`. -/
theorem opt_mix_le {k g f m : ℕ} (hk : g + f ≤ k) {W X₀ X ω : ℝ} (hω : 0 ≤ ω) (hW : ω ≤ W)
    (hX₀ : 0 ≤ X₀) (hX : X₀ ≤ X) {SN SF : Multiset ℂ}
    (hN : ∀ z ∈ SN, 0 ≤ z.re ∧ z.re ≤ X₀ ∧ 0 ≤ z.im ∧ z.im ≤ ω)
    (hF : ∀ z ∈ SF, X₀ ≤ z.re ∧ z.re ≤ X ∧ 0 ≤ z.im ∧ z.im ≤ W)
    (h1 : SN.card ≤ m * g) (h2 : SF.card ≤ m * f) :
    opt 0 k (SN + SF) ≤ tour 0 SF + m * (2 * X + 3 * W) + g * ω := by
  have key : opt 0 k (SN + SF) - m * (2 * X + 3 * W) - g * ω ≤ tour 0 SF := by
    refine le_csInf ⟨_, SF.toList, by simp, rfl⟩ ?_
    rintro c ⟨l, rfl, rfl⟩
    obtain ⟨LN, hp, hs⟩ := exists_sorted Complex.im SN.toList
    have hLN : (LN : Multiset ℂ) = SN := by rw [Multiset.coe_eq_coe.2 hp]; simp
    subst hLN
    obtain ⟨R, hR, hc⟩ := exists_mixed_plan hk hW hX₀ hX m 0 LN l le_rfl hω hs
      (fun z hz => hN z (by simpa using hz)) (fun z hz => hF z (by simpa using hz))
      (by simpa using h1) (by simpa using h2)
    have h3 := opt_le_of_plan (O := 0) hR
    have h4 := plen_le_pathLen 0 0 l
    rw [routeLen]
    rw [sub_zero] at hc
    linarith
  linarith

end MixAux

end AngularPartitionConjectureCounterexample
