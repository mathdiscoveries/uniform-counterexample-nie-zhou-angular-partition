/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Cost

/-! # Finite first variation of the optimal cost -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace VariationAux

/-! ### Sums over edges -/

theorem edgeSum_append (q : ℂ → ℂ → ℝ) (z b : ℂ) (t : List ℂ) : ∀ (s : List ℂ) (a : ℂ),
    edgeSum q a (s ++ z :: t) b = edgeSum q a s z + edgeSum q z t b
  | [], a => by simp [edgeSum]
  | y :: s, a => by simp [edgeSum, edgeSum_append q z b t s y, add_assoc]

theorem edgeSum_add (q q' : ℂ → ℂ → ℝ) (b : ℂ) : ∀ (l : List ℂ) (a : ℂ),
    edgeSum (fun a b => q a b + q' a b) a l b = edgeSum q a l b + edgeSum q' a l b
  | [], a => by simp [edgeSum]
  | y :: l, a => by simp only [edgeSum, edgeSum_add q q' b l y]; ring

theorem edgeSum_mul (c : ℝ) (q : ℂ → ℂ → ℝ) (b : ℂ) : ∀ (l : List ℂ) (a : ℂ),
    edgeSum (fun a b => c * q a b) a l b = c * edgeSum q a l b
  | [], a => by simp [edgeSum]
  | y :: l, a => by simp only [edgeSum, edgeSum_mul c q b l y]; ring

theorem edgeSum_map (f : ℂ → ℂ) (b : ℂ) : ∀ (l : List ℂ) (a : ℂ),
    edgeSum dist (f a) (l.map f) (f b) = edgeSum (fun a b => dist (f a) (f b)) a l b
  | [], a => by simp [edgeSum]
  | y :: l, a => by simp only [List.map_cons, edgeSum, edgeSum_map f b l y]

theorem edgeSum_le {S : ℂ → Prop} {q q' : ℂ → ℂ → ℝ}
    (h : ∀ a b, S a → S b → q a b ≤ q' a b) {b : ℂ} (hb : S b) : ∀ (l : List ℂ) (a : ℂ),
    S a → (∀ z ∈ l, S z) → edgeSum q a l b ≤ edgeSum q' a l b
  | [], a, ha, _ => h a b ha hb
  | y :: l, a, ha, hl => by
    have hy : S y := hl y (by simp)
    have h1 := h a y ha hy
    have h2 := edgeSum_le h hb l y hy fun z hz => hl z (by simp [hz])
    simp only [edgeSum]
    linarith

theorem planSum_cons (q : ℂ → ℂ → ℝ) (r : List ℂ) (P : List (List ℂ)) :
    planSum q (r :: P) = edgeSum q 0 r 0 + planSum q P := by
  simp [planSum]

theorem planSum_add (q q' : ℂ → ℂ → ℝ) (P : List (List ℂ)) :
    planSum (fun a b => q a b + q' a b) P = planSum q P + planSum q' P := by
  induction P with
  | nil => simp [planSum]
  | cons r P ih => simp only [planSum_cons, ih, edgeSum_add]; ring

theorem planSum_mul (c : ℝ) (q : ℂ → ℂ → ℝ) (P : List (List ℂ)) :
    planSum (fun a b => c * q a b) P = c * planSum q P := by
  induction P with
  | nil => simp [planSum]
  | cons r P ih => simp only [planSum_cons, ih, edgeSum_mul]; ring

theorem planSum_le {S : ℂ → Prop} {q q' : ℂ → ℂ → ℝ} (h0 : S 0)
    (h : ∀ a b, S a → S b → q a b ≤ q' a b) {P : List (List ℂ)} (hP : ∀ r ∈ P, ∀ z ∈ r, S z) :
    planSum q P ≤ planSum q' P :=
  List.sum_le_sum fun r hr => edgeSum_le h h0 r 0 h0 (hP r hr)

theorem dist_le_edgeSum (b : ℂ) : ∀ (l : List ℂ) (a : ℂ), dist a b ≤ edgeSum dist a l b
  | [], a => le_rfl
  | y :: l, a => by
    have h1 := dist_le_edgeSum b l y
    have h2 := dist_triangle a y b
    simp only [edgeSum]
    linarith

theorem isPlan_map {k : ℕ} {x : Multiset ℂ} {P : List (List ℂ)} (hP : IsPlan k x P)
    (f : ℂ → ℂ) : IsPlan k (x.map f) (P.map (List.map f)) := by
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    simpa using hP.1 r' hr'
  · rw [← hP.2, Multiset.map_coe, List.map_flatten]

/-- The image of a feasible plan bounds the optimal cost of the image configuration. -/
theorem opt_map_le_planSum {k : ℕ} {x : Multiset ℂ} {P : List (List ℂ)} (hP : IsPlan k x P)
    (f : ℂ → ℂ) (h0 : f 0 = 0) :
    opt 0 k (x.map f) ≤ planSum (fun a b => dist (f a) (f b)) P := by
  refine (opt_le_of_plan (isPlan_map hP f)).trans (le_of_eq ?_)
  rw [planCost_eq_planSum]
  simp only [planSum, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have h := edgeSum_map f 0 r 0
  rw [h0] at h
  exact h

/-! ### The linear part of the field -/

/-- First variation of the edge length under the field `(x₁, -x₂)`. -/
noncomputable def linVar (a b : ℂ) : ℝ := ((b - a).re ^ 2 - (b - a).im ^ 2) / dist a b

/-- First variation of the edge length under the field `(D(x₁), -D'(x₁) x₂)`, where `d = D'`. -/
noncomputable def devVar (D d : ℝ → ℝ) (a b : ℂ) : ℝ :=
  ((b - a).re * (D b.re - D a.re) - (b - a).im * (d b.re * b.im - d a.re * a.im)) / dist a b

theorem firstVar_split (V : ℝ → ℝ) (c : ℝ) (a b : ℂ) :
    firstVar (axisField V) a b =
      c * linVar a b + devVar (fun r => V r - c * r) (fun r => deriv V r - c) a b := by
  simp only [firstVar, axisField, linVar, devVar, Complex.sub_re, Complex.sub_im]
  ring

theorem dist_sq (a b : ℂ) : dist a b ^ 2 = (b - a).re ^ 2 + (b - a).im ^ 2 := by
  rw [dist_comm, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem abs_linVar_le (a b : ℂ) : |linVar a b| ≤ dist a b := by
  have h := dist_sq a b
  have hd : 0 ≤ dist a b := dist_nonneg
  rcases hd.eq_or_lt with h0 | h0
  · simp [linVar, ← h0]
  · rw [linVar, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
    constructor <;> nlinarith [sq_nonneg (b - a).re, sq_nonneg (b - a).im]

theorem diag_real {t d d' q X Y : ℝ} (ht : 0 < t) (hd : 0 < d) (h : d ^ 2 = X ^ 2 + Y ^ 2)
    (h' : d' ^ 2 = (X / (1 + t)) ^ 2 + ((1 + t) * Y) ^ 2) (hq : q * d = X ^ 2 - Y ^ 2) :
    d' ≤ d - t * q + 3 / 2 * t ^ 2 * d := by
  have hX : (X / (1 + t)) ^ 2 ≤ (1 - 2 * t + 3 * t ^ 2) * X ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : 0 ≤ X ^ 2 * (4 * t ^ 3 + 3 * t ^ 4) := by positivity
    linarith
  have hY : 0 ≤ t ^ 2 * Y ^ 2 := by positivity
  have key : d' ^ 2 ≤ d ^ 2 - 2 * t * (q * d) + 3 * t ^ 2 * d ^ 2 := by
    rw [hq, h', h]
    linarith
  have h2 : 2 * d * d' ≤ 2 * d * (d - t * q + 3 / 2 * t ^ 2 * d) := by
    linarith [sq_nonneg (d - d')]
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem dist_diagC_le {t : ℝ} (ht : 0 < t) (a b : ℂ) :
    dist (diagC t a) (diagC t b) ≤ dist a b - t * linVar a b + 3 / 2 * t ^ 2 * dist a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [linVar]
  · have hd : 0 < dist a b := dist_pos.2 hab
    refine diag_real ht hd (dist_sq a b) ?_ (div_mul_cancel₀ _ hd.ne')
    rw [dist_sq]
    simp only [diagC, Complex.sub_re, Complex.sub_im]
    ring

theorem planSum_diagC_le {t : ℝ} (ht : 0 < t) {k : ℕ} {x : Multiset ℂ} {P : List (List ℂ)}
    (hP : IsPlan k x P) :
    t * planSum linVar P ≤
      planSum dist P - opt 0 k (x.map (diagC t)) + 3 / 2 * t ^ 2 * planSum dist P := by
  have h1 := opt_map_le_planSum hP (diagC t) (by simp [diagC, Complex.ext_iff])
  have h2 : planSum (fun a b => dist (diagC t a) (diagC t b)) P ≤
      planSum (fun a b => (1 + 3 / 2 * t ^ 2) * dist a b + (-t) * linVar a b) P :=
    planSum_le (S := fun _ => True) trivial
      (fun a b _ _ => by linarith [dist_diagC_le ht a b]) (fun _ _ _ _ => trivial)
  rw [planSum_add, planSum_mul, planSum_mul] at h2
  linarith

theorem abs_planSum_linVar_le (P : List (List ℂ)) : |planSum linVar P| ≤ planSum dist P := by
  have h1 : planSum linVar P ≤ planSum dist P :=
    planSum_le (S := fun _ => True) trivial
      (fun a b _ _ => (abs_le.1 (abs_linVar_le a b)).2) (fun _ _ _ _ => trivial)
  have h2 : planSum (fun a b => (-1) * dist a b) P ≤ planSum linVar P :=
    planSum_le (S := fun _ => True) trivial
      (fun a b _ _ => by linarith [(abs_le.1 (abs_linVar_le a b)).1]) (fun _ _ _ _ => trivial)
  rw [planSum_mul] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-! ### The part of the field which is constant away from the depot -/

/-- `D` vanishes at `0`, equals `g` from `ρ` on and has Lipschitz constant `B₁`. The function `d`
is bounded by `B₁`, has Lipschitz constant `B₂` and vanishes beyond `ρ`. In `dev_of` it is the
derivative of `D`; the structure itself does not require this. -/
structure Dev (B₁ B₂ ρ g : ℝ) (D d : ℝ → ℝ) : Prop where
  zero : D 0 = 0
  lip : ∀ r s, |D r - D s| ≤ B₁ * |r - s|
  const : ∀ r, ρ ≤ r → D r = g
  bound : ∀ r, |d r| ≤ B₁
  lip' : ∀ r s, |d r - d s| ≤ B₂ * |r - s|
  flat : ∀ r, ρ < r → d r = 0

theorem dev_of {B₁ B₂ ρ c g : ℝ} {V : ℝ → ℝ} (hV : Differentiable ℝ V) (h0 : V 0 = 0)
    (hc : ∀ r, ρ ≤ r → V r = c * r + g) (h1 : ∀ r, |deriv V r - c| ≤ B₁)
    (h2 : ∀ r s, |deriv V r - deriv V s| ≤ B₂ * |r - s|) :
    Dev B₁ B₂ ρ g (fun r => V r - c * r) (fun r => deriv V r - c) := by
  have hD : ∀ r, HasDerivAt (fun r => V r - c * r) (deriv V r - c) r := fun r => by
    have h := (hV r).hasDerivAt.fun_sub ((hasDerivAt_id' r).const_mul c)
    rw [mul_one] at h
    exact h
  refine ⟨by simp [h0], fun r s => ?_, fun r hr => by simp [hc r hr], h1, fun r s => ?_,
    fun r hr => ?_⟩
  · have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun r => V r - c * r)
      (C := B₁) (s := Set.univ) (x := s) (y := r) (fun x _ => (hD x).differentiableAt)
      (fun x _ => by rw [(hD x).deriv]; exact h1 x) convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using this
  · simpa using h2 r s
  · have he : V =ᶠ[𝓝 r] fun r => c * r + g := by
      filter_upwards [lt_mem_nhds hr] with s hs using hc s hs.le
    have hl : HasDerivAt (fun r : ℝ => c * r + g) c r := by
      simpa using ((hasDerivAt_id r).const_mul c).add_const g
    show deriv V r - c = 0
    rw [(hl.congr_of_eventuallyEq he).deriv, sub_self]

/-- Points of the closed thin wedge. -/
def InW (R α : ℝ) (z : ℂ) : Prop := 0 ≤ z.re ∧ z.re ≤ R ∧ |z.im| ≤ α * z.re

theorem inW_zero {R α : ℝ} (hR : 0 < R) : InW R α 0 := by simp [InW, hR.le]

theorem InW.im_le {R α : ℝ} (hα : 0 < α) {z : ℂ} (h : InW R α z) : |z.im| ≤ α * R :=
  h.2.2.trans (mul_le_mul_of_nonneg_left h.2.1 hα.le)

theorem edge_real {d X Y u v B m : ℝ} (hd : 0 < d) (h : d ^ 2 = X ^ 2 + Y ^ 2) (hB : 0 ≤ B)
    (hm : 0 ≤ m) (hu : |u| ≤ B * |X|) (hv : |v| ≤ m * d + B * |Y|) :
    |(X * u - Y * v) / d - u| ≤ 3 * B * (d - X) + m * d := by
  have hX : |X| ≤ d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Y]) hd.le
  have hY : |Y| ≤ d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg X]) hd.le
  have hdX : 0 ≤ d - X := by linarith [(abs_le.1 hX).2]
  have e : (X * u - Y * v) / d - u = (-((d - X) * u) + -(Y * v)) / d := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have h1 := abs_add_le (-((d - X) * u)) (-(Y * v))
  rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hdX] at h1
  have h2 : (d - X) * |u| ≤ (d - X) * (B * d) :=
    mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hX hB)) hdX
  have h3 : |Y| * |v| ≤ |Y| * (m * d + B * |Y|) := mul_le_mul_of_nonneg_left hv (abs_nonneg Y)
  have h4 : |Y| * (m * d) ≤ d * (m * d) := mul_le_mul_of_nonneg_right hY (by positivity)
  have h5 : |Y| * |Y| ≤ (d - X) * (2 * d) := by
    have : |Y| * |Y| = (d - X) * (d + X) := by rw [abs_mul_abs_self]; linarith
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hX).2]) hdX
  have h6 := mul_le_mul_of_nonneg_left h5 hB
  linarith

section Path

variable {B₁ B₂ ρ g R α : ℝ} {D d : ℝ → ℝ}

theorem devVar_symm (a b : ℂ) : devVar D d a b = devVar D d b a := by
  simp only [devVar, dist_comm a b, Complex.sub_re, Complex.sub_im]
  ring

theorem edge_up (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α) (hR : R ≤ 2)
    {a b : ℂ} (hb : InW R α b) :
    |devVar D d a b - (D b.re - D a.re)| ≤
      3 * B₁ * (dist a b - (b.re - a.re)) + 2 * α * B₂ * dist a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [devVar]
  have hd : 0 < dist a b := dist_pos.2 hab
  refine edge_real (Y := (b - a).im) hd (dist_sq a b) hB₁ (by positivity) (h.lip _ _) ?_
  have hX : |(b - a).re| ≤ dist a b :=
    abs_le_of_sq_le_sq (by rw [dist_sq]; linarith [sq_nonneg (b - a).im]) hd.le
  have e : d b.re * b.im - d a.re * a.im = (d b.re - d a.re) * b.im + d a.re * (b - a).im := by
    simp only [Complex.sub_im]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have h1 : |d b.re - d a.re| ≤ B₂ * dist a b :=
      (h.lip' _ _).trans (mul_le_mul_of_nonneg_left hX hB₂)
    have h2 : |b.im| ≤ 2 * α :=
      (hb.im_le hα).trans (by nlinarith)
    calc _ ≤ B₂ * dist a b * (2 * α) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h.bound _) (abs_nonneg _)

theorem edge_down (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α) (hR : R ≤ 2)
    {a b : ℂ} (ha : InW R α a) :
    |devVar D d a b + (D b.re - D a.re)| ≤
      3 * B₁ * (dist a b + (b.re - a.re)) + 2 * α * B₂ * dist a b := by
  have := edge_up (a := b) h hB₁ hB₂ hα hR ha
  rw [devVar_symm, dist_comm b a] at this
  rw [show devVar D d a b + (D b.re - D a.re) = devVar D d a b - (D a.re - D b.re) by ring,
    show dist a b + (b.re - a.re) = dist a b - (a.re - b.re) by ring]
  exact this

theorem path_up (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α) (hR : R ≤ 2)
    {b : ℂ} (hb : InW R α b) : ∀ (l : List ℂ) (a : ℂ), (∀ z ∈ l, InW R α z) →
    |edgeSum (devVar D d) a l b - (D b.re - D a.re)| ≤
      3 * B₁ * (edgeSum dist a l b - (b.re - a.re)) + 2 * α * B₂ * edgeSum dist a l b
  | [], a, _ => edge_up h hB₁ hB₂ hα hR hb
  | y :: l, a, hl => by
    have h1 := abs_le.1 (edge_up (a := a) h hB₁ hB₂ hα hR (hl y (by simp)))
    have h2 := abs_le.1 (path_up h hB₁ hB₂ hα hR hb l y fun z hz => hl z (by simp [hz]))
    simp only [edgeSum]
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem path_down (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α) (hR : R ≤ 2)
    (b : ℂ) : ∀ (l : List ℂ) (a : ℂ), InW R α a → (∀ z ∈ l, InW R α z) →
    |edgeSum (devVar D d) a l b + (D b.re - D a.re)| ≤
      3 * B₁ * (edgeSum dist a l b + (b.re - a.re)) + 2 * α * B₂ * edgeSum dist a l b
  | [], a, ha, _ => edge_down h hB₁ hB₂ hα hR ha
  | y :: l, a, ha, hl => by
    have hy := hl y (by simp)
    have h1 := abs_le.1 (edge_down (b := y) h hB₁ hB₂ hα hR ha)
    have h2 := abs_le.1 (path_down h hB₁ hB₂ hα hR b l y hy fun z hz => hl z (by simp [hz]))
    simp only [edgeSum]
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem path_flat (h : Dev B₁ B₂ ρ g D d) {b : ℂ} (hb : ρ < b.re) : ∀ (l : List ℂ) (a : ℂ),
    ρ < a.re → (∀ z ∈ l, ρ < z.re) → edgeSum (devVar D d) a l b = 0 := by
  have h0 : ∀ a b : ℂ, ρ < a.re → ρ < b.re → devVar D d a b = 0 := fun a b ha hb => by
    simp [devVar, h.const _ ha.le, h.const _ hb.le, h.flat _ ha, h.flat _ hb]
  intro l
  induction l with
  | nil => exact fun a ha _ => h0 a b ha hb
  | cons y l ih =>
    intro a ha hl
    have hy := hl y (by simp)
    simp only [edgeSum]
    rw [h0 a y ha hy, ih y hy fun z hz => hl z (by simp [hz]), add_zero]

theorem dist_le_abs (a b : ℂ) : dist a b ≤ |b.re - a.re| + |b.im - a.im| := by
  rw [dist_comm, Complex.dist_eq]
  simpa using Complex.norm_le_abs_re_add_abs_im (b - a)

theorem dist_zero_le (hα : 0 < α) (hR : R ≤ 2) {p : ℂ} (hp : InW R α p) :
    dist 0 p ≤ p.re + 2 * α := by
  have h1 := dist_le_abs 0 p
  have h2 : |p.im| ≤ 2 * α := (hp.im_le hα).trans (by nlinarith)
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, abs_of_nonneg hp.1] at h1
  linarith

/-- Change of `D` along an excursion between two far points. -/
theorem excursion (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α) (hR : R ≤ 2)
    (hρ : 0 < ρ) (hαR : 4 * α * R ≤ ρ) {p q : ℂ} (hp : InW R α p) (hq : InW R α q)
    (hp' : 2 * ρ < p.re) (hq' : 2 * ρ < q.re) {s : List ℂ} (hs : ∀ z ∈ s, InW R α z) :
    |edgeSum (devVar D d) p s q| ≤
      5 * B₁ * (edgeSum dist p s q - dist p q) + 2 * α * B₂ * edgeSum dist p s q := by
  have hL := dist_le_edgeSum q s p
  have hL0 : 0 ≤ edgeSum dist p s q := dist_nonneg.trans hL
  by_cases hz : ∀ z ∈ s, ρ < z.re
  · rw [path_flat h (by linarith) s p (by linarith) hz, abs_zero]
    have : 0 ≤ edgeSum dist p s q - dist p q := by linarith
    positivity
  push Not at hz
  obtain ⟨z, hzs, hzρ⟩ := hz
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hzs
  have hzW := hs z hzs
  have h1 := abs_le.1 (path_down h hB₁ hB₂ hα hR z s₁ p hp fun w hw => hs w (by simp [hw]))
  have h2 := abs_le.1 (path_up h hB₁ hB₂ hα hR hq s₂ z fun w hw => hs w (by simp [hw]))
  rw [edgeSum_append] at hL hL0 ⊢
  rw [edgeSum_append]
  rw [h.const p.re (by linarith)] at h1
  rw [h.const q.re (by linarith)] at h2
  have h3 : |g - D z.re| ≤ B₁ * ρ := by
    rw [← h.const ρ le_rfl]
    refine (h.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hB₁)
    rw [abs_of_nonneg (by linarith)]
    linarith [hzW.1]
  have h3 := abs_le.1 h3
  have h4 : dist p q ≤ |q.re - p.re| + ρ / 2 := by
    have e1 := dist_le_abs p q
    have e2 := abs_sub q.im p.im
    have e3 := hp.im_le hα
    have e4 := hq.im_le hα
    linarith
  have h5 : |q.re - p.re| ≤ p.re + q.re - 4 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
  generalize edgeSum dist p s₁ z = L₁ at *
  generalize edgeSum dist z s₂ q = L₂ at *
  have h6 : B₁ * (2 * ρ + 3 * (L₁ + L₂ - p.re - q.re + 2 * z.re)) ≤
      B₁ * (5 * (L₁ + L₂ - dist p q)) :=
    mul_le_mul_of_nonneg_left (by linarith) hB₁
  exact abs_le.2 ⟨by linarith [h1.1, h2.1, h3.1, h3.2], by linarith [h1.2, h2.2, h3.1, h3.2]⟩

open Classical in
/-- Test for abscissa larger than `2ρ`. -/
noncomputable def far (ρ : ℝ) (z : ℂ) : Bool := decide (2 * ρ < z.re)

theorem split_far (l : List ℂ) : (∀ z ∈ l, far ρ z = false) ∨
    ∃ s q l', l = s ++ q :: l' ∧ (∀ z ∈ s, far ρ z = false) ∧ far ρ q = true := by
  induction l with
  | nil => simp
  | cons y l ih =>
    cases hy : far ρ y with
    | true => exact Or.inr ⟨[], y, l, by simp, by simp, hy⟩
    | false =>
      rcases ih with h | ⟨s, q, l', rfl, h1, h2⟩
      · exact Or.inl (by simpa [hy] using h)
      · exact Or.inr ⟨y :: s, q, l', by simp, by simpa [hy] using h1, h2⟩

theorem filter_near {s : List ℂ} (hs : ∀ z ∈ s, far ρ z = false) : s.filter (far ρ) = [] := by
  rw [List.filter_eq_nil_iff]
  intro z hz
  simp [hs z hz]

theorem tail_near (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α)
    (hR : R ≤ 2) (hρ : 0 < ρ) {l : List ℂ} {p : ℂ} (hp : InW R α p) (hp' : 2 * ρ < p.re)
    (hl : ∀ z ∈ l, InW R α z) (hs : ∀ z ∈ l, far ρ z = false) :
    |edgeSum (devVar D d) p l 0 - g| ≤
      5 * B₁ * (edgeSum dist p l 0 - edgeSum dist p (l.filter (far ρ)) 0)
        + 2 * α * B₂ * edgeSum dist p l 0 + 6 * B₁ * α := by
  have h1 := path_down h hB₁ hB₂ hα hR 0 l p hp hl
  rw [Complex.zero_re, h.zero, h.const p.re (by linarith), zero_sub, zero_sub,
    ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
  have h2 := dist_zero_le hα hR hp
  have h3 := dist_le_edgeSum 0 l p
  rw [dist_comm] at h2
  rw [filter_near hs]
  simp only [edgeSum]
  have h4 := mul_le_mul_of_nonneg_left h2 hB₁
  have h5 := mul_le_mul_of_nonneg_left h3 hB₁
  linarith

/-- The part of a route after a far point. -/
theorem tail_bound (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α)
    (hR : R ≤ 2) (hρ : 0 < ρ) (hαR : 4 * α * R ≤ ρ) (n : ℕ) : ∀ (l : List ℂ) (p : ℂ),
    l.length ≤ n → InW R α p → 2 * ρ < p.re → (∀ z ∈ l, InW R α z) →
    |edgeSum (devVar D d) p l 0 - g| ≤
      5 * B₁ * (edgeSum dist p l 0 - edgeSum dist p (l.filter (far ρ)) 0)
        + 2 * α * B₂ * edgeSum dist p l 0 + 6 * B₁ * α := by
  induction n with
  | zero =>
    intro l p hl hp hp' _
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    exact tail_near h hB₁ hB₂ hα hR hρ hp hp' (by simp) (by simp)
  | succ n ih =>
    intro l p hl hp hp' hlW
    rcases split_far (ρ := ρ) l with hs | ⟨s, q, l', rfl, hs, hq⟩
    · exact tail_near h hB₁ hB₂ hα hR hρ hp hp' hlW hs
    · have hqW := hlW q (by simp)
      have hq' : 2 * ρ < q.re := by simpa [far] using hq
      have h1 := abs_le.1 (excursion h hB₁ hB₂ hα hR hρ hαR hp hqW hp' hq'
        (s := s) fun z hz => hlW z (by simp [hz]))
      have h2 := abs_le.1 (ih l' q (by simp at hl; omega) hqW hq' fun z hz => hlW z (by simp [hz]))
      rw [List.filter_append, filter_near hs, List.nil_append, List.filter_cons_of_pos hq,
        edgeSum_append, edgeSum_append]
      simp only [edgeSum]
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem abs_g_le (h : Dev B₁ B₂ ρ g D d) (hρ : 0 < ρ) : |g| ≤ B₁ * ρ := by
  have := h.lip ρ 0
  rwa [h.const ρ le_rfl, h.zero, sub_zero, sub_zero, abs_of_pos hρ] at this

/-- Contribution of one route. -/
theorem route_bound (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α)
    (hR0 : 0 < R) (hR : R ≤ 2) (hρ : 0 < ρ) (hαR : 4 * α * R ≤ ρ) {l : List ℂ}
    (hl : ∀ z ∈ l, InW R α z) :
    |edgeSum (devVar D d) 0 l 0 - 2 * g| ≤
      5 * B₁ * (edgeSum dist 0 l 0 - edgeSum dist 0 (l.filter (far ρ)) 0)
        + 2 * α * B₂ * edgeSum dist 0 l 0 + 12 * B₁ * α
        + (if l.any (far ρ) then 0 else 2 * B₁ * ρ) := by
  rcases split_far (ρ := ρ) l with hs | ⟨s, q, l', rfl, hs, hq⟩
  · have h1 := abs_le.1 (path_up h hB₁ hB₂ hα hR (inW_zero hR0) l 0 hl)
    have h2 := abs_le.1 (abs_g_le h hρ)
    have h3 := dist_le_edgeSum 0 l 0
    have hn : l.any (far ρ) = false := by
      rw [List.any_eq_false]
      exact fun z hz => by simp [hs z hz]
    rw [filter_near hs, hn]
    simp only [edgeSum, dist_self, sub_self, sub_zero] at h1 h3 ⊢
    have h4 := mul_nonneg hB₁ h3
    have h5 : 0 ≤ B₁ * α := by positivity
    simp only [Bool.false_eq_true, ite_false]
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  · have hqW := hl q (by simp)
    have hq' : 2 * ρ < q.re := by simpa [far] using hq
    have h1 := path_up h hB₁ hB₂ hα hR hqW s 0 fun z hz => hl z (by simp [hz])
    have h2 := abs_le.1 (tail_bound h hB₁ hB₂ hα hR hρ hαR l'.length l' q le_rfl hqW hq'
      fun z hz => hl z (by simp [hz]))
    rw [Complex.zero_re, h.zero, h.const q.re (by linarith), sub_zero, sub_zero] at h1
    have h1 := abs_le.1 h1
    have h3 := mul_le_mul_of_nonneg_left (dist_zero_le hα hR hqW) hB₁
    have h4 := mul_le_mul_of_nonneg_left (dist_le_edgeSum q s 0) hB₁
    have hn : (s ++ q :: l').any (far ρ) = true := by simp [hq]
    rw [hn, List.filter_append, filter_near hs, List.nil_append, List.filter_cons_of_pos hq,
      edgeSum_append, edgeSum_append]
    simp only [edgeSum, ite_true]
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- Contribution of all routes, in terms of the saving obtained by deleting near points. -/
theorem planSum_dev_bound (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α)
    (hR0 : 0 < R) (hR : R ≤ 2) (hρ : 0 < ρ) (hαR : 4 * α * R ≤ ρ) (P : List (List ℂ))
    (hP : ∀ r ∈ P, ∀ z ∈ r, InW R α z) :
    |planSum (devVar D d) P - 2 * g * P.length| ≤
      5 * B₁ * (planSum dist P - planSum dist (P.map (List.filter (far ρ))))
        + 2 * α * B₂ * planSum dist P + 12 * B₁ * α * P.length
        + 2 * B₁ * ρ * (P.filter fun r => !r.any (far ρ)).length := by
  induction P with
  | nil => simp [planSum]
  | cons r P ih =>
    have h1 := abs_le.1 (route_bound h hB₁ hB₂ hα hR0 hR hρ hαR (hP r (by simp)))
    have h2 := abs_le.1 (ih fun r' hr' => hP r' (by simp [hr']))
    simp only [List.map_cons, planSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases hr : r.any (far ρ) with
    | true =>
      rw [List.filter_cons_of_neg (by simp [hr])]
      simp only [hr, ite_true] at h1
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    | false =>
      rw [List.filter_cons_of_pos (by simp [hr])]
      simp only [hr, Bool.false_eq_true, ite_false] at h1
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

end Path

/-! ### Near points of a plan -/

/-- For a plan whose cost is within `ε` of the optimum, deleting the near points saves at most
the optimal cost of the near points plus `ε`. -/
theorem saving_le {k : ℕ} (hk : 1 ≤ k) {ρ ε : ℝ} {x : Multiset ℂ} {P : List (List ℂ)}
    (hP : IsPlan k x P) (hc : planSum dist P ≤ opt 0 k x + ε)
    [DecidablePred fun z : ℂ => z.re ≤ 2 * ρ] :
    planSum dist P - planSum dist (P.map (List.filter (far ρ))) ≤
      opt 0 k (x.filter fun z => z.re ≤ 2 * ρ) + ε := by
  have h1 : IsPlan k (x.filter fun z => ¬ z.re ≤ 2 * ρ) (P.map (List.filter (far ρ))) := by
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      exact (List.length_filter_le _ _).trans (hP.1 r' hr')
    · rw [← hP.2, Multiset.filter_coe, ← List.filter_flatten]
      congr 1
      exact List.filter_congr fun z _ => by simp [far]
  have h2 := opt_le_of_plan (O := 0) h1
  rw [planCost_eq_planSum] at h2
  have h3 := (opt_adm 0 hk).subadd (x.filter fun z => z.re ≤ 2 * ρ)
    (x.filter fun z => ¬ z.re ≤ 2 * ρ)
  rw [Multiset.filter_add_not] at h3
  linarith

/-- The number of routes which serve only near points. -/
theorem near_routes_le {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} {x : Multiset ℂ} {P : List (List ℂ)}
    (hP : IsPlan k x P) (hM : Merged k P) [DecidablePred fun z : ℂ => z.re ≤ 2 * ρ] :
    ((P.filter fun r => !r.any (far ρ)).length : ℝ) ≤
      2 * ((x.filter fun z => z.re ≤ 2 * ρ).card : ℝ) / k + 1 := by
  have hsub : (P.filter fun r => !r.any (far ρ)).Sublist P := List.filter_sublist
  have h1 : IsPlan k ((P.filter fun r => !r.any (far ρ)).flatten : Multiset ℂ)
      (P.filter fun r => !r.any (far ρ)) :=
    ⟨fun r hr => hP.1 r (hsub.subset hr), rfl⟩
  have h2 : Merged k (P.filter fun r => !r.any (far ρ)) :=
    ⟨fun r hr => hM.1 r (hsub.subset hr), hM.2.sublist hsub⟩
  refine (Merged.length_le hk h1 h2).trans ?_
  have h3 : ((P.filter fun r => !r.any (far ρ)).flatten : Multiset ℂ) ≤
      x.filter fun z => z.re ≤ 2 * ρ := by
    rw [Multiset.le_filter, ← hP.2]
    refine ⟨Multiset.coe_le.2 hsub.flatten.subperm, fun z hz => ?_⟩
    obtain ⟨r, hr, hzr⟩ := List.mem_flatten.1 (Multiset.mem_coe.1 hz)
    have hr2 := (List.mem_filter.1 hr).2
    simp only [Bool.not_eq_true', List.any_eq_false] at hr2
    simpa [far] using hr2 z hzr
  have h4 : (Multiset.card ((P.filter fun r => !r.any (far ρ)).flatten : Multiset ℂ) : ℝ) ≤
      (x.filter fun z => z.re ≤ 2 * ρ).card := by exact_mod_cast Multiset.card_le_card h3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  gcongr

/-- The part of the field which is constant away from the depot, on a nearly optimal plan. -/
theorem dev_bound {B₁ B₂ ρ g R α ε : ℝ} {D d : ℝ → ℝ} (h : Dev B₁ B₂ ρ g D d) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hα : 0 < α) (hR0 : 0 < R) (hR : R ≤ 2) (hρ : 0 < ρ) (hαR : 4 * α * R ≤ ρ)
    {k : ℕ} (hk : 1 ≤ k) {x : Multiset ℂ} {P : List (List ℂ)} (hP : IsPlan k x P)
    (hM : Merged k P) (hc : planSum dist P ≤ opt 0 k x + ε) (hx : ∀ z ∈ x, InW R α z)
    [DecidablePred fun z : ℂ => z.re ≤ 2 * ρ] :
    planSum (devVar D d) P ≤ 2 * g * P.length +
      (B₁ * (5 * (opt 0 k (x.filter fun z => z.re ≤ 2 * ρ) + ε)
          + 24 * α * ((x.card : ℝ) / k + 1)
          + 4 * ρ * (((x.filter fun z => z.re ≤ 2 * ρ).card : ℝ) / k + 1))
        + 2 * α * B₂ * (opt 0 k x + ε)) := by
  have hPx : ∀ r ∈ P, ∀ z ∈ r, InW R α z := fun r hr z hz => hx z (by
    rw [← hP.2]
    exact Multiset.mem_coe.2 (List.mem_flatten.2 ⟨r, hr, hz⟩))
  have h1 := (abs_le.1 (planSum_dev_bound h hB₁ hB₂ hα hR0 hR hρ hαR P hPx)).2
  have h2 := mul_le_mul_of_nonneg_left (saving_le (ρ := ρ) hk hP hc) hB₁
  have h3 := mul_le_mul_of_nonneg_left (near_routes_le (ρ := ρ) hk hP hM)
    (mul_nonneg hB₁ hρ.le)
  have h4 := mul_le_mul_of_nonneg_left (Merged.length_le hk hP hM) (mul_nonneg hB₁ hα.le)
  have h5 := mul_le_mul_of_nonneg_left hc (mul_nonneg hα.le hB₂)
  have h6 : 0 ≤ B₁ * α := by positivity
  have h7 : 0 ≤ B₁ * ρ := by positivity
  rw [mul_div_assoc] at h3 h4
  linarith

/-! ### Assembly -/

/-- One deformation on a nearly optimal plan. -/
theorem single_bound {k : ℕ} {R α t E c : ℝ} {Tp Tm : ℂ → ℂ} {V : ℝ → ℝ}
    (hTp : Tp 0 = 0) (hTm : Tm 0 = 0)
    (hT : ∀ a b : ℂ, (a = 0 ∨ (0 < a.re ∧ a.re < R ∧ |a.im| ≤ α * a.re)) →
      (b = 0 ∨ (0 < b.re ∧ b.re < R ∧ |b.im| ≤ α * b.re)) →
      (dist (Tp a) (Tp b) + dist (Tm a) (Tm b)) / 2 ≤
        dist a b + t * firstVar (axisField V) a b + E * dist a b)
    {x : Multiset ℂ} {P : List (List ℂ)} (hP : IsPlan k x P)
    (hx : ∀ z ∈ x, 0 < z.re ∧ z.re < R ∧ |z.im| ≤ α * z.re) :
    (opt 0 k (x.map Tp) + opt 0 k (x.map Tm)) / 2 ≤
      (1 + E) * planSum dist P + t * c * planSum linVar P
        + t * planSum (devVar (fun r => V r - c * r) (fun r => deriv V r - c)) P := by
  have h1 := opt_map_le_planSum hP Tp hTp
  have h2 := opt_map_le_planSum hP Tm hTm
  have h3 : planSum (fun a b => dist (Tp a) (Tp b) + dist (Tm a) (Tm b)) P ≤
      planSum (fun a b => (2 * (1 + E)) * dist a b + ((2 * t * c) * linVar a b
        + (2 * t) * devVar (fun r => V r - c * r) (fun r => deriv V r - c) a b)) P := by
    refine planSum_le (S := fun z => z = 0 ∨ (0 < z.re ∧ z.re < R ∧ |z.im| ≤ α * z.re))
      (Or.inl rfl) (fun a b ha hb => ?_) fun r hr z hz => Or.inr (hx z ?_)
    · have := hT a b ha hb
      rw [firstVar_split V c] at this
      linarith
    · rw [← hP.2]
      exact Multiset.mem_coe.2 (List.mem_flatten.2 ⟨r, hr, hz⟩)
  rw [planSum_add, planSum_add, planSum_add, planSum_mul, planSum_mul, planSum_mul] at h3
  linarith

/-- The identity part and the route-count part after summation. -/
theorem assemble_main {t A S Sg G L o od ε Q N n : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (ho : 0 ≤ o)
    (hL : L ≤ o + ε) (hn : 0 ≤ n) (hQ : |Q| ≤ L)
    (hQ' : t * Q ≤ L - od + 3 / 2 * t ^ 2 * L) (hN : n ≤ N) (hN' : N ≤ 2 * n + 1) :
    t * Q * S + 2 * t * N * Sg ≤ A * (o - od) + 2 * t * max (G * n) (G * (2 * n + 1))
      + 24 * t * (|S - A| + t * A) * o + 24 * t * |Sg - G| * (n + 1)
      + (A + 3 / 2 * t ^ 2 * A + t * |S - A|) * ε := by
  have h1 : Q * (S - A) ≤ (o + ε) * |S - A| :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hQ.trans hL) (abs_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left hQ' hA
  have h3 := mul_le_mul_of_nonneg_left hL hA
  have h4 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ t ^ 2 * A)
  have h5 : N * (Sg - G) ≤ (2 * n + 1) * |Sg - G| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (hn.trans hN)).trans
      (mul_le_mul_of_nonneg_right hN' (abs_nonneg _))
  have h6 : N * G ≤ max (G * n) (G * (2 * n + 1)) := by
    rcases le_total 0 G with hG | hG
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have h1 := mul_le_mul_of_nonneg_left h1 ht.le
  have h5 := mul_le_mul_of_nonneg_left h5 ht.le
  have h6 := mul_le_mul_of_nonneg_left h6 ht.le
  have p1 : 0 ≤ t * |S - A| * o := by positivity
  have p2 : 0 ≤ t ^ 2 * A * o := by positivity
  have p3 : 0 ≤ t * |Sg - G| * n := by positivity
  have p4 : 0 ≤ t * |Sg - G| := by positivity
  linarith

/-- The error terms after summation. -/
theorem assemble_err {t E B₁ B₂ α ρ L o on ε n n₀ c : ℝ} (ht : 0 < t) (hE : 0 ≤ E)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hα : 0 < α) (hρ : 0 < ρ) (ho : 0 ≤ o) (hon : 0 ≤ on)
    (hL : L ≤ o + ε) (hn₀ : 0 ≤ n₀) (hc : 0 ≤ c) :
    c * ((1 + E) * L - o + t * (B₁ * (5 * (on + ε) + 24 * α * (n + 1) + 4 * ρ * (n₀ + 1))
        + 2 * α * B₂ * (o + ε))) ≤
      24 * c * (t * B₁ * on + t * B₁ * ρ * (n₀ + 1) + t * B₁ * α * (n + 1)
        + (E + t * B₂ * α) * o)
      + c * (1 + E + 5 * t * B₁ + 2 * t * α * B₂) * ε := by
  have h1 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 1 + E)
  have p1 : 0 ≤ t * B₁ * on := by positivity
  have p2 : 0 ≤ t * B₁ * ρ * (n₀ + 1) := by positivity
  have p3 : 0 ≤ E * o := by positivity
  have p4 : 0 ≤ t * B₂ * α * o := by positivity
  have key : (1 + E) * L - o + t * (B₁ * (5 * (on + ε) + 24 * α * (n + 1) + 4 * ρ * (n₀ + 1))
        + 2 * α * B₂ * (o + ε)) ≤
      24 * (t * B₁ * on + t * B₁ * ρ * (n₀ + 1) + t * B₁ * α * (n + 1)
        + (E + t * B₂ * α) * o) + (1 + E + 5 * t * B₁ + 2 * t * α * B₂) * ε := by
    linarith
  have := mul_le_mul_of_nonneg_left key hc
  linarith

theorem le_of_forall_eps {a b K : ℝ} (hK : 0 ≤ K) (h : ∀ ε : ℝ, 0 < ε → a ≤ b + K * ε) :
    a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h (ε / (K + 1)) (by positivity)
  have h2 : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end VariationAux

open Classical in
/-- Pointwise first variation, summed over a finite family of deformations of one thin wedge. -/
theorem variation : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ι : Type) [Fintype ι] (k : ℕ), 1 ≤ k →
    ∀ (R α ρ t E B₁ B₂ A G : ℝ), 0 < R → R ≤ 2 → 0 < α → α ≤ 1 → 0 < ρ → 4 * α * R ≤ ρ →
    0 < t → t ≤ 1 / 2 → 0 ≤ E → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ A →
    ∀ (Tp Tm : ι → ℂ → ℂ) (V : ι → ℝ → ℝ) (cid cg : ι → ℝ),
    (∀ l, Tp l 0 = 0) → (∀ l, Tm l 0 = 0) → (∀ l, Differentiable ℝ (V l)) → (∀ l, V l 0 = 0) →
    (∀ l r, ρ ≤ r → V l r = cid l * r + cg l) → (∀ l r, |deriv (V l) r - cid l| ≤ B₁) →
    (∀ l r s, |deriv (V l) r - deriv (V l) s| ≤ B₂ * |r - s|) →
    (∀ l, ∀ a b : ℂ, (a = 0 ∨ (0 < a.re ∧ a.re < R ∧ |a.im| ≤ α * a.re)) →
      (b = 0 ∨ (0 < b.re ∧ b.re < R ∧ |b.im| ≤ α * b.re)) →
      (dist (Tp l a) (Tp l b) + dist (Tm l a) (Tm l b)) / 2 ≤
        dist a b + t * firstVar (axisField (V l)) a b + E * dist a b) →
    ∀ x : Multiset ℂ, (∀ z ∈ x, 0 < z.re ∧ z.re < R ∧ |z.im| ≤ α * z.re) →
    ∑ l, ((opt 0 k (x.map (Tp l)) + opt 0 k (x.map (Tm l))) / 2 - opt 0 k x) ≤
      A * (opt 0 k x - opt 0 k (x.map (diagC t)))
      + 2 * t * max (G * ((x.card : ℝ) / k)) (G * (2 * (x.card : ℝ) / k + 1))
      + C₀ * t * (|∑ l, cid l - A| + t * A) * opt 0 k x
      + C₀ * t * |∑ l, cg l - G| * ((x.card : ℝ) / k + 1)
      + C₀ * Fintype.card ι * (t * B₁ * opt 0 k (x.filter fun z => z.re ≤ 2 * ρ)
        + t * B₁ * ρ * (((x.filter fun z => z.re ≤ 2 * ρ).card : ℝ) / k + 1)
        + t * B₁ * α * ((x.card : ℝ) / k + 1)
        + (E + t * B₂ * α) * opt 0 k x) := by
  refine ⟨24, by norm_num, ?_⟩
  intro ι _ k hk R α ρ t E B₁ B₂ A G hR0 hR hα _ hρ hαR ht _ hE hB₁ hB₂ hA Tp Tm V cid cg
    hTp hTm hV hV0 hVc hV1 hV2 hT x hx
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hxW : ∀ z ∈ x, VariationAux.InW R α z := fun z hz =>
    ⟨(hx z hz).1.le, (hx z hz).2.1.le, (hx z hz).2.2⟩
  refine VariationAux.le_of_forall_eps
    (K := (A + 3 / 2 * t ^ 2 * A + t * |∑ l, cid l - A|)
      + (Fintype.card ι : ℝ) * (1 + E + 5 * t * B₁ + 2 * t * α * B₂)) (by positivity)
    fun ε hε => ?_
  obtain ⟨P, hP, hM, hcost⟩ := exists_merged_plan 0 hk x hε
  rw [planCost_eq_planSum] at hcost
  have hone : ∀ l, (opt 0 k (x.map (Tp l)) + opt 0 k (x.map (Tm l))) / 2 - opt 0 k x ≤
      ((1 + E) * planSum dist P - opt 0 k x
        + t * (B₁ * (5 * (opt 0 k (x.filter fun z => z.re ≤ 2 * ρ) + ε)
          + 24 * α * ((x.card : ℝ) / k + 1)
          + 4 * ρ * (((x.filter fun z => z.re ≤ 2 * ρ).card : ℝ) / k + 1))
        + 2 * α * B₂ * (opt 0 k x + ε)))
      + (t * planSum VariationAux.linVar P) * cid l + (2 * t * P.length) * cg l := fun l => by
    have h1 := VariationAux.single_bound (c := cid l) (hTp l) (hTm l) (hT l) hP hx
    have h2 := mul_le_mul_of_nonneg_left (VariationAux.dev_bound
      (VariationAux.dev_of (hV l) (hV0 l) (hVc l) (hV1 l) (hV2 l))
      hB₁ hB₂ hα hR0 hR hρ hαR hk hP hM hcost.le hxW) ht.le
    linarith
  refine (Finset.sum_le_sum fun l _ => hone l).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have hN' := Merged.length_le hk hP hM
  rw [mul_div_assoc] at hN' ⊢
  have m1 := VariationAux.assemble_main (S := ∑ l, cid l) (Sg := ∑ l, cg l) (G := G) ht hA
    (opt_nonneg 0 k x) hcost.le (by positivity) (VariationAux.abs_planSum_linVar_le P)
    (VariationAux.planSum_diagC_le ht hP) (IsPlan.card_div_le hk hP) hN'
  have m2 := VariationAux.assemble_err (n := (x.card : ℝ) / k) ht hE hB₁ hB₂ hα hρ
    (opt_nonneg 0 k x)
    (opt_nonneg 0 k (x.filter fun z => z.re ≤ 2 * ρ)) hcost.le
    (by positivity : 0 ≤ ((x.filter fun z => z.re ≤ 2 * ρ).card : ℝ) / k)
    (Nat.cast_nonneg (Fintype.card ι))
  linarith

end AngularPartitionConjectureCounterexample
