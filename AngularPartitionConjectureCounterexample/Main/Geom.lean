/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Basic

/-! # Cones at points of the unit square -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.MainAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

/-- Reflection in the coordinate axes according to two signs. -/
def flip (σ τ : ℝ) (z : ℂ) : ℂ := ⟨σ * z.re, τ * z.im⟩

/-- The cone of slopes in `(m, m']`. -/
def cn (m m' : ℝ) : Set ℂ := {z | 0 < z.re ∧ m * z.re < z.im ∧ z.im ≤ m' * z.re}

/-- The cone `cn m m'` cut at abscissa `h`, reflected and moved to `p`. -/
def piece (σ τ : ℝ) (p : ℂ) (h m m' : ℝ) : Set ℂ :=
  {z | flip σ τ (z - p) ∈ cn m m' ∧ (flip σ τ (z - p)).re < h}

/-- Points of the square in strips around the four lines which define `piece`. The strips follow
the whole lines, not only the sides of `piece`. -/
def strip (σ τ : ℝ) (p : ℂ) (h m m' r : ℝ) : Set ℂ :=
  {z | z ∈ unitSquare ∧ (|(flip σ τ (z - p)).re| ≤ r ∨ |(flip σ τ (z - p)).re - h| ≤ r ∨
    |(flip σ τ (z - p)).im - m * (flip σ τ (z - p)).re| ≤ 2 * r ∨
    |(flip σ τ (z - p)).im - m' * (flip σ τ (z - p)).re| ≤ 2 * r)}

theorem flip_flip {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (z : ℂ) :
    flip σ τ (flip σ τ z) = z := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp [flip]

theorem continuous_flip (σ τ : ℝ) : Continuous (flip σ τ) := by
  have : flip σ τ = fun z : ℂ => ((σ * z.re : ℝ) : ℂ) + ((τ * z.im : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [flip]
  rw [this]
  fun_prop

theorem measurePreserving_flip {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    MeasurePreserving (flip σ τ) volume volume := by
  have hc : MeasurePreserving (fun z : ℂ => conj z) volume volume :=
    Complex.conjLIE.measurePreserving
  have hn : MeasurePreserving (fun z : ℂ => -z) volume volume :=
    Measure.measurePreserving_neg volume
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · have : flip 1 1 = id := by funext z; apply Complex.ext <;> simp [flip]
    rw [this]; exact MeasurePreserving.id _
  · have : flip 1 (-1) = fun z : ℂ => conj z := by
      funext z; apply Complex.ext <;> simp [flip]
    rw [this]; exact hc
  · have : flip (-1) 1 = (fun z : ℂ => -z) ∘ fun z : ℂ => conj z := by
      funext z; apply Complex.ext <;> simp [flip]
    rw [this]; exact hn.comp hc
  · have : flip (-1) (-1) = fun z : ℂ => -z := by
      funext z; apply Complex.ext <;> simp [flip]
    rw [this]; exact hn

theorem dist_flip {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (a b : ℂ) :
    dist (flip σ τ a) (flip σ τ b) = dist a b := by
  have h1 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im]
  congr 1
  simp only [flip]
  linear_combination (a.re - b.re) ^ 2 * h1 + (a.im - b.im) ^ 2 * h2

theorem flip_zero (σ τ : ℝ) : flip σ τ 0 = 0 := by
  apply Complex.ext <;> simp [flip]

theorem flip_sub (σ τ : ℝ) (a b : ℂ) : flip σ τ (a - b) = flip σ τ a - flip σ τ b := by
  apply Complex.ext <;> simp [flip] <;> ring

theorem measurableSet_cn (m m' : ℝ) : MeasurableSet (cn m m') := by
  have h1 : Measurable fun z : ℂ => z.re := Complex.measurable_re
  have h2 : Measurable fun z : ℂ => z.im := Complex.measurable_im
  exact ((measurableSet_lt measurable_const h1).inter
    ((measurableSet_lt (h1.const_mul m) h2).inter (measurableSet_le h2 (h1.const_mul m'))))

theorem measurable_loc (σ τ : ℝ) (p : ℂ) : Measurable fun z : ℂ => flip σ τ (z - p) :=
  ((continuous_flip σ τ).comp (continuous_id.sub continuous_const)).measurable

theorem measurableSet_piece (σ τ : ℝ) (p : ℂ) (h m m' : ℝ) :
    MeasurableSet (piece σ τ p h m m') := by
  have h1 := measurable_loc σ τ p
  exact (h1 (measurableSet_cn m m')).inter
    (measurableSet_lt (Complex.measurable_re.comp h1) measurable_const)

theorem measurableSet_unitSquare : MeasurableSet unitSquare := by
  have h1 : Measurable fun z : ℂ => z.re := Complex.measurable_re
  have h2 : Measurable fun z : ℂ => z.im := Complex.measurable_im
  exact ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)).inter
    ((measurableSet_le measurable_const h2).inter (measurableSet_le h2 measurable_const))

theorem measurableSet_strip (σ τ : ℝ) (p : ℂ) (h m m' r : ℝ) :
    MeasurableSet (strip σ τ p h m m' r) := by
  have h1 := measurable_loc σ τ p
  have hre : Measurable fun z : ℂ => (flip σ τ (z - p)).re := Complex.measurable_re.comp h1
  have him : Measurable fun z : ℂ => (flip σ τ (z - p)).im := Complex.measurable_im.comp h1
  have hab : ∀ {f : ℂ → ℝ} (c : ℝ), Measurable f → MeasurableSet {z | |f z| ≤ c} :=
    fun c hf => measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  exact measurableSet_unitSquare.inter ((hab r hre).union ((hab r (hre.sub_const h)).union
    ((hab (2 * r) (him.sub (hre.const_mul m))).union (hab (2 * r) (him.sub (hre.const_mul m'))))))

theorem strip_subset (σ τ : ℝ) (p : ℂ) (h m m' r : ℝ) :
    strip σ τ p h m m' r ⊆ unitSquare := fun _ hz => hz.1

theorem volume_unitSquare : volume unitSquare = 1 := by
  have h : unitSquare = Complex.measurableEquivRealProd ⁻¹' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    ext z
    exact Iff.rfl
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

theorem measurableSet_amb : MeasurableSet amb := by
  have h1 : Measurable fun z : ℂ => |z.re| := continuous_abs.measurable.comp Complex.measurable_re
  have h2 : Measurable fun z : ℂ => |z.im| := continuous_abs.measurable.comp Complex.measurable_im
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)

theorem volume_amb : volume amb = 16 := by
  have h : amb = Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-2) 2 ×ˢ Set.Icc (-2) 2) := by
    ext z
    exact and_congr abs_le abs_le
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem norm_le_of_mem_square {z : ℂ} (hz : z ∈ unitSquare) : ‖z‖ ≤ 3 / 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [← abs_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num), ← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  nlinarith

theorem unitSquare_subset_ball : unitSquare ⊆ Metric.closedBall 0 4 := fun z hz => by
  have := norm_le_of_mem_square hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith

theorem amb_subset_ball : amb ⊆ Metric.closedBall 0 4 := fun z hz => by
  obtain ⟨h1, h2⟩ := hz
  have := Complex.norm_le_abs_re_add_abs_im z
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith

theorem isCompact_unitSquare : IsCompact unitSquare := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_closedBall.subset
    unitSquare_subset_ball)
  have h1 : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have h2 : Continuous fun z : ℂ => z.im := Complex.continuous_im
  exact ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)).inter
    ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))

/-- A graph strip over the unit interval has small area. -/
theorem volume_graph_strip (f : ℝ → ℝ) (hf : Measurable f) (r : ℝ) :
    volume {q : ℝ × ℝ | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |q.2 - f q.1| ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have hms : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |q.2 - f q.1| ≤ r} :=
    (measurable_fst measurableSet_Icc).inter (measurableSet_le
      (continuous_abs.measurable.comp (measurable_snd.sub (hf.comp measurable_fst)))
      measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hms]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |q.2 - f q.1| ≤ r})
      ≤ ∫⁻ x, (Set.Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * r)) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx]
          calc _ ≤ volume (Set.Icc (f x - r) (f x + r)) := by
                refine measure_mono fun y hy => ?_
                have := abs_le.1 hy.2
                simp only at this
                exact ⟨by linarith [this.1], by linarith [this.2]⟩
            _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_Icc]; congr 1; ring
        · rw [Set.indicator_of_notMem hx]
          refine le_of_eq ?_
          convert measure_empty (μ := (volume : Measure ℝ))
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hx h.1
    _ = ENNReal.ofReal (2 * r) := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]; simp

theorem volume_strip_im (f : ℝ → ℝ) (hf : Measurable f) (r : ℝ) :
    volume {z : ℂ | z ∈ unitSquare ∧ |z.im - f z.re| ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have hms : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |q.2 - f q.1| ≤ r} :=
    (measurable_fst measurableSet_Icc).inter (measurableSet_le
      (continuous_abs.measurable.comp (measurable_snd.sub (hf.comp measurable_fst)))
      measurable_const)
  refine le_trans ?_ (volume_graph_strip f hf r)
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hms.nullMeasurableSet]
  exact measure_mono fun z hz => ⟨hz.1.1, hz.2⟩

theorem volume_strip_re (c r : ℝ) :
    volume {z : ℂ | z ∈ unitSquare ∧ |z.re - c| ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have hms : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |q.2 - c| ≤ r} :=
    (measurable_fst measurableSet_Icc).inter (measurableSet_le
      (continuous_abs.measurable.comp (measurable_snd.sub measurable_const))
      measurable_const)
  refine le_trans ?_ (volume_graph_strip (fun _ => c) measurable_const r)
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have hcomp := hsw.comp Complex.volume_preserving_equiv_real_prod
  rw [← hcomp.measure_preimage hms.nullMeasurableSet]
  exact measure_mono fun z hz => ⟨hz.1.2, hz.2⟩

theorem abs_sign_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ) : |σ * x| = |x| := by
  rcases hσ with rfl | rfl <;> simp

theorem volume_strip_le {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (p : ℂ)
    (h m m' : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (strip σ τ p h m m' r) ≤ 12 * r := by
  have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ1 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hline : ∀ m : ℝ, ∀ z : ℂ, |(flip σ τ (z - p)).im - m * (flip σ τ (z - p)).re|
      = |z.im - (p.im + τ * m * σ * (z.re - p.re))| := by
    intro m z
    rw [← abs_sign_mul hτ (z.im - _)]
    congr 1
    simp only [flip, Complex.sub_re, Complex.sub_im]
    linear_combination (m * σ * (z.re - p.re)) * hτ1
  have hv : ∀ c : ℝ, ∀ z : ℂ, |(flip σ τ (z - p)).re - c| = |z.re - (p.re + σ * c)| := by
    intro c z
    rw [← abs_sign_mul hσ (z.re - _)]
    congr 1
    simp only [flip, Complex.sub_re]
    linear_combination c * hσ1
  have hmeas : ∀ m : ℝ, Measurable fun x : ℝ => p.im + τ * m * σ * (x - p.re) := fun m => by
    fun_prop
  have hsub : strip σ τ p h m m' r ⊆
      ({z : ℂ | z ∈ unitSquare ∧ |z.re - (p.re + σ * 0)| ≤ r} ∪
        {z : ℂ | z ∈ unitSquare ∧ |z.re - (p.re + σ * h)| ≤ r}) ∪
      ({z : ℂ | z ∈ unitSquare ∧ |z.im - (p.im + τ * m * σ * (z.re - p.re))| ≤ 2 * r} ∪
        {z : ℂ | z ∈ unitSquare ∧ |z.im - (p.im + τ * m' * σ * (z.re - p.re))| ≤ 2 * r}) := by
    rintro z ⟨hz, h1 | h1 | h1 | h1⟩
    · refine Or.inl (Or.inl ⟨hz, ?_⟩)
      rw [← hv, sub_zero]; exact h1
    · refine Or.inl (Or.inr ⟨hz, ?_⟩)
      rw [← hv]; exact h1
    · refine Or.inr (Or.inl ⟨hz, ?_⟩)
      rw [← hline]; exact h1
    · refine Or.inr (Or.inr ⟨hz, ?_⟩)
      rw [← hline]; exact h1
  have hbound : volume (strip σ τ p h m m' r) ≤ ENNReal.ofReal (12 * r) := by
    calc _ ≤ _ := measure_mono hsub
      _ ≤ (ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * r))
          + (ENNReal.ofReal (2 * (2 * r)) + ENNReal.ofReal (2 * (2 * r))) :=
        (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (volume_strip_re _ r) (volume_strip_re _ r)))
          ((measure_union_le _ _).trans (add_le_add
            (volume_strip_im (fun x => p.im + τ * m * σ * (x - p.re)) (hmeas m) (2 * r))
            (volume_strip_im (fun x => p.im + τ * m' * σ * (x - p.re)) (hmeas m') (2 * r)))))
      _ = ENNReal.ofReal (12 * r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

theorem flip_near {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {O p z : ℂ} {r : ℝ}
    (hr : dist O p ≤ r) :
    |(flip σ τ (z - p)).re - (flip σ τ (z - O)).re| ≤ r ∧
    |(flip σ τ (z - p)).im - (flip σ τ (z - O)).im| ≤ r := by
  have h1 := Complex.abs_re_le_norm (O - p)
  have h2 := Complex.abs_im_le_norm (O - p)
  rw [← Complex.dist_eq] at h1 h2
  constructor
  · have : (flip σ τ (z - p)).re - (flip σ τ (z - O)).re = σ * (O - p).re := by
      simp only [flip, Complex.sub_re]; ring
    rw [this, abs_sign_mul hσ]; linarith
  · have : (flip σ τ (z - p)).im - (flip σ τ (z - O)).im = τ * (O - p).im := by
      simp only [flip, Complex.sub_im]; ring
    rw [this, abs_sign_mul hτ]; linarith

/-- A line of slope in `[0,1]` which separates two points at distance `r` is close to both. -/
theorem line_near {x y x' y' m r : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hx : |x - x'| ≤ r)
    (hy : |y - y'| ≤ r) : |(y - m * x) - (y' - m * x')| ≤ 2 * r := by
  have h1 : (y - m * x) - (y' - m * x') = (y - y') - m * (x - x') := by ring
  have h2 : |m * (x - x')| ≤ r := by
    rw [abs_mul, abs_of_nonneg hm0]
    nlinarith [abs_nonneg (x - x')]
  rw [h1]
  linarith [abs_sub (y - y') (m * (x - x'))]

theorem piece_near {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {O p z : ℂ}
    {h m m' r : ℝ} (hr : dist O p ≤ r) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hm0' : 0 ≤ m')
    (hm1' : m' ≤ 1) (hz : z ∈ unitSquare) (hp : z ∈ piece σ τ p h m m') :
    flip σ τ (z - O) ∈ cn m m' ∨ z ∈ strip σ τ p h m m' r := by
  obtain ⟨h1, h2⟩ := flip_near hσ hτ (z := z) hr
  have l1 := abs_le.1 (line_near hm0 hm1 h1 h2)
  have l2 := abs_le.1 (line_near hm0' hm1' h1 h2)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := hp
  rw [abs_le] at h1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c1, c2⟩ := hcon
  have c3 : ¬ (|(flip σ τ (z - p)).re| ≤ r ∨ |(flip σ τ (z - p)).re - h| ≤ r ∨
    |(flip σ τ (z - p)).im - m * (flip σ τ (z - p)).re| ≤ 2 * r ∨
    |(flip σ τ (z - p)).im - m' * (flip σ τ (z - p)).re| ≤ 2 * r) := fun hh => c2 ⟨hz, hh⟩
  simp only [not_or, abs_le, not_and, not_le] at c3
  obtain ⟨d1, -, d2, d3⟩ := c3
  have hr0 : 0 ≤ r := dist_nonneg.trans hr
  refine c1 ⟨?_, ?_, ?_⟩
  · linarith [d1 (by linarith), h1.2]
  · linarith [d2 (by linarith), l1.2]
  · by_contra h5
    linarith [d3 (by linarith [l2.1, l2.2]), l2.1, l2.2]

theorem near_piece {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {O p z : ℂ}
    {h m m' r : ℝ} (hr : dist O p ≤ r) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hm0' : 0 ≤ m')
    (hm1' : m' ≤ 1) (hz : z ∈ unitSquare) (hh : (flip σ τ (z - p)).re ≤ h)
    (hp : flip σ τ (z - O) ∈ cn m m') :
    z ∈ piece σ τ p h m m' ∨ z ∈ strip σ τ p h m m' r := by
  obtain ⟨h1, h2⟩ := flip_near hσ hτ (z := z) hr
  have l1 := abs_le.1 (line_near hm0 hm1 h1 h2)
  have l2 := abs_le.1 (line_near hm0' hm1' h1 h2)
  obtain ⟨a1, a2, a3⟩ := hp
  rw [abs_le] at h1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c1, c2⟩ := hcon
  have c3 : ¬ (|(flip σ τ (z - p)).re| ≤ r ∨ |(flip σ τ (z - p)).re - h| ≤ r ∨
    |(flip σ τ (z - p)).im - m * (flip σ τ (z - p)).re| ≤ 2 * r ∨
    |(flip σ τ (z - p)).im - m' * (flip σ τ (z - p)).re| ≤ 2 * r) := fun hh => c2 ⟨hz, hh⟩
  simp only [not_or, abs_le, not_and, not_le] at c3
  obtain ⟨d1, d4, d2, d3⟩ := c3
  have hr0 : 0 ≤ r := dist_nonneg.trans hr
  refine c1 ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · linarith [d1 (by linarith), h1.2]
  · linarith [d2 (by linarith [l1.1, l1.2]), l1.2]
  · by_contra h5
    linarith [d3 (by linarith [l2.1, l2.2]), l2.1, l2.2]
  · by_contra h5
    linarith [d4 (by linarith)]

/-- Room for a cone of half height at every point of the square. -/
theorem exists_room {p : ℂ} (hp : p ∈ unitSquare) :
    ∃ σ τ h : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ 1 / 2 ≤ h ∧ h ≤ 1 ∧
      (∀ z ∈ unitSquare, (flip σ τ (z - p)).re ≤ h) ∧
      ∀ m m' : ℝ, 0 ≤ m → m' ≤ 1 / 2 → piece σ τ p h m m' ⊆ unitSquare := by
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  have main : ∀ σ τ h : ℝ, (σ = 1 ∧ h = 1 - p.re ∨ σ = -1 ∧ h = p.re) →
      (τ = 1 ∧ p.im ≤ 1 / 2 ∨ τ = -1 ∧ 1 / 2 ≤ p.im) → h ≤ 1 →
      (∀ z ∈ unitSquare, (flip σ τ (z - p)).re ≤ h) ∧
      ∀ m m' : ℝ, 0 ≤ m → m' ≤ 1 / 2 → piece σ τ p h m m' ⊆ unitSquare := by
    intro σ τ h hσ hτ hh
    constructor
    · rintro z ⟨⟨z1, z2⟩, z3, z4⟩
      rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [flip, Complex.sub_re] <;> linarith
    · rintro m m' hm hm' z ⟨⟨z1, z2, z3⟩, z4⟩
      have e1 : 0 ≤ (flip σ τ (z - p)).im := by nlinarith
      have e2 : (flip σ τ (z - p)).im ≤ 1 / 2 := by nlinarith
      rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hτ with ⟨rfl, h5⟩ | ⟨rfl, h5⟩ <;>
        simp only [flip, Complex.sub_re, Complex.sub_im] at z1 z4 e1 e2 <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rcases le_total p.re (1 / 2) with h1 | h1 <;> rcases le_total p.im (1 / 2) with h2 | h2
  · exact ⟨1, 1, 1 - p.re, by simp, by simp, by linarith, by linarith,
      main _ _ _ (by simp) (Or.inl ⟨rfl, h2⟩) (by linarith)⟩
  · exact ⟨1, -1, 1 - p.re, by simp, by simp, by linarith, by linarith,
      main _ _ _ (by simp) (Or.inr ⟨rfl, h2⟩) (by linarith)⟩
  · exact ⟨-1, 1, p.re, by simp, by simp, by linarith, by linarith,
      main _ _ _ (by simp) (Or.inl ⟨rfl, h2⟩) (by linarith)⟩
  · exact ⟨-1, -1, p.re, by simp, by simp, by linarith, by linarith,
      main _ _ _ (by simp) (Or.inr ⟨rfl, h2⟩) (by linarith)⟩

end AngularPartitionConjectureCounterexample.MainAux
