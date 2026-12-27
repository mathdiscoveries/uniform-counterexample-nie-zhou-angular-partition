/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Sweep
public import AngularPartitionConjectureCounterexample.Main.Geom
public import AngularPartitionConjectureCounterexample.Main.Local

/-!
# The transfer lemma for finite partitions of the circle

Fix a depot `p` in the unit square, and for each capacity `k` select a scale `L` and a partition
from a finite list. The partitions are arbitrary finite partitions of the whole circle into
half-open arcs. For `⌊L² k²⌋` independent uniform customers in the unit square, suppose that the
loss of the sectors at `p` is at least `d k` with probability tending to one, for a fixed `d > 0`.
Then, with the same selection, at every depot of a fixed ball around `p` and for all block
parameters `M k ≥ 1` with `M k = o(k)`, the loss of the sweep heuristic is at least `d k / 2` with
probability tending to one.
-/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The half-open arc of the circle which starts at the angle `a` and ends before the angle `b`,
as a set of angles in `[0, 2π)`. For `0 ≤ a < 2π` and `a < b ≤ a + 2π` these are all half-open arcs
of positive length; the arc passes through the angle zero when `2π < b`. -/
def arc (a b : ℝ) : Set ℝ :=
  {θ | (0 ≤ θ ∧ θ < 2 * Real.pi) ∧ ((a ≤ θ ∧ θ < b) ∨ θ + 2 * Real.pi < b)}

/-- For `a > 0`, the full-turn arc from `a` to `2π + a` contains zero. -/
theorem zero_mem_arc {a : ℝ} (_ha : 0 < a) : (0 : ℝ) ∈ arc a (2 * Real.pi + a) :=
  ⟨⟨le_rfl, Real.two_pi_pos⟩, Or.inr (by linarith)⟩

/-- An arc is open at its right end. -/
theorem right_notMem_arc {a b : ℝ} : b ∉ arc a b := by
  rintro ⟨-, h | h⟩
  · exact lt_irrefl _ h.2
  · linarith [Real.two_pi_pos]

/-- A partition of the whole circle into finitely many half-open arcs of positive length. An arc
may wrap past angle zero. -/
structure ArcPartition where
  /-- The number of arcs. -/
  J : ℕ
  /-- The first angle of each arc. -/
  left : Fin J → ℝ
  /-- The end of each arc. -/
  right : Fin J → ℝ
  left_nonneg : ∀ i, 0 ≤ left i
  left_lt : ∀ i, left i < 2 * Real.pi
  left_lt_right : ∀ i, left i < right i
  right_le : ∀ i, right i ≤ left i + 2 * Real.pi
  existsUnique_mem : ∀ θ : ℝ, 0 ≤ θ → θ < 2 * Real.pi → ∃! i, θ ∈ arc (left i) (right i)

namespace ArcPartition

/-- The sector with apex `q` over the arc number `i`. The apex has polar angle zero. -/
def sector (P : ArcPartition) (q : ℂ) (i : Fin P.J) : Set ℂ :=
  {z | polarAngle q z ∈ arc (P.left i) (P.right i)}

/-- The sum over the sectors at `q` of the optimal costs of the customers in the sector. -/
noncomputable def sectorCost (P : ArcPartition) (q : ℂ) (k : ℕ) {n : ℕ} (V : Fin n → ℂ) : ℝ :=
  ∑ i, opt q k (restr V (P.sector q i))

/-- The directions of an arc, as a cone without its apex. -/
def cone (P : ArcPartition) (i : Fin P.J) : Set ℂ :=
  {w | w ≠ 0 ∧ polarAngle 0 w ∈ arc (P.left i) (P.right i)}

open Classical in
/-- The left ends of the arcs, their right ends, and their right ends shifted by `-2π`. On the
circle, membership in an arc can change only at these angles, but it need not change at each of
them. -/
noncomputable def cuts (P : ArcPartition) : Finset ℝ :=
  Finset.univ.biUnion fun i => {P.left i, P.right i, P.right i - 2 * Real.pi}

end ArcPartition

namespace TransferAux

/-- Signed distance of `w` from the line through the origin in the direction `c`. -/
noncomputable def ell (c : ℝ) (w : ℂ) : ℝ := Real.cos c * w.im - Real.sin c * w.re

theorem abs_ell_le (c : ℝ) (w : ℂ) : |ell c w| ≤ ‖w‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold ell
  nlinarith [sq_nonneg (Real.cos c * w.re + Real.sin c * w.im), Real.sin_sq_add_cos_sq c]

theorem ell_eq (c : ℝ) (O z : ℂ) :
    ell c (z - O) = ‖z - O‖ * Real.sin (polarAngle O z - c) := by
  have h := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 (Complex.arg (z - O))
  set m : ℤ := toIcoDiv Real.two_pi_pos 0 (Complex.arg (z - O)) with hm
  have h' : polarAngle O z = Complex.arg (z - O) - m * (2 * Real.pi) := by
    unfold polarAngle
    linarith
  rw [Real.sin_sub, h', Real.sin_sub_int_mul_two_pi, Real.cos_sub_int_mul_two_pi]
  have h1 := Complex.norm_mul_cos_arg (z - O)
  have h2 := Complex.norm_mul_sin_arg (z - O)
  unfold ell
  rw [← h1, ← h2]
  ring

theorem sin_nonpos_of {θ : ℝ} (h1 : Real.pi ≤ θ) (h2 : θ < 2 * Real.pi) : Real.sin θ ≤ 0 := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

/-- If `0 ≤ θ` and `θ' < 2π` have sines of the same strict sign, then `θ' - θ < π`. -/
theorem same_half {θ θ' : ℝ} (h0 : 0 ≤ θ) (h1' : θ' < 2 * Real.pi)
    (hs : 0 < Real.sin θ * Real.sin θ') : θ' - θ < Real.pi := by
  by_contra hc
  have hc : Real.pi ≤ θ' - θ := not_lt.1 hc
  have h1 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have h2 : Real.sin θ' ≤ 0 := sin_nonpos_of (by linarith) h1'
  have := mul_nonneg h1 (neg_nonneg.2 h2)
  linarith

theorem side_aux {θ θ' c : ℝ} (hl : θ ≤ θ') (hp : θ' - θ < Real.pi)
    (hs : 0 < Real.sin (θ - c) * Real.sin (θ' - c)) :
    (c ≤ θ ↔ c ≤ θ') ∧ (c < θ ↔ c < θ') := by
  have key : ∀ a b : ℝ, -Real.pi ≤ a → a ≤ 0 → 0 ≤ b → b ≤ Real.pi →
      Real.sin a * Real.sin b ≤ 0 := fun a b h1 h2 h3 h4 => by
    have h5 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 h1
    have h6 := Real.sin_nonneg_of_nonneg_of_le_pi h3 h4
    exact mul_nonpos_of_nonpos_of_nonneg h5 h6
  constructor
  · refine ⟨fun h => h.trans hl, fun h => ?_⟩
    by_contra hc
    have hc := not_le.1 hc
    linarith [key (θ - c) (θ' - c) (by linarith) (by linarith) (by linarith) (by linarith)]
  · refine ⟨fun h => h.trans_le hl, fun h => ?_⟩
    by_contra hc
    have hc := not_lt.1 hc
    linarith [key (θ - c) (θ' - c) (by linarith) (by linarith) (by linarith) (by linarith)]

theorem same_side_of_sin {θ θ' : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) (h0' : 0 ≤ θ')
    (h1' : θ' < 2 * Real.pi) (hz : 0 < Real.sin θ * Real.sin θ') {c : ℝ}
    (hs : 0 < Real.sin (θ - c) * Real.sin (θ' - c)) :
    (c ≤ θ ↔ c ≤ θ') ∧ (c < θ ↔ c < θ') := by
  rcases le_total θ θ' with hl | hl
  · exact side_aux hl (same_half h0 h1' hz) hs
  · rw [mul_comm] at hz hs
    have := side_aux hl (same_half h0' h1 hz) hs
    exact ⟨this.1.symm, this.2.symm⟩

theorem arc_iff {a b θ θ' : ℝ} (h : 0 ≤ θ ∧ θ < 2 * Real.pi) (h' : 0 ≤ θ' ∧ θ' < 2 * Real.pi)
    (ha : a ≤ θ ↔ a ≤ θ') (hb : b ≤ θ ↔ b ≤ θ')
    (hb' : b - 2 * Real.pi ≤ θ ↔ b - 2 * Real.pi ≤ θ') : θ ∈ arc a b ↔ θ' ∈ arc a b := by
  have e1 : θ < b ↔ θ' < b := by rw [← not_le, ← not_le, hb]
  have e2 : θ + 2 * Real.pi < b ↔ θ' + 2 * Real.pi < b := by
    rw [← lt_sub_iff_add_lt, ← lt_sub_iff_add_lt, ← not_le, ← not_le, hb']
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [ha, e1, e2]
  exact and_congr_left fun _ => ⟨fun _ => h', fun _ => h⟩

theorem cuts_mem (P : ArcPartition) (i : Fin P.J) :
    P.left i ∈ P.cuts ∧ P.right i ∈ P.cuts ∧ P.right i - 2 * Real.pi ∈ P.cuts := by
  classical
  unfold ArcPartition.cuts
  refine ⟨?_, ?_, ?_⟩ <;> refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩ <;> simp

/-- A point far from all lines through `p` in the directions of the cuts keeps its sector when the
apex moves. -/
theorem sector_moved (P : ArcPartition) {C : Finset ℝ} (h0 : (0 : ℝ) ∈ C) (hP : P.cuts ⊆ C)
    {p q z : ℂ} {t : ℝ} (hq : dist q p ≤ t) (hz : ∀ c ∈ C, t < |ell c (z - p)|)
    (i : Fin P.J) : z ∈ P.sector p i ↔ z ∈ P.sector q i := by
  have hprod : ∀ c ∈ C, 0 < Real.sin (polarAngle p z - c) * Real.sin (polarAngle q z - c) := by
    intro c hc
    have h1 := hz c hc
    have h2 : |ell c (z - p) - ell c (z - q)| ≤ t := by
      have e : ell c (z - p) - ell c (z - q) = ell c (q - p) := by
        unfold ell; simp only [Complex.sub_im, Complex.sub_re]; ring
      rw [e]
      exact (abs_ell_le c _).trans (by rwa [← Complex.dist_eq])
    have h3 : 0 < ell c (z - p) * ell c (z - q) := by
      have h4 := abs_le.1 h2
      rcases le_total 0 (ell c (z - p)) with h | h
      · rw [abs_of_nonneg h] at h1
        have : 0 ≤ t := dist_nonneg.trans hq
        exact mul_pos (by linarith) (by linarith)
      · rw [abs_of_nonpos h] at h1
        have : 0 ≤ t := dist_nonneg.trans hq
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [ell_eq, ell_eq] at h3
    have h5 : 0 ≤ ‖z - p‖ * ‖z - q‖ := by positivity
    by_contra hc'
    have := mul_nonpos_of_nonneg_of_nonpos h5 (not_lt.1 hc')
    linarith [show ‖z - p‖ * Real.sin (polarAngle p z - c)
      * (‖z - q‖ * Real.sin (polarAngle q z - c)) = ‖z - p‖ * ‖z - q‖
      * (Real.sin (polarAngle p z - c) * Real.sin (polarAngle q z - c)) by ring]
  have hzero := hprod 0 h0
  rw [sub_zero, sub_zero] at hzero
  have h1 := SweepAux.polarAngle_mem p z
  have h2 := SweepAux.polarAngle_mem q z
  have hside : ∀ c ∈ C, (c ≤ polarAngle p z ↔ c ≤ polarAngle q z) := fun c hc =>
    (same_side_of_sin h1.1 h1.2 h2.1 h2.2 hzero (hprod c hc)).1
  obtain ⟨ha, hb, hb'⟩ := cuts_mem P i
  exact arc_iff h1 h2 (hside _ (hP ha)) (hside _ (hP hb)) (hside _ (hP hb'))

/-! ## The cones are angular -/

theorem polarAngle_sub (O z : ℂ) : polarAngle 0 (z - O) = polarAngle O z := by
  unfold polarAngle; rw [sub_zero]

theorem polarAngle_exp {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
    polarAngle 0 (Complex.exp (θ * Complex.I)) = θ := by
  unfold polarAngle
  rw [sub_zero, Complex.arg_exp_mul_I, toIcoMod_toIocMod]
  exact (toIcoMod_eq_self Real.two_pi_pos).2 ⟨h0, by simpa using h1⟩

theorem angular_cone (P : ArcPartition) (i : Fin P.J) : IsAngular (P.cone i) where
  zero_notMem := fun h => h.1 rfl
  smul_mem := by
    rintro z ⟨h1, h2⟩ s hs
    refine ⟨mul_ne_zero (by exact_mod_cast hs.ne') h1, ?_⟩
    have : polarAngle 0 ((s : ℂ) * z) = polarAngle 0 z := by
      unfold polarAngle
      rw [sub_zero, sub_zero, Complex.arg_real_mul _ hs]
    rwa [this]
  finite_cuts := by
    refine ⟨P.cuts, fun θ θ' h0 h1 h0' h1' h => ?_⟩
    obtain ⟨ha, hb, hb'⟩ := cuts_mem P i
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [polarAngle_exp h0 h1, polarAngle_exp h0' h1']
    exact and_congr (by simp [Complex.exp_ne_zero])
      (arc_iff ⟨h0, h1⟩ ⟨h0', h1'⟩ (h _ ha).1 (h _ hb).1 (h _ hb').1)

theorem cone_disjoint (P : ArcPartition) :
    Pairwise fun i j => Disjoint (P.cone i) (P.cone j) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro w ⟨-, h1⟩ ⟨-, h2⟩
  have h := SweepAux.polarAngle_mem 0 w
  exact hij ((P.existsUnique_mem _ h.1 h.2).unique h1 h2)

/-- Customers at the depot do not matter for the sector sum. -/
theorem sectorCost_le_cones (P : ArcPartition) (q : ℂ) {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (V : Fin n → ℂ) :
    P.sectorCost q k V ≤ ∑ i, opt q k (restr V {z | z - q ∈ P.cone i}) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hA := opt_adm q hk
  have h1 : restr V (P.sector q i) ≤ restr V {z | z - q ∈ P.cone i} + restr V {q} := by
    refine MainAux.restr_le_add fun j hj => ?_
    by_cases h : V j = q
    · exact Or.inr h
    · refine Or.inl ⟨sub_ne_zero.2 h, ?_⟩
      rw [polarAngle_sub]
      exact hj
  have h2 := (hA.mono _ _ h1).trans (hA.subadd _ _)
  linarith [MainAux.opt_at_depot q hk V]

/-! ## The strip around the lines of the cuts -/

/-- The part of the unit square within distance `t` of the lines through `p` in the directions of
the set `C`. -/
def nearLines (C : Finset ℝ) (p : ℂ) (t : ℝ) : Set ℂ :=
  ⋃ c ∈ C, {z | z ∈ unitSquare ∧ |ell c (z - p)| ≤ t}

theorem nearLines_subset (C : Finset ℝ) (p : ℂ) (t : ℝ) : nearLines C p t ⊆ unitSquare :=
  Set.iUnion₂_subset fun _ _ _ hz => hz.1

theorem continuous_ell (c : ℝ) (p : ℂ) : Continuous fun z : ℂ => ell c (z - p) := by
  unfold ell
  exact (continuous_const.mul (Complex.continuous_im.comp (continuous_id.sub continuous_const))).sub
    (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)))

theorem measurableSet_nearLines (C : Finset ℝ) (p : ℂ) (t : ℝ) :
    MeasurableSet (nearLines C p t) :=
  Finset.measurableSet_biUnion _ fun c _ => MainAux.measurableSet_unitSquare.inter
    (isClosed_le (continuous_ell c p).abs continuous_const).measurableSet

theorem volume_strip_re_graph (f : ℝ → ℝ) (hf : Measurable f) (r : ℝ) :
    volume {z : ℂ | z ∈ unitSquare ∧ |z.re - f z.im| ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have hms : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |q.2 - f q.1| ≤ r} :=
    (measurable_fst measurableSet_Icc).inter (measurableSet_le
      (continuous_abs.measurable.comp (measurable_snd.sub (hf.comp measurable_fst)))
      measurable_const)
  refine le_trans ?_ (MainAux.volume_graph_strip f hf r)
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have hcomp := hsw.comp Complex.volume_preserving_equiv_real_prod
  rw [← hcomp.measure_preimage hms.nullMeasurableSet]
  exact measure_mono fun z hz => ⟨hz.1.2, hz.2⟩

theorem volume_strip_line (c : ℝ) (p : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    volume {z : ℂ | z ∈ unitSquare ∧ |ell c (z - p)| ≤ t} ≤ ENNReal.ofReal (4 * t) := by
  have hdiv : ∀ a x : ℝ, 1 / 2 ≤ |a| → |a * x| ≤ t → |x| ≤ 2 * t := fun a x h1 h2 => by
    rw [abs_mul] at h2
    nlinarith [abs_nonneg x]
  have hcs : 1 / 2 ≤ |Real.cos c| ∨ 1 / 2 ≤ |Real.sin c| := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    have h1 := Real.sin_sq_add_cos_sq c
    rw [← sq_abs (Real.sin c), ← sq_abs (Real.cos c)] at h1
    nlinarith [abs_nonneg (Real.sin c), abs_nonneg (Real.cos c), h.1, h.2]
  have e4 : 4 * t = 2 * (2 * t) := by ring
  rw [e4]
  rcases hcs with h | h
  · have h0 : Real.cos c ≠ 0 := fun h' => by rw [h', abs_zero] at h; norm_num at h
    refine le_trans (measure_mono ?_) (MainAux.volume_strip_im
      (fun x => p.im + Real.sin c / Real.cos c * (x - p.re)) (by fun_prop) (2 * t))
    refine fun z hz => ⟨hz.1, ?_⟩
    refine hdiv (Real.cos c) _ h (le_of_eq_of_le ?_ hz.2)
    congr 1
    unfold ell
    simp only [Complex.sub_im, Complex.sub_re]
    field_simp
    ring
  · have h0 : Real.sin c ≠ 0 := fun h' => by rw [h', abs_zero] at h; norm_num at h
    refine le_trans (measure_mono ?_) (volume_strip_re_graph
      (fun y => p.re + Real.cos c / Real.sin c * (y - p.im)) (by fun_prop) (2 * t))
    refine fun z hz => ⟨hz.1, ?_⟩
    refine hdiv (Real.sin c) _ h (le_of_eq_of_le ?_ hz.2)
    rw [← abs_neg]
    congr 1
    unfold ell
    simp only [Complex.sub_im, Complex.sub_re]
    field_simp
    ring

theorem volume_nearLines_le (C : Finset ℝ) (p : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (nearLines C p t) ≤ 4 * C.card * t := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc volume (nearLines C p t)
      ≤ ∑ c ∈ C, volume {z : ℂ | z ∈ unitSquare ∧ |ell c (z - p)| ≤ t} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ C, ENNReal.ofReal (4 * t) :=
        Finset.sum_le_sum fun c _ => volume_strip_line c p ht
    _ = ENNReal.ofReal (4 * C.card * t) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-! ## Moving the depot for a fixed sample -/

/-- Parts (i) and (ii): moving the depot from `p` to `q` lowers the loss of the sectors by at most a
term for the motion of the depot plus `P.J` times the optimal cost at `p` of the customers near the
lines. -/
theorem loss_moved (P : ArcPartition) {C : Finset ℝ} (h0 : (0 : ℝ) ∈ C) (hP : P.cuts ⊆ C)
    {p q : ℂ} {t : ℝ} (hq : dist q p ≤ t) {k : ℕ} (hk : 1 ≤ k) {D : ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ D * k ^ 2) {V : Fin n → ℂ} (hV : ∀ i, V i ∈ unitSquare) :
    P.sectorCost p k V - opt p k (customers V)
      ≤ P.sectorCost q k V - opt q k (customers V) + (P.J + 1) * (2 * t * (2 * D * k + 1))
        + P.J * opt p k (restr V (nearLines C p t)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : 0 ≤ t := dist_nonneg.trans hq
  have hA := opt_adm p hk
  have hmove : ∀ (O O' : ℂ) (S : Multiset ℂ), dist O O' ≤ t → S.card ≤ n →
      opt O k S ≤ opt O' k S + 2 * t * (2 * D * k + 1) := by
    intro O O' S hO hS
    refine (opt_depot_le O O' hk S).trans (add_le_add_right ?_ _)
    have hS' : (S.card : ℝ) ≤ D * k ^ 2 := le_trans (by exact_mod_cast hS) hn
    have h1 : 2 * (S.card : ℝ) / k ≤ 2 * D * k := by
      rw [div_le_iff₀ hk0]
      nlinarith
    have h2 : 0 ≤ 2 * (S.card : ℝ) / k := by positivity
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hsec : ∀ i, opt p k (restr V (P.sector p i)) ≤ opt q k (restr V (P.sector q i))
      + 2 * t * (2 * D * k + 1) + opt p k (restr V (nearLines C p t)) := by
    intro i
    have h1 : restr V (P.sector p i) ≤ restr V (P.sector q i) + restr V (nearLines C p t) := by
      refine MainAux.restr_le_add fun j hj => ?_
      by_cases h : ∀ c ∈ C, t < |ell c (V j - p)|
      · exact Or.inl ((sector_moved P h0 hP hq h i).1 hj)
      · push Not at h
        obtain ⟨c, hc, h⟩ := h
        exact Or.inr (Set.mem_iUnion₂.2 ⟨c, hc, hV j, h⟩)
    have h2 := (hA.mono _ _ h1).trans (hA.subadd _ _)
    have h3 := hmove p q (restr V (P.sector q i)) (by rwa [dist_comm])
      (MainAux.card_restr_le V _)
    linarith
  have hsum : P.sectorCost p k V ≤ P.sectorCost q k V
      + P.J * (2 * t * (2 * D * k + 1)) + P.J * opt p k (restr V (nearLines C p t)) := by
    refine (Finset.sum_le_sum fun i _ => hsec i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [ArcPartition.sectorCost]
  have hglob := hmove q p (customers V) hq (MainAux.card_customers V).le
  linarith

/-- Part (iii): the sector sum is at most the cost of the sweep, up to a small error. -/
theorem sectorCost_le_sweep (P : ArcPartition) : ∃ B : ℝ, 0 < B ∧ ∀ q : ℂ, ‖q‖ ≤ 2 →
    ∀ (k M n : ℕ) (V : Fin n → ℂ), 1 ≤ k → 1 ≤ M → (∀ i, ‖V i‖ ≤ 2) →
      P.sectorCost q k V ≤ sweepCost q k M V + B * (√((M : ℝ) * k) + M + 1) := by
  obtain ⟨B, hB, h⟩ := sweep_lower P.cone (angular_cone P) (cone_disjoint P)
  exact ⟨B, hB, fun q hq k M n V hk hM hV =>
    (sectorCost_le_cones P q hk V).trans (h q hq k M n V hk hM hV)⟩

/-! ## Probability -/

/-- A probability tending to one passes to events which contain the first ones up to small
events. -/
theorem tendsto_one_of_error {n : ℕ → ℕ} {G G' : ∀ k, Set (Fin (n k) → ℂ)}
    (hG : Tendsto (fun k => sampleLaw (n k) (G k)) atTop (𝓝 1))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      sampleLaw (n k) (G k) ≤ sampleLaw (n k) (G' k) + ENNReal.ofReal ε) :
    Tendsto (fun k => sampleLaw (n k) (G' k)) atTop (𝓝 1) := by
  have hprob : ∀ m, sampleLaw m Set.univ = 1 := fun m => by
    have := unif_isProbabilityMeasure MainAux.square_facts.2.1 MainAux.square_facts.1 m
    rw [sampleLaw_eq_unif]
    exact measure_univ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun k =>
    ((measure_mono (Set.subset_univ _)).trans_eq (hprob _)).trans_lt hb⟩
  obtain ⟨b, hab, hb1⟩ := exists_between ha
  have hsub : 0 < b - a := tsub_pos_of_lt hab
  have hbt : b - a ≠ ⊤ := ((tsub_le_self.trans_lt hb1).trans ENNReal.one_lt_top).ne
  filter_upwards [h (b - a).toReal (ENNReal.toReal_pos hsub.ne' hbt),
    hG.eventually_const_lt hb1] with k h1 h2
  rw [ENNReal.ofReal_toReal hbt] at h1
  by_contra hc
  have h3 := (h2.trans_le h1).trans_le (add_le_add_left (not_lt.1 hc) _)
  rw [add_tsub_cancel_of_le hab.le] at h3
  exact lt_irrefl _ h3

/-- The choice of the radius of the ball. -/
theorem exists_radius (J K D c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 4 ∧
      J * (K * (√(D * (c * t)) + D * (c * t))) + (J + 1) * (4 * t * D) < d / 8 := by
  have hc : Continuous fun t : ℝ =>
      J * (K * (√(D * (c * t)) + D * (c * t))) + (J + 1) * (4 * t * D) := by fun_prop
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      J * (K * (√(D * (c * t)) + D * (c * t))) + (J + 1) * (4 * t * D) < d / 8 :=
    hc.continuousAt.eventually_lt_const (by simpa using hd)
  obtain ⟨t, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  exact ⟨t, h3.1, h3.2, h2⟩

end TransferAux

open TransferAux in
/-- **Transfer lemma.** Consider a finite list of scales `L x` and finite partitions `P x` of
the whole circle into half-open arcs, a depot `p` in the unit square and a selection `sel k` from
the list. Suppose that for `⌊L² k²⌋` uniform customers the sum of the optima over the sectors at
`p` exceeds the global optimum at `p` by at least `d k`, for a fixed `d > 0`, with probability
tending to one. Then there is a ball around `p` such that, with the same selection, for every depot
in the ball and all block parameters `M k ≥ 1` with `M k = o(k)` the sweep heuristic exceeds the
optimum by at least `d k / 2`, with probability tending to one. -/
theorem transfer_lemma {ι : Type*} [Fintype ι] (L : ι → ℝ) (P : ι → ArcPartition) (sel : ℕ → ι)
    {p : ℂ} (hp : p ∈ unitSquare) {d : ℝ} (hd : 0 < d)
    (hloss : Tendsto (fun k : ℕ => sampleLaw ⌊L (sel k) ^ 2 * (k : ℝ) ^ 2⌋₊
      {V | d * k ≤ (P (sel k)).sectorCost p k V - opt p k (customers V)}) atTop (𝓝 1)) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Metric.ball p r, ∀ M : ℕ → ℕ, (∀ k, 1 ≤ M k) →
      Tendsto (fun k => (M k : ℝ) / k) atTop (𝓝 0) →
      Tendsto (fun k : ℕ => sampleLaw ⌊L (sel k) ^ 2 * (k : ℝ) ^ 2⌋₊
        {V | d / 2 * k ≤ sweepCost q k (M k) V - opt q k (customers V)}) atTop (𝓝 1) := by
  classical
  obtain ⟨K, hK, hG, -⟩ := exists_growth
  choose Bx hBx hsweep using fun x => sectorCost_le_sweep (P x)
  obtain ⟨J, hJ0, hJ⟩ : ∃ J : ℝ, 0 ≤ J ∧ ∀ x, ((P x).J : ℝ) ≤ J :=
    ⟨∑ x, ((P x).J : ℝ), by positivity, fun x =>
      Finset.single_le_sum (f := fun x => ((P x).J : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ x)⟩
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, L x ^ 2 ≤ D :=
    ⟨∑ x, L x ^ 2, by positivity, fun x =>
      Finset.single_le_sum (f := fun x => L x ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ x)⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, Bx x ≤ B :=
    ⟨∑ x, Bx x, fun x => Finset.single_le_sum (f := Bx) (fun x _ => (hBx x).le)
      (Finset.mem_univ x)⟩
  set C : Finset ℝ := insert 0 (Finset.univ.biUnion fun x => (P x).cuts) with hC
  have hC0 : (0 : ℝ) ∈ C := Finset.mem_insert_self _ _
  have hCP : ∀ x, (P x).cuts ⊆ C := fun x =>
    (Finset.subset_biUnion_of_mem (fun x => (P x).cuts) (Finset.mem_univ x)).trans
      (Finset.subset_insert _ _)
  obtain ⟨t, ht0, ht1, ht⟩ := exists_radius J K D (4 * C.card) hd
  refine ⟨t, ht0, fun q hq M hM1 hM => tendsto_one_of_error hloss fun ε hε => ?_⟩
  have hqt : dist q p ≤ t := (Metric.mem_ball.1 hq).le
  have hp4 := MainAux.norm_le_of_mem_square hp
  have hq2 : ‖q‖ ≤ 2 := by
    have h1 : ‖q‖ ≤ ‖q - p‖ + ‖p‖ := by simpa using norm_add_le (q - p) p
    rw [← Complex.dist_eq] at h1
    linarith
  set E : Set ℂ := nearLines C p t with hE
  set η : ℝ := d / (16 * (J + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hJη : J * η ≤ d / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₀, hk₀⟩ := restr_concentration K D η ε hK.le hD0 hη0 hε
  have hconst : ∀ᶠ k : ℕ in atTop, 2 * K * J + (J + 1) * (2 * t) ≤ d / 16 * k := by
    have h1 : Tendsto (fun k : ℕ => d / 16 * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    exact h1.eventually_ge_atTop _
  filter_upwards [MainAux.small_error 0 B (show 0 < d / 16 by positivity) hM, hconst,
    eventually_ge_atTop k₀, eventually_ge_atTop 1] with k herr hcon hkk hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : ((⌊L (sel k) ^ 2 * (k : ℝ) ^ 2⌋₊ : ℕ) : ℝ) ≤ D * k ^ 2 :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right (hD _) (by positivity))
  generalize ⌊L (sel k) ^ 2 * (k : ℝ) ^ 2⌋₊ = n at hn ⊢
  generalize sel k = x
  obtain ⟨hQt, hQ0, hQr⟩ := MainAux.square_facts
  have hEm : MeasurableSet E := measurableSet_nearLines C p t
  have hdev := hk₀ k hkk n hn (opt p k) (opt_adm p hk) (hG k hk p (by linarith)) E unitSquare hEm
    MainAux.measurableSet_unitSquare MainAux.unitSquare_subset_ball hQ0
  have hEx := MainAux.Ex_small (opt_adm p hk) hK.le (hG k hk p (by linarith)) hEm
    MainAux.measurableSet_unitSquare (nearLines_subset C p t) MainAux.unitSquare_subset_ball hQ0 n
    (a := D * (4 * C.card * t) * k ^ 2) (by
      rw [hQr, div_one]
      calc (n : ℝ) * volume.real E ≤ D * k ^ 2 * (4 * C.card * t) :=
            mul_le_mul hn (volume_nearLines_le C p ht0.le) measureReal_nonneg (by positivity)
        _ = _ := by ring)
  have hsq : √(D * (4 * C.card * t) * (k : ℝ) ^ 2) = √(D * (4 * C.card * t)) * k := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
  have hdv : D * (4 * C.card * t) * (k : ℝ) ^ 2 / k = D * (4 * C.card * t) * k := by
    field_simp
  rw [hsq, hdv] at hEx
  rw [sampleLaw_eq_unif]
  have hsub : {V : Fin n → ℂ | d * k ≤ (P x).sectorCost p k V - opt p k (customers V)}
      ≤ᵐ[unif unitSquare n] ({V : Fin n → ℂ | d / 2 * k
          ≤ sweepCost q k (M k) V - opt q k (customers V)} ∪
        {V | η * k ≤ |opt p k (restr V E) - Ex unitSquare n (opt p k) E|} : Set (Fin n → ℂ)) := by
    filter_upwards [MainAux.ae_mem MainAux.measurableSet_unitSquare hQ0 hQt n] with V hV hle
    have hle : d * k ≤ (P x).sectorCost p k V - opt p k (customers V) := hle
    by_cases hb : η * k ≤ |opt p k (restr V E) - Ex unitSquare n (opt p k) E|
    · exact Or.inr hb
    refine Or.inl ?_
    change d / 2 * k ≤ sweepCost q k (M k) V - opt q k (customers V)
    have h1 := (abs_lt.1 (not_le.1 hb)).2
    have h2 := loss_moved (P x) hC0 (hCP x) hqt hk hn hV
    have h3 := hsweep x q hq2 k (M k) n V hk (hM1 k) fun i =>
      (MainAux.norm_le_of_mem_square (hV i)).trans (by norm_num)
    have h4 : Bx x * (√((M k : ℝ) * k) + M k + 1) ≤ B * (√((M k : ℝ) * k) + M k + 1) :=
      mul_le_mul_of_nonneg_right (hB x) (by positivity)
    set y := opt p k (restr V E) with hy
    have hy0 : 0 ≤ y := opt_nonneg _ _ _
    have h5 : ((P x).J : ℝ) * y ≤ J * y := mul_le_mul_of_nonneg_right (hJ x) hy0
    have h6 : (((P x).J : ℝ) + 1) * (2 * t * (2 * D * k + 1))
        ≤ (J + 1) * (2 * t * (2 * D * k + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith [hJ x]) (by positivity)
    have h7 : J * y ≤ J * (K * (√(D * (4 * C.card * t)) * k + D * (4 * C.card * t) * k + 2)
        + η * k) := mul_le_mul_of_nonneg_left (by linarith) hJ0
    have h8 := mul_le_mul_of_nonneg_right hJη hk0.le
    have h9 := mul_le_mul_of_nonneg_right ht.le hk0.le
    have h10 : 0 ≤ d * k := by positivity
    rw [zero_mul, zero_add] at herr
    linarith
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add_right hdev _))

end AngularPartitionConjectureCounterexample
