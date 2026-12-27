/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.RadialKernel.Density
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # The normalized primitive and the radial profile

Let the kernel have the density (10) for almost every `R > 0`. The bounds near the origin exclude a
signed atom at zero and normalize the additive constant of the primitive `B`. The dilation identity
is then a differential equation for the radial profile `F`. For a locally Lipschitz `F` with
`F(R) ≥ β R² / 2` for all `R > 0` it forces the lower bound `β R² / 2 + 2 R³ / 3`. -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Set Filter Topology ProbabilityTheory

variable {P N : Kernel ℝ ℝ}

/-- The dilation identity (6) of `sources/lean-proof.md`: for almost every `R > 0` the signed mass of
`[0, R]` is `R F'(R) - 2 F(R)`. -/
def DilationIdentity (P N : Kernel ℝ ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ᵐ R, 0 < R → (P R).real (Icc 0 R) - (N R).real (Icc 0 R) = R * deriv F R - 2 * F R

/-- The bounds (7) of `sources/lean-proof.md` for the signed mass of `[0, s]`, along one sequence of
radii `s` which tends to zero, with one constant `K`. -/
def NearOriginBounds (P N : Kernel ℝ ℝ) : Prop :=
  ∃ K : ℝ, ∃ s : ℕ → ℝ, (∀ j, 0 < s j) ∧ Tendsto s atTop (𝓝 0) ∧
    ∀ᵐ R, 0 < R → ∀ j, 2 * s j < R →
      R ^ 2 - 4 * s j ^ 2 - K * (s j + s j ^ 2)
        ≤ ((P R).real (Icc 0 (s j)) - (N R).real (Icc 0 (s j))) / s j ∧
      ((P R).real (Icc 0 (s j)) - (N R).real (Icc 0 (s j))) / s j
        ≤ 2 * R ^ 2 + K * (s j + s j ^ 2)

/-- The masses of the intervals `[0, s j]` tend to the mass of zero. -/
lemma tendsto_real_Icc_zero (κ : Measure ℝ) [IsFiniteMeasure κ] {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hs0 : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => κ.real (Icc 0 (s j))) atTop (𝓝 (κ.real {0})) := by
  have h := tendsto_integral_of_dominated_convergence (μ := κ)
    (F := fun j => (Icc 0 (s j)).indicator fun _ => (1 : ℝ))
    (f := ({0} : Set ℝ).indicator fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun j => (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable)
    (integrable_const _)
    (fun j => ae_of_all _ fun r => by
      by_cases hr : r ∈ Icc 0 (s j)
      · simp [indicator_of_mem hr]
      · simp [indicator_of_notMem hr])
    (ae_of_all _ fun r => by
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · have h1 : ∀ j, r ∉ Icc 0 (s j) := fun j hj => absurd hj.1 (not_le.2 hr)
        have h2 : r ∉ ({0} : Set ℝ) := hr.ne
        simp only [indicator_of_notMem h2, indicator_of_notMem (h1 _)]
        exact tendsto_const_nhds
      · have h1 : ∀ j, (0 : ℝ) ∈ Icc 0 (s j) := fun j => ⟨le_rfl, (hs j).le⟩
        have h2 : (0 : ℝ) ∈ ({0} : Set ℝ) := rfl
        simp only [indicator_of_mem h2, indicator_of_mem (h1 _)]
        exact tendsto_const_nhds
      · have h2 : r ∉ ({0} : Set ℝ) := hr.ne'
        rw [indicator_of_notMem h2]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hs0.eventually (gt_mem_nhds hr)] with j hj
        rw [indicator_of_notMem fun h3 : r ∈ Icc 0 (s j) => absurd h3.2 (not_le.2 hj)])
  simpa only [integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ (measurableSet_singleton (0 : ℝ)), smul_eq_mul, mul_one] using h

/-- The bounds near the origin exclude a signed atom at zero, for almost every outer radius. -/
lemma IsRadialPair.real_singleton_zero (h : IsRadialPair P N) (h7 : NearOriginBounds P N) :
    ∀ᵐ R, 0 < R → (P R).real {0} = (N R).real {0} := by
  obtain ⟨K, s, hs, hs0, hb⟩ := h7
  filter_upwards [h.finite, hb] with R h1 h2 hR
  obtain ⟨_, _⟩ := h1 hR
  have h3 := (tendsto_real_Icc_zero (P R) hs hs0).sub (tendsto_real_Icc_zero (N R) hs hs0)
  have hsmall : ∀ᶠ j in atTop, 2 * s j < R := by
    filter_upwards [hs0.eventually (gt_mem_nhds (half_pos hR))] with j hj
    linarith
  have hlo : Tendsto (fun j => s j * (R ^ 2 - 4 * s j ^ 2 - K * (s j + s j ^ 2))) atTop (𝓝 0) := by
    have := hs0.mul (((tendsto_const_nhds (x := R ^ 2)).sub ((hs0.pow 2).const_mul 4)).sub
      ((hs0.add (hs0.pow 2)).const_mul K))
    simpa using this
  have hhi : Tendsto (fun j => s j * (2 * R ^ 2 + K * (s j + s j ^ 2))) atTop (𝓝 0) := by
    have := hs0.mul ((tendsto_const_nhds (x := 2 * R ^ 2)).add
      ((hs0.add (hs0.pow 2)).const_mul K))
    simpa using this
  have h4 : Tendsto (fun j => (P R).real (Icc 0 (s j)) - (N R).real (Icc 0 (s j))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hsmall] with j hj
      have := (h2 hR j hj).1
      rwa [le_div_iff₀ (hs j), mul_comm] at this
    · filter_upwards [hsmall] with j hj
      have := (h2 hR j hj).2
      rwa [div_le_iff₀ (hs j), mul_comm _ (s j)] at this
  exact sub_eq_zero.1 (tendsto_nhds_unique h3 h4)

/-- The signed mass of `[0, s]` in terms of the density. -/
lemma HasRadialDensity.mass {B : ℝ → ℝ} {R s : ℝ} (h : HasRadialDensity P N B R) (hs : 0 < s)
    (hsR : s ≤ R) :
    (P R).real (Icc 0 s) - (N R).real (Icc 0 s) = s * B R - ∫ r in (0 : ℝ)..s, B r := by
  have hset : (Icc 0 s ∩ Ioo 0 R : Set ℝ) =ᵐ[volume] Ioc 0 s := by
    have h1 : ∀ᵐ r : ℝ, r ≠ R := by simp [ae_iff]
    filter_upwards [h1] with r hr
    refine propext ⟨fun h2 => ⟨h2.2.1, h2.1.2⟩, fun h2 => ⟨⟨h2.1.le, h2.2⟩, h2.1, ?_⟩⟩
    exact lt_of_le_of_ne (h2.2.trans hsR) hr
  have hB : IntegrableOn B (Ioc 0 s) := h.1.mono_set (Ioc_subset_Ioc_right hsR)
  rw [h.2 _ measurableSet_Icc, setIntegral_congr_set hset,
    integral_sub (integrableOn_const (by simp)) hB, setIntegral_const, smul_eq_mul,
    intervalIntegral.integral_of_le hs.le, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hs.le]

/-- **The additive constant.** After subtraction of a constant, `B(R)` lies between `R²` and
`2 R²` for almost every `R > 0`. The constant is the limit of the averages of `B`, see
`exists_tendsto_average`. -/
theorem exists_normalization {B : ℝ → ℝ} (hd : ∀ᵐ R, 0 < R → HasRadialDensity P N B R)
    (h7 : NearOriginBounds P N) :
    ∃ c : ℝ, ∀ᵐ R, 0 < R → R ^ 2 ≤ B R - c ∧ B R - c ≤ 2 * R ^ 2 := by
  obtain ⟨K, s, hs, hs0, hb⟩ := h7
  let b : ℕ → ℝ := fun j => (∫ r in (0 : ℝ)..s j, B r) / s j
  have hgood : ∀ᵐ R, 0 < R → ∀ᶠ j in atTop,
      R ^ 2 - 4 * s j ^ 2 - K * (s j + s j ^ 2) ≤ B R - b j ∧
        B R - b j ≤ 2 * R ^ 2 + K * (s j + s j ^ 2) := by
    filter_upwards [hd, hb] with R h1 h2 hR
    filter_upwards [hs0.eventually (gt_mem_nhds (half_pos hR))] with j hj
    have h3 := h2 hR j (by linarith)
    rw [(h1 hR).mass (hs j) (by linarith [hs j])] at h3
    have h4 : (s j * B R - ∫ r in (0 : ℝ)..s j, B r) / s j = B R - b j := by
      have := (hs j).ne'
      simp only [b]
      field_simp
    rwa [h4] at h3
  have hlo : ∀ R : ℝ, Tendsto (fun j => R ^ 2 - 4 * s j ^ 2 - K * (s j + s j ^ 2)) atTop
      (𝓝 (R ^ 2)) := fun R => by
    have := ((tendsto_const_nhds (x := R ^ 2)).sub ((hs0.pow 2).const_mul 4)).sub
      ((hs0.add (hs0.pow 2)).const_mul K)
    simpa using this
  have hhi : ∀ R : ℝ, Tendsto (fun j => 2 * R ^ 2 + K * (s j + s j ^ 2)) atTop
      (𝓝 (2 * R ^ 2)) := fun R => by
    have := (tendsto_const_nhds (x := 2 * R ^ 2)).add ((hs0.add (hs0.pow 2)).const_mul K)
    simpa using this
  obtain ⟨R₀, hR₀, h₀⟩ := exists_mem_open_of_ae isOpen_Ioi ⟨(1 : ℝ), mem_Ioi.2 one_pos⟩ hgood
  have hcpt : ∃ᶠ j in atTop, b j ∈ Icc (B R₀ - (2 * R₀ ^ 2 + 1)) (B R₀ - (R₀ ^ 2 - 1)) := by
    refine Eventually.frequently ?_
    filter_upwards [h₀ hR₀, (hlo R₀).eventually (lt_mem_nhds (sub_one_lt _)),
      (hhi R₀).eventually (gt_mem_nhds (lt_add_one _))] with j h1 h2 h3
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  obtain ⟨c, _, u, hu, hc⟩ := isCompact_Icc.tendsto_subseq' hcpt
  refine ⟨c, ?_⟩
  filter_upwards [hgood] with R h1 hR
  have h2 := hu.tendsto_atTop.eventually (h1 hR)
  have h3 : Tendsto (fun j => B R - b (u j)) atTop (𝓝 (B R - c)) := tendsto_const_nhds.sub hc
  exact ⟨le_of_tendsto_of_tendsto ((hlo R).comp hu.tendsto_atTop) h3 (h2.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto h3 ((hhi R).comp hu.tendsto_atTop) (h2.mono fun _ h => h.2)⟩

/-- A density as in (10) at almost every radius makes `B` integrable down to zero. -/
lemma intervalIntegrable_of_density {B : ℝ → ℝ} (hd : ∀ᵐ R, 0 < R → HasRadialDensity P N B R)
    {x : ℝ} (hx : 0 < x) : IntervalIntegrable B volume 0 x := by
  obtain ⟨y, hy, h1⟩ := exists_mem_open_of_ae isOpen_Ioi ⟨x + 1, mem_Ioi.2 (lt_add_one x)⟩ hd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  exact (h1 (hx.trans hy)).1.mono_set (Ioc_subset_Ioc_right (le_of_lt hy))

/-- **Convergence of the averages.** The averages `b_s = s⁻¹ ∫₀ˢ B` converge as `s` decreases to
zero, and after subtraction of the limit `B(R)` lies between `R²` and `2 R²` for almost every
`R > 0`. -/
theorem exists_tendsto_average {B : ℝ → ℝ} (hd : ∀ᵐ R, 0 < R → HasRadialDensity P N B R)
    (h7 : NearOriginBounds P N) :
    ∃ c : ℝ, Tendsto (fun s => (∫ r in (0 : ℝ)..s, B r) / s) (𝓝[>] 0) (𝓝 c) ∧
      ∀ᵐ R, 0 < R → R ^ 2 ≤ B R - c ∧ B R - c ≤ 2 * R ^ 2 := by
  obtain ⟨c, hc⟩ := exists_normalization hd h7
  have hc' : ∀ s : ℝ, ∀ᵐ r ∂volume.restrict (Icc 0 s), c ≤ B r ∧ B r ≤ c + 2 * s ^ 2 := by
    intro s
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    have h1 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
    filter_upwards [hc, h1] with r h2 h3 h4
    have h5 := h2 (lt_of_le_of_ne h4.1 h3.symm)
    have h6 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h4.1 h4.2 2
    constructor <;> nlinarith [sq_nonneg r]
  have hb : ∀ s : ℝ, 0 < s → c ≤ (∫ r in (0 : ℝ)..s, B r) / s ∧
      (∫ r in (0 : ℝ)..s, B r) / s ≤ c + 2 * s ^ 2 := by
    intro s hs
    have hi := intervalIntegrable_of_density hd hs
    have h1 := intervalIntegral.integral_mono_ae_restrict hs.le
      (intervalIntegrable_const (c := c)) hi ((hc' s).mono fun _ h => h.1)
    have h2 := intervalIntegral.integral_mono_ae_restrict hs.le hi
      (intervalIntegrable_const (c := c + 2 * s ^ 2)) ((hc' s).mono fun _ h => h.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1 h2
    exact ⟨(le_div_iff₀ hs).2 (by linarith), (div_le_iff₀ hs).2 (by linarith)⟩
  have hlim : Tendsto (fun s : ℝ => c + 2 * s ^ 2) (𝓝[>] 0) (𝓝 c) := by
    have h1 : Continuous fun s : ℝ => c + 2 * s ^ 2 := by fun_prop
    have h2 := h1.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ⟨c, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_, hc⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using (hb s hs).1
  · filter_upwards [self_mem_nhdsWithin] with s hs using (hb s hs).2

/-- **The differential equation.** If `F` is locally Lipschitz on `(0, ∞)`, is at least
`β R² / 2`, and satisfies `R F' - 2 F = R (R² + n) - ∫₀ᴿ (r² + n)` with `0 ≤ n ≤ R²`, then
`F(R) ≥ β R² / 2 + 2 R³ / 3`. -/
theorem profile_ge_of_equation {F n : ℝ → ℝ} {β : ℝ}
    (hF : ∀ a b, 0 < a → a ≤ b → ∃ K, LipschitzOnWith K F (Icc a b))
    (hlow : ∀ R, 0 < R → β * R ^ 2 / 2 ≤ F R)
    (hni : ∀ R, 0 < R → IntervalIntegrable n volume 0 R)
    (hn : ∀ᵐ R, 0 < R → 0 ≤ n R ∧ n R ≤ R ^ 2)
    (hode : ∀ᵐ R, 0 < R →
      R * deriv F R - 2 * F R = R * (R ^ 2 + n R) - ∫ r in (0 : ℝ)..R, (r ^ 2 + n r))
    {R : ℝ} (hR : 0 < R) :
    β * R ^ 2 / 2 + 2 * R ^ 3 / 3 ≤ F R := by
  let S : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, n r
  have hS0 : ∀ x, 0 < x → 0 ≤ S x := fun x hx =>
    intervalIntegral.integral_nonneg_of_ae_restrict hx.le (by
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      have h1 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
      filter_upwards [hn, h1] with r h2 h3 h4
      exact (h2 (lt_of_le_of_ne h4.1 h3.symm)).1)
  have hS1 : ∀ x, 0 < x → S x ≤ x ^ 3 / 3 := fun x hx => by
    have h1 : S x ≤ ∫ r in (0 : ℝ)..x, r ^ 2 := by
      refine intervalIntegral.integral_mono_ae_restrict hx.le (hni x hx)
        ((continuous_pow 2).intervalIntegrable _ _) ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      have h1 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
      filter_upwards [hn, h1] with r h2 h3 h4
      exact (h2 (lt_of_le_of_ne h4.1 h3.symm)).2
    rw [integral_pow] at h1
    norm_num at h1
    exact h1
  let J : ℝ → ℝ := fun x => (F x - (2 / 3 * x ^ 3 + S x)) * (x ^ 2)⁻¹
  have hJ : ∀ a, 0 < a → a ≤ R → J a ≤ J R := by
    intro a ha haR
    have hu : uIcc a R = Icc a R := uIcc_of_le haR
    obtain ⟨K, hK⟩ := hF a R ha haR
    have hFac : AbsolutelyContinuousOnInterval F a R := by
      rw [← hu] at hK
      exact hK.absolutelyContinuousOnInterval
    have hniR := hni R hR
    have hsub : uIcc a R ⊆ uIcc 0 R := by
      rw [hu, uIcc_of_le hR.le]
      exact Icc_subset_Icc_left ha.le
    have hSac : AbsolutelyContinuousOnInterval S a R :=
      (hniR.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc).mono hsub
    have hpac : AbsolutelyContinuousOnInterval (fun x : ℝ => 2 / 3 * x ^ 3) a R :=
      (contDiff_const.mul (contDiff_id.pow 3)).contDiffOn.absolutelyContinuousOnInterval
    have hiac : AbsolutelyContinuousOnInterval (fun x : ℝ => (x ^ 2)⁻¹) a R := by
      refine ContDiffOn.absolutelyContinuousOnInterval
        ((contDiff_id.pow 2).contDiffOn.inv fun x hx => ?_)
      rw [hu] at hx
      exact pow_ne_zero 2 (ha.trans_le hx.1).ne'
    have hJac : AbsolutelyContinuousOnInterval J a R := (hFac.sub (hpac.add hSac)).mul hiac
    have hderiv : ∀ᵐ x, x ∈ Ioc a R → 0 ≤ deriv J x := by
      filter_upwards [hFac.ae_differentiableAt, hniR.ae_hasDerivAt_integral, hode]
        with x h1 h2 h3 hx
      have hx0 : 0 < x := ha.trans hx.1
      have hxI : x ∈ uIcc a R := by
        rw [hu]
        exact ⟨hx.1.le, hx.2⟩
      have hFd := (h1 hxI).hasDerivAt
      have hSd : HasDerivAt S (n x) x := h2 (hsub hxI) 0 left_mem_uIcc
      have hpd : HasDerivAt (fun x : ℝ => 2 / 3 * x ^ 3) (2 / 3 * (3 * x ^ 2)) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
      have hid : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x := by
        simpa using (hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx0.ne')
      have hd : HasDerivAt J ((deriv F x - (2 / 3 * (3 * x ^ 2) + n x)) * (x ^ 2)⁻¹
          + (F x - (2 / 3 * x ^ 3 + S x)) * (-(2 * x) / (x ^ 2) ^ 2)) x :=
        (hFd.sub (hpd.add hSd)).mul hid
      have h4 : ∫ r in (0 : ℝ)..x, (r ^ 2 + n r) = x ^ 3 / 3 + S x := by
        rw [intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable _ _) (hni x hx0),
          integral_pow]
        norm_num [S]
      have h5 := h3 hx0
      rw [h4] at h5
      have h6 : deriv F x = (x * (x ^ 2 + n x) - (x ^ 3 / 3 + S x) + 2 * F x) / x := by
        rw [eq_div_iff hx0.ne']
        linarith
      have h7 : (deriv F x - (2 / 3 * (3 * x ^ 2) + n x)) * (x ^ 2)⁻¹
          + (F x - (2 / 3 * x ^ 3 + S x)) * (-(2 * x) / (x ^ 2) ^ 2) = S x / x ^ 3 := by
        rw [h6]
        field_simp
        ring
      rw [hd.deriv, h7]
      exact div_nonneg (hS0 x hx0) (by positivity)
    have hint := hJac.integral_deriv_eq_sub
    have hpos : 0 ≤ ∫ x in a..R, deriv J x := by
      rw [intervalIntegral.integral_of_le haR]
      exact setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' measurableSet_Ioc).2 hderiv)
    linarith
  have hJlow : ∀ a, 0 < a → β / 2 - a ≤ J a := by
    intro a ha
    simp only [J]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 := hlow a ha
    have h2 := hS1 a ha
    nlinarith
  have hlim : β / 2 ≤ J R := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have ha : 0 < min R (ε / 2) := lt_min hR (half_pos hε)
    have h1 := (hJlow _ ha).trans (hJ _ ha (min_le_left _ _))
    have h2 := min_le_right R (ε / 2)
    linarith
  simp only [J] at hlim
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hlim
  have := hS0 R hR
  linarith

/-- **The radial profile.** Let the kernel have a density as in (10) and satisfy the dilation
identity (6) and the bounds (7) near the origin. Then a locally Lipschitz profile that satisfies the
lower bound in (4) is at least the upper bound in (4). -/
theorem profile_ge_of_density {B F : ℝ → ℝ} {β : ℝ}
    (hd : ∀ᵐ R, 0 < R → HasRadialDensity P N B R)
    (h6 : DilationIdentity P N F) (h7 : NearOriginBounds P N)
    (hF : ∀ a b, 0 < a → a ≤ b → ∃ K, LipschitzOnWith K F (Icc a b))
    (hlow : ∀ R, 0 < R → β * R ^ 2 / 2 ≤ F R) {R : ℝ} (hR : 0 < R) :
    β * R ^ 2 / 2 + 2 * R ^ 3 / 3 ≤ F R := by
  obtain ⟨c, hc⟩ := exists_normalization hd h7
  have hBi : ∀ x, 0 < x → IntervalIntegrable B volume 0 x := by
    intro x hx
    obtain ⟨y, hy, h1⟩ := exists_mem_open_of_ae isOpen_Ioi ⟨x + 1, mem_Ioi.2 (lt_add_one x)⟩ hd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact (h1 (hx.trans hy)).1.mono_set (Ioc_subset_Ioc_right (le_of_lt hy))
  have hci : ∀ x : ℝ, IntervalIntegrable (fun r : ℝ => c + r ^ 2) volume 0 x := fun x =>
    (continuous_const.add (continuous_pow 2)).intervalIntegrable _ _
  refine profile_ge_of_equation (n := fun r => B r - (c + r ^ 2)) hF hlow
    (fun x hx => (hBi x hx).sub (hci x)) ?_ ?_ hR
  · filter_upwards [hc] with x h1 hx
    have := h1 hx
    constructor <;> linarith
  · filter_upwards [hd, h6] with x h1 h2 hx
    rw [← h2 hx, (h1 hx).mass hx le_rfl]
    have h3 : (fun r => r ^ 2 + (B r - (c + r ^ 2))) = fun r => B r - c := by
      funext r
      ring
    rw [h3, intervalIntegral.integral_sub (hBi x hx) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring

end AngularPartitionConjectureCounterexample
