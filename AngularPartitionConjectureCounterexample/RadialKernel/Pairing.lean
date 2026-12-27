/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.RadialKernel.Constancy
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Signed radial kernels and the variation identity

A signed radial kernel is written as the difference of two measurable families `P R`, `N R` of
measures. For almost every `R > 0` both measures are supported on `[0, R]`, and for every `A` their
total masses have a common essential bound for `0 < R ≤ A`. The variation identity for smooth test
functions which vanish on the diagonal leads to identities for products `g(R) q(r)` of test
functions. Let the kernels be s-finite and let `q` be smooth with compact support in `(0, ∞)`. If
such identities hold for `q` near every point of `(0, ∞)` with one function `B` that is locally
integrable on `(0, ∞)`, then for almost every `R > 0` the kernel pairs with `q` like the density
`B(R) - B(r)` on `(0, R)`. -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff

/-- The two parts of a signed radial kernel: for almost every `R > 0` the measures `P R` and `N R`
are supported on `[0, R]`, and for every `A` their masses have a common essential bound for
`0 < R ≤ A`. -/
structure IsRadialPair (P N : Kernel ℝ ℝ) : Prop where
  /-- For every `A` the total masses have a common essential bound for `0 < R ≤ A`, also near
  zero. -/
  bounded : ∀ A : ℝ, ∃ C : ℝ, ∀ᵐ R, 0 < R → R ≤ A →
    P R univ ≤ ENNReal.ofReal C ∧ N R univ ≤ ENNReal.ofReal C
  /-- For almost every `R > 0` the measures at outer radius `R` live on `[0, R]`. -/
  supported : ∀ᵐ R, 0 < R → P R (Icc 0 R)ᶜ = 0 ∧ N R (Icc 0 R)ᶜ = 0

/-- The integral of `q` against the signed measure `P R - N R`. -/
noncomputable def radialPairing (P N : Kernel ℝ ℝ) (q : ℝ → ℝ) (R : ℝ) : ℝ :=
  (∫ r, q r ∂P R) - ∫ r, q r ∂N R

/-- Admissible test functions for outer radii in `I`: smooth, compactly supported in `R ∈ I`,
vanishing near `r = 0`, and zero on the diagonal `r = R`. -/
structure IsRadialTest (I : Set ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  /-- Joint smoothness. -/
  smooth : ContDiff ℝ ∞ (Function.uncurry φ)
  /-- Compact support in the outer radius. -/
  compact : ∃ K, IsCompact K ∧ K ⊆ I ∧ ∀ R ∉ K, ∀ r, φ R r = 0
  /-- Vanishing near the origin. -/
  vanish : ∃ ε > 0, ∀ R r, r < ε → φ R r = 0
  /-- Vanishing on the outer boundary. -/
  diag : ∀ R, φ R R = 0

/-- The variation identity (8) of `sources/lean-proof.md` for outer radii in `I`: the mixed derivative
of every admissible test function integrates to zero against the kernel. -/
def VariationIdentity (P N : Kernel ℝ ℝ) (I : Set ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → ℝ, IsRadialTest I φ →
    ∫ R in I, radialPairing P N (fun r => deriv (fun r' => deriv (fun R' => φ R' r') R) r) R = 0

/-- A compact subset of an open half-line stays away from the endpoint. -/
lemma exists_gap_of_compact {e : ℝ} {K : Set ℝ} (hK : IsCompact K) (hKs : K ⊆ Ioi e) :
    ∃ p, e < p ∧ K ⊆ Ici p := by
  obtain ⟨p, hp, hpl⟩ := (hK.insert (e + 1)).exists_isLeast (insert_nonempty _ _)
  refine ⟨p, ?_, fun x hx => hpl (mem_insert_of_mem _ hx)⟩
  rcases hp with rfl | hp
  · linarith
  · exact hKs hp

/-- A primitive of a smooth function is smooth. -/
lemma contDiff_primitive {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun R => ∫ r in (0 : ℝ)..R, q r := by
  have h : ∀ x, HasDerivAt (fun R => ∫ r in (0 : ℝ)..R, q r) (q x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable _ _)
      (hq.continuous.stronglyMeasurableAtFilter _ _) hq.continuous.continuousAt
  have hd : deriv (fun R => ∫ r in (0 : ℝ)..R, q r) = q := funext fun x => (h x).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun x => (h x).differentiableAt, hq⟩

/-- The derivative of a primitive of a smooth function. -/
lemma hasDerivAt_primitive {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (x : ℝ) :
    HasDerivAt (fun R => ∫ r in (0 : ℝ)..R, q r) (q x) x :=
  intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable _ _)
    (hq.continuous.stronglyMeasurableAtFilter _ _) hq.continuous.continuousAt

/-- An integral from `0` to `R` vanishes if the integrand is zero up to `R`. -/
lemma primitive_eq_zero {k : ℝ → ℝ} {p R : ℝ} (hp : 0 ≤ p) (hk : ∀ r < p, k r = 0) (hR : R < p) :
    ∫ r in (0 : ℝ)..R, k r = 0 := by
  rcases hp.eq_or_lt with rfl | hp
  · apply intervalIntegral.integral_zero_ae
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with r hr0 hr
    rw [uIoc, mem_Ioc] at hr
    refine hk r (lt_of_le_of_ne (hr.2.trans ?_) hr0)
    simp [hR.le]
  · apply intervalIntegral.integral_zero_ae
    refine ae_of_all _ fun r hr => hk r ?_
    rw [uIoc, mem_Ioc] at hr
    exact hr.2.trans_lt (max_lt hp hR)

/-- A smooth function of integral one supported in a given interval `(0, e)`. -/
lemma exists_unit_bump {e : ℝ} (he : 0 < e) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ Ioo 0 e ∧ ∫ r, f r = 1 := by
  let u : ContDiffBump (e / 2) := ⟨e / 8, e / 4, by linarith, by linarith⟩
  refine ⟨u.normed volume, u.contDiff_normed, u.hasCompactSupport_normed, ?_, u.integral_normed⟩
  rw [u.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro x hx
  simp only [u, mem_Icc] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

variable {P N : Kernel ℝ ℝ}

/-- For almost every `R` both parts are finite measures. -/
lemma IsRadialPair.finite (h : IsRadialPair P N) :
    ∀ᵐ R, 0 < R → IsFiniteMeasure (P R) ∧ IsFiniteMeasure (N R) := by
  choose C hC using h.bounded
  have h1 : ∀ᵐ R : ℝ, ∀ n : ℕ, 0 < R → R ≤ n →
      P R univ ≤ ENNReal.ofReal (C n) ∧ N R univ ≤ ENNReal.ofReal (C n) :=
    ae_all_iff.2 fun n => hC n
  filter_upwards [h1] with R hR h0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨⟨(hR n h0 hn).1.trans_lt ENNReal.ofReal_lt_top⟩,
    ⟨(hR n h0 hn).2.trans_lt ENNReal.ofReal_lt_top⟩⟩

lemma measurable_radialPairing [IsSFiniteKernel P] [IsSFiniteKernel N] {q : ℝ → ℝ}
    (hq : Continuous q) : Measurable (radialPairing P N q) := by
  have hq' : StronglyMeasurable (Function.uncurry fun _ : ℝ => q) :=
    (hq.comp continuous_snd).stronglyMeasurable
  exact (hq'.integral_kernel_prod_right (κ := P)).measurable.sub
    (hq'.integral_kernel_prod_right (κ := N)).measurable

lemma IsRadialPair.pairing_bound (h : IsRadialPair P N) {q : ℝ → ℝ} (hq : Continuous q)
    (hqc : HasCompactSupport q) (A : ℝ) :
    ∃ C, ∀ᵐ R, 0 < R → R ≤ A → |radialPairing P N q R| ≤ C := by
  obtain ⟨M, hM⟩ := hqc.exists_bound_of_continuous hq
  obtain ⟨C, hC⟩ := h.bounded A
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have key : ∀ μ : Measure ℝ, μ univ ≤ ENNReal.ofReal C → |∫ r, q r ∂μ| ≤ M * max C 0 := by
    intro μ hμ
    have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hM)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
    rwa [ENNReal.toReal_ofReal'] at h2
  refine ⟨M * max C 0 + M * max C 0, ?_⟩
  filter_upwards [hC] with R hR h0 hA
  exact (abs_sub _ _).trans (add_le_add (key _ (hR h0 hA).1) (key _ (hR h0 hA).2))

/-- A measurable function which is bounded on compact subsets of `(0, ∞)` is locally integrable
there. -/
lemma locallyIntegrableOn_of_bound {B : ℝ → ℝ} (hB : Measurable B)
    (h : ∀ ε > 0, ∀ A, ∃ C, ∀ᵐ R, ε < R → R ≤ A → |B R| ≤ C) :
    LocallyIntegrableOn B (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  obtain ⟨C, hC⟩ := h (x / 2) (by linarith) (x + 1)
  refine ⟨Ioo (x / 2) (x + 1), mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  refine Integrable.of_bound hB.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_of_ae hC, ae_restrict_mem measurableSet_Ioo] with R hR hRm
  exact hR hRm.1 hRm.2.le

lemma IsRadialPair.pairing_locallyIntegrableOn [IsSFiniteKernel P] [IsSFiniteKernel N]
    (h : IsRadialPair P N) {q : ℝ → ℝ} (hq : Continuous q) (hqc : HasCompactSupport q) :
    LocallyIntegrableOn (radialPairing P N q) (Ioi 0) := by
  refine locallyIntegrableOn_of_bound (measurable_radialPairing hq) fun ε hε A => ?_
  obtain ⟨C, hC⟩ := h.pairing_bound hq hqc A
  exact ⟨C, by filter_upwards [hC] with R hR h1 h2 using hR (hε.trans h1) h2⟩

/-- The kernel does not see functions which vanish up to the outer radius. -/
lemma IsRadialPair.pairing_eq_zero (h : IsRadialPair P N) {q : ℝ → ℝ} {p : ℝ}
    (hq : ∀ r < p, q r = 0) : ∀ᵐ R, 0 < R → R < p → radialPairing P N q R = 0 := by
  filter_upwards [h.supported] with R hR h0 hp
  have key : ∀ μ : Measure ℝ, μ (Icc 0 R)ᶜ = 0 → ∫ r, q r ∂μ = 0 := by
    intro μ hμ
    refine integral_eq_zero_of_ae ?_
    have : ∀ᵐ r ∂μ, r ∈ Icc 0 R := hμ
    filter_upwards [this] with r hr
    exact hq r (hr.2.trans_lt hp)
  rw [radialPairing, key _ (hR h0).1, key _ (hR h0).2, sub_zero]

/-- The variation identity for the test function `g(R) (Q(r) - Q(R) Φ(r))`, where `Q` and `Φ` are
the primitives of `q` and of a function `f` of integral one supported below the outer radii. -/
lemma IsRadialPair.product_identity (h : IsRadialPair P N) {I : Set ℝ} (hI : MeasurableSet I)
    (hI0 : I ⊆ Ioi 0) (hv : VariationIdentity P N I) {e : ℝ} {f q g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ioo 0 e)
    (hf1 : ∫ r, f r = 1)
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ioi 0)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ I)
    (hge : tsupport g ⊆ Ioi e)
    (hi1 : Integrable fun R => deriv g R * radialPairing P N q R)
    (hi2 : Integrable fun R => radialPairing P N f R *
      deriv (fun R => g R * ∫ r in (0 : ℝ)..R, q r) R) :
    ∫ R, deriv g R * radialPairing P N q R
      = ∫ R, radialPairing P N f R * deriv (fun R => g R * ∫ r in (0 : ℝ)..R, q r) R := by
  let Q : ℝ → ℝ := fun R => ∫ r in (0 : ℝ)..R, q r
  let Φ : ℝ → ℝ := fun R => ∫ r in (0 : ℝ)..R, f r
  have hQ : ContDiff ℝ ∞ Q := contDiff_primitive hq
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_primitive hf
  have hgQ : ContDiff ℝ ∞ fun R => g R * Q R := hg.mul hQ
  obtain ⟨p1, hp1, hK1⟩ := exists_gap_of_compact hqc.isCompact hqs
  obtain ⟨p2, hp2, hK2⟩ := exists_gap_of_compact hfc.isCompact
    (hfs.trans Ioo_subset_Ioi_self)
  have hq0 : ∀ r < p1, q r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun hh => absurd (hK1 hh) (not_le.2 hr)
  have hf0 : ∀ r < p2, f r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun hh => absurd (hK2 hh) (not_le.2 hr)
  have hΦ1 : ∀ R, e < R → Φ R = 1 := by
    intro R hR
    change ∫ r in (0 : ℝ)..R, f r = 1
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hf1]
    intro r hr
    have := hfs (subset_tsupport f hr)
    exact ⟨this.1, this.2.le.trans hR.le⟩
  let φ : ℝ → ℝ → ℝ := fun R r => g R * Q r - g R * Q R * Φ r
  have hφ : IsRadialTest I φ := by
    refine ⟨?_, ⟨tsupport g, hgc.isCompact, hgs, ?_⟩, ⟨min p1 p2, lt_min hp1 hp2, ?_⟩, ?_⟩
    · exact ((hg.comp contDiff_fst).mul (hQ.comp contDiff_snd)).sub
        ((hgQ.comp contDiff_fst).mul (hΦ.comp contDiff_snd))
    · intro R hR r
      simp [φ, image_eq_zero_of_notMem_tsupport hR]
    · intro R r hr
      have h1 : Q r = 0 := primitive_eq_zero hp1.le hq0 (hr.trans_le (min_le_left _ _))
      have h2 : Φ r = 0 := primitive_eq_zero hp2.le hf0 (hr.trans_le (min_le_right _ _))
      simp [φ, h1, h2]
    · intro R
      by_cases hR : R ∈ tsupport g
      · simp [φ, hΦ1 R (hge hR)]
      · simp [φ, image_eq_zero_of_notMem_tsupport hR]
  have hmix : ∀ R r, deriv (fun r' => deriv (fun R' => φ R' r') R) r
      = deriv g R * q r - deriv (fun R => g R * Q R) R * f r := by
    intro R r
    have h1 : ∀ r', deriv (fun R' => φ R' r') R
        = deriv g R * Q r' - deriv (fun R => g R * Q R) R * Φ r' := fun r' =>
      (((hg.differentiable (by simp) R).hasDerivAt.mul_const _).sub
        ((hgQ.differentiable (by simp) R).hasDerivAt.mul_const _)).deriv
    rw [funext h1]
    exact (((hasDerivAt_primitive hq r).const_mul _).sub
      ((hasDerivAt_primitive hf r).const_mul _)).deriv
  have h8 := hv φ hφ
  have h9 : ∫ R in I, (deriv g R * radialPairing P N q R
      - radialPairing P N f R * deriv (fun R => g R * Q R) R) = 0 := by
    rw [← h8]
    refine setIntegral_congr_ae hI ?_
    filter_upwards [h.finite] with R hR hRI
    obtain ⟨h1, h2⟩ := hR (hI0 hRI)
    have iq : ∀ μ : Measure ℝ, IsFiniteMeasure μ → Integrable q μ := fun μ _ =>
      hq.continuous.integrable_of_hasCompactSupport hqc
    have if' : ∀ μ : Measure ℝ, IsFiniteMeasure μ → Integrable f μ := fun μ _ =>
      hf.continuous.integrable_of_hasCompactSupport hfc
    rw [funext (hmix R)]
    simp only [radialPairing]
    rw [integral_sub ((iq _ h1).const_mul _) ((if' _ h1).const_mul _),
      integral_sub ((iq _ h2).const_mul _) ((if' _ h2).const_mul _)]
    simp only [integral_const_mul]
    ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub hi1 hi2] at h9
  · linarith
  · intro R hR
    have h1 : deriv g R = 0 := by
      by_contra hcon
      exact hR (hgs (support_deriv_subset hcon))
    have h2 : deriv (fun R => g R * Q R) R = 0 := by
      by_contra hcon
      exact hR (hgs (closure_mono (Function.support_mul_subset_left g Q)
        (support_deriv_subset hcon)))
    simp [h1, h2]

/-- Let `B` be locally integrable on `(0, ∞)`. If the identity with product test functions holds
near every point of `(e, ∞)`, then the pairing with `q` is given by `B` up to a constant almost
everywhere there. -/
theorem IsRadialPair.pairing_const [IsSFiniteKernel P] [IsSFiniteKernel N]
    (h : IsRadialPair P N) {e : ℝ} (he : 0 ≤ e) {B q : ℝ → ℝ}
    (hB : LocallyIntegrableOn B (Ioi 0))
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ioi 0)
    (hid : ∀ x, e < x → ∃ a b, e < a ∧ a < x ∧ x < b ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
        ∫ R, deriv g R * radialPairing P N q R
          = ∫ R, B R * deriv (fun R => g R * ∫ r in (0 : ℝ)..R, q r) R) :
    ∃ c, ∀ᵐ R, e < R → radialPairing P N q R - (∫ r in (0 : ℝ)..R, q r) * B R
      + ∫ r in (0 : ℝ)..R, q r * B r = c := by
  refine ae_const_of_locally fun x hx => ?_
  obtain ⟨a, b, hea, hax, hxb, hab⟩ := hid x hx
  have ha : 0 < a := he.trans_lt hea
  have hsub : Icc a b ⊆ Ioi 0 := fun y hy => ha.trans_le hy.1
  obtain ⟨c, hc⟩ := ae_const_of_product_tests ha (hax.trans hxb) hq
    (integrable_mul_of_support hq.continuous hqc (subset_tsupport q)
      (hB.integrableOn_compact_subset hqs hqc.isCompact))
    (((h.pairing_locallyIntegrableOn hq.continuous hqc).integrableOn_compact_subset hsub
      isCompact_Icc).mono_set Ioo_subset_Icc_self)
    ((hB.integrableOn_compact_subset hsub isCompact_Icc).mono_set Ioo_subset_Icc_self) hab
  exact ⟨c, Ioo a b, isOpen_Ioo, ⟨hax, hxb⟩, hc⟩

/-- For test functions supported in `(e, ∞)` the constant is zero, and the pairing is the integral
against the density `B(R) - B(r)` on `(0, R)`. -/
theorem IsRadialPair.pairing_eq [IsSFiniteKernel P] [IsSFiniteKernel N]
    (h : IsRadialPair P N) {e : ℝ} (he : 0 ≤ e) {B q : ℝ → ℝ}
    (hB : LocallyIntegrableOn B (Ioi 0))
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ioi e)
    (hid : ∀ x, e < x → ∃ a b, e < a ∧ a < x ∧ x < b ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
        ∫ R, deriv g R * radialPairing P N q R
          = ∫ R, B R * deriv (fun R => g R * ∫ r in (0 : ℝ)..R, q r) R) :
    ∀ᵐ R, 0 < R → radialPairing P N q R = ∫ r in (0 : ℝ)..R, (B R - B r) * q r := by
  have hqs0 : tsupport q ⊆ Ioi 0 := hqs.trans (Ioi_subset_Ioi he)
  obtain ⟨p, hp, hK⟩ := exists_gap_of_compact hqc.isCompact hqs
  have hp0 : 0 ≤ p := he.trans hp.le
  have hq0 : ∀ r < p, q r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun hh => absurd (hK hh) (not_le.2 hr)
  have hqB : Integrable fun r => q r * B r :=
    integrable_mul_of_support hq.continuous hqc (subset_tsupport q)
      (hB.integrableOn_compact_subset hqs0 hqc.isCompact)
  obtain ⟨c, hc⟩ := h.pairing_const he hB hq hqc hqs0 hid
  have hz := h.pairing_eq_zero hq0
  have hc0 : c = 0 := by
    obtain ⟨R, hR, h1, h2⟩ := exists_mem_open_of_ae isOpen_Ioo (nonempty_Ioo.2 hp) (hc.and hz)
    rw [← h1 hR.1, h2 (he.trans_lt hR.1) hR.2, primitive_eq_zero hp0 hq0 hR.2,
      primitive_eq_zero hp0 (fun r hr => by rw [hq0 r hr, zero_mul]) hR.2]
    ring
  filter_upwards [hc, hz] with R h1 h2 hR
  by_cases hRp : R < p
  · rw [h2 hR hRp, primitive_eq_zero hp0 (fun r hr => by rw [hq0 r hr, mul_zero]) hRp]
  · have h3 := h1 (hp.trans_le (not_lt.1 hRp))
    have h4 : ∫ r in (0 : ℝ)..R, (B R - B r) * q r
        = B R * (∫ r in (0 : ℝ)..R, q r) - ∫ r in (0 : ℝ)..R, q r * B r := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((hq.continuous.intervalIntegrable _ _).const_mul _) hqB.intervalIntegrable]
      refine intervalIntegral.integral_congr fun r _ => ?_
      ring
    rw [h4]
    linarith

end AngularPartitionConjectureCounterexample
