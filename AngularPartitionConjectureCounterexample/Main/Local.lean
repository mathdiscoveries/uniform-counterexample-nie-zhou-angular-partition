/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Core
public import AngularPartitionConjectureCounterexample.Main.SweepGain

/-! # The probability that the sweep is close to the optimum -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.MainAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem sqrt_scale {x k : ℝ} (hk : 0 < k) : √(x * k) = √(x / k) * k := by
  have h : x * k = x / k * k ^ 2 := by field_simp
  rw [h, Real.sqrt_mul' _ (sq_nonneg k), Real.sqrt_sq hk.le]

theorem small_error (C B : ℝ) {δ : ℝ} (hδ : 0 < δ) {M : ℕ → ℕ}
    (hM : Tendsto (fun k => (M k : ℝ) / k) atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop, C * √k + B * (√((M k : ℝ) * k) + M k + 1) ≤ δ * k := by
  have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hs : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → Tendsto (fun k => √(f k)) atTop (𝓝 0) :=
    fun h => by simpa using h.sqrt
  have h2 : Tendsto (fun k : ℕ => C * √((1 : ℝ) / k)
      + B * (√((M k : ℝ) / k) + (M k : ℝ) / k + 1 / k)) atTop (𝓝 0) := by
    have := ((hs h1).const_mul C).add ((((hs hM).add hM).add h1).const_mul B)
    simpa using this
  filter_upwards [h2.eventually_lt_const hδ, eventually_ge_atTop 1] with k hk hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have e1 := sqrt_scale (x := 1) hk0
  rw [one_mul] at e1
  have e2 := sqrt_scale (x := (M k : ℝ)) hk0
  have e3 : (M k : ℝ) / k * k = M k := div_mul_cancel₀ _ hk0.ne'
  have e4 : (1 : ℝ) / k * k = 1 := div_mul_cancel₀ _ hk0.ne'
  have h3 := mul_le_mul_of_nonneg_right hk.le hk0.le
  refine le_trans (le_of_eq ?_) h3
  linear_combination C * e1 + B * e2 - B * e3 - B * e4

theorem opt_le_linear {K : ℝ} (hK : 0 ≤ K) {k n : ℕ} (hk : 1 ≤ k) {O : ℂ}
    (hG : Growth K k (opt O k)) (hn : (n : ℝ) ≤ 4 * k ^ 2) {V : Fin n → ℂ}
    (hV : ∀ i, V i ∈ unitSquare) : opt O k (customers V) ≤ 7 * K * k := by
  have h := hG (customers V) fun z hz => by
    obtain ⟨i, rfl⟩ := mem_customers.1 hz
    exact (norm_le_of_mem_square (hV i)).trans (by norm_num)
  rw [card_customers] at h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : √(n : ℝ) ≤ 2 * k := by
    rw [Real.sqrt_le_left (by positivity)]; linarith
  have h2 : (n : ℝ) / k ≤ 4 * k := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc _ ≤ _ := h
    _ ≤ K * (7 * k) := mul_le_mul_of_nonneg_left (by linarith) hK
    _ = _ := by ring

/-- Outside the exceptional event the sweep costs more than `1 + η / (112 K)` optima. -/
theorem good_event {N : ℕ} {K η s C E k d sw op b eb : ℝ} (hK : 0 < K) (hη : 0 < η) (hk : 0 < k)
    {a e : ℕ → ℝ} (ha : ∀ i < N, e i - d ≤ a i) (hb : b ≤ eb + d)
    (hd : (N + 1) * d = η / 16 * k) (hs : (N + 1) * ((55 * K + 20) * s) ≤ η / 8)
    (hgain : η / 2 * k - (N + 1) * ((55 * K + 20) * s) * k - C
      ≤ (∑ i ∈ Finset.range N, e i) - eb)
    (hsweep : (∑ i ∈ Finset.range N, a i) - b - E ≤ sw - op)
    (hsmall : C + E ≤ η / 8 * k) (hop : op ≤ 7 * K * k) :
    ¬ sw ≤ (1 + η / (112 * K)) * op := by
  have h1 : (∑ i ∈ Finset.range N, e i) - N * d ≤ ∑ i ∈ Finset.range N, a i := by
    have := Finset.sum_le_sum fun i hi => ha i (Finset.mem_range.1 hi)
    rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have h2 := mul_le_mul_of_nonneg_right hs hk.le
  have h3 : η / (112 * K) * op ≤ η / 16 * k := by
    calc _ ≤ η / (112 * K) * (7 * K * k) := mul_le_mul_of_nonneg_left hop (by positivity)
      _ = _ := by field_simp; norm_num
  have h4 : 0 < η * k := by positivity
  intro h5
  linarith

theorem local_bound {K : ℝ} (hK : 0 < K)
    (hG : ∀ k : ℕ, 1 ≤ k → ∀ O : ℂ, ‖O‖ ≤ 4 → Growth K k (opt O k)) (F : Fan) {p : ℂ}
    (hp : p ∈ unitSquare) {σ τ h : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hh : 1 / 2 ≤ h) (hh2 : ∀ z ∈ unitSquare, (flip σ τ (z - p)).re ≤ h)
    (hh3 : ∀ m m' : ℝ, 0 ≤ m → m' ≤ 1 / 2 → piece σ τ p h m m' ⊆ unitSquare)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hsη : (F.N + 1) * ((55 * K + 20) * s) ≤ η / 8) {M : ℕ → ℕ} (hM1 : ∀ k, 1 ≤ M k)
    (hM : Tendsto (fun k => (M k : ℝ) / k) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ O : ℂ, ‖O‖ ≤ 2 → dist O p ≤ s ^ 2 →
      η * k ≤ (∑ i ∈ Finset.range F.N, eOpt k (F.cone i ∩ tri F.H)) - eOpt k (tri F.H) →
      sampleLaw ⌊(F.H / h) ^ 2 * (k : ℝ) ^ 2⌋₊
        {V | sweepCost O k (M k) V ≤ (1 + η / (112 * K)) * opt O k (customers V)}
        ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hmean⟩ := mean_gain hK.le hG F hp hσ hτ hh hh2 hh3 hs hs1 hη.le
  obtain ⟨B, hB, hsweep⟩ := sweep_gain F hσ hτ
  have hN : (0 : ℝ) < F.N + 1 := by positivity
  obtain ⟨k₀, hconc⟩ := restr_concentration K 4 (η / (16 * (F.N + 1))) (ε / (F.N + 1)) hK.le
    (by norm_num) (by positivity) (by positivity)
  filter_upwards [small_error C B (show 0 < η / 8 by positivity) hM, eventually_ge_atTop k₀,
    eventually_ge_atTop 1] with k hsmall hk0 hk O hO hr hmain
  have hO4 : ‖O‖ ≤ 4 := hO.trans (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn := count_le F.H_pos F.H_le hh k
  have hgain := hmean k hk O hO4 hr hmain
  generalize ⌊(F.H / h) ^ 2 * (k : ℝ) ^ 2⌋₊ = n at hn hgain ⊢
  rw [sampleLaw_eq_unif]
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℕ → Set ℂ,
      (∀ i < F.N, A i = gset σ τ O (F.m i) (F.m (i + 1))) ∧ A F.N = gset σ τ O (1 / 4) (1 / 2) :=
    ⟨fun i => if i < F.N then gset σ τ O (F.m i) (F.m (i + 1)) else gset σ τ O (1 / 4) (1 / 2),
      fun i hi => ite_eq_left hi, ite_eq_right (lt_irrefl _)⟩
  have hdev : ∀ i ∈ Finset.range (F.N + 1), (unif unitSquare n)
      {V | η / (16 * (F.N + 1)) * k ≤
        |opt O k (restr V (A i)) - Ex unitSquare n (opt O k) (A i)|}
      ≤ ENNReal.ofReal (ε / (F.N + 1)) := by
    intro i hi
    refine hconc k hk0 n hn _ (opt_adm O hk) (hG k hk O hO4) _ _ ?_ measurableSet_unitSquare
      unitSquare_subset_ball square_facts.2.1
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hi) with h1 | h1
    · rw [hA1 i h1]; exact measurableSet_gset _ _ _ _ _
    · rw [h1, hA2]; exact measurableSet_gset _ _ _ _ _
  have hsub : ∀ᵐ V ∂(unif unitSquare n),
      V ∈ {V | sweepCost O k (M k) V ≤ (1 + η / (112 * K)) * opt O k (customers V)} →
      V ∈ ⋃ i ∈ Finset.range (F.N + 1), {V : Fin n → ℂ | η / (16 * (F.N + 1)) * k ≤
        |opt O k (restr V (A i)) - Ex unitSquare n (opt O k) (A i)|} := by
    filter_upwards [ae_mem measurableSet_unitSquare square_facts.2.1 square_facts.1 n]
      with V hV hle
    by_contra hcon
    have hc : ∀ i < F.N + 1, |opt O k (restr V (A i)) - Ex unitSquare n (opt O k) (A i)|
        ≤ η / (16 * (F.N + 1)) * k := fun i hi => by
      by_contra h1
      exact hcon (Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, (not_le.1 h1).le⟩)
    have hlast := (abs_le.1 (hc F.N (Nat.lt_succ_self _))).2
    rw [hA2] at hlast
    refine good_event hK hη hkpos (d := η / (16 * (F.N + 1)) * k)
      (a := fun i => opt O k (restr V (gset σ τ O (F.m i) (F.m (i + 1)))))
      (e := fun i => Ex unitSquare n (opt O k) (gset σ τ O (F.m i) (F.m (i + 1)))) ?_
      (by linarith) (by field_simp) hsη hgain
      (hsweep O hO k (M k) n V hk (hM1 k) fun i =>
        (norm_le_of_mem_square (hV i)).trans (by norm_num)) hsmall
      (opt_le_linear hK.le hk (hG k hk O hO4) hn hV) hle
    intro i hi
    have h1 := (abs_le.1 (hc i (Nat.lt_succ_of_lt hi))).1
    rw [hA1 i hi] at h1
    linarith
  calc _ ≤ _ := measure_mono_ae hsub
    _ ≤ _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range (F.N + 1), ENNReal.ofReal (ε / (F.N + 1)) := Finset.sum_le_sum hdev
    _ = ENNReal.ofReal ε := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      field_simp

theorem exists_bound (𝓛 : List Fan) : ∃ N : ℕ, ∀ F ∈ 𝓛, F.N ≤ N := by
  induction 𝓛 with
  | nil => exact ⟨0, by simp⟩
  | cons G l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max G.N N, fun F hF => ?_⟩
    rcases List.mem_cons.1 hF with rfl | h
    · exact le_max_left _ _
    · exact (hN F h).trans (le_max_right _ _)

/-- A step size for which the change of the depot is harmless for all fans of the list. -/
theorem exists_step {K η : ℝ} (hK : 0 < K) (hη : 0 < η) (𝓛 : List Fan) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ ∀ F ∈ 𝓛, (F.N + 1) * ((55 * K + 20) * s) ≤ η / 8 := by
  obtain ⟨N, hN⟩ := exists_bound 𝓛
  have hc : 0 < ((N : ℝ) + 1) * (55 * K + 20) := by positivity
  refine ⟨min (1 / 2) (η / 8 / ((N + 1) * (55 * K + 20))), by positivity, min_le_left _ _,
    fun F hF => ?_⟩
  set s := min (1 / 2) (η / 8 / (((N : ℝ) + 1) * (55 * K + 20))) with hs
  have h0 : 0 < s := by positivity
  have h1 : s * (((N : ℝ) + 1) * (55 * K + 20)) ≤ η / 8 := by
    rw [← le_div_iff₀ hc]; exact min_le_right _ _
  have h2 : (F.N : ℝ) ≤ N := by exact_mod_cast hN F hF
  calc ((F.N : ℝ) + 1) * ((55 * K + 20) * s) ≤ (N + 1) * ((55 * K + 20) * s) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = s * (((N : ℝ) + 1) * (55 * K + 20)) := by ring
    _ ≤ _ := h1

/-- From some `k` on, every scale in a finite set gives at least `k` customers. -/
theorem exists_scale_threshold (Λ : Finset ℝ) (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∃ k₂ : ℕ, ∀ k ≥ k₂, ∀ l ∈ Λ, k ≤ ⌊l ^ 2 * (k : ℝ) ^ 2⌋₊ := by
  refine ⟨⌈∑ l ∈ Λ, 1 / l ^ 2⌉₊, fun k hk l hl => Nat.le_floor ?_⟩
  have h0 := hΛ l hl
  have h1 : 1 / l ^ 2 ≤ k :=
    calc 1 / l ^ 2 ≤ ∑ l ∈ Λ, 1 / l ^ 2 :=
          Finset.single_le_sum (f := fun l : ℝ => 1 / l ^ 2) (fun i _ => by positivity) hl
      _ ≤ (⌈∑ l ∈ Λ, 1 / l ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- The first theorem of `Main`, for the larger event with a non-strict inequality. -/
theorem sweep_loses_strong :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ Λ : Finset ℝ, (∀ l ∈ Λ, 0 < l) ∧ ∃ k₀ : ℕ,
      ∀ O : ℂ, Metric.infDist O unitSquare ≤ ρ → ∃ L : ℕ → ℝ, (∀ k ≥ k₀, L k ∈ Λ) ∧
        (∀ k ≥ k₀, k ≤ ⌊L k ^ 2 * (k : ℝ) ^ 2⌋₊) ∧
        ∀ M : ℕ → ℕ, (∀ k, 1 ≤ M k) → Tendsto (fun k => (M k : ℝ) / k) atTop (𝓝 0) →
          Tendsto (fun k : ℕ => sampleLaw ⌊L k ^ 2 * (k : ℝ) ^ 2⌋₊
            {V | sweepCost O k (M k) V ≤ (1 + γ) * opt O k (customers V)}) atTop (𝓝 0) := by
  classical
  obtain ⟨𝓛, η, hη, hcore⟩ := core
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hcore
  obtain ⟨K, hK, hG, -⟩ := exists_growth
  obtain ⟨s, hs, hs1, hsη⟩ := exists_step hK hη 𝓛
  have hr : 0 < s ^ 2 := by positivity
  obtain ⟨t, htQ, htf, hcov⟩ := isCompact_unitSquare.finite_cover_balls (half_pos hr)
  have hroom : ∀ p : ℂ, ∃ σ τ h : ℝ, p ∈ unitSquare → (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      1 / 2 ≤ h ∧ h ≤ 1 ∧ (∀ z ∈ unitSquare, (flip σ τ (z - p)).re ≤ h) ∧
      ∀ m m' : ℝ, 0 ≤ m → m' ≤ 1 / 2 → piece σ τ p h m m' ⊆ unitSquare := by
    intro p
    by_cases hp : p ∈ unitSquare
    · obtain ⟨σ, τ, h, H⟩ := exists_room hp
      exact ⟨σ, τ, h, fun _ => H⟩
    · exact ⟨1, 1, 1, fun h => absurd h hp⟩
  choose σ τ h hroom using hroom
  set Λ : Finset ℝ := (𝓛.toFinset ×ˢ htf.toFinset).image fun q => q.1.H / h q.2 with hΛdef
  have hmemΛ : ∀ F ∈ 𝓛, ∀ p ∈ t, F.H / h p ∈ Λ := fun F hF p hp =>
    Finset.mem_image.2 ⟨(F, p), Finset.mem_product.2 ⟨List.mem_toFinset.2 hF,
      htf.mem_toFinset.2 hp⟩, rfl⟩
  have hΛ : ∀ l ∈ Λ, 0 < l := by
    intro l hl
    obtain ⟨⟨F, p⟩, hq, rfl⟩ := Finset.mem_image.1 hl
    have hp := htQ (htf.mem_toFinset.1 (Finset.mem_product.1 hq).2)
    have h1 := (hroom p hp).2.2.1
    exact div_pos F.H_pos (by linarith)
  obtain ⟨k₂, hk₂⟩ := exists_scale_threshold Λ hΛ
  refine ⟨η / (112 * K), by positivity, s ^ 2 / 4, by positivity, Λ, hΛ, max k₁ k₂, ?_⟩
  intro O hO
  obtain ⟨p, hpt, hOp⟩ : ∃ p ∈ t, dist O p ≤ s ^ 2 := by
    have hne : unitSquare.Nonempty := ⟨0, by simp [unitSquare]⟩
    obtain ⟨q, hq, hOq⟩ := (Metric.infDist_lt_iff hne).1
      (hO.trans_lt (show s ^ 2 / 4 < s ^ 2 / 2 by linarith))
    obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.1 (hcov hq)
    exact ⟨p, hp, by linarith [dist_triangle O q p, Metric.mem_ball.1 hqp]⟩
  have hpQ := htQ hpt
  have hO2 : ‖O‖ ≤ 2 := by
    have h1 := norm_le_of_mem_square hpQ
    have h2 : ‖O‖ ≤ ‖O - p‖ + ‖p‖ := by simpa using norm_add_le (O - p) p
    rw [← Complex.dist_eq] at h2
    nlinarith
  have hFex : ∀ k : ℕ, ∃ F : Fan, F ∈ 𝓛 ∧ (k₁ ≤ k →
      η * k ≤ (∑ i ∈ Finset.range F.N, eOpt k (F.cone i ∩ tri F.H)) - eOpt k (tri F.H)) := by
    intro k
    by_cases hk : k₁ ≤ k
    · obtain ⟨F, hF, h1⟩ := hk₁ k hk
      exact ⟨F, hF, fun _ => h1⟩
    · obtain ⟨F, hF, -⟩ := hk₁ k₁ le_rfl
      exact ⟨F, hF, fun h1 => absurd h1 hk⟩
  choose F hF hFk using hFex
  obtain ⟨r1, r2, r3, -, r4, r5⟩ := hroom p hpQ
  refine ⟨fun k => (F k).H / h p, fun k _ => hmemΛ _ (hF k) p hpt,
    fun k hk => hk₂ k ((le_max_right _ _).trans hk) _ (hmemΛ _ (hF k) p hpt), ?_⟩
  intro M hM1 hM
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he0, he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have he1 : (0 : ℝ) < e := by exact_mod_cast he0
  have hall := (eventually_all_finset 𝓛.toFinset).2 fun G hGm =>
    local_bound hK hG G hpQ r1 r2 r3 r4 r5 hs.le hs1 hη (hsη G (List.mem_toFinset.1 hGm)) hM1 hM he1
  filter_upwards [hall, eventually_ge_atTop k₁] with k h1 h2
  refine (h1 (F k) (List.mem_toFinset.2 (hF k)) O hO2 hOp (hFk k h2)).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]
  exact he.le

end AngularPartitionConjectureCounterexample.MainAux
