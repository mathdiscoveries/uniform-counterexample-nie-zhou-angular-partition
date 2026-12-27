/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.EdgeEst
public import AngularPartitionConjectureCounterexample.Variation
public import AngularPartitionConjectureCounterexample.Core.Expect

/-! # Transport of the triangle by a deformation, and the integrated first variation -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample.CoreAux

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

theorem norm_le_of_mem_tri {H : ℝ} (hH : H ≤ 1) {z : ℂ} (hz : z ∈ tri H) : ‖z‖ ≤ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have h := norm_le_abs_add_abs z
  rw [abs_of_pos h1, abs_of_pos (by linarith : 0 < z.im)] at h
  linarith

theorem zero_notMem_tri (H : ℝ) : (0 : ℂ) ∉ tri H := fun h => lt_irrefl _ h.1

/-- The deformation, extended by zero outside the triangle. -/
theorem exists_deform (B ρ H₀ : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ) (hρH : 4 * ρ ≤ H₀) (hH₀ : H₀ ≤ 1) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ (t H : ℝ) (P : ℝ → ℝ), 0 < t → t < t₀ → H₀ ≤ H → H ≤ 1 →
    GoodP B P → ∃ T : ℂ → ℂ, Measurable T ∧ T 0 = 0 ∧ (∀ z, ‖T z‖ ≤ 4) ∧ Set.InjOn T (tri H) ∧
      T '' tri H = tri H ∧ (∀ s ⊆ tri H, MeasurableSet s → volume (T '' s) = volume s) ∧
      (∀ a ∈ insert 0 (tri H), ∀ b ∈ insert 0 (tri H), dist (T a) (T b) ≤ 2 * dist a b) ∧
      ∀ m α : ℝ, 1 / 4 ≤ m → m ≤ 1 / 2 → 0 < α → α ≤ 1 / 4 → ∀ a b : ℂ,
        (a = 0 ∨ (0 < a.re ∧ |a.im| ≤ α * a.re ∧ dir m * a ∈ tri H ∧ dir m * conj a ∈ tri H)) →
        (b = 0 ∨ (0 < b.re ∧ |b.im| ≤ α * b.re ∧ dir m * b ∈ tri H ∧ dir m * conj b ∈ tri H)) →
        (dist (T (dir m * a)) (T (dir m * b)) + dist (T (dir m * conj a)) (T (dir m * conj b))) / 2
          ≤ dist a b + t * firstVar (axisField (prof ρ H P m)) a b
            + C * (t ^ 2 + t * α) * dist a b := by
  classical
  obtain ⟨C, t₀, hC, ht₀, h⟩ := exists_deformation_edge B ρ H₀ hB hρ hρH hH₀
  refine ⟨C, t₀, hC, ht₀, fun t H P ht htt hH hH1 hP => ?_⟩
  obtain ⟨T, hT, h0, hinj, him, hvol, hlip, hedge⟩ := h t H P ht htt hH hH1 hP
  set T' : ℂ → ℂ := fun z => if z ∈ tri H then T z else 0 with hT'
  have e1 : ∀ z ∈ tri H, T' z = T z := fun z hz => ite_eq_left hz
  have e0 : T' 0 = T 0 := by rw [h0]; exact ite_eq_right (zero_notMem_tri H)
  have e2 : ∀ z ∈ insert 0 (tri H), T' z = T z := by
    rintro z (rfl | hz)
    · exact e0
    · exact e1 z hz
  have e3 : ∀ s ⊆ tri H, T' '' s = T '' s := fun s hs => Set.image_congr fun z hz => e1 z (hs hz)
  refine ⟨T', Measurable.ite (measurableSet_tri H) hT measurable_const, by rw [e0, h0], ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ tri H
    · rw [e1 z hz]
      exact norm_le_of_mem_tri hH1 (him ▸ Set.mem_image_of_mem T hz)
    · have : T' z = 0 := ite_eq_right hz
      rw [this]; simp
  · exact hinj.congr fun z hz => (e1 z hz).symm
  · rw [e3 _ subset_rfl, him]
  · intro s hs hm
    rw [e3 s hs, hvol s hs hm]
  · intro a ha b hb
    rw [e2 a ha, e2 b hb]
    exact hlip a ha b hb
  · intro m α hm hm2 hα hα2 a b ha hb
    have key : ∀ a : ℂ, (a = 0 ∨ (0 < a.re ∧ |a.im| ≤ α * a.re ∧ dir m * a ∈ tri H ∧
        dir m * conj a ∈ tri H)) → T' (dir m * a) = T (dir m * a) ∧
        T' (dir m * conj a) = T (dir m * conj a) := by
      rintro a (rfl | ⟨-, -, h1, h2⟩)
      · simp only [map_zero, mul_zero, and_self]; exact e0
      · exact ⟨e1 _ h1, e1 _ h2⟩
    rw [(key a ha).1, (key a ha).2, (key b hb).1, (key b hb).2]
    exact hedge m α hm hm2 hα hα2 a b ha hb

theorem integral_opt_rot {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH1 : H ≤ 1) {T : ℂ → ℂ}
    (hT : Measurable T) (h4 : ∀ z, ‖T z‖ ≤ 4) {R u : ℝ} (hR : 0 < R) (hR2 : R ≤ 2)
    (hu : u ≤ R ^ 2) {A : Set ℂ} (e : ℂ ≃ₗᵢ[ℝ] ℂ) (hA : e '' wedge R u = A) (hsub : A ⊆ tri H) :
    ∫ V, opt 0 k ((restr V A).map T) ∂(unif amb (16 * k ^ 2)) =
      ∫ V, opt 0 k ((restr V (wedge R u)).map fun z => T (e z)) ∂(unif amb (16 * k ^ 2)) := by
  rw [← hA]
  exact integral_opt_image hk (measurableSet_wedge R u) (wedge_subset_amb hR hR2 hu)
    e.continuous.measurable e.injective.injOn (fun s _ hs => volume_isometry_image e hs)
    (hA ▸ hsub.trans (tri_subset_amb hH1)) hT (fun z _ => h4 z) _

theorem measurableSet_rot_image (m R u : ℝ) : MeasurableSet (rot m '' wedge R u) := by
  have h : rot m '' wedge R u = (rot m).symm ⁻¹' wedge R u :=
    (rot m).toEquiv.image_eq_preimage_symm _
  rw [h]
  exact (rot m).symm.continuous.measurable (measurableSet_wedge R u)

/-- Transport of the triangle by the deformation, cut along rotated copies of thin wedges. -/
theorem eOpt_tri_le {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH1 : H ≤ 1) {T : ℂ → ℂ}
    (hT : Measurable T) (h0 : T 0 = 0) (h4 : ∀ z, ‖T z‖ ≤ 4) (hinj : Set.InjOn T (tri H))
    (him : T '' tri H = tri H)
    (hvol : ∀ s ⊆ tri H, MeasurableSet s → volume (T '' s) = volume s)
    (hlip : ∀ a ∈ insert 0 (tri H), ∀ b ∈ insert 0 (tri H), dist (T a) (T b) ≤ 2 * dist a b)
    {σ : Type*} (s : Finset σ) (c R : σ → ℝ) (u : ℝ) (hR : ∀ q ∈ s, 0 < R q)
    (hR2 : ∀ q ∈ s, R q ≤ 2) (hu : ∀ q ∈ s, u ≤ R q ^ 2)
    (hsub : ∀ q ∈ s, rot (c q) '' wedge (R q) u ⊆ tri H) :
    eOpt k (tri H) ≤ ∑ q ∈ s,
        ((∫ V, opt 0 k ((restr V (wedge (R q) u)).map fun z => T (rot (c q) z))
            ∂(unif amb (16 * k ^ 2)))
          + ∫ V, opt 0 k ((restr V (wedge (R q) u)).map fun z => T (rotc (c q) z))
            ∂(unif amb (16 * k ^ 2))) / 2
      + 2 * eOpt k (tri H \ ⋃ q ∈ s, rot (c q) '' wedge (R q) u) := by
  set D : σ → Set ℂ := fun q => rot (c q) '' wedge (R q) u with hD
  set L := tri H \ ⋃ q ∈ s, D q with hL
  have hDm : ∀ q, MeasurableSet (D q) := fun q => measurableSet_rot_image _ _ _
  have hLm : MeasurableSet L :=
    (measurableSet_tri H).diff (Finset.measurableSet_biUnion s fun q _ => hDm q)
  have hcov : tri H ⊆ L ∪ ⋃ q ∈ s, D q := by rw [hL, Set.sdiff_union_self]; exact Set.subset_union_left
  have e1 : eOpt k (tri H) = ∫ V, opt 0 k ((restr V (tri H)).map T) ∂(unif amb (16 * k ^ 2)) := by
    conv_lhs => rw [← him]
    exact eOpt_image hk (measurableSet_tri H) (tri_subset_amb hH1) hT hinj hvol
      (by rw [him]; exact tri_subset_amb hH1)
  have hi : ∀ q ∈ s, Integrable (fun V : Fin (16 * k ^ 2) → ℂ => opt 0 k ((restr V (D q)).map T))
      (unif amb (16 * k ^ 2)) := fun q _ => integrable_opt_map hk (hDm q) hT (fun z _ => h4 z) _
  have hiL := integrable_opt hk hLm (16 * k ^ 2)
  have e2 : eOpt k (tri H) ≤ ∫ V, (2 * opt 0 k (restr V L)
      + ∑ q ∈ s, opt 0 k ((restr V (D q)).map T)) ∂(unif amb (16 * k ^ 2)) := by
    rw [e1]
    refine integral_mono (integrable_opt_map hk (measurableSet_tri H) hT (fun z _ => h4 z) _)
      ((hiL.const_mul 2).add (integrable_finsetSum _ hi)) fun V => ?_
    refine (opt_map_restr_le hk V s D hcov T).trans (add_le_add ?_ le_rfl)
    have hmem : ∀ a : ℂ, (a = 0 ∨ a ∈ restr V L) → a ∈ insert 0 (tri H) := by
      rintro a (rfl | ha)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_restr ha).1
    have := opt_map_le hk (S := restr V L) (O := 0) T (c := 2) (by norm_num)
      fun a b ha hb => hlip a (hmem a ha) b (hmem b hb)
    rwa [h0] at this
  refine e2.trans (le_of_eq ?_)
  rw [integral_add (hiL.const_mul 2) (integrable_finsetSum _ hi), integral_const_mul,
    integral_finsetSum _ hi, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  have h1 := integral_opt_rot hk hH1 hT h4 (hR q hq) (hR2 q hq) (hu q hq) (rot (c q)) rfl (hsub q hq)
  have h2 := integral_opt_rot hk hH1 hT h4 (hR q hq) (hR2 q hq) (hu q hq) (rotc (c q))
    (rotc_image_wedge _ _ _) (hsub q hq)
  rw [← h1, ← h2]
  ring

theorem eOpt_rot_wedge {k : ℕ} (hk : 1 ≤ k) {R u c : ℝ} (hR : 0 < R) (hR2 : R ≤ 2)
    (hu : u ≤ R ^ 2) (h : rot c '' wedge R u ⊆ amb) :
    eOpt k (rot c '' wedge R u) = eOpt k (wedge R u) :=
  eOpt_isometry hk _ (measurableSet_wedge R u) (wedge_subset_amb hR hR2 hu) h

/-! ## The integrated first variation -/

theorem max_route_le {G c : ℝ} (hc : 0 ≤ c) :
    max (G * c) (G * (2 * c + 1)) ≤ max G (2 * G) * c + |G| := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_left G (2 * G)) hc
  have h2 := mul_le_mul_of_nonneg_right (le_max_right G (2 * G)) hc
  have h3 := le_abs_self G
  have h4 := abs_nonneg G
  exact max_le (by linarith) (by linarith)

theorem integral_lin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (a b c d e f : ℝ) :
    Integrable (fun x => a * f₁ x + b * f₂ x + c * f₃ x + d * f₄ x + e * f₅ x + f) μ ∧
    ∫ x, (a * f₁ x + b * f₂ x + c * f₃ x + d * f₄ x + e * f₅ x + f) ∂μ =
      a * (∫ x, f₁ x ∂μ) + b * (∫ x, f₂ x ∂μ) + c * (∫ x, f₃ x ∂μ) + d * (∫ x, f₄ x ∂μ)
        + e * (∫ x, f₅ x ∂μ) + f := by
  have i1 := h₁.const_mul a
  have i2 := i1.add (h₂.const_mul b)
  have i3 := i2.add (h₃.const_mul c)
  have i4 := i3.add (h₄.const_mul d)
  have i5 := i4.add (h₅.const_mul e)
  have i6 := i5.add (integrable_const f)
  refine ⟨i6, ?_⟩
  have e6 := integral_add i5 (integrable_const f)
  have e5 := integral_add i4 (h₅.const_mul e)
  have e4 := integral_add i3 (h₄.const_mul d)
  have e3 := integral_add i2 (h₃.const_mul c)
  have e2 := integral_add i1 (h₂.const_mul b)
  simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul]
    at e2 e3 e4 e5 e6
  rw [e6, e5, e4, e3, e2]

theorem restr_filter {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) (r : ℝ) [DecidablePred fun z : ℂ => z.re ≤ r] :
    (restr V A).filter (fun z => z.re ≤ r) = restr V (A ∩ {z | z.re ≤ r}) := by
  classical
  unfold restr
  rw [Multiset.filter_filter]
  refine Multiset.ext.2 fun a => ?_
  simp only [Multiset.count_filter, Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]

open Classical in
/-- The first variation, integrated over the sample. -/
theorem variation_int : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ι : Type) [Fintype ι] (k : ℕ), 1 ≤ k →
    ∀ (R u ρ t E B₁ B₂ A G : ℝ), 0 < R → R ≤ 2 → 0 < u → u ≤ R ^ 2 / 4 → 0 < ρ →
    4 * (u / R ^ 2) * R ≤ ρ →
    0 < t → t ≤ 1 / 2 → 0 ≤ E → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ A →
    ∀ (Tp Tm : ι → ℂ → ℂ) (V : ι → ℝ → ℝ) (cid cg : ι → ℝ),
    (∀ l, Measurable (Tp l)) → (∀ l, Measurable (Tm l)) →
    (∀ l z, ‖Tp l z‖ ≤ 4) → (∀ l z, ‖Tm l z‖ ≤ 4) →
    (∀ l, Tp l 0 = 0) → (∀ l, Tm l 0 = 0) → (∀ l, Differentiable ℝ (V l)) → (∀ l, V l 0 = 0) →
    (∀ l r, ρ ≤ r → V l r = cid l * r + cg l) → (∀ l r, |deriv (V l) r - cid l| ≤ B₁) →
    (∀ l r s, |deriv (V l) r - deriv (V l) s| ≤ B₂ * |r - s|) →
    (∀ l, ∀ a b : ℂ, (a = 0 ∨ (0 < a.re ∧ a.re < R ∧ |a.im| ≤ u / R ^ 2 * a.re)) →
      (b = 0 ∨ (0 < b.re ∧ b.re < R ∧ |b.im| ≤ u / R ^ 2 * b.re)) →
      (dist (Tp l a) (Tp l b) + dist (Tm l a) (Tm l b)) / 2 ≤
        dist a b + t * firstVar (axisField (V l)) a b + E * dist a b) →
    ∑ l, (((∫ x, opt 0 k ((restr x (wedge R u)).map (Tp l)) ∂(unif amb (16 * k ^ 2)))
        + ∫ x, opt 0 k ((restr x (wedge R u)).map (Tm l)) ∂(unif amb (16 * k ^ 2))) / 2
          - eOpt k (wedge R u)) ≤
      A * (eOpt k (wedge R u) - eOpt k (wedge (R / (1 + t)) u))
      + 2 * t * (max G (2 * G) * (k * u) + |G|)
      + C₀ * t * (|∑ l, cid l - A| + t * A) * eOpt k (wedge R u)
      + C₀ * t * |∑ l, cg l - G| * (k * u + 1)
      + C₀ * Fintype.card ι * (t * B₁ * eOpt k (wedge R u ∩ {z | z.re ≤ 2 * ρ})
        + t * B₁ * ρ * (k * volume.real (wedge R u ∩ {z | z.re ≤ 2 * ρ}) + 1)
        + t * B₁ * (u / R ^ 2) * (k * u + 1)
        + (E + t * B₂ * (u / R ^ 2)) * eOpt k (wedge R u)) := by
  obtain ⟨C₀, hC₀, hvar⟩ := variation
  refine ⟨C₀, hC₀, fun ι _ k hk R u ρ t E B₁ B₂ A G hR hR2 hu hu2 hρ hαρ ht ht2 hE hB₁ hB₂ hA
    Tp Tm V cid cg mTp mTm nTp nTm zTp zTm hV hV0 hlin hder hder2 hedge => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set W := wedge R u with hW
  set Z := W ∩ {z : ℂ | z.re ≤ 2 * ρ} with hZ
  set α := u / R ^ 2 with hα
  set S₁ := ∑ l, cid l with hS₁
  set S₂ := ∑ l, cg l with hS₂
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by rw [hα, div_le_one (by positivity)]; nlinarith [sq_nonneg R]
  have hu3 : u ≤ R ^ 2 := by nlinarith [sq_nonneg R]
  have hWm : MeasurableSet W := measurableSet_wedge R u
  have hWa : W ⊆ amb := wedge_subset_amb hR hR2 hu3
  have hZm : MeasurableSet Z :=
    hWm.inter (measurableSet_le Complex.measurable_re measurable_const)
  have hprob := isProb (16 * k ^ 2)
  set μ := unif amb (16 * k ^ 2) with hμ
  have iX : Integrable (fun x : Fin (16 * k ^ 2) → ℂ => opt 0 k (restr x W)) μ :=
    integrable_opt hk hWm _
  have iX' : Integrable (fun x : Fin (16 * k ^ 2) → ℂ => opt 0 k (restr x Z)) μ :=
    integrable_opt hk hZm _
  have iY : Integrable (fun x : Fin (16 * k ^ 2) → ℂ => opt 0 k ((restr x W).map (diagC t))) μ :=
    integrable_opt_map hk hWm (measurable_diagC t) (norm_diagC_le ht ht2 hR hR2 hu2) _
  have iN : Integrable (fun x : Fin (16 * k ^ 2) → ℂ => ((restr x W).card : ℝ)) μ :=
    integrable_card hWm _
  have iN' : Integrable (fun x : Fin (16 * k ^ 2) → ℂ => ((restr x Z).card : ℝ)) μ :=
    integrable_card hZm _
  have ip : ∀ l, Integrable (fun x : Fin (16 * k ^ 2) → ℂ => opt 0 k ((restr x W).map (Tp l))) μ :=
    fun l => integrable_opt_map hk hWm (mTp l) (fun z _ => nTp l z) _
  have im : ∀ l, Integrable (fun x : Fin (16 * k ^ 2) → ℂ => opt 0 k ((restr x W).map (Tm l))) μ :=
    fun l => integrable_opt_map hk hWm (mTm l) (fun z _ => nTm l z) _
  set K : ℝ := C₀ * Fintype.card ι with hK
  set a₁ : ℝ := A + C₀ * t * (|S₁ - A| + t * A) + K * (E + t * B₂ * α) with ha₁
  set a₃ : ℝ := (2 * t * max G (2 * G) + C₀ * t * |S₂ - G| + K * (t * B₁ * α)) / k with ha₃
  set a₄ : ℝ := K * (t * B₁) with ha₄
  set a₅ : ℝ := K * (t * B₁ * ρ) / k with ha₅
  set a₆ : ℝ := 2 * t * |G| + C₀ * t * |S₂ - G| + K * (t * B₁ * ρ) + K * (t * B₁ * α) with ha₆
  obtain ⟨iR, eR⟩ := integral_lin iX iY iN iX' iN' a₁ (-A) a₃ a₄ a₅ a₆
  have hpt : ∀ x : Fin (16 * k ^ 2) → ℂ,
      ∑ l, ((opt 0 k ((restr x W).map (Tp l)) + opt 0 k ((restr x W).map (Tm l))) / 2
        - opt 0 k (restr x W)) ≤
      a₁ * opt 0 k (restr x W) + (-A) * opt 0 k ((restr x W).map (diagC t))
        + a₃ * ((restr x W).card : ℝ) + a₄ * opt 0 k (restr x Z) + a₅ * ((restr x Z).card : ℝ)
        + a₆ := by
    intro x
    have h := hvar ι k hk R α ρ t E B₁ B₂ A G hR hR2 hα0 hα1 hρ hαρ ht ht2 hE hB₁ hB₂ hA
      Tp Tm V cid cg zTp zTm hV hV0 hlin hder hder2 hedge (restr x W) (fun z hz => by
        obtain ⟨h1, h2, h3⟩ := mem_restr hz
        exact ⟨h1, h2, h3.le⟩)
    rw [restr_filter] at h
    refine h.trans ?_
    have hmax := max_route_le (G := G) (c := ((restr x W).card : ℝ) / k) (by positivity)
    rw [show 2 * (((restr x W).card : ℝ) / k) + 1 = 2 * ((restr x W).card : ℝ) / k + 1 by ring]
      at hmax
    have hmax2 := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * t)
    have hid : A * (opt 0 k (restr x W) - opt 0 k ((restr x W).map (diagC t)))
        + 2 * t * (max G (2 * G) * (((restr x W).card : ℝ) / k) + |G|)
        + C₀ * t * (|S₁ - A| + t * A) * opt 0 k (restr x W)
        + C₀ * t * |S₂ - G| * (((restr x W).card : ℝ) / k + 1)
        + K * (t * B₁ * opt 0 k (restr x Z)
          + t * B₁ * ρ * (((restr x Z).card : ℝ) / k + 1)
          + t * B₁ * α * (((restr x W).card : ℝ) / k + 1)
          + (E + t * B₂ * α) * opt 0 k (restr x W)) =
      a₁ * opt 0 k (restr x W) + (-A) * opt 0 k ((restr x W).map (diagC t))
        + a₃ * ((restr x W).card : ℝ) + a₄ * opt 0 k (restr x Z) + a₅ * ((restr x Z).card : ℝ)
        + a₆ := by
      rw [ha₁, ha₃, ha₄, ha₅, ha₆]; ring
    rw [← hid]
    linarith
  have iL : ∀ l ∈ Finset.univ, Integrable (fun x : Fin (16 * k ^ 2) → ℂ =>
      (opt 0 k ((restr x W).map (Tp l)) + opt 0 k ((restr x W).map (Tm l))) / 2
        - opt 0 k (restr x W)) μ := fun l _ => (((ip l).add (im l)).div_const 2).sub iX
  have hint := integral_mono (integrable_finsetSum _ iL) iR hpt
  rw [integral_finsetSum _ iL, eR, integral_card hWm hWa, integral_card hZm
    (Set.inter_subset_left.trans hWa), eOpt_diagC hk hR hR2 hu2 ht ht2,
    volume_real_wedge hR hu.le] at hint
  have eL : ∀ l, ∫ x, ((opt 0 k ((restr x W).map (Tp l)) + opt 0 k ((restr x W).map (Tm l))) / 2
        - opt 0 k (restr x W)) ∂μ = ((∫ x, opt 0 k ((restr x W).map (Tp l)) ∂μ)
        + ∫ x, opt 0 k ((restr x W).map (Tm l)) ∂μ) / 2 - eOpt k W := by
    intro l
    have h1 := integral_sub (((ip l).add (im l)).div_const 2) iX
    simp only [Pi.add_apply] at h1
    rw [h1, integral_div, integral_add (ip l) (im l)]
    rfl
  simp only [eL] at hint
  refine hint.trans (le_of_eq ?_)
  change a₁ * eOpt k W + -A * eOpt k (wedge (R / (1 + t)) u) + a₃ * (k ^ 2 * u) + a₄ * eOpt k Z
    + a₅ * (k ^ 2 * volume.real Z) + a₆ = _
  rw [ha₁, ha₃, ha₄, ha₅, ha₆]
  field_simp
  ring

end AngularPartitionConjectureCounterexample.CoreAux
