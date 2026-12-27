/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Mix
public import AngularPartitionConjectureCounterexample.Variation
public import AngularPartitionConjectureCounterexample.EdgeEst
public import AngularPartitionConjectureCounterexample.TestFn
public import AngularPartitionConjectureCounterexample.Core.Asym
public import AngularPartitionConjectureCounterexample.Core.Consts
public import AngularPartitionConjectureCounterexample.Core.Upper

/-! # A fan that loses a constant factor -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace CoreAux

theorem goodV_of_prof {Θ χ : ℝ → ℝ} (hΘ : ContDiff ℝ 4 Θ) (hχ : ContDiff ℝ 4 χ)
    {B ρ H₀ b C₂ : ℝ} (hH₀ : 0 < H₀)
    (h : ∀ (H m : ℝ) (P : ℝ → ℝ), H₀ ≤ H → H ≤ 1 → GoodP B P → 1 / 4 ≤ m → m ≤ 1 / 2 →
      Differentiable ℝ (prof ρ H P m) ∧ prof ρ H P m 0 = 0 ∧
      (∀ r, 2 * ρ ≤ r → prof ρ H P m r = cId H P m * r + cG P m) ∧
      (∀ r, |deriv (prof ρ H P m) r - cId H P m| ≤ b / ρ) ∧
      ∀ r s, |deriv (prof ρ H P m) r - deriv (prof ρ H P m) s| ≤ C₂ * |r - s|)
    {H : ℝ} (hH : H₀ ≤ H) (hH1 : H ≤ 1) (hP : GoodP B (Pfam Θ χ H)) : GoodV Θ χ ρ b C₂ H := by
  intro m hm hm2
  obtain ⟨a1, a2, a3, a4, a5⟩ := h H m _ hH hH1 hP hm hm2
  have hH' : 0 < H := hH₀.trans_le hH
  have e1 : cId H (Pfam Θ χ H) m = phiI Θ χ m (H * mu m) :=
    cId_Pfam (hΘ.differentiable (by norm_num)) (hχ.differentiable (by norm_num)) hH' m
  have e2 : cG (Pfam Θ χ H) m = phiG Θ χ m (H * mu m) :=
    cG_Pfam (hΘ.differentiable (by norm_num)) (hχ.differentiable (by norm_num)) hH' m
  rw [e1] at a4
  simp only [e1, e2] at a3
  exact ⟨a1, a2, a3, a4, a5⟩

/-- The saving of `wedge_saving` at finitely many radii. -/
theorem saving_cells {β δ : ℝ} (h : ∀ R : ℝ, 1 / 2 ≤ R → R ≤ 1 → ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ u : ℝ, 0 < u → u < u₀ →
        ∀ᶠ k : ℕ in atTop, eOpt k (wedge R u) ≤ k * u * (β + 4 / 3 * R - δ)) (r : ℕ → ℝ) (n : ℕ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ j < n, 1 / 2 ≤ r j → r j ≤ 1 →
      ∀ᶠ k : ℕ in atTop, eOpt k (wedge (r j) u) ≤ k * u * (β + 4 / 3 * r j - δ) := by
  refine eventually_forall_lt fun j _ => ?_
  by_cases hj : 1 / 2 ≤ r j ∧ r j ≤ 1
  · obtain ⟨u₀, hu₀, h0⟩ := h _ hj.1 hj.2
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hu₀)] with u h1 h2 _ _
    exact h0 u h1 h2
  · exact Eventually.of_forall fun u h1 h2 => absurd ⟨h1, h2⟩ hj

end CoreAux

open CoreAux

theorem core : ∃ (𝓛 : List Fan) (η : ℝ), 0 < η ∧ ∀ᶠ k : ℕ in atTop, ∃ F ∈ 𝓛,
    η * k ≤ (∑ i ∈ Finset.range F.N, eOpt k (F.cone i ∩ tri F.H)) - eOpt k (tri F.H) := by
  obtain ⟨β, hβ⟩ := exists_isBeta
  have hβ0 : 0 < β := by linarith [hβ.1]
  obtain ⟨δ, hδ, hsave⟩ := wedge_saving hβ
  obtain ⟨w, Θ, χ, ε, δ₂, ε', t₁, hε, hε4, hδ₂, hε', ht₁, ht₁2, -, hΘ, hχ, hw0, -, hwΘ, hΘ0, -,
    -, hs, hX, hneg⟩ := exists_testFunctions δ hδ
  obtain ⟨L, hL, hφ, hwL, hsums⟩ := small_sums hΘ hχ hs hwΘ hΘ0
  set X := ∫ m in (1 / 4 : ℝ)..(1 / 2), χ m * m / (1 + m ^ 2)
  obtain ⟨B, hB, hP⟩ := Pfam_good hΘ hχ hs
  obtain ⟨C₀, hC₀, hupper⟩ := sum_upper
  obtain ⟨C₁, hC₁, hprof⟩ := prof_facts
  -- smallest scale
  obtain ⟨H₀, hH₀, hHε, hHs⟩ := exists_small (b := ε / 4) (K := C₀ * L * (β + 4 + 2))
    (c := X * δ₂ / 48) (by positivity) (by positivity) (by positivity)
  have hH1 : H₀ ≤ 1 := by linarith
  have he₁ : C₀ * (L * H₀ ^ 2) * (β + 4 + 2) ≤ X * δ₂ / 48 := by
    refine le_trans ?_ hHs
    have : H₀ ^ 2 ≤ H₀ := by nlinarith
    calc _ = H₀ ^ 2 * (C₀ * L * (β + 4 + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  obtain ⟨e₀, he₀, -, he₀s⟩ := exists_small (b := 1) (K := 2 / H₀ + 3)
    (c := X * δ₂ / 16) one_pos (by positivity) (by positivity)
  -- cutoff radius and deformation
  obtain ⟨ρ, hρ, hρH, hρs⟩ := exists_small (b := H₀ / 4)
    (K := 2 + C₀ * (C₁ * B * (32 * (β + 8) + 1) + 66 * (C₁ * B))) (c := e₀ / 4)
    (by positivity) (by positivity) (by positivity)
  have hρH4 : 4 * ρ ≤ H₀ := by linarith
  obtain ⟨CE, tE, hCE, htE, hdef⟩ := exists_deform B ρ H₀ hB.le hρ hρH4 hH1
  obtain ⟨C₂, hC₂, hprof⟩ := hprof B ρ H₀ hB.le hρ hρH4 hH1
  -- amplitude
  obtain ⟨t, ht, htm, hts⟩ := exists_small (b := min (t₁ / 2) (tE / 2))
    (K := C₀ * (2 * L) * (β + 4 + 2) + (C₀ * L * (β + 4) + C₀ * (CE * (β + 4)))) (c := e₀ / 4)
    (lt_min (by positivity) (by positivity)) (by positivity) (by positivity)
  have htt₁ : t < t₁ := by linarith [htm.trans (min_le_left _ _)]
  have httE : t < tE := by linarith [htm.trans (min_le_right _ _)]
  have ht2 : t ≤ 1 / 2 := by linarith
  -- grid
  obtain ⟨M₀, hneg⟩ := hneg t ht htt₁
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (32 * (β + 9) / H₀ / (X * δ₂))
  obtain ⟨M, hMdef⟩ : ∃ M, M = M₀ + M₁ + 11 := ⟨_, rfl⟩
  have hM11 : 11 ≤ M := by omega
  have hM : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hMl : 2 * ((β + 9) / H₀) ≤ X * δ₂ * M / 16 := by
    have h1 : (M₁ : ℝ) ≤ M := by exact_mod_cast (by omega : M₁ ≤ M)
    have h2 := hM₁.trans h1
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : 32 * (β + 9) / H₀ = 32 * ((β + 9) / H₀) := by ring
    linarith
  obtain ⟨hl2, hl4, hl32⟩ := lam_bounds ht ht2 hM11
  have hl1 := one_lt_lam ht hM
  obtain ⟨J, hJt, hJl, hJH, hJr⟩ := exists_scales ht ht2 hM11 hH₀ hH1
  obtain ⟨I, hMI, hIt, hI⟩ := exists_indices ht ht2 hM11
  obtain ⟨JJ, hJJ⟩ : ∃ JJ, JJ = J + I := ⟨_, rfl⟩
  have hidx : ∀ u, ∀ x ∈ cells t M J u, cidx t M u x < JJ := by
    intro u x hx
    obtain ⟨h1, h2⟩ := mem_cells.1 hx
    have h3 : idx t M (cmid t M u x) < I :=
      hI _ (le_trans (by norm_num) (mid_ge (ncell (lam t M) (scl t M x.1) u) x.2)) (mid_le h2)
    unfold cidx
    omega
  -- accuracy and cell size
  obtain ⟨e, he, hee⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε' ∧ e ≤ 1 :=
    ⟨min ε' 1, lt_min hε' one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε₁, hε₁, hε₁m, hε₁s⟩ := exists_small
    (b := min (1 / 4) (min (ρ / 4) (min (lam t M - 1) (e / 3))))
    (K := C₀ * (2 * (C₁ * B) / ρ + (CE + C₂) * (β + 4))) (c := e₀ / 4)
    (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by linarith) (by positivity))))
    (by positivity) (by positivity)
  simp only [le_min_iff] at hε₁m
  obtain ⟨hε4', hερ, hεl, hεe⟩ := hε₁m
  obtain ⟨u, ⟨hu, hang, hcard, hscl⟩, husum, husave⟩ := ((small_cells ht hM J JJ hε₁).and
    ((hsums t M J ht hM).and (saving_cells hsave (wrad t M) JJ))).exists
  have hR0 : ∀ j, 0 < wrad t M j := fun j => rad_pos ht _
  have hR98 : ∀ j, wrad t M j ≤ 9 / 8 := fun j => rad_le ht hM _
  have hang' : ∀ j < JJ, u / wrad t M j ^ 2 ≤ lam t M - 1 := fun j hj => (hang j hj).trans hεl
  -- deformations
  have hTex : ∀ h, ∃ T : ℂ → ℂ, h < J →
      GoodT Θ χ ρ CE t (scl t M h) T ∧ FullT (scl t M h) T := by
    intro h
    by_cases hh : h < J
    · obtain ⟨T, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hdef t (scl t M h) (Pfam Θ χ (scl t M h)) ht httE
        (hJH h hh) (scl_le_one ht hM h) (hP _ (scl_pos ht hM h) (scl_le_one ht hM h))
      exact ⟨T, fun _ => ⟨⟨a1, a2, a3, a8⟩, a4, a5, a6, a7⟩⟩
    · exact ⟨id, fun h' => absurd h' hh⟩
  choose T hT using hTex
  have hV : ∀ h < J, GoodV Θ χ ρ (C₁ * B) C₂ (scl t M h) := fun h hh =>
    goodV_of_prof hΘ hχ hH₀ hprof (hJH h hh) (scl_le_one ht hM h)
      (hP _ (scl_pos ht hM h) (scl_le_one ht hM h))
  -- the fans
  set F : Fin J → Fan := fun h => uFan (scl t M h) (ncell (lam t M) (scl t M h) u)
    (scl_pos ht hM h) (scl_le_one ht hM h) (hscl h h.2).1 with hF
  obtain ⟨η, hη⟩ : ∃ η, η = X * δ₂ * M / (16 * (J + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hJη : J * η ≤ X * δ₂ * M / 16 := by
    have h1 : ((J : ℝ) + 1) * η = X * δ₂ * M / 16 := by rw [hη]; field_simp
    linarith
  refine ⟨(List.finRange J).map F, η, hη0, ?_⟩
  -- large capacity
  have hk1 := eventually_forall_lt (n := JJ) fun j hj => wedge_asym hβ (hR0 j) (hR98 j) hu
    ((hang j hj).trans (by linarith)) ((hang j hj).trans hεe) he hρ
  have hk2 := eventually_forall_lt (n := JJ) (l := atTop) (p := fun j (k : ℕ) =>
      1 / 2 ≤ wrad t M j → wrad t M j ≤ 1 →
        eOpt k (wedge (wrad t M j) u) ≤ k * u * (β + 4 / 3 * wrad t M j - δ)) fun j hj => by
    by_cases h : 1 / 2 ≤ wrad t M j ∧ wrad t M j ≤ 1
    · filter_upwards [husave j hj h.1 h.2] with k hk _ _ using hk
    · exact Eventually.of_forall fun k h1 h2 => absurd ⟨h1, h2⟩ h
  have hk3 := eventually_forall_lt (n := J) fun h hh => small_set_asym hβ
    (measurableSet_rest t M u h)
    (Set.sdiff_subset.trans (tri_subset_amb (scl_le_one ht hM h)))
    (by linarith : 0 < lam t M - 1)
    ((volume_rest ht hM (by linarith) hu hang' (hidx u) (fun h hh => (hscl h hh).2.1) hh
      (hscl h hh).1).le.trans (hscl h hh).2.2)
  have hk4 : ∀ᶠ k : ℕ in atTop, (1 + L) / (u * ρ) ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hk1, hk2, hk3, hk4, eventually_ge_atTop 1] with k hk1 hk2 hk3 hk4 hk
  by_contra hcon
  push Not at hcon
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hku : 0 < (k : ℝ) * u := by positivity
  have hkuρ : 1 + L ≤ k * u * ρ := by
    rw [div_le_iff₀ (by positivity)] at hk4
    linarith
  have hcell : ∀ x ∈ cells t M J u, ∀ z : ℂ, 0 < z.re → z.re < wrad t M (cidx t M u x) →
      |z.im| ≤ u / wrad t M (cidx t M u x) ^ 2 * z.re →
      dir (cmid t M u x) * z ∈ tri (scl t M x.1) := by
    rintro ⟨h, q⟩ hx z h1 h2 h3
    obtain ⟨hh, hq⟩ := mem_cells.1 hx
    exact (cell_in ht hM (by linarith) hu hang' (hidx u) (fun h hh => (hscl h hh).2.1) hh
      (hscl h hh).1 hq h1 h2 h3).2
  have hup := hupper Θ χ w ρ (C₁ * B) C₂ CE t u X (β + 4) β L ε₁ H₀ e₀ (X * δ₂ / 48) M J JJ k T
    hρ (by linarith) (by positivity) hC₂.le hCE.le ht ht2 hM hu (by linarith) hβ0.le hL hX.le
    (by omega) hk (fun h hh => (hT h hh).1) hV hcell
    (fun j _ => by
      have h1 := hwL _ (rad_pos (M := M) ht j) ((rad_le ht hM j).trans (by norm_num))
      exact ⟨mul_nonneg (by positivity) (hw0 _), (le_abs_self _).trans h1.1, h1.2⟩)
    hang hε4' hερ husum hφ hl4 hcard
    (fun j hj => (hk1 j hj).1.trans
      (mul_le_mul_of_nonneg_left (by linarith [hR98 j, hee.2]) hku.le))
    (fun j hj => (hk1 j hj).2.2) (by linarith) (by linarith) hJr he₁
    (by linarith) (hidx u)
  have hlow := sum_lower ht hM (by linarith) hu hk hang' (hidx u) (fun h hh => (hscl h hh).2.1)
    (fun h hh => (hscl h hh).1) (fun h hh => (hT h hh).1) (fun h hh => (hT h hh).2)
    (η := η) (e := (β + 9) * (lam t M - 1)) hk3
    (fun h hh => hcon (F ⟨h, hh⟩) (List.mem_map.2 ⟨⟨h, hh⟩, List.mem_finRange _, rfl⟩))
  -- normalized costs of the wedges
  have hw2 : ∀ j, wrad t M j = rad t M j / lam t M ^ 2 := fun j => rad_add ht hM j 2
  have hwr : ∀ j, wrad t M j ≤ rad t M j := fun j => rad_anti ht hM (by omega)
  have hQ := hneg M (by omega) hM J β (fun j => eOpt k (wedge (wrad t M j) u) / (k * u))
    (by linarith [hJr J le_rfl])
    (fun j hj => by
      have h1 := (hk1 j (by omega)).2.1
      rw [le_div_iff₀ hku]
      refine le_trans ?_ h1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hee.1]) hku.le)
    (fun j hj => by
      have h1 := (hk1 j (by omega)).1
      rw [div_le_iff₀ hku]
      refine h1.trans ?_
      rw [mul_comm (β + 4 / 3 * rad t M j + ε')]
      exact mul_le_mul_of_nonneg_left (by linarith [hee.1, hwr j]) hku.le)
    (fun j hj h1 h2 => by
      have h3 : 1 / 2 ≤ wrad t M j := by
        rw [hw2, le_div_iff₀ (by positivity)]
        linarith
      have h4 := hk2 j (by omega) h3 ((hwr j).trans (by linarith))
      rw [div_le_iff₀ hku]
      refine h4.trans ?_
      rw [mul_comm (β + 4 / 3 * rad t M j - δ)]
      exact mul_le_mul_of_nonneg_left (by linarith [hwr j]) hku.le)
  refine final_num (I := ((JJ - J : ℕ) : ℝ)) hkr hX hδ₂ hMr he₀ (by positivity) he₀s le_rfl hJt
    ?_ hJη ?_ hQ hup hlow
  · rw [hJJ, Nat.add_sub_cancel_left]
    exact hIt
  · refine le_trans ?_ hMl
    have := mul_le_mul_of_nonneg_left hJl (by linarith : 0 ≤ β + 9)
    have h2 : (β + 9) * (1 / H₀) = (β + 9) / H₀ := by ring
    linarith

end AngularPartitionConjectureCounterexample
