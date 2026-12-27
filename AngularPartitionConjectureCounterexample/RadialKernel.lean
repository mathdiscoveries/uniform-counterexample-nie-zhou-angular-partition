/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.RadialKernel.Primitive
public import AngularPartitionConjectureCounterexample.RadialKernel.Identity
public import AngularPartitionConjectureCounterexample.RadialKernel.Calculus

/-! # Solution of the variation identity

Part 9 of `sources/lean-proof.md`: statements about an arbitrary signed radial kernel, the
difference of two s-finite kernels. The variation identity (8), for a kernel without signed mass at
zero, gives the identity (9) and, for almost every `R > 0`, the density (10), with one primitive
`B`. With the dilation identity (6), the bounds (7) near the origin and the bounds (4), a locally
Lipschitz radial profile is `F(R) = β R² / 2 + 2 R³ / 3`. The conditions (4), (6), (7), (8) are hypotheses here. -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Set Filter Topology ProbabilityTheory

variable {P N : Kernel ℝ ℝ}

/-- **Identification of the kernel.** Let the variation identity (8) hold for outer radii near
every point of `(0, ∞)`, and let the kernel have no signed mass at zero for almost every
outer radius. Then one function `B`, essentially bounded on compact subsets of `(0, ∞)`,
satisfies the identity (9), and for almost every `R > 0` the function `B` is integrable on
`(0, R]` and the kernel is `1_{0 < r < R} (B(R) - B(r)) dr`, as in (10). -/
theorem exists_radial_density [IsSFiniteKernel P] [IsSFiniteKernel N] (h : IsRadialPair P N)
    (h0 : ∀ᵐ R, 0 < R → (P R).real {0} = (N R).real {0})
    (h8 : ∀ x : ℝ, 0 < x → ∃ a b, 0 < a ∧ a < x ∧ x < b ∧ VariationIdentity P N (Ioo a b)) :
    ∃ B : ℝ → ℝ, Measurable B ∧
      (∀ ε > 0, ∀ A, ∃ C, ∀ᵐ R, ε < R → R ≤ A → |B R| ≤ C) ∧
      TestIdentity P N B ∧ ∀ᵐ R, 0 < R → HasRadialDensity P N B R := by
  obtain ⟨B, hBm, hBb, hq⟩ := h.exists_primitive h8
  have hBl : LocallyIntegrableOn B (Ioi 0) := locallyIntegrableOn_of_bound hBm hBb
  have hd := h.hasRadialDensity h0 hBl hq
  exact ⟨B, hBm, hBb, h.testIdentity_of_density hBl hd, hd⟩

/-- **Equivalence of (9) and (10).** Let `P` and `N` be s-finite kernels that satisfy `IsRadialPair`
and have equal masses at zero for almost every `R > 0`, and let `B` be locally integrable on
`(0, ∞)`. The identity for all test functions holds if and only if, for almost every `R > 0`, `B` is
integrable on `(0, R]` and the density formula holds. -/
theorem testIdentity_iff_density [IsSFiniteKernel P] [IsSFiniteKernel N] (h : IsRadialPair P N)
    (h0 : ∀ᵐ R, 0 < R → (P R).real {0} = (N R).real {0}) {B : ℝ → ℝ}
    (hB : LocallyIntegrableOn B (Ioi 0)) :
    TestIdentity P N B ↔ ∀ᵐ R, 0 < R → HasRadialDensity P N B R :=
  ⟨h.density_of_testIdentity h0 hB, h.testIdentity_of_density hB⟩

/-- **The radial profile.** The dilation identity (6), the bounds (7) near the origin, the variation
identity (8) and the bounds (4) determine a locally Lipschitz profile `F`. -/
theorem radial_profile_eq [IsSFiniteKernel P] [IsSFiniteKernel N] (h : IsRadialPair P N)
    {F : ℝ → ℝ} {β : ℝ} (hF : ∀ a b, 0 < a → a ≤ b → ∃ K, LipschitzOnWith K F (Icc a b))
    (h4 : ∀ R, 0 < R → β * R ^ 2 / 2 ≤ F R ∧ F R ≤ β * R ^ 2 / 2 + 2 * R ^ 3 / 3)
    (h6 : DilationIdentity P N F) (h7 : NearOriginBounds P N)
    (h8 : ∀ x : ℝ, 0 < x → ∃ a b, 0 < a ∧ a < x ∧ x < b ∧ VariationIdentity P N (Ioo a b))
    {R : ℝ} (hR : 0 < R) :
    F R = β * R ^ 2 / 2 + 2 * R ^ 3 / 3 := by
  obtain ⟨B, _, _, _, hd⟩ := exists_radial_density h (h.real_singleton_zero h7) h8
  exact le_antisymm (h4 R hR).2 (profile_ge_of_density hd h6 h7 hF (fun x hx => (h4 x hx).1) hR)

end AngularPartitionConjectureCounterexample
