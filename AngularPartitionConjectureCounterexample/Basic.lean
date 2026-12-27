/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AngularPartitionConjectureCounterexample.Defs

/-! # Auxiliary objects used in the proof -/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology

/-- Sum of a function of consecutive pairs along `a, l, b`. -/
noncomputable def edgeSum (q : ℂ → ℂ → ℝ) : ℂ → List ℂ → ℂ → ℝ
  | a, [], b => q a b
  | a, x :: l, b => q a x + edgeSum q x l b

/-- `edgeSum` over all routes of a plan with depot `0`. -/
noncomputable def planSum (q : ℂ → ℂ → ℝ) (R : List (List ℂ)) : ℝ :=
  (R.map fun r => edgeSum q 0 r 0).sum

/-- Shortest closed tour through the depot and all points of `S`. -/
noncomputable def tour (O : ℂ) (S : Multiset ℂ) : ℝ :=
  sInf {c : ℝ | ∃ l : List ℂ, (l : Multiset ℂ) = S ∧ routeLen O l = c}

/-- A plan with no empty route in which no two routes can be merged. -/
def Merged (k : ℕ) (R : List (List ℂ)) : Prop :=
  (∀ r ∈ R, r ≠ []) ∧ R.Pairwise fun a b => k < a.length + b.length

/-- Functionals of finite point configurations used below. -/
structure Adm (Φ : Multiset ℂ → ℝ) : Prop where
  zero : Φ 0 = 0
  mono : ∀ S T, S ≤ T → Φ S ≤ Φ T
  subadd : ∀ S T, Φ (S + T) ≤ Φ S + Φ T
  cont : ∀ n : ℕ, Continuous fun V : Fin n → ℂ => Φ (customers V)

/-- Growth bound on configurations inside the disc of radius `4`. -/
def Growth (K : ℝ) (k : ℕ) (Φ : Multiset ℂ → ℝ) : Prop :=
  ∀ S : Multiset ℂ, (∀ z ∈ S, ‖z‖ ≤ 4) →
    Φ S ≤ K * (√(S.card : ℝ) + (S.card : ℝ) / k + 1)

/-- The ambient square `[-2,2]²`. -/
def amb : Set ℂ := {z | |z.re| ≤ 2 ∧ |z.im| ≤ 2}

/-- `n` independent uniform points of `B`. -/
noncomputable def unif (B : Set ℂ) (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ => ProbabilityTheory.cond volume B

open Classical in
/-- The part of the sample inside `A`. -/
noncomputable def restr {n : ℕ} (V : Fin n → ℂ) (A : Set ℂ) : Multiset ℂ :=
  (customers V).filter (· ∈ A)

/-- Expected value of `Φ` on the part of the sample inside `A`. -/
noncomputable def Ex (B : Set ℂ) (n : ℕ) (Φ : Multiset ℂ → ℝ) (A : Set ℂ) : ℝ :=
  ∫ V, Φ (restr V A) ∂(unif B n)

/-- Expected optimal cost of the points in `A`, at density `k²`, with depot `0`. -/
noncomputable def eOpt (k : ℕ) (A : Set ℂ) : ℝ := Ex amb (16 * k ^ 2) (opt 0 k) A

/-- Expected tour length of the points in `A`, at density `k²`. -/
noncomputable def eTour (k : ℕ) (A : Set ℂ) : ℝ := Ex amb (16 * k ^ 2) (tour 0) A

/-- Thin symmetric triangular wedge with abscissas in `(0, R)` and area `u`. -/
def wedge (R u : ℝ) : Set ℂ := {z | 0 < z.re ∧ z.re < R ∧ |z.im| < u / R ^ 2 * z.re}

/-- The triangle with apex `0`, vertical side at abscissa `H`, and slopes in `(1/4, 1/2]`. -/
def tri (H : ℝ) : Set ℂ := {z | 0 < z.re ∧ z.re < H ∧ z.re / 4 < z.im ∧ z.im ≤ z.re / 2}

/-- Finitely many slopes cutting the triangle `tri H` into cones. -/
structure Fan where
  H : ℝ
  N : ℕ
  m : ℕ → ℝ
  H_pos : 0 < H
  H_le : H ≤ 1
  m_zero : m 0 = 1 / 4
  m_last : m N = 1 / 2
  mono : Monotone m

/-- The `i`-th cone of a fan. -/
def Fan.cone (F : Fan) (i : ℕ) : Set ℂ :=
  {z | 0 < z.re ∧ F.m i * z.re < z.im ∧ z.im ≤ F.m (i + 1) * z.re}

/-- `diag(1/(1+t), 1+t)`. -/
noncomputable def diagC (t : ℝ) (z : ℂ) : ℂ := ⟨z.re / (1 + t), (1 + t) * z.im⟩

/-- First variation of the length of the edge from `a` to `b` under the field `U`. -/
noncomputable def firstVar (U : ℂ → ℂ) (a b : ℂ) : ℝ :=
  ((b - a).re * (U b - U a).re + (b - a).im * (U b - U a).im) / dist a b

/-- The field `(V(x₁), -V'(x₁) x₂)`. -/
noncomputable def axisField (V : ℝ → ℝ) (z : ℂ) : ℂ := ⟨V z.re, -(deriv V z.re) * z.im⟩

/-- Smooth step: `0` for `s ≤ 1/2` and `1` for `s ≥ 1`. -/
noncomputable def cut (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

/-- Radial factor of the stream function `g(x₁) P(x₂/x₁)`. -/
noncomputable def gfun (ρ H x : ℝ) : ℝ := cut (x / ρ) * (x * (1 - x / H))

/-- `√(1+m²)`. -/
noncomputable def mu (m : ℝ) : ℝ := √(1 + m ^ 2)

/-- Radial displacement along the ray of slope `m`, at distance `r`. -/
noncomputable def prof (ρ H : ℝ) (P : ℝ → ℝ) (m r : ℝ) : ℝ :=
  mu m * (cut (r / mu m / ρ) * (1 - r / mu m / H)) * deriv P m
    - m / mu m * deriv (gfun ρ H) (r / mu m) * P m

/-- Constant part of `prof` away from the depot. -/
noncomputable def cG (P : ℝ → ℝ) (m : ℝ) : ℝ := mu m * deriv P m - m / mu m * P m

/-- Linear part of `prof` away from the depot. -/
noncomputable def cId (H : ℝ) (P : ℝ → ℝ) (m : ℝ) : ℝ :=
  -(deriv P m) / H + 2 * m * P m / (H * mu m ^ 2)

/-- Unit complex number in the direction of slope `m`. -/
noncomputable def dir (m : ℝ) : ℂ := ⟨1 / mu m, m / mu m⟩

/-- The constant of the travelling salesman tour through uniform points, as used below. -/
def IsBeta (β : ℝ) : Prop :=
  1 / 5 ≤ β ∧ ∀ A : Set ℂ, MeasurableSet A → A ⊆ amb →
    Tendsto (fun k : ℕ => eTour k A / k) atTop (𝓝 (β * volume.real A))

/-- Area preserving vector field with stream function `g(x₁) P(x₂/x₁)`. -/
noncomputable def vField (ρ H : ℝ) (P : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨gfun ρ H z.re / z.re * deriv P (z.im / z.re),
    gfun ρ H z.re / z.re * deriv P (z.im / z.re) * (z.im / z.re)
      - deriv (gfun ρ H) z.re * P (z.im / z.re)⟩

/-- Angular profiles of class `C³` which vanish outside the slopes `(1/4, 1/2)`, with derivatives
up to order three bounded by `B`. -/
structure GoodP (B : ℝ) (P : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 P
  supp : ∀ m : ℝ, m ≤ 1 / 4 ∨ 1 / 2 ≤ m → P m = 0
  bound : ∀ i : ℕ, i ≤ 3 → ∀ m : ℝ, |iteratedDeriv i P m| ≤ B

/-- The profile used at scale `H`. -/
noncomputable def Pfam (Θ χ : ℝ → ℝ) (H m : ℝ) : ℝ :=
  χ m * (H * (1 + m ^ 2)) * Θ (H * mu m)

/-- Coefficient of the number of routes after summation over scales. -/
noncomputable def Bc (w Θ : ℝ → ℝ) (R : ℝ) : ℝ := R ^ 3 * Θ R - R * w R

/-- `Bc`, doubled where it is positive. -/
noncomputable def Bp (w Θ : ℝ → ℝ) (R : ℝ) : ℝ := max (Bc w Θ R) (2 * Bc w Θ R)

/-- Geometric grid of decreasing radii, starting from `√5/2`. Each radius is the previous one
divided by `(1+t)^(1/M)`. -/
noncomputable def rad (t : ℝ) (M j : ℕ) : ℝ := mu (1 / 2) * (1 + t) ^ (-(j : ℝ) / M)

/-- A positively homogeneous set of directions with finitely many changes of membership. -/
structure IsAngular (K : Set ℂ) : Prop where
  zero_notMem : (0 : ℂ) ∉ K
  smul_mem : ∀ z ∈ K, ∀ s : ℝ, 0 < s → (s : ℂ) * z ∈ K
  finite_cuts : ∃ c : Finset ℝ, ∀ θ θ' : ℝ, 0 ≤ θ → θ < 2 * Real.pi → 0 ≤ θ' →
    θ' < 2 * Real.pi → (∀ x ∈ c, (x ≤ θ ↔ x ≤ θ') ∧ (x < θ ↔ x < θ')) →
    (Complex.exp (θ * Complex.I) ∈ K ↔ Complex.exp (θ' * Complex.I) ∈ K)

end AngularPartitionConjectureCounterexample
