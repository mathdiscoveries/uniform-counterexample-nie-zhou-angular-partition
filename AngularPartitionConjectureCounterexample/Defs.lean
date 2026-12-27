/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

/-!
# Euclidean capacitated vehicle routing and the sweep heuristic: definitions

The plane is `ℂ`, with first coordinate `re` and second coordinate `im`; `dist` on `ℂ` is the
Euclidean distance. Demands are one and the vehicle capacity is a positive integer `k`.
-/

@[expose] public section

namespace AngularPartitionConjectureCounterexample

open MeasureTheory Filter Topology

/-- Length of the polygonal path which starts at `a`, visits the points of the list in order,
and ends at `b`. -/
noncomputable def pathLen : ℂ → List ℂ → ℂ → ℝ
  | a, [], b => dist a b
  | a, x :: l, b => dist a x + pathLen x l b

/-- Length of the closed route from the depot `O` through the listed customers back to `O`. -/
noncomputable def routeLen (O : ℂ) (l : List ℂ) : ℝ := pathLen O l O

/-- `R` is a feasible list of routes for the customer multiset `S`: every route serves at most
`k` customers and every customer is served exactly once. -/
def IsPlan (k : ℕ) (S : Multiset ℂ) (R : List (List ℂ)) : Prop :=
  (∀ r ∈ R, r.length ≤ k) ∧ (R.flatten : Multiset ℂ) = S

/-- Total length of a list of routes. -/
noncomputable def planCost (O : ℂ) (R : List (List ℂ)) : ℝ := (R.map (routeLen O)).sum

/-- `OPT`: the least total length of a feasible list of routes. -/
noncomputable def opt (O : ℂ) (k : ℕ) (S : Multiset ℂ) : ℝ :=
  sInf {c : ℝ | ∃ R : List (List ℂ), IsPlan k S R ∧ planCost O R = c}

/-- The multiset of customer positions of a labelled sample. -/
def customers {n : ℕ} (V : Fin n → ℂ) : Multiset ℂ := Finset.univ.val.map V

/-- Polar angle of `x` around `O`, in `[0, 2π)`, equal to zero at `x = O`. -/
noncomputable def polarAngle (O x : ℂ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg (x - O))

/-- Order of the labels in the sweep: by polar angle, ties by label. -/
def SweepLE (O : ℂ) {n : ℕ} (V : Fin n → ℂ) (i j : Fin n) : Prop :=
  polarAngle O (V i) < polarAngle O (V j) ∨
    (polarAngle O (V i) = polarAngle O (V j) ∧ i ≤ j)

open Classical in
/-- The labels sorted in sweep order. -/
noncomputable def sweepOrder (O : ℂ) {n : ℕ} (V : Fin n → ℂ) : List (Fin n) :=
  (List.finRange n).insertionSort (SweepLE O V)

/-- The blocks of Algorithm 1: consecutive groups of `M * k` customers in sweep order, the last
group possibly shorter. -/
noncomputable def sweepBlocks (O : ℂ) (k M : ℕ) {n : ℕ} (V : Fin n → ℂ) : List (List (Fin n)) :=
  (sweepOrder O V).toChunks (M * k)

/-- `S_M`: the total cost when every block is served optimally. -/
noncomputable def sweepCost (O : ℂ) (k M : ℕ) {n : ℕ} (V : Fin n → ℂ) : ℝ :=
  ((sweepBlocks O k M V).map fun b => opt O k (b.map V : List ℂ)).sum

/-- The closed unit square. -/
def unitSquare : Set ℂ := {z | (0 ≤ z.re ∧ z.re ≤ 1) ∧ (0 ≤ z.im ∧ z.im ≤ 1)}

/-- The law of `n` independent uniform points of the unit square. -/
noncomputable def sampleLaw (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ => volume.restrict unitSquare

/-- Conjecture 2 of Nie and Zhou (arXiv:2304.11281) for the depot `O`: for every `ε > 0` there is
a constant block parameter `M ≥ 1` such that, for every sequence of capacities
`1 ≤ k(n) ≤ n`, Algorithm 1 is within a factor `1 + ε` of the optimum with probability tending
to one. Every block is solved exactly here and no running time is imposed, so this is a necessary
condition for the conjecture as stated in the paper. Its negation refutes the conjecture. -/
def NieZhouConjecture (O : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 1 ≤ M ∧ ∀ k : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ k n ∧ k n ≤ n) →
    Tendsto (fun n => sampleLaw n
      {V | sweepCost O (k n) M V ≤ (1 + ε) * opt O (k n) (customers V)}) atTop (𝓝 1)

end AngularPartitionConjectureCounterexample
