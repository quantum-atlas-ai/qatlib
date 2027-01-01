/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.ClosedTable
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.SmoothList
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Boundary
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Alternative
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Nonuniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical finite Lie counterexample and its precise domain boundary
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}
open SourceTermCount
variable {p r : ℕ} {s y M L : ℝ}

/-- A complete physical realization of the common-domain reading.
Each generator is skew-adjoint on its own ambient domain. The
closed commutators obey the finite table and the closure of the
sum on the full intersection generates the unique target. -/
def PhysicalData (hd : 0 < δ) (hb : δ ≤ 1) :=
  Presented hd hb ∧
  (∀ i, SkewAdjointGraph (groups hd i)) ∧ SkewAdjointGraph target ∧
  closure (testGraph δ) = targetGraph ∧ closure (sumGraph hd) = targetGraph ∧
  (∀ i j, closure (commGraph (groups hd i) (groups hd j)) =
    {p : Ambient × Ambient | p.2 = rowAction i j p.1})

/-- The choice of realization matters to the count. The same
restricted derivative also admits a different individual
extension that implements the exact recursive word. The given
forward group fails to preserve the common test domain. -/
theorem comparison (hd : 0 < δ) (hb : δ < 1/24) :
    PhysicalData hd (by linarith) ∧
    (∃ (s : ℝ) (w : Test δ), right s (includeTest δ w) ∉ Set.range (includeTest δ)) ∧
    Realizes (backward δ) smoothReverse ∧ SkewAdjointGraph smoothReverse ∧
    smoothReverse clock ≠ left hd clock ∧
    ∀ k r : ℕ, 0 < r → ∀ t : ℝ,
      let w := execution standard k r t
      w.length = r*(4*5^k) ∧
      (∀ G ∈ w, ∃ u : ℝ, G = right u ∨ G = smoothReverse u) ∧
      product w = target t :=
  ⟨full_data hd _,leaves hd (by linarith),smooth_realizes δ,adjoint hd (smooth_realizes δ),
    distinct hd hb,fun k _ hr => smooth_recursion k hr⟩

/-- At any fixed positive order these finite Lie instances
invalidate both the integer prescription and every absolute
multiplicative estimate with fixed additive slack. The same
conclusion holds for active and full heights. -/
theorem physical_failure (hp : 0 < p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 1 ≤ M) :
    ∀ᶠ s : ℝ in atTop, ∀ hs : 1 ≤ s,
      let δ := spacing s
      let hd := (valid hs).1
      let hb := (valid hs).2
      δ < 1/24 ∧ PhysicalData hd hb ∧
      (∀ n ∈ ([2,3] : List ℕ), ∀ ε, Accuracy s ε → Fails hd hb n p ε C L M) ∧
      ∀ xs : List (Gate Ambient), (∀ G ∈ xs, Factor hd G) →
        ∀ c : ℂ, ‖c‖ = 1 →
        ‖c • target clock (inputState hd hb) - product xs (inputState hd hb)‖ ≤ 1/16 →
        s^4/8 ≤ (xs.length:ℝ) := by
  filter_upwards [nonuniform hp hC hL hM,eventually_ge_atTop 3] with s h ht hs
  have h₀ : 0 < s := by linarith
  have hδ : spacing s < 1/24 := by
    rw [spacing,div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 4
    linarith
  refine ⟨hδ,full_data _ _,fun n hn ε he => (h hs).2 n (by simp at hn;omega) ε he,?_⟩
  intro xs hw c hc hx
  have hq := necessary (valid hs).1 (valid hs).2 xs hw hc hx
  rw [spacing,← div_eq_mul_one_div,le_div_iff₀ (by positivity)] at hq
  linarith only [hq]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
