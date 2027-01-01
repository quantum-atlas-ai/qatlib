/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Heights
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A resource guarantee using only the initial quadratic norms
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

variable {vs : List (Pair M → ℝ)} {C m t ε : ℝ}

/-- Explicit growth allowance for an initial quadratic bound.
It is generally costlier than a direct full-orbit estimate. -/
def inflation (L : ℕ) (C t : ℝ) := Real.exp (L*(4*C)*t)

/-- Nonnegative time and coefficients guarantee a factor of
at least one, including zero duration. -/
theorem inflation_ge (L : ℕ) (hc : 0 ≤ C) (ht : 0 ≤ t) : 1 ≤ inflation L C t :=
  Real.one_le_exp_iff.mpr (by positivity)

/-- A bound on the unweighted quadratic norms of the initial
Schwartz function suffices to control the entire physical
orbit. No prior knowledge of that orbit is needed. -/
theorem from_initial (hc : 0 < C) (hv : Bounded vs C)
    (hm : 0 ≤ m) (v : Wave M) (hz : ∀ a, ‖monomial M a v‖ ≤ m)
    {U : ℝ → Gate (Hilbert M)} (hu : Solves (terms vs).sum U) :
    inclusion M v ∈ heightClass U t (m*inflation vs.length C t) := by
  obtain ⟨gs,X,γ,hg,hx,hi,hB⟩ := realization hc hv
  have hgs : gs.length = vs.length := by
    simpa only [terms,List.length_map] using congrArg List.length hg
  rw [← hx] at hu
  refine subset_closure ⟨v,rfl,fun s hs => ⟨X.act s v,(orbit_agrees hu v s).symm,?_⟩⟩
  refine (closing_height_iff hc hv (by unfold inflation;positivity) _).mp fun j => ?_
  have hg' := graph_growth hi.total (by positivity) (by positivity)
    (total_row hi hB) v (closing_height hc.le hv hm v hz) hs.1 j
  rw [hgs] at hg'
  refine hg'.trans ?_
  rw [← mul_assoc C m (inflation vs.length C t),inflation]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))) (by positivity)

/-- The original recursive list and count, now certified on
the entire class described just by the initial monomial norms.
The time-dependent exponential allowance is displayed. -/
theorem input_schedule (hl : 0 < vs.length) (hc : 0 < C) (hv : Bounded vs C)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (he : 0 < ε) (hr : ε ≤ C*m*t) (k : ℕ) :
    let a := m*inflation vs.length C t
    ∃ w, Schedule vs k C a t ε w ∧
      (w.length:ℝ) ≤ 10*SourceTermCount.eq5Bound (k+1) vs.length (4*C) (C*a) t ε +
        SourceTermCount.sourceMacroCount vs.length (k+1) ∧
      ∀ U, Solves (terms vs).sum U → ∀ v : Wave M, (∀ b, ‖monomial M b v‖ ≤ m) →
        ‖U t (inclusion M v) - product w (inclusion M v)‖ ≤ ε := by
  have hM := le_mul_of_one_le_right hm (inflation_ge vs.length hc.le ht)
  have ha := hm.trans hM
  have hR := hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hc.le) ht)
  obtain ⟨w,hw,hb⟩ := recursive_product hl hc hv ha ht he hR k
  exact ⟨w,hw,hb,fun U hu v h => hw.accuracy U hu _ (from_initial hc hv hm v h hu)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
