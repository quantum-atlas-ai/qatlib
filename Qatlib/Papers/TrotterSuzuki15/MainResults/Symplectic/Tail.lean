/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.LowBlock
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Telescope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An unprojected simulation with a quantitative discarded-norm allowance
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

/-- A quantified low-occupation approximation on the exact
trajectory. The approximating vector may change with time. -/
def LowOrbit (U : ℝ → Gate (Hilbert M)) (z : Hilbert M) (n : ℕ) (t δ : ℝ) :=
  ∀ s ∈ Icc 0 t, NearLow n δ (U s z)

variable {vs : List (Pair M → ℝ)} {k n : ℕ} {C t ε δ : ℝ}
variable {w : List (Gate (Hilbert M))} {U : ℝ → Gate (Hilbert M)} {z : Hilbert M}

/-- The prescribed list on a trajectory with discarded norm δ.
Its total error is bounded by the chosen precision plus 2rδ,
where r is the original number of repeated blocks. A tail
hypothesis is used only at the start of each block. -/
theorem Schedule.tail (h : Schedule vs k C (allowance n) t ε w)
    (hl : 0 < vs.length) (hc : 0 < C) (hv : Bounded vs C)
    (ht : 0 < t) (he : 0 < ε) (hy : ε ≤ C*allowance n*t)
    (hu : Solves (terms vs).sum U) (hz : LowOrbit U z n t δ) :
    ‖U t z - product w z‖ ≤ ε + 2*segments vs k C (allowance n) t ε*δ := by
  let r := segments vs k C (allowance n) t ε
  have hr : 0 < r := h.positive
  obtain ⟨gs,hg,hg'⟩ := h.recursive
  have hh (j : ℕ) (hj : j < r) :
      ‖U (t/r) (U (j*(t/r)) z) - product (steps gs k 1 (t/r)) (U (j*(t/r)) z)‖ ≤
        ε/r + 2*δ := by
    have htime : (j:ℝ)*(t/r) ∈ Icc 0 t := by
      refine ⟨by positivity,?_⟩
      calc
        _ ≤ (r:ℝ)*(t/r) := by gcongr
        _ = _ := by field_simp
    exact low_block hg hl hc hv ht he hy hr rfl hu (hz _ htime)
  rw [hg']
  refine (accumulate hr hu z hh).trans ?_
  change (r:ℝ)*(ε/r+2*δ) ≤ ε + 2*r*δ
  rw [mul_add,show (r:ℝ)*(ε/r) = ε by field_simp]
  exact le_of_eq (by ring)

/-- Splitting the precision evenly between product error and
tail error suffices if each discarded Hilbert norm is at most
ε/(4r). This is an explicit meaning of a negligible tail. -/
theorem Schedule.cutoff (h : Schedule vs k C (allowance n) t (ε/2) w)
    (hl : 0 < vs.length) (hc : 0 < C) (hv : Bounded vs C)
    (ht : 0 < t) (he : 0 < ε) (hy : ε/2 ≤ C*allowance n*t)
    (hu : Solves (terms vs).sum U)
    (hz : LowOrbit U z n t (ε/(4*segments vs k C (allowance n) t (ε/2)))) :
    ‖U t z - product w z‖ ≤ ε := by
  refine (h.tail hl hc hv ht (half_pos he) hy hu hz).trans ?_
  have hr := h.positive
  exact le_of_eq (by field_simp;ring)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
