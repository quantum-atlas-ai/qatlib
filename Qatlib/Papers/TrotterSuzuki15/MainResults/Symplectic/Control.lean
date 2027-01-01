/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite velocity matrix for an ordered product of pulses
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable {J : Type} {S : Set (Operator D)} {G : J → Flow D}

/-- An ordered list of pulses with signed duration coordinates.
Each occurrence of the same index shares its duration. -/
def pulses (G : J → Flow D) : List J → (J → ℝ) → Gate D
  | [], _ => 1
  | i::is, a => (G i).act (a i) * pulses G is a

/-- The zero vector of durations gives the identity. -/
theorem pulses_zero (G : J → Flow D) (is : List J) : pulses G is 0 = 1 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [pulses,ih,mul_one]
    exact LinearIsometryEquiv.ext fun v => (G i).zero v

/-- A uniform cost for each pulse gives their aggregate count
even when the durations depend on time. -/
theorem pulses_written {n : J → ℕ} (h : ∀ i t, Written S (n i) ((G i).act t))
    (is : List J) (a : J → ℝ) : Written S (is.map n).sum (pulses G is a) := by
  induction is with
  | nil => exact empty_word S 0
  | cons i is ih => exact (h i (a i)).mul ih

variable [Fintype J] [DecidableEq J]

/-- The coefficient matrix mapping instantaneous pulse speeds
to the output-side generator. A new pulse transports every column
of the remaining product by its adjoint action. -/
def speed (A : J → Vector J →L[ℝ] Vector J) :
    List J → Vector J → Vector J →L[ℝ] Vector J
  | [], _ => 0
  | i::is, a =>
    (ContinuousLinearMap.proj i : Vector J →L[ℝ] ℝ).smulRight (Pi.single i 1) +
      (NormedSpace.exp (a i • A i)).comp (speed A is a)

/-- Explicit recursion for the velocity coefficients. -/
theorem speed_cons (A : J → Vector J →L[ℝ] Vector J) (i : J) (is : List J)
    (a v : Vector J) : speed A (i::is) a v =
      v i • Pi.single i 1 + NormedSpace.exp (a i • A i) (speed A is a v) := rfl

/-- At zero duration a list with no repetitions selects exactly
its own coordinates. -/
theorem speed_zero (A : J → Vector J →L[ℝ] Vector J) (is : List J) (hn : is.Nodup)
    (v : Vector J) (j : J) : speed A is 0 v j = if j ∈ is then v j else 0 := by
  induction is with
  | nil => simp [speed]
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    rw [speed_cons,Pi.zero_apply,zero_smul,NormedSpace.exp_zero,one_apply_eq_self,
      Pi.add_apply,Pi.smul_apply,Pi.single_apply,ih hs]
    by_cases he : j = i
    · subst j
      simp [hi]
    simp [he]

/-- Listing all directions once gives an invertible initial
matrix even for a redundant set of algebraic generators. -/
theorem speed_origin (A : J → Vector J →L[ℝ] Vector J) :
    speed A Finset.univ.toList 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  funext j
  rw [speed_zero A _ (Finset.nodup_toList _)]
  simp

/-- The velocity matrix is continuously differentiable in all
the duration coordinates. -/
theorem speed_smooth (A : J → Vector J →L[ℝ] Vector J) (is : List J) :
    ContDiff ℝ 1 (speed A is) := by
  induction is with
  | nil => exact contDiff_const
  | cons i is ih =>
    have h := (smooth (A i)).comp
      (ContinuousLinearMap.proj i : Vector J →L[ℝ] ℝ).contDiff
    exact contDiff_const.add (h.clm_comp ih)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
