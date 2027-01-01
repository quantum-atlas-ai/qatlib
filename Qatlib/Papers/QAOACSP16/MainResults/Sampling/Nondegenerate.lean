/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Sampling.Algorithm
public import Qatlib.Papers.QAOACSP16.MainResults.Performance.Nonconstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A corrected typical-instance theorem for nonconstant predicates

The preselected terms and both angles are fixed before sampling.
With a positive arity-dependent gain constant the number of shots
is the ceiling of a constant times √D log s plus one. This is an
explicit bound on circuit repetitions, in the given real-angle
model and with access to the supplied Boolean predicates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Trial

open PredicateFour.CSPFamily PredicateFour.CSPModel Estimate Dependence Selection
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

/-- Nonempty measurement budget for inverse failure target s. -/
def rounds (k D : ℕ) (v s : ℝ) := ⌈Real.log s / gap k D v⌉₊ + 1

/-- The budget is positive even for a nonrestrictive target. -/
theorem rounds_pos (k D : ℕ) (v s : ℝ) : 0 < rounds k D v s := Nat.succ_pos _

/-- Sufficiently many runs for the conditional measurement bound. -/
theorem rounds_ge (k D : ℕ) (v s : ℝ) :
    Real.log s / gap k D v ≤ rounds k D v s :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

/-- The actual number of repetitions in the square-root schedule. -/
theorem rounds_eq (k D : ℕ) (v s : ℝ) :
    rounds k D v s = ⌈4 * Real.sqrt D * Real.log s / rate k v⌉₊ + 1 := by
  rw [rounds,gap,div_div_eq_mul_div]
  ring_nf

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} {test : Fin F.m → P → (V → Bool) → Bool}
variable {k D : ℕ} {v : ℝ}

/-- Explicit corrected version of Theorem 2 under an average
selected variance floor. Every shot is a genuine output of a
truncated phase circuit, evaluated on the original constraints. -/
theorem with_mass (T : Selection F) (he : implements F test) (ht : F.Typical)
    (hw : F.BoundedArity k) (hd : F.BoundedDegree D) (hk : 0 < k) (hD : 0 < D)
    (hv : 0 < v) (hm : v * F.m ≤ T.mass)
    (hl : slack k ≤ rate k v * Real.sqrt D) (s : ℝ) (hs : 0 < s) :
    1 - (32*(k:ℝ)^2 / rate k v ^ 2)*((D:ℝ)^3/F.m) ≤
      eventMass F.instanceLaw (fun ω =>
        1 - 1/s ≤ (shots (T.drive.cost ω) (angle k) (phaseAngle D)).probEvent
          (fun y => mu (F.instance ω) + gap k D v ≤
            satFraction (F.instance ω) (answer test ω (rounds_pos k D v s) y))) := by
  refine (sub_le_sub_left (failure_le hk hD F.m (rate k v)) _).trans ?_
  exact typical T he hD hv (rounds_pos _ _ _ _) hs (rounds_ge _ _ _ _) ht hw
    (fun x => (hd x).trans (Nat.le_succ D)) hk hm hl

/-- A nonconstant Boolean predicate at each possible outcome
is sufficient. There is no requirement on the incidence graph
or on which nonempty support carries the variance. -/
theorem with_nonconstant (he : implements F test) (ht : F.Typical)
    (hw : F.BoundedArity k) (hd : F.BoundedDegree D) (hk : 0 < k) (hD : 0 < D)
    (hn : ∀ i p, varies (F.pred i p)) (hl : slack k ≤ rate k (floorMass k) * Real.sqrt D) :
    ∃ T : Selection F, ∀ s : ℝ, 0 < s →
    1 - (32*(k:ℝ)^2 / rate k (floorMass k) ^ 2)*((D:ℝ)^3/F.m) ≤
      eventMass F.instanceLaw (fun ω =>
        1 - 1/s ≤ (shots (T.drive.cost ω) (angle k) (phaseAngle D)).probEvent
          (fun y => mu (F.instance ω) + gap k D (floorMass k) ≤
            satFraction (F.instance ω)
              (answer test ω (rounds_pos k D (floorMass k) s) y))) := by
  obtain ⟨T,hm⟩ := choose_supports hw hn
  exact ⟨T,with_mass T he ht hw hd hk hD (floorMass_pos k) hm hl⟩

end Qatlib.Papers.QAOACSP16.MainResults.Trial
