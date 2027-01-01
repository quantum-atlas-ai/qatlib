/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Budget
public import Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime.Flow

@[expose] public section

/-!
# Explicit Pauli witnesses at arbitrary positive physical times
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Unscaled

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Wires evolution)

variable {n g : ℕ} {A : Type} [Fintype A] [DecidableEq A]

open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)

variable {t : ℝ}

/-- An energy and a single jump row of width 4n+4 on n+2 data qubits. -/
abbrev Model (n : ℕ) := Lists (dim (Wires n)) 1 (4*n+4)

/-- Rescale only the energy to compensate for the selected physical
duration. The jump is the zero operator. -/
def instanceAt (f : Table n) (t : ℝ) : Model n :=
  PhysicalTime.rescale (SpinPauli.family f) t⁻¹

theorem duration (f : Table n) (ht : 0 < t) :
    (instanceAt f t).spec.flow t ht.le = evolution f :=
  PhysicalTime.transport _ (SpinPauli.no_jump n _) ht

/-- The entire family retains the prescribed phase interval. The
normalized duration remains exponentially large even for t=1. -/
theorem data_at (f : Table n) (ht : 0 < t) :
    Printed (instanceAt f t).energy (data (Wires n)) ∧
    (∀ i, Printed ((instanceAt f t).jumps i) (data (Wires n))) ∧
    (∀ i, (instanceAt f t).spec.jump i = 0) ∧
    (2:ℝ)^n ≤ t*(instanceAt f t).scale := by
  obtain ⟨_,hH,hJ,h₀,_⟩ := specification f
  obtain ⟨i,hi⟩ := SpinPauli.large_term n (SpinFrequency.selector f)
  exact ⟨PhysicalTime.printed hH (inv_pos.mpr ht).le,hJ,h₀,
    hi.trans (PhysicalTime.normalized (SpinPauli.family f) ht i)⟩

/-- At every positive physical time and fixed tolerance the uniform
gate budget must grow exponentially unless the coefficient family is
restricted. The normalized-time estimates are unaffected. -/
theorem fixed_error (n : ℕ) :
    ∃ f : Table n, ∀ (t : ℝ) (ht : 0 < t) (A : Type) [Fintype A] [DecidableEq A]
      (g : ℕ) (u : Program (Wires n) A g),
      finiteDiamondNorm ((realize u).map - (instanceAt f t).spec.flow t ht.le) ≤
        ENNReal.ofReal (1/8) → 2^n ≤ (548+66*(n+1))*g := by
  obtain ⟨f,hf⟩ := hard n
  refine ⟨f,?_⟩
  intro t ht A _ _ g u he
  rw [duration f ht] at he
  exact hf A g u he

end Qatlib.Papers.LindbladSim16.MainResults.Unscaled
