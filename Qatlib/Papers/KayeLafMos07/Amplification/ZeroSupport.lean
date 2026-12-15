/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedAmplitudeAmplification
import Mathlib.Tactic

/-!
# Zero marked mass and the exhaustive fallback

[KayeLaflammeMosca2007], Theorem 8.4.1, printed p. 177. Identity preparation on
|0⟩ can miss the good outcome 1 for every amplification depth. Step 4
can still find that outcome by scanning the domain. Full support makes
zero measured mass equivalent to an empty marked set.
-/

@[expose] public section

namespace Qatlib.Papers.KayeLafMos07

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-- With identity preparation, the amplification circuit always misses the
marked outcome true, which the finite exhaustive fallback does find. -/
theorem zero_mass_has_solution (k : ℕ) :
    MeasureProb (Run (preparedMark {true}) (preparedAACircuit (1 : Matrix Bool Bool ℂ) false k)
      (Ket false)) {true} = 0 ∧ [false, true].find? id = some true := by
  have hz : MeasureProb (preparedAAState (1 : Matrix Bool Bool ℂ) false) {true} = 0 := by
    simp [preparedAAState, MeasureProb, BornProb, Qatlib.Foundations.PureStateMath.Ket]
  exact ⟨by rwa [(prepared_aa_endpoint_states 1 false {true} k (Matrix.unitaryGroup Bool ℂ).one_mem).1 hz], rfl⟩

/-- A finite preparation with nonzero amplitude at every possible solution
has zero marked probability exactly when the marked set is empty. -/
theorem mass_zero_iff_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : QState ι)
    (S : Finset ι) (hs : ∀ x ∈ S, ψ x ≠ 0) : MeasureProb ψ S = 0 ↔ S = ∅ := by
  constructor
  · intro hz
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hp : 0 < BornProb ψ x := by simpa [BornProb] using sq_pos_of_pos (norm_pos_iff.mpr (hs x hx))
    have hle : BornProb ψ x ≤ MeasureProb ψ S :=
      Finset.single_le_sum (f := BornProb ψ) (fun i _ => sq_nonneg ‖ψ i‖) hx
    linarith
  · rintro rfl
    simp [MeasureProb]

end Qatlib.Papers.KayeLafMos07
