/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.ProductConnection
public import Qatlib.Papers.RiemannQITE25.MainResults.DiscreteCooling

@[expose] public section

/-!
# Energy of the actual unfolded group-commutator word

The one-step estimate of Equation (15) in arXiv:2504.01065v1
has a common constant for the full family of schedules, depths
and initial unitaries at fixed Hermitian Hamiltonian. The bound
depends only on the size of the step being tested.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.WordCooling

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.DoubleBracket22.MainResults.Model (Mat)
open Qatlib.Concepts.ImaginaryFlow.Normalize (State)
open Qatlib.Papers.RiemannQITE25.MainResults.PureState
open Qatlib.Papers.RiemannQITE25.MainResults.DiscreteCooling
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open Qatlib.Papers.RiemannQITE25.MainResults.ProductConnection

variable {d : ℕ} {H : Mat d}

/-- Unfolded state in the Euclidean coordinates of the energy and variance. -/
def current (hH : H.IsHermitian) (z : Fin d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (s : ℕ → ℝ) (k : ℕ) : State d :=
  WithLp.toLp 2 (output hH z U gcStep s k)

/-- A uniform, absolute quadratic energy remainder for the actual circuit,
including its preparation from an arbitrary unitary at depth zero. -/
theorem word_energy_remainder (hH : H.IsHermitian) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Fin d) (U : Matrix.unitaryGroup (Fin d) ℂ) (s : ℕ → ℝ)
      (k : ℕ), s k ∈ Set.Icc (0 : ℝ) 1 →
      let v := current hH z U s
      ‖v (k+1)‖ = 1 ∧
      |energy H (v (k+1)) - (energy H (v k) - 2 * s k * variance H (v k))| ≤ C * s k ^ 2 := by
  obtain ⟨C,hC,hb⟩ := step_energy_remainder hH
  refine ⟨C,hC,?_⟩
  intro z U s k hs v
  have hn : ‖v k‖ = 1 := (BornBridge.normalized_iff_norm_toEuclidean_fromVec _).mp
    (output_normalized hH z U gcStep s k)
  have ht : v (k+1) = step H (v k) (s k) := by
    apply WithLp.ofLp_injective 2
    exact gc_word_state hH z U s k
  rw [ht]
  exact ⟨step_norm hH hn _, hb _ hn _ hs⟩

end Qatlib.Papers.RiemannQITE25.MainResults.WordCooling
