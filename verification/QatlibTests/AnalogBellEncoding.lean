/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnalogSimCode24.MainResults.EncodedBlocks
public import Qatlib.Papers.AnalogSimCode24.MainResults.LocalErrorDetection
public import Qatlib.Papers.AnalogSimCode24.MainResults.PhaseInfidelity
import Mathlib.Tactic.NormNum

/-! Ordinary consumers of the selected Bell code, the full zero-energy
compression and the phase-aligned infidelity bound. -/

@[expose] public section
noncomputable section

namespace QatlibTests.AnalogBellEncoding

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AnalogSimCode24.MainResults.GadgetModel
open Qatlib.Papers.AnalogSimCode24.MainResults.SimulationModel
open Qatlib.Papers.AnalogSimCode24.MainResults
open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

/-- Two blocks give a 16-dimensional encoded subspace. -/
theorem two_block_dimension :
    Module.finrank ℂ (LinearMap.range (encodeBlocks 2)) = 16 := by
  simpa using encoded_block_dimension 2

/-- The full zero-energy projector kills the physical same-site XZ product
at the nondegenerate penalty values 1 and 2. -/
theorem same_site_product (b : Fin 2) (i : Fin 4) :
    P0 (fun _ : Fin 2 => 1) (fun _ => 2) *
      ((PauliUnit.X.op b i).mat * (PauliUnit.Z.op b i).mat) *
        P0 (fun _ : Fin 2 => 1) (fun _ => 2) = 0 := by
  exact zero_compression_pauli_product _ _ b i (by norm_num)

/-- The physical propagator comparison on an encoded input yields the
infidelity stated in Corollary B.4. -/
theorem evolved_state_bound {I : Type} [Fintype I] [DecidableEq I]
    (Hsim V Htar P : Matrix I I ℂ) (t penalty M : ℝ)
    (hA : (Hsim + V).IsHermitian) (hB : Htar.IsHermitian)
    (u : QState I) (hu : Normalized u) (hP : P *ᵥ u = u) (hM : 0 ≤ M / penalty)
    (hc : PhaseClose (propagator (Hsim + V) t * P) (propagator Htar t * P)
      (Real.sqrt (M / penalty) * (6 + 13 * M * t))) :
    infidelity (targetState Htar t u) (noisyState Hsim V t u) ≤
      (M / penalty) * (6 + 13 * M * t) ^ 2 :=
  phase_bound_to_corollary Hsim V Htar P t penalty M hA hB u hu hP hM hc

end QatlibTests.AnalogBellEncoding
