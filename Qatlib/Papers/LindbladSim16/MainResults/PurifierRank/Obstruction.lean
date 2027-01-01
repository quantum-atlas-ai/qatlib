/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PurifierRank.Return

@[expose] public section

/-!
# An h-bit purifier cannot support the full transported indicator reflection
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PurifierRank

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Papers.LindbladSim16.MainResults.Mirror

variable {n r h : ℕ} {I A B : Type}

set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small bypass)

variable [Fintype A] [DecidableEq A]

/-- A rank obstruction for the literal indicator-only reflection in
Section 4.6. The tested registers have arbitrary size. The final
register left untouched by the test consists of h bits. The result
is independent of the synthesis cost or choice of unitary E. -/
theorem mismatch (hh : 1 ≤ h) (hr : 16*2^h ≤ r)
    (e : Small (bypass (width n) 1) r h ↪ A × Reg h)
    (U : Matrix (A × Reg h) (A × Reg h) ℂ)
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (z : A)
    (f : Table n) (s : SignCube (Fin n)) :
    ∃ k : Fin r,
      ‖mirror false f r (pulse s k) (pulse s k)‖^2 + 13/64 ≤
      ‖through U (blank z) (e (retained hh s k)) (e (retained hh s k))‖^2 := by
  have h₂ : 2 ≤ r := by
    have hp : 0 < (2:ℕ)^h := by positivity
    omega
  have hc : Fintype.card (Reg h) = 2^h := by
    simp [Reg]
  obtain ⟨k,hk⟩ := high_return U z hu ((retained hh s).trans e)
    (by rw [hc]; exact hr) (by omega)
  refine ⟨k,?_⟩
  exact (add_le_add_left (low_return f s k h₂) (13/64)).trans
    ((show (9:ℝ)/16+13/64 ≤ 49/64 by norm_num).trans hk)

end Qatlib.Papers.LindbladSim16.MainResults.PurifierRank
