/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Approximation
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Separation
import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Segment
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Packing distinguishable channels into equal-length gate descriptions

The coding scale is chosen after fixing the gate count. Work qubits may
be entangled with the output before being discarded.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

/-- Number of bins on each side of the origin for a g-step circuit. -/
def resolution (n g : ℕ) := 16384 * 2^n * (g+1)

theorem accuracy_le (n : ℕ) : accuracy n ≤ 1 := by
  have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  rw [accuracy,div_le_iff₀ (by positivity)]
  linarith

theorem resolution_bound (n g : ℕ) :
    g*(32/(resolution n g : ℝ)) ≤ accuracy n/4 := by
  unfold resolution accuracy
  push_cast
  field_simp
  linarith

theorem reverse_error {D : ℕ} {T U : Module.End ℂ (Operator D)} {δ : ℝ} (hd : 0 ≤ δ)
    (h : finiteDiamondNorm (T-U) ≤ ENNReal.ofReal δ) :
    finiteDiamondNorm (U-T) ≤ ENNReal.ofReal δ := by
  rw [finiteDiamondNorm_le_iff_uniform _ _ _ _ hd] at h ⊢
  intro r X
  have he := h r X
  rw [diamond_tensorLeft_map_sub] at he
  rw [diamond_tensorLeft_map_sub,← neg_sub,Matrix.traceNorm_neg]
  exact he

theorem same_code {u v : Program W A g}
    (h : ∀ i, (u i).describe (resolution n g) = (v i).describe (resolution n g)) :
    finiteDiamondNorm ((realize u).map - (realize v).map) ≤ ENNReal.ofReal (accuracy n) := by
  have hp := clean_close (show 0 < resolution n g by unfold resolution; positivity) h
  have hc := discard_diamond (clean_iso u) (hp.trans (resolution_bound n g))
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith only [accuracy_pos n,accuracy_le n]

/-- At most one table can have a realizing circuit with a particular
address sequence and entry grid. -/
theorem collisions {f f' : Table n} {u v : Program (Sites n) A g}
    (h₁ : finiteDiamondNorm ((realize u).map - target f) ≤ ENNReal.ofReal (accuracy n))
    (h₂ : finiteDiamondNorm ((realize v).map - target f') ≤ ENNReal.ofReal (accuracy n))
    (h : ∀ i, (u i).describe (resolution n g) = (v i).describe (resolution n g)) : f = f' := by
  have ha := (accuracy_pos n).le
  have h₃ := same_code h
  have h₄ := diamond_triangle _ _ _ ha ha (reverse_error ha h₁) h₃
  exact separation ((diamond_triangle _ _ _ (add_nonneg ha ha) ha h₄ h₂).trans
    (ENNReal.ofReal_le_ofReal (by linarith)))

omit [DecidableEq A] in
theorem description_count (k : ℕ) :
    Fintype.card (Description (Sites n) A k) =
      (n+1+Fintype.card A)^2*(2*k+1)^32 := by
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,grid_count]
  ring

/-- Exact finite packing constraint for a common work register. -/
theorem packing (u : Table n → Program (Sites n) A g)
    (h : ∀ f, finiteDiamondNorm ((realize (u f)).map - target f) ≤
      ENNReal.ofReal (accuracy n)) :
    2^(2^n) ≤ ((n+1+Fintype.card A)^2*(2*resolution n g+1)^32)^g := by
  let c (f : Table n) (i : Fin g) := (u f i).describe (resolution n g)
  have hinj : Function.Injective c := fun f f' he =>
    collisions (h f) (h f') (congrFun he)
  have hc := Fintype.card_le_of_injective _ hinj
  rwa [table_count,Fintype.card_fun,Fintype.card_fin,description_count] at hc

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
