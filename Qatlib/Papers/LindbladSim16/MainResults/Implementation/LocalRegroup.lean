/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalWires
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identical gates and queries after treating the flag as workspace

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Padding
variable {Ω I J : Type} {D n d m q l b a k h g : ℕ} {t ε S : ℝ}
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (slice)
open Qatlib.Papers.LindbladSim16.MainResults.Implementation.TwoSides (wires)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Plan Legal run place output Realized)
open Qatlib.Papers.LindbladSim16.MainResults.Native (layout pack prefix_read suffix_read)
open Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation (shift shift_place)
variable {w : ℕ} {Q : Relative.Device Ω}


namespace LocalSimulation

/-- The same physical operations, with only the total length relabeled. -/
def regroup (gs : Plan Q (w+(n+1))) : Plan Q (w+1+n) :=
  gs.map (place (finCongr (index_eq w n)).toEmbedding)

theorem regroup_legal {gs : Plan Q (w+(n+1))} (hl : Legal gs) : Legal (regroup gs) :=
  Relative.place_legal hl

/-- Relabeling preserves the two prices individually. -/
theorem prices (gs : Plan Q (w+(n+1))) :
    Relative.gates (regroup gs) = Relative.gates gs ∧
    Relative.calls (regroup gs) = Relative.calls gs := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a gs ih =>
    cases a <;> simp [regroup,place,Relative.gates,Relative.calls,
      show Relative.gates (gs.map (place (finCongr (index_eq w n)).toEmbedding)) =
        Relative.gates gs from ih.1,
      show Relative.calls (gs.map (place (finCongr (index_eq w n)).toEmbedding)) =
        Relative.calls gs from ih.2]

/-- Every matrix element, including those outside the original zero input, is relabeled. -/
theorem regroup_run {gs : Plan Q (w+(n+1))} (hl : Legal gs) (ω : Ω)
    (x y : Reg (w+(n+1))) :
    run ω (regroup gs) (shift (index_eq w n) x) (shift (index_eq w n) y) = run ω gs x y := by
  have h := Relative.place_run ω (shift_place (index_eq w n)) hl
  have he := congrArg (fun M => M (shift (index_eq w n) x) y) h
  simp only [Native.packed_column,Native.packed_row] at he
  exact he

/-- Blank work bits in the regrouped layout include a blank flag. -/
theorem regroup_output (v : Fin D ≃ Reg n) {gs : Plan Q (w+(n+1))}
    (hl : Legal gs) (ω : Ω) (u : Reg w) (z : Fin 2) (i j : Fin D) :
    output v (w+1) (regroup gs) ω (frame w (u,z),i) j =
      output (wires v) w gs ω (u,address z i) (address 0 j) := by
  have he := regroup_run hl ω (layout (wires v) w (u,address z i))
    (layout (wires v) w (fun _ => false,address 0 j))
  rw [layout_eq,layout_eq,frame_zero] at he
  exact he

/-- Kraus operator at the new work label, before summing the two flag outcomes. -/
theorem slice_eq (v : Fin D ≃ Reg n) {gs : Plan Q (w+(n+1))}
    (hl : Legal gs) (ω : Ω) (u : Reg w) (z : Fin 2) :
    slice (output v (w+1) (regroup gs) ω) (frame w (u,z)) =
      (leg D z)ᴴ * slice (output (wires v) w gs ω) u * leg D 0 := by
  ext i j
  simp only [slice,regroup_output v hl ω]
  simp [Matrix.mul_apply,leg,slice]

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
