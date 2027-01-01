/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalInput
public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Output
public import Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation.Layout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reclassifying the leading data bit as the final work bit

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

/-- Identify the two values of the flag with a single qubit. -/
def bit : Fin 2 ≃ Reg 1 where
  toFun a _ := decide (a = 1)
  invFun x := if x 0 then 1 else 0
  left_inv a := by fin_cases a <;> simp
  right_inv x := by
    funext j
    obtain rfl := Subsingleton.elim j 0
    cases he : x 0 <;> simp [he]

/-- Appending the flag gives all discarded output labels exactly once. -/
def frame (w : ℕ) : Reg w × Fin 2 ≃ Reg (w+1) :=
  (Equiv.prodCongr (Equiv.refl _) bit).trans (regAppendEquiv w 1).symm

theorem frame_zero (w : ℕ) : frame w (fun _ => false,0) = fun _ => false := by
  change (regAppendEquiv w 1).symm _ = _
  apply (regAppendEquiv w 1).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- Both interpretations use the identical total number of wires. -/
theorem index_eq (w n : ℕ) : w+(n+1) = w+1+n := by omega

theorem shifted {n N : ℕ} (h : n = N) (x : Reg n) (i : Fin n) (j : Fin N)
    (hi : i.val = j.val) : shift h x j = x i := by
  subst N
  obtain rfl := Fin.ext hi
  rfl

/-- The change of labels is a cast of the total length. It inserts no gates. -/
theorem layout_eq (v : Fin D ≃ Reg n) (u : Reg w) (a : Fin 2) (i : Fin D) :
    shift (index_eq w n) (layout (wires v) w (u,address a i)) =
      layout v (w+1) (frame w (u,a),i) := by
  change shift _ ((regAppendEquiv w (n+1)).symm (u,wires v (address a i))) =
    (regAppendEquiv (w+1) n).symm ((regAppendEquiv w 1).symm (u,bit a),v i)
  funext j
  refine Fin.addCases (fun r => ?_) (fun r => ?_) j
  · rw [prefix_read]
    refine Fin.addCases (fun s => ?_) (fun s => ?_) r
    · rw [shifted (index_eq w n) _ (s.castAdd (n+1)) ((s.castAdd 1).castAdd n) rfl,prefix_read,prefix_read]
    · obtain rfl := Subsingleton.elim s 0
      rw [shifted _ _ (Fin.natAdd w 0) _ (by simp),suffix_read,suffix_read,
        TwoSides.lead,TwoSides.side_address]
      rfl
  · rw [shifted _ _ (Fin.natAdd w r.succ) _ (by simp; omega),
      suffix_read,suffix_read,TwoSides.body,TwoSides.base_address]

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
