/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalEnvelope
public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial cost of the actual one-flag schedule at the chosen sampler tolerance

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


namespace LocalSimulation

variable {M : Option (Fin m) → ℝ} {T : Family Ω D m d}
variable (v : Fin D ≃ Reg n) (l : ℕ) (P : Bound M T) (ω : Ω)
open Qatlib.Papers.LindbladSim16.MainResults.Implementation.TwoSides (wires count oracle)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Realized Plan Legal gates calls output)
open Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
  (inflation horizon segment radius segmentCap)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary (scale)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
set_option synthInstance.maxSize 4096

/-- Explicit joint charge for oracle calls and ordinary gates at the
mesh used by the uniformly accurate circuit. -/
theorem estimate (hd : 0 < d) (ht : 0 ≤ t) (he : 0 < ε) :
    let τ := t*budget M
    let r := radius (n+1) d (m+d+1) τ ε
    let l := depth d τ ε
    let Q := oracle v M l T
    let q := count d l
    let a := Ordinary.budget (horizon d (n+1) (m+d+1) τ) (ε/2)
    let b := Refinement.depth a
    let h := slots a
    let k := Detector.price m q b h
    let s := steps v l P ω t
    (price Q (n+1) m q b h k s:ℝ) ≤
      scale τ * (3*((SparseBudget.polynomial.eval r:ℕ):ℝ)) := by
  intro τ r l Q q a b h k s
  have hn : n+1 ≤ r := by unfold r radius; omega
  have hr : d ≤ r := by unfold r radius; omega
  have hm : m+d+1 ≤ r := by unfold r radius; omega
  have hs : (s:ℝ) ≤ 4*((inflation r r r:ℝ)*scale τ) :=
    (step_bound v l P ω hd ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (SparseBudget.inflation_mono hr hn hm))
        (Ordinary.time_pos τ).le) (by norm_num))
  have hc : price Q (n+1) m q b h k s ≤ 3*(s*segmentCap r) :=
    (finite v l M T q b h s).trans
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left s (envelope d n m τ he)))
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,SparseBudget.eval]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (segmentCap r))) (by norm_num)).trans_eq ?_
  rw [SparseBudget.price,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
