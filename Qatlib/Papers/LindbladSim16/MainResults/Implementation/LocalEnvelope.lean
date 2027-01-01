/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalCompare
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One public polynomial radius for time, list width and fractional precision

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

/-- Enlarging the polynomial argument by d+1 also covers an empty jump list. -/
theorem factor (d n m : ℕ) : 16*d^4 ≤ inflation d (n+1) (m+d+1) := by
  calc
    16*d^4 = 1*(4*d^2*1)^2 := by ring
    _ ≤ (m+d+1)*(4*d^2*(2*(n+1)+1))^2 := by gcongr <;> omega
    _ ≤ inflation d (n+1) (m+d+1) := by unfold inflation; omega

/-- The scale estimate uses the squared bound only on jumps.
The number of segments is common to the entire input family. -/
theorem step_bound (hd : 0 < d) (ht : 0 ≤ t) :
    (steps v l P ω t:ℝ) ≤ 4*horizon d (n+1) (m+d+1) (t*budget M) := by
  have hf : 16*(d:ℝ)^4 ≤ (inflation d (n+1) (m+d+1):ℝ) := by
    exact_mod_cast factor d n m
  have hc := positive P
  have hl : t*(lists v l P ω).scale ≤ horizon d (n+1) (m+d+1) (t*budget M) := by
    refine (mul_le_mul_of_nonneg_left (scale_bound v l P ω hd) ht).trans ?_
    rw [mul_left_comm,horizon]
    exact mul_le_mul hf (le_max_right _ _) (mul_nonneg ht hc.le) (by positivity)
  exact (Ordinary.short _ _).trans
    (mul_le_mul_of_nonneg_left (max_le (SparseBudget.horizon_one _ _ _ _) hl) (by norm_num))

/-- The new width is independent of n. Both it and the value precision
fit inside the earlier sparse polynomial at the same enlarged radius. -/
theorem envelope (d n m : ℕ) (τ : ℝ) (he : 0 < ε) :
    let r := radius (n+1) d (m+d+1) τ ε
    let l := depth d τ ε
    let a := Ordinary.budget (horizon d (n+1) (m+d+1) τ) (ε/2)
    let h := slots a
    segment (n+1) l (Refinement.depth a) h m (count d l) (level h) ≤ segmentCap r := by
  intro r l a h
  let L := SparseData.precision (n+1) (m+d+1) τ ε
  have hl : l ≤ L := by
    unfold l L depth SparseData.precision
    have hu : Nat.clog 2 (d+1) ≤ Nat.clog 2 (m+d+1+1) :=
      Nat.clog_mono_right _ (by omega)
    omega
  have hq : count d l ≤ SlotTerms.count d (n+1) L := by
    rw [TwoSides.size,SlotTerms.count_eq]
    exact (show 4*(l+1)*d^2 ≤ 4*(L+1)*d^2 from by gcongr).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  exact (SparseBudget.monotone le_rfl hl le_rfl le_rfl (show m ≤ m+d+1 from by omega)
    hq le_rfl).trans (SparseBudget.envelope d (n+1) (m+d+1) τ he)

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
