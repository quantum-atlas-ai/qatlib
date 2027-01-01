/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalScale
public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Input-independent preparations on the doubled register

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
set_option synthInstance.maxSize 4096

/-- Jump probabilities are determined by row masses alone. -/
theorem same_jumps (L R : Lists D m q) (hh : L.h = R.h) (hc : L.c = R.c)
    (t : ℝ) (W : Operator b) (z : Fin b) (h : ℕ) :
    Rejection.jumps L t W z h = Rejection.jumps R t W z h := by
  have hj : Draw.jumpTable L t = Draw.jumpTable R t := by
    funext j
    cases j <;> simp only [Draw.jumpTable,Mass.jump,hc]
  have hv : L.v = R.v := by simp only [Lists.v,hc]
  have hb : Mass.background L t = Mass.background R t := by simp only [Mass.background,hh,hv]
  simp only [Rejection.jumps,Rejection.jumpLoad,Draw.jumpPrior,hj,hb,hv]

/-- Identical coefficients fix the conditional preparations also on branches of zero mass. -/
theorem same_indicators (L R : Lists D m q) (hh : L.h = R.h) (hc : L.c = R.c)
    (t : ℝ) (he : (L.rows t).coeff = (R.rows t).coeff)
    (W : Operator b) (z : Fin b) (h : ℕ) :
    Rejection.indicators (h:=h) L t W z = Rejection.indicators R t W z := by
  have hd : Conditional.driftTable L t = Conditional.driftTable R t := by
    funext x
    rw [Conditional.driftTable,Conditional.driftTable,he]
  have hm : Conditional.coefficients L t = Conditional.coefficients R t := by
    funext j x
    rw [Conditional.coefficients,Conditional.coefficients,he]
  have hb : Mass.background L t = Mass.background R t := by
    simp only [Mass.background,Lists.v,hh,hc]
  funext p
  simp only [Rejection.indicators,Rejection.conditional,Rejection.driftLoad,Rejection.markLoad,
    Conditional.driftPrior,hd,hb,hm]

/-- One reference suffices for all sampling, amplification and timing parameters. -/
theorem common (o : Ω) (t : ℝ) (b h : ℕ) :
    SparseProgram.Common (lists v l P) o t b h := by
  have he (ω : Ω) : (lists v l P ω).h = (lists v l P o).h := by
    simp only [Lists.h,lists,TwoSides.row]
  have hj (ω : Ω) : (lists v l P ω).c = (lists v l P o).c := by
    funext i
    simp only [Lists.c,lists,TwoSides.row]
  exact ⟨fun ω => common_mass v l P ω o,fun ω => common_coeff v l P ω o t,
    fun ω => same_indicators _ _ (he ω) (hj ω) t (common_coeff v l P ω o t) _ _ h,
    fun ω => same_jumps _ _ (he ω) (hj ω) t _ _ h⟩

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
