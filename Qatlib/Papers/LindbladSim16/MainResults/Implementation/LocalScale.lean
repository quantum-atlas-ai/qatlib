/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalRows
public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time and coefficients of the sparse list in the doubled register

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


/-- Coefficient sums are independent of the unknown instance. -/
theorem common_mass (o : Ω) : (lists v l P ω).scale = (lists v l P o).scale := by
  simp only [Lists.scale,Lists.h,Lists.v,Lists.c,lists,TwoSides.row]

/-- The same equality holds for every branch amplitude. -/
theorem common_coeff (o : Ω) (t : ℝ) :
    ((lists v l P ω).rows t).coeff = ((lists v l P o).rows t).coeff := by
  funext j x
  cases j <;> rcases x with _|_|⟨_,_,_⟩ <;>
    simp only [Lists.rows,Lists.coeff,lists,TwoSides.row]

/-- The simulated time is charged against a dimension-independent coefficient
budget. In particular no n-dependent orientation factor is required. -/
theorem scale_bound (hd : 0 < d) :
    (lists v l P ω).scale ≤ 16*(d:ℝ)^4 * budget M := by
  let B := 4*(d:ℝ)^2
  have hb : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast hd))
  have ha : (lists v l P ω).h ≤ B * M none :=
    TwoSides.mass_bound v M l T none ω (P.pos none)
  have hj (i : Fin m) : (lists v l P ω).c i ≤ B * M (some i) :=
    TwoSides.mass_bound v M l T (some i) ω (P.pos _)
  have H := SparseLists.scale_le _ (J:=fun i => M (some i)) hb (P.pos none).le ha hj
  rw [show B^2 = 16*(d:ℝ)^4 from by dsimp only [B]; ring] at H
  exact H

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
