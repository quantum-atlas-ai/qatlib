/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PurifierRank.Growth
public import Qatlib.Papers.LindbladSim16.MainResults.PurifierRank.Obstruction
public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Cutoff

@[expose] public section

/-!
# A constant-probability obstruction with a negligible Hamming tail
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

open Filter
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small bypass slots cutoff
  allowance allowance_pos discarded_probability beforeWord count cutoff_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)

/-- Addresses for a test that leaves h purifier bits untouched.
Any extra tested registers are allowed. -/
abbrev Code (n r h : ℕ) (A : Type) :=
  Small (bypass (width n) 1) r h ↪ A × Reg h

/-- The example is nonvacuous even if the tested space has only one
slot per retained word. -/
theorem exists_code (n r h : ℕ) :
    Nonempty (Code n r h (Small (bypass (width n) 1) r h)) :=
  ⟨⟨fun a => (a,fun _ => false),fun _ _ he => congrArg Prod.fst he⟩⟩

/-- A cutoff of the stated order with tiny discarded probability
still cannot implement the full transported P₀ test on every retained
address when only h purifier bits escape the blank test. -/
theorem obstruction (f : Table n) (s : SignCube (Fin n)) :
    ∀ᶠ r : ℕ in atTop, ∃ h : ℕ, ∃ hh : 1 ≤ h,
      (h:ℝ) ≤ 451 * (Real.log r / Real.log (Real.log r)) ∧
      (∑ a : Word n r, if h < count (unit n) a then
        ‖beforeWord ((data f).rows (step r)) none (zeroLabel (width n) 1) a‖^2
        else 0) ≤ (1/(32*r:ℝ))^2 ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (e : Code n r h A)
        (U : Matrix (A × Reg h) (A × Reg h) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
        ∀ z : A, ∃ k : Fin r,
          ‖mirror false f r (pulse s k) (pulse s k)‖^2 + 13/64 ≤
          ‖through U (blank z) (e (retained hh s k)) (e (retained hh s k))‖^2 := by
  have ht : Tendsto (fun r : ℕ => Real.log (r:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [short_register 451,eventually_gt_atTop 0,
    ht.eventually (eventually_gt_atTop 1)] with r h₀ hr hx
  let a := allowance (segments 1 1) (1/(r:ℝ))
  have hp : 0 < (1/(r:ℝ)) := by positivity
  have hu : 1/(r:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hr)
  have ha : 0 < a := allowance_pos (segments_pos 1 1) hp
  have hl : 1 * (1:ℝ) / (1/(r:ℝ)) = r := by rw [one_mul,one_div,one_div,inv_inv]
  have hs := Addressed.slot_bound (s:=1) (t:=1) (by norm_num) hp hu (by rw [hl]; exact hx)
  dsimp only at hs
  rw [hl] at hs
  refine ⟨slots a,cutoff_pos _,hs,?_,fun A _ _ e U hU z =>
    mismatch (cutoff_pos _) (h₀ _ hs) e U hU z f s⟩
  have hh : r * (step r * (data f).scale) ≤ Real.log 2 := by
    rw [normalized,mul_one,accumulated hr]
  refine (discarded_probability (data f) (step_nonneg r) hh
    (show 0 < a/32 by positivity)).trans ?_
  have he : a ≤ 1/(r:ℝ) :=
    (div_le_self (le_min hp.le zero_le_one)
      (show (1:ℝ) ≤ segments 1 1 by exact_mod_cast segments_pos (1:ℝ) 1)).trans
        (min_le_left _ _)
  exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right he
    (show (0:ℝ) ≤ 32 by norm_num)) 2).trans_eq (by ring)

end Qatlib.Papers.LindbladSim16.MainResults.PurifierRank
