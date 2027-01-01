/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Input

@[expose] public section

/-!
# The coefficient scale excluded by the physical-time positive bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (dim basis probe Sites Table)
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {W : Type} [Fintype W] [DecidableEq W]
  {n k D q : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency (base stride index interval)
open Qatlib.Papers.LindbladSim16.MainResults.SpinResponse (tilt)
open Real

open Qatlib.Concepts.BlockEncoding.EncodingCore

private theorem large (n k : ℕ) :
    (2:ℝ)^n ≤ π*base k*(1+(stride n:ℝ)) := by
  have hb : (1:ℝ) ≤ base k := by
    exact_mod_cast (show 1 ≤ base k by rw [base]; omega)
  have hp : 1 ≤ π*base k :=
    one_le_mul_of_one_le_of_one_le (by linarith only [Real.pi_gt_three]) hb
  have hs : (2:ℝ)^n ≤ stride n := by
    exact_mod_cast (Nat.self_le_factorial (2^n)).trans (Nat.le_mul_of_pos_left _
      (show 0 < 8 by decide))
  exact (hs.trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_mul_of_one_le_left (by positivity) hp)

/-- A single term already has an exponentially large coefficient.
The number of Pauli terms alone does not control the normalized time. -/
theorem large_term (n k : ℕ) :
    ∃ i, (2:ℝ)^n ≤ ‖(input n k).energy.coeff i‖ := by
  refine ⟨(number n).symm (none,false,false),?_⟩
  have he : signed k ((none : Option (Fin n)),false,false) =
      π*base k*(1+(stride n:ℝ)) := by
    simp only [signed,coefficient,Bool.false_eq_true,ite_false]
    ring
  simp only [input,terms,Equiv.apply_symm_apply,he,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  exact (large n k).trans (le_abs_self _)

/-- At physical time one, Eq. (7) yields normalized time at least
2^n for n address qubits. The family therefore tests only estimates
stated without a coefficient or normalized-time dependence. -/
theorem scale_lower (n k : ℕ) : (2:ℝ)^n ≤ (input n k).scale := by
  obtain ⟨i,hi⟩ := large_term n k
  have hh : (2:ℝ)^n ≤ (input n k).h := hi.trans
    (Finset.single_le_sum (f:=fun j => ‖(input n k).energy.coeff j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  exact hh.trans (le_add_of_nonneg_right (input n k).v_nonneg)

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
