/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Sector

@[expose] public section

/-!
# Single-jump sectors of the transported full indicator projection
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
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Papers.LindbladSim16.MainResults.Mirror

variable {n r h : ℕ} {I A B : Type}

set_option synthInstance.maxSize 4096

/-- Indicator blank with the purifier address of the chosen jump. -/
def input (s : SignCube (Fin n)) (k : Fin r) : Word n r :=
  fun i => ((pulse s k i).1,zeroLabel (width n) 1)

theorem selected (s : SignCube (Fin n)) (k : Fin r) :
    accepts false (input s k) = true :=
  decide_eq_true ⟨fun _ => rfl,by simp⟩

theorem vanishing (f : Table n) (s : SignCube (Fin n)) (k : Fin r)
    (y : Word n r) (hy : accepts false y = true) (he : y ≠ input s k) :
    parallel r (load false f r) (pulse s k) y = 0 := by
  have ha := of_decide_eq_true hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hp : (pulse s k i).1 ≠ (y i).1 :=
    fun h => hi (Prod.ext h.symm (ha.1 i))
  rw [parallel,Matrix.of_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (unchanged f r _ _ hp)

/-- The width-one jump has unit conditional probability on its
indicator mark, before any approximation. -/
theorem active (f : Table n) (s : SignCube (Fin n)) (hr : 0 < r) :
    ‖load false f r (event s) ((event s).1,zeroLabel (width n) 1)‖^2 = 1 := by
  let R := (data f).rows (step r)
  let j := some (label n (s,true))
  have ht : 0 < step r := div_pos (Real.log_pos one_lt_two) (by positivity)
  have hu : 0 < R.mass j := by
    unfold R j
    rw [Lists.jump_mass,row_mass]
    exact mul_pos (Real.sqrt_pos.mpr ht) (amplitude_pos _ _)
  have he : ‖R.coeff j (event s).2‖ = R.mass j := by
    unfold R j
    rw [Lists.jump_mass,row_mass]
    change ‖(Real.sqrt (step r):ℂ) *
      (amplitude f ((label n).symm (label n (s,true))):ℂ)‖ = _
    rw [Equiv.symm_apply_apply,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (amplitude_pos _ _).le]
  rw [load_entry,purify,ite_eq_right (by decide)]
  change ‖(1 : Matrix (Purifier n) (Purifier n) ℂ) j j *
    prepare f r j (event s).2 (zeroLabel _ _)‖^2 = _
  rw [Matrix.one_apply_eq,one_mul,prepare,ite_eq_left hu,coefficientPrepare,
    nonnegativePrepare_column _ _ (fun _ => Real.sqrt_nonneg _),
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt
      (div_nonneg (norm_nonneg _) (coefficientMass_nonneg _))]
  exact (congrArg (fun x => x / R.mass j) he).trans (div_self hu.ne')

end Qatlib.Papers.LindbladSim16.MainResults.PurifierRank
