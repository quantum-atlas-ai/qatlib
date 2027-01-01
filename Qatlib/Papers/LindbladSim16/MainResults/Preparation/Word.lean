/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Preparation.Data

@[expose] public section

/-!
# Single-jump events survive any nonzero Hamming cutoff

Fix one address and observe its true-side jump, at one arbitrary
slot, with all other controls at bypass. Different slot positions
are disjoint basis events before and after injective encoding.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Preparation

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

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

abbrev Letter (n : ℕ) := Option (Fin (width n)) × Label (width n) 1

/-- The active indicator of a single width-one jump. -/
def event (s : SignCube (Fin n)) : Letter n :=
  (some (label n (s,true)), .inr (.inl 0))

/-- A history with one specified jump and bypass everywhere else. -/
def pulse (s : SignCube (Fin n)) (k : Fin r) : Fin r → Letter n :=
  fun i => if i = k then event s else bypass (width n) 1

theorem pulse_count (s : SignCube (Fin n)) (k : Fin r) :
    count (bypass (width n) 1) (pulse s k) = 1 := by
  have hb (i : Fin r) : bit (bypass (width n) 1) (pulse s k i) =
      if i = k then 1 else 0 := by
    by_cases hi : i = k <;> simp [pulse,hi,bit,bypass,event]
  simp [count,hb]

theorem pulse_injective (s : SignCube (Fin n)) :
    Function.Injective (pulse (r := r) s) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  simp [pulse,hij,event,bypass] at he

/-- Every one-jump history belongs to the retained subspace. -/
def retained (hh : 1 ≤ h) (s : SignCube (Fin n)) :
    Fin r ↪ Small (bypass (width n) 1) r h :=
  ⟨fun k => ⟨pulse s k,by rw [pulse_count]; exact hh⟩,
    fun _ _ he => pulse_injective _ (congrArg Subtype.val he)⟩

theorem event_weight (f : Table n) (s : SignCube (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    law ((data f).rows t) (event s) = t * amplitude f (s,true)^2 := by
  change ((data f).rows t).mass (some (label n (s,true))) *
    ‖(Real.sqrt t:ℂ) * (amplitude f ((label n).symm (label n (s,true))):ℂ)‖ = _
  rw [Lists.jump_mass,row_mass,Equiv.symm_apply_apply,norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),Complex.norm_of_nonneg (amplitude_pos _ _).le,
    ←sq,mul_pow,Real.sq_sqrt ht]

theorem pulse_product (f : Table n) (s : SignCube (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin r) :
    ∏ i, law ((data f).rows t) (pulse s k i) =
      t * amplitude f (s,true)^2 * (1+t/2)^(r-1) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hb (i : Fin r) (hi : i ∈ Finset.univ.erase k) :
      law ((data f).rows t) (pulse s k i) = 1+t/2 := by
    rw [pulse,ite_eq_right (Finset.mem_erase.mp hi).1,bypass_law _ ht,zero_energy,total_jump]
    ring
  rw [Finset.prod_congr rfl hb,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ,Fintype.card_fin,pulse,ite_eq_left rfl,event_weight _ _ ht]

end Qatlib.Papers.LindbladSim16.MainResults.Preparation
