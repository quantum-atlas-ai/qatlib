/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Selector.Bound
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Activity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A family with a hard preparation table

Only the positive jump coefficients depend on the table. The system
Pauli matrices, row labels, normalized duration and squared coefficient
mass are all fixed independently of its contents.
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

/-- Two rows per address, with the larger mass on the marked side. -/
def width (n : ℕ) := 2^n*2

abbrev Addr (n : ℕ) := SignCube (Fin n) × Bool

/-- Fixed jump labeling by an n-bit address and one side bit. -/
def label (n : ℕ) : Addr n ≃ Fin (width n) :=
  Fintype.equivFinOfCardEq (by simp [Addr,width])

/-- Ratio of the two magnitudes is two. -/
def multiplier (f : Table n) (p : Addr n) : ℝ :=
  if f p.1 = p.2 then 2 else 1

def amplitude (f : Table n) (p : Addr n) :=
  multiplier f p * factor (5*2^n)

theorem amplitude_pos (f : Table n) (p : Addr n) : 0 < amplitude f p := by
  rw [amplitude,multiplier,factor]
  split <;> positivity

theorem pair_mass (f : Table n) (s : SignCube (Fin n)) :
    ∑ b, amplitude f (s,b)^2 = 1/(2:ℝ)^n := by
  rw [Fintype.sum_bool]
  cases h : f s <;>
    simp [amplitude,multiplier,h,mul_pow,factor_square] <;> field_simp <;> ring

theorem gap {f f' : Table n} {s : SignCube (Fin n)} (h : f s ≠ f' s) :
    |amplitude f (s,true)^2 - amplitude f' (s,true)^2| = 3/(5*(2:ℝ)^n) := by
  have he : |multiplier f (s,true)^2 - multiplier f' (s,true)^2| = 3 := by
    cases h₁ : f s <;> cases h₂ : f' s <;> norm_num [multiplier,h₁,h₂] <;>
      exact (h (h₁.trans h₂.symm)).elim
  rw [amplitude,amplitude,mul_pow,mul_pow,←sub_mul,abs_mul,he,abs_of_nonneg (sq_nonneg _),
    factor_square]
  push_cast
  rw [div_eq_mul_inv]

theorem total_mass (f : Table n) : ∑ p, amplitude f p ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pair_mass,Finset.sum_const,Finset.card_univ,card_signCube,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_one_div_cancel (by positivity)

/-- A width-one Pauli list. Every address and extra bit specifies a
distinct Z string. Only the displayed coefficient varies with f. -/
def data (f : Table n) : Lists (dim (Sites n)) (width n) 1 where
  energy := ⟨fun _ => 0,fun _ => 1,fun _ => one_mem _⟩
  hermitian := by simp [Qatlib.Papers.RepeatedLind23.MainResults.Signal.Terms.op]
  jumps j := ⟨fun _ => amplitude f ((label n).symm j),
    fun _ => string (augment (fun _ => ((label n).symm j).2) ((label n).symm j).1),
    fun _ => string_unitary _⟩

theorem zero_energy (f : Table n) : (data f).h = 0 := by
  simp [Lists.h,coefficientMass,data]

theorem row_mass (f : Table n) (p : Addr n) :
    (data f).c (label n p) = amplitude f p := by
  simp [Lists.c,coefficientMass,data,(amplitude_pos f p).le]

theorem total_jump (f : Table n) : (data f).v = 1 := by
  rw [Lists.v,←(label n).sum_comp]
  simp only [row_mass,total_mass]

theorem normalized (f : Table n) : (data f).scale = 1 := by
  rw [Lists.scale,zero_energy,total_jump,zero_add]

end Qatlib.Papers.LindbladSim16.MainResults.Preparation
