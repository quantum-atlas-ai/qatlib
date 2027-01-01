/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Step
public import Qatlib.Concepts.Information.Channels.RawChannelWord.CptpWordBound.RawChannelWord
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm

@[expose] public section

/-!
# Kraus formulas on an arbitrary finite reference

The reference is left unchanged. The contraction estimate is applied only
to the exact channel and never assumes that the Euler step preserves trace.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ChannelTheory.Stinespring

variable {D m r : ℕ}

/-- Operators on the system and a reference of dimension r. -/
abbrev Joint (D r : ℕ) := Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ

/-- Read the system block between two reference labels. -/
def block (a b : Fin r) : Joint D r →ₗ[ℂ] Operator D where
  toFun X i j := X (i,a) (j,b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem block_apply (a b : Fin r) (X : Joint D r) (i j : Fin D) :
    block a b X i j = X (i,a) (j,b) := rfl

theorem block_ext {X Y : Joint D r} (h : ∀ a b, block a b X = block a b Y) : X = Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (h a b) i) j

theorem block_map (a b : Fin r) (T : Module.End ℂ (Operator D)) (X : Joint D r) :
    block a b (tensorLeft T X) = T (block a b X) := rfl

theorem block_left (a b : Fin r) (K : Operator D) (X : Joint D r) :
    block a b ((K ⊗ₖ (1 : Operator r)) * X) = K * block a b X := by
  ext i j
  simp only [block_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem block_right (a b : Fin r) (K : Operator D) (X : Joint D r) :
    block a b (X * (K ⊗ₖ (1 : Operator r))) = block a b X * K := by
  ext i j
  simp only [block_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem gain_reference (L : Fin m → Operator D) (X : Joint D r) :
    tensorLeft (gain L) X = ∑ j, (L j ⊗ₖ (1 : Operator r)) * X *
      ((L j)ᴴ ⊗ₖ (1 : Operator r)) := by
  apply block_ext
  intro a b
  simp only [block_map,gain_apply,map_sum,block_right,block_left]

namespace Spec

variable (S : Spec D m)

/-- The exact CPTP channel of the full Lindblad dynamics. -/
def channel (t : ℝ) (ht : 0 ≤ t) : QuantumChannel D D :=
  ⟨S.flow t ht,(completelyPositive_iff_physlib _).mpr
    (lindbladSemigroupMap_cp S.model t ht), trace_lindbladSemigroup S.model t⟩

theorem flow_contraction {t : ℝ} (ht : 0 ≤ t) (X : Joint D r) :
    (tensorLeft (S.flow t ht) X).traceNorm ≤ X.traceNorm :=
  channel_raw_contraction (S.channel t ht) r X

theorem generator_reference (X : Joint D r) :
    tensorLeft S.generator X = (S.drift ⊗ₖ (1 : Operator r)) * X +
      X * (S.driftᴴ ⊗ₖ (1 : Operator r)) + tensorLeft (gain S.jump) X := by
  apply block_ext
  intro a b
  rw [block_map,generator_apply,map_add,map_add,block_left,block_right,block_map]

/-- The quadratic term on the joint system and reference. -/
def quadratic (X : Joint D r) : Joint D r :=
  (S.drift ⊗ₖ (1 : Operator r)) * X * (S.driftᴴ ⊗ₖ (1 : Operator r))

theorem step_reference {t : ℝ} (ht : 0 ≤ t) (X : Joint D r) :
    tensorLeft (S.step t) X = X + (t : ℂ) • tensorLeft S.generator X +
      (t : ℂ)^2 • S.quadratic X := by
  apply block_ext
  intro a b
  rw [block_map,step_expansion S ht,map_add,map_add,map_smul,map_smul,block_map,
    quadratic,block_right,block_left]

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
