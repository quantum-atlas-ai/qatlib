/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.RegisterCZ

@[expose] public section

/-!
# CNOT from a controlled Z

A change of basis on the target converts the symmetric phase gate into
a directed controlled flip. The proof acts on every computational basis
state of the entire register, including all spectator wires.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace Qatlib.Concepts.ClusterPatterns.ClusterCompile

open Qatlib.Concepts.MbqcFlow.FlowDecision

/-- A controlled-Z gate acts on a basis ket by the sign determined by its control and target
bits. -/
private theorem cz_ket {n : ℕ} (c t : Fin n) (x : Reg n) :
    ApplyGate (networkCzGateB c t) (Qatlib.Foundations.PureStateMath.Ket x)=
      (if x c && x t then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  funext y
  simp only [ApplyGate,networkCzGateB,Matrix.mulVec_diagonal,Qatlib.Foundations.PureStateMath.Ket,
    Pi.smul_apply,smul_eq_mul]
  by_cases hy : y=x <;> simp [hy]

/-- Conjugating controlled-Z by Hadamard on its target gives CNOT when the control and target
wires are distinct. -/
theorem mbqcCnot_matrix {n : ℕ} (c t : Fin n) (hct : c≠t) :
    wireGate n t Hadamard*networkCzGateB c t*wireGate n t Hadamard=cnotGate n c t := by
  have hc (x : Reg n) : ApplyGate
      (wireGate n t Hadamard*networkCzGateB c t*wireGate n t Hadamard) (Qatlib.Foundations.PureStateMath.Ket x)=
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ x c)) := by
    simp only [applyGate_mul,applyGate_wireGate_ket,reflectionApplyGate_add,
      reflectionApplyGate_smul,cz_ket]
    simp only [Function.update_of_ne hct,Function.update_self,Function.update_idem]
    cases hxc : x c <;> cases hxt : x t <;>
      simp [Hadamard] <;>
      funext y <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
      ring_nf <;> norm_num [show ((Real.sqrt 2 : ℂ)⁻¹)^2=(1/2 : ℂ) from by
        rw [inv_pow, sqrt2_sq, one_div]] <;> ring
  ext y x
  have he := congrFun ((hc x).trans (applyGate_cnotGate_ket n c t hct x).symm) y
  simpa [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,mul_ite] using! he

end Qatlib.Concepts.ClusterPatterns.ClusterCompile
