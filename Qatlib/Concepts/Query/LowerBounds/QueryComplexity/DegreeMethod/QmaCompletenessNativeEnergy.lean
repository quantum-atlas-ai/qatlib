/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.QmaCompletenessNativeOutput
public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.QmaCompletenessLocalEnergy

@[expose] public section

/-!
# Energy lower bounds from finite local tables

This module evaluates an integer local term on filled local registers and bounds the energy of
the physical matrix it represents. Support on at most five qubits and entry norms at most one
give the lower bound `-32 * mass ψ`, a finite-dimensional estimate used for the local terms of
[KitaevShenVyalyi2002].

## Main statements

* `value_fill`: Filled-register entries recover the original dyadic table.
* `local_table_lower`: A represented five-qubit term with bounded entries has energy at least
  `-32 * mass ψ`.

## References

* [Kitaev, Shen, and Vyalyi, 2002][KitaevShenVyalyi2002]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib Matrix
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped Classical
set_option autoImplicit false
noncomputable section

/-- Evaluating a local term on filled local registers recovers the dyadic interpretation of its
real and imaginary integer table entries. -/
theorem value_fill {N : ℕ} (b : ℕ) (t : IntegerLocalTerm N)
    (u v : Reg t.support.card) :
    value b t (fill t.support u) (fill t.support v)=dyadicValue b (t.re u v) (t.im u v) := by
  simp only [value,partitionLift_apply,mask_fill,outside_fill,ite_true]

/-- A matrix represented by an integer local term on at most five qubits, with all entry norms
at most one, has energy at least `-32 * mass ψ` on every state. -/
theorem local_table_lower {m n : ℕ} (b : ℕ) (t : IntegerLocalTerm (m+n))
    (H : Matrix (Clock m×Reg n) (Clock m×Reg n) ℂ)
    (ht : t.support.card ≤ 5)
    (hv : value b t=Matrix.reindex (flattenEquiv m n).symm (flattenEquiv m n).symm H)
    (hH : ∀p q,‖H p q‖ ≤ 1) (ψ : QState (Clock m×Reg n)) :
    -(32:ℝ)*mass ψ ≤ energy H ψ := by
  have hn : ∀u v : Reg t.support.card,‖dyadicValue b (t.re u v) (t.im u v)‖ ≤ 1 := by
    intro u v
    have he:=congrArg (fun M : Matrix (Reg (m+n)) (Reg (m+n)) ℂ =>
      M (fill t.support u) (fill t.support v)) hv

    rw [value_fill] at he
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm] at he
    rw [he]
    exact hH _ _
  have hl:=partitionLift_five_qubit_energy_lower t.support.card ht (split t.support)
    (fun u v => dyadicValue b (t.re u v) (t.im u v)) hn
    (fun x : Reg (m+n) => ψ (flattenEquiv m n x))
  change -(32:ℝ)*mass (fun x => ψ (flattenEquiv m n x)) ≤
    energy (value b t) (fun x => ψ (flattenEquiv m n x)) at hl
  rw [hv] at hl
  have he:=energy_reindex (flattenEquiv m n).symm H ψ
  have hm:=mass_reindex (flattenEquiv m n).symm ψ
  change energy (Matrix.reindex (flattenEquiv m n).symm (flattenEquiv m n).symm H)
    (fun x => ψ (flattenEquiv m n x))=energy H ψ at he
  change mass (fun x => ψ (flattenEquiv m n x))=mass ψ at hm
  rw [he,hm] at hl
  exact hl

end
end Qatlib.Concepts.QueryComplexity.DegreeMethod
