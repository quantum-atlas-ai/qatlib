/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryTransfer
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalLayouts

@[expose] public section

/-!
# Putting the two label registers in the same physical slot

This is a change of tensor order only. It is used to connect the ordinary
oracle program to the variable-width register construction.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

open Matrix
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-- Move the temporary label next to the label accessed by the ordinary call. -/
def group (J I : Type) : Space J I ≃ Host ((J × J) × I) where
  toFun := fun (k,a,b,c,j,i) => (a,b,c,(k,j),i)
  invFun := fun (a,b,c,(k,j),i) => (k,a,b,c,j,i)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The same ordinary matrix with its two labels grouped together. -/
def packed (U : Matrix (Space J I) (Space J I) ℂ) :=
  Matrix.reindex (group J I) (group J I) U

/-- The grouped matrix remains unitary. -/
theorem packed_unitary {U : Matrix (Space J I) (Space J I) ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) : packed U ∈ Matrix.unitaryGroup _ ℂ :=
  unitaryGroup_reindex _ hu

private theorem lift_entry {A H K : Type} [Fintype H] [DecidableEq H]
    (a : A → ℂ) (M : Matrix H K ℂ) (u : A) (j : H) (k : K) :
    (prepareLift (I := H) a * M) (u,j) k = a u * M j k := by
  simp [Matrix.mul_apply,prepareLift,ite_mul]

/-- Both labels start in the same clean state. -/
theorem group_initial (z : J) :
    Matrix.reindex (group J I) (Equiv.refl I)
      (blank z (Host (J × I)) * initial (I := I) z) = initial (I := I) (z,z) := by
  ext ⟨a,b,c,⟨k,j⟩,i⟩ y
  change (blank z (Host (J × I)) * initial (I := I) z) (k,a,b,c,j,i) y =
    initial (I := I) (z,z) (a,b,c,(k,j),i) y
  rw [put_column]
  simp only [initial,frame,scaleEightFrame,hamiltonianFrame,averageFrame,lift_entry]
  by_cases h : k = z <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,h]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
/-- Tracing the two labels together or first tracing the temporary copy gives
the same reduced matrix. -/
theorem discard_group (X : Matrix (Space J I) (Space J I) ℂ) :
    discard (packed X) = discard X.traceLeft := by
  ext i k
  let e : (J × J) × Bool × Bool × Bool ≃ J × Bool × Bool × Bool × J :=
    ⟨fun ((u,j),c,b,a) => (j,c,b,a,u),fun (j,c,b,a,u) => ((u,j),c,b,a),
      fun _ => rfl, fun _ => rfl⟩
  let f := fun p : J × Bool × Bool × Bool × J =>
    X (p.2.2.2.2,p.2.2.2.1,p.2.2.1,p.2.1,p.1,i)
      (p.2.2.2.2,p.2.2.2.1,p.2.2.1,p.2.1,p.1,k)
  have he := Equiv.sum_comp e f
  simp only [Fintype.sum_prod_type] at he
  simp only [Signal.discard,Matrix.traceLeft,Matrix.of_apply,Fintype.sum_prod_type]
  exact he

/-- Matrix products are preserved by grouping the two labels. -/
theorem packed_product (U V : Matrix (Space J I) (Space J I) ℂ) :
    packed (U * V) = packed U * packed V :=
  (Matrix.reindexAlgEquiv ℂ ℂ (group J I)).map_mul U V

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
