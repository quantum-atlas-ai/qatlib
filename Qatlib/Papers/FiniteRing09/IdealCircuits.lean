/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.FiniteRing09.MainResults.SourceIdealProblems
public import Qatlib.Concepts.Linear.Spectrum.SimplicialOps.SimplexState.FaceLayer
public import Qatlib.Foundations.Information.States.TensorRegisters.SwapReadout
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle

/-!
# Reversible ideal operations

[FiniteRing09], Section 4. Reversible addition constructs the translated
ideal state with its original normalization. The controlled-SWAP circuit
distinguishes the equal and disjoint coset cases. The colon-ideal oracle
writes all products with the supplied generators into separate coset
registers.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.FiniteRing09.IdealCircuits

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.TensorRegisters.SwapReadout
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.SimplicialOps.SimplexState
open Qatlib.Papers.FiniteRing09.MainResults.SourceIdealProblems
open scoped Classical

variable {R : Type} [Ring R] [Fintype R] [DecidableEq R]

/-- The finite computational support of the uniform left-ideal state. -/
def support (I : Ideal R) : Finset R := by
  classical exact Finset.univ.filter (fun x => x ∈ I)

/-- The positive, uniform amplitude on the ideal's computational support. -/
def idealState (I : Ideal R) : QState R := uniformOn (support I)

/-- The ideal state has norm one, since the ideal contains zero. -/
theorem ideal_state_normalized (I : Ideal R) : Normalized (idealState I) := by
  classical
  apply uniformOn_normalized
  refine ⟨0, ?_⟩
  simp [support]

/-- Translation on the answer register creates the uniform coset ket. -/
def cosetState (I : Ideal R) (a : R) : QState R := fun x => idealState I (x - a)

/-- The actual addition oracle sends the ideal ket to the coset ket, leaving its control fixed. -/
theorem coset_preparation (I : Ideal R) (a : R) :
    ApplyGate (AddOracle fun x : R => x) (TensorState (Ket a) (idealState I)) =
      TensorState (Ket a) (cosetState I a) := by
  funext p
  rcases p with ⟨x, y⟩
  rw [applyGate_addOracle, tensorState_apply, tensorState_apply]
  by_cases h : x = a
  · subst x; rfl
  · simp [Qatlib.Foundations.PureStateMath.Ket, h]

/-- The inner product behind the swap test is one for a translation in the ideal and zero
on a different coset. -/
theorem coset_overlap (I : Ideal R) (a : R) :
    (star (idealState I) ⬝ᵥ cosetState I a) = if a ∈ I then 1 else 0 := by
  classical
  by_cases ha : a ∈ I
  · rw [ite_eq_left ha]
    have he : cosetState I a = idealState I := by
      funext x
      have hmem : x - a ∈ I ↔ x ∈ I := by
        constructor
        · intro hx
          simpa using I.add_mem hx ha
        · exact fun hx => I.sub_mem hx ha
      simp [cosetState, idealState, uniformOn, support, hmem]
    rw [he]
    exact (normalized_iff_inner_self _).1 (ideal_state_normalized I)
  · rw [ite_eq_right ha]
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ I
    · have hn : x - a ∉ I := by
        intro h
        apply ha
        simpa only [sub_sub_cancel] using I.sub_mem hx h
      simp [cosetState, idealState, uniformOn, support, hn]
    · simp [idealState, uniformOn, support, hx]

/-- The difference of the two measured control weights of the executed swap test decides
membership in the supplied ideal. -/
theorem swap_membership_readout (I : Ideal R) (a : R) :
    outcomeWeight (idealState I) (cosetState I a) false -
      outcomeWeight (idealState I) (cosetState I a) true =
        if a ∈ I then 1 else 0 := by
  classical
  rw [actual_born_overlap, coset_overlap]
  by_cases h : a ∈ I <;> simp [h]

/-- The colon oracle translates one copy of the ideal for every supplied generator. -/
def colonWord {m : ℕ} (j : Fin m → R) : Matrix (R × (Fin m → R)) (R × (Fin m → R)) ℂ :=
  AddOracle (fun x i => x * j i)

/-- The colon oracle is a unitary without any success postselection. -/
theorem colon_unitary {m : ℕ} (j : Fin m → R) :
    colonWord j ∈ Matrix.unitaryGroup (R × (Fin m → R)) ℂ :=
  addOracle_unitary _

/-- The actual output fibre is the product of uniform coset amplitudes. -/
theorem colon_oracle_fibre {m : ℕ} (I : Ideal R) (j : Fin m → R) (ψ : QState R) (x : R)
    (y : Fin m → R) :
    ApplyGate (colonWord j) (TensorState ψ (fun z => ∏ i, idealState I (z i))) (x, y) =
      ψ x * ∏ i, cosetState I (x * j i) (y i) := by
  unfold colonWord
  rw [applyGate_addOracle, tensorState_apply]
  rfl

omit [Fintype R] [DecidableEq R] in
/-- Products on an additive generating family suffice for the colon-ideal membership promise. -/
theorem colon_from_generators {m : ℕ} (I J : Ideal R) (j : Fin m → R)
    (hgen : AddSubgroup.closure (Set.range j) = J.toAddSubgroup) (x : R) :
    (∀ i, x * j i ∈ I) ↔ x ∈ idealColon I J := by
  rw [source_idealColon_membership]
  refine ⟨fun h y hy => ?_, fun h i => ?_⟩
  · let P : AddSubgroup R :=
      { carrier := {z | x * z ∈ I}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change x * (a + b) ∈ I
          rw [mul_add]
          exact I.add_mem ha hb
        neg_mem' := fun {a} ha => by
          change x * -a ∈ I
          rw [mul_neg]
          exact I.neg_mem ha }
    have hP : AddSubgroup.closure (Set.range j) ≤ P :=
      (AddSubgroup.closure_le P).mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    rw [hgen] at hP
    exact hP hy
  · apply h
    change j i ∈ J.toAddSubgroup
    rw [← hgen]
    exact AddSubgroup.subset_closure ⟨i, rfl⟩

end Qatlib.Papers.FiniteRing09.IdealCircuits
