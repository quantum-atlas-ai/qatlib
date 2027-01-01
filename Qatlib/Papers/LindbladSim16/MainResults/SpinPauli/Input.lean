/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Expansion

@[expose] public section

/-!
# Exact printed width, zero jump and Hamiltonian matrix of the spin family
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

theorem wires (n : ℕ) : Fintype.card (Wires n) = n+2 := by
  simp [Wires,Sites]

theorem energy (n k : ℕ) :
    (input n k).spec.ham = ∑ j : Option (Fin n), piece k j := by
  change (terms (fun i => signed k (number n i)) (fun i => letters (number n i))).op = _
  rw [terms_op,(number n).sum_comp (fun l => (signed k l:ℂ) • word (letters l)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,piece]
  exact Finset.sum_congr rfl fun v _ => expansion k j v

theorem no_jump (n k : ℕ) (i : Fin 1) : (input n k).spec.jump i = 0 := by
  simp [Lists.spec,input,terms_op]

/-- Every coefficient is a nonnegative real and every term has
a Pauli word with phase between zero and 2π, even in the zero jump. -/
theorem format (n k : ℕ) :
    Printed (input n k).energy (data (Wires n)) ∧
      ∀ i, Printed ((input n k).jumps i) (data (Wires n)) := by
  unfold input
  exact ⟨printed _ _,fun _ => printed _ _⟩

theorem piece_blank (k : ℕ) (j : Option (Fin n)) :
    piece k j * probe (∅ : Finset (Wires n)) = 0 := by
  rw [piece,Matrix.sum_mul]
  simp only [Matrix.smul_mul,controlled_inactive,smul_zero,Finset.sum_const_zero]

theorem inactive_column (n k : ℕ) :
    (input n k).spec.ham * probe (∅ : Finset (Wires n)) = 0 := by
  rw [energy,Matrix.sum_mul]
  simp only [piece_blank,Finset.sum_const_zero]

/-- A coherence with the inactive reference is annihilated on its
right by Hermiticity and the vanishing reference column. -/
theorem inactive_right (k : ℕ) (x : Finset (Wires n)) :
    probe x * (input n k).spec.ham = 0 := by
  have h := congrArg Matrix.conjTranspose (inactive_column n k)
  rw [Matrix.conjTranspose_mul,(input n k).spec.hermitian.eq,
    Matrix.conjTranspose_zero,probe,Matrix.conjTranspose_single,star_one] at h
  have h' := congrArg (fun M => probe x * M) h
  rw [←Matrix.mul_assoc,probe,Matrix.single_mul_single_same,one_mul,Matrix.mul_zero] at h'
  exact h'

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
