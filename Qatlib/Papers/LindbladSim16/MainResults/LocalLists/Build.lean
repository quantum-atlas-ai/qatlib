/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalLists.Input
public import Qatlib.Papers.LindbladSim16.MainResults.JumpFactor.Semigroup

@[expose] public section

/-!
# An exact table in the phase and coefficient convention of Eqs. (5)–(7)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalLists

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)
open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
  (Supported dictionary width combine represent)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

variable {D n k m p q r : ℕ} {v : Fin D ≃ Reg n}

/-- Both energy and jump rows use nonnegative magnitudes and
Pauli strings with one phase in the printed interval. -/
def Form (v : Fin D ≃ Reg n) (R : Lists D m q) :=
  Printed R.energy v ∧ ∀ j, Printed (R.jumps j) v

theorem Form.product {R : Lists D m q} (hp : Form v R) :
    Native.ProductLists v R := by
  apply Native.pauli_tables
  · intro i
    obtain ⟨_,θ,_,_,s,_,h⟩ := hp.1 i
    exact ⟨θ,s,h⟩
  · intro j i
    obtain ⟨_,θ,_,_,s,_,h⟩ := hp.2 j i
    exact ⟨θ,s,h⟩

variable (v : Fin D ≃ Reg n) (k : ℕ)
  (c : Fin (width n k) → ℂ) (hh : (combine (dictionary v k) c).IsHermitian)
  (C : Matrix (Fin m) (Fin (width n k)) ℂ)

def build : Lists D m (width n k) where
  energy := terms v k c
  hermitian := by rw [operator]; exact hh
  jumps j := terms v k (C j)

theorem form : Form v (build v k c hh C) :=
  ⟨printed v k c,fun j => printed v k (C j)⟩

theorem hamiltonian : (build v k c hh C).spec.ham = combine (dictionary v k) c :=
  operator v k c

theorem jumps : (build v k c hh C).spec.jump = JumpFactor.jumps (dictionary v k) C :=
  funext fun j => operator v k (C j)

theorem scale : (build v k c hh C).scale = coefficientMass c + JumpFactor.mass C := by
  simp only [Lists.scale,Lists.h,Lists.v,Lists.c,build,cost,JumpFactor.mass]

theorem spec_eq {A B : Spec D m} (he : A.ham = B.ham) (hj : A.jump = B.jump) : A = B := by
  cases A
  cases B
  congr 1

end Qatlib.Papers.LindbladSim16.MainResults.LocalLists
