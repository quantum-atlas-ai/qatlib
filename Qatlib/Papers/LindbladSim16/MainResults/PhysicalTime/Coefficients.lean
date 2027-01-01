/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime.Polynomial

@[expose] public section

/-!
# Sufficient coefficient bounds in the Pauli input convention
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)

variable {D n m q : ℕ} {s t ε c : ℝ}

open Polynomial
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

/-- If every coefficient is at most R(n), the size polynomial for
the input is QR+M(QR)². The jump row sums enter quadratically. -/
def size (M Q R : Polynomial ℕ) : Polynomial ℕ := Q*R+M*(Q*R)^2

private theorem row (u : Terms D q) (Q R : ℕ) (hq : q ≤ Q)
    (h : ∀ i, ‖u.coeff i‖ ≤ (R:ℝ)) : coefficientMass u.coeff ≤ (Q:ℝ)*R := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (Nat.cast_nonneg _)

variable (L : Lists D m q) (M Q R : Polynomial ℕ)
  (hm : m ≤ M.eval n) (hq : q ≤ Q.eval n)
  (hh : ∀ i, ‖L.energy.coeff i‖ ≤ ((R.eval n:ℕ):ℝ))
  (hj : ∀ j i, ‖(L.jumps j).coeff i‖ ≤ ((R.eval n:ℕ):ℝ))

include hm hq hh hj

theorem size_bound : L.scale ≤ (((size M Q R).eval n:ℕ):ℝ) := by
  have h (j : Fin m) : L.c j ^ 2 ≤ (((Q.eval n:ℕ):ℝ)*R.eval n)^2 :=
    pow_le_pow_left₀ (L.c_nonneg j) (row _ _ _ hq (hj j)) 2
  simp only [size,eval_add,eval_mul,eval_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  refine add_le_add (row L.energy _ _ hq hh)
    ((Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)

/-- Physical-time cost in the abstract for Pauli lists with
polynomially bounded row counts, lengths and coefficient magnitudes.
All bounds are witnessed on the same legal one-qubit and CNOT circuit. -/
theorem bounded (d : Fin D ≃ Reg n)
    (hH : ∀ i, ∃ θ s, L.energy.gate i = Native.phased d θ s)
    (hJ : ∀ j i, ∃ θ s, (L.jumps j).gate i = Native.phased d θ s)
    (ht : 1 ≤ t) (he : 0 < ε) (hx : 1 < Real.log (t/ε)) :
    ∃ (w : ℕ) (gs : List (ReflectionGate (w+n))), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        16*(((price M Q (size M Q R)).eval n:ℕ):ℝ)*t*Real.log (t/ε)^2 ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) -
        L.spec.flow t (zero_le_one.trans ht)) ≤ ENNReal.ofReal ε :=
  physical L d M Q _ hm hq (size_bound L M Q R hm hq hh hj)
    (Native.pauli_tables d L hH hJ) ht he hx

end Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime
