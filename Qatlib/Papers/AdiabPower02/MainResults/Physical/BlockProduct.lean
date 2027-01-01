/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DataTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Composing approximate data blocks on the same work wires

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

variable {c d : ℕ} {A B : Matrix (Reg n) (Reg n) ℂ}

/-- A physical implementation with a gate count and an operator error.
Both the target and the realized block are unitary. -/
def Implements (m : ℕ) (A : Matrix (Reg n) (Reg n) ℂ) (c : ℕ) (δ : ℝ) :=
  ∃ (p : List (Gate n m)) (U : Matrix (Reg n) (Reg n) ℂ),
    p.length ≤ c ∧ Clean p U ∧ U ∈ unitaryGroup (Reg n) ℂ ∧
    A ∈ unitaryGroup (Reg n) ℂ ∧ ‖U-A‖ ≤ δ

/-- The empty program realizes the identity. -/
theorem empty (n m : ℕ) : Implements (n := n) m 1 0 0 := by
  refine ⟨[],1,le_rfl,?_,one_mem _,one_mem _,?_⟩
  · simp [Clean,execute]
  · simp

/-- Local Hadamards require one gate per bit and no approximation. -/
theorem had (n m : ℕ) : Implements m (HadamardN n) n 0 := by
  have h := transform_spec n m
  exact ⟨_,_,h.1.le,h.2,hadamardN_unitary n,hadamardN_unitary n,by simp⟩

/-- A single telescoping step in operator norm. -/
theorem multiply_error {I : Type} [Fintype I] [DecidableEq I]
    {A B U V : Matrix I I ℂ}
    (ha : A ∈ unitaryGroup I ℂ) (hv : V ∈ unitaryGroup I ℂ) :
    ‖U*V - A*B‖ ≤ ‖U-A‖ + ‖V-B‖ := by
  have ht := dist_triangle (U*V) (A*V) (A*B)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← sub_mul,← mul_sub,
    CStarRing.norm_mul_coe_unitary _ ⟨V,hv⟩,CStarRing.norm_coe_unitary_mul ⟨A,ha⟩] at ht
  exact ht

/-- The first block in the list acts first on a column, so the later block
appears on the left of the matrix product. -/
theorem Implements.seq (h : Implements m A c δ) (k : Implements m B d ε) :
    Implements m (B*A) (c+d) (ε+δ) := by
  obtain ⟨p,U,hp,hU,hu,ha,he⟩ := h
  obtain ⟨q,V,hq,hV,hv,hb,hf⟩ := k
  exact ⟨p++q,V*U,by rw [List.length_append]; exact Nat.add_le_add hp hq,
    hU.then_do hV,(unitaryGroup (Reg n) ℂ).mul_mem hv hu,
    (unitaryGroup (Reg n) ℂ).mul_mem hb ha,
    (multiply_error hb hu).trans (add_le_add hf he)⟩

/-- Read out a bound in the full clean-input operator norm. -/
theorem Implements.physical (h : Implements m A c δ) :
    ∃ p : List (Gate n m), p.length ≤ c ∧ execute p ∈ unitaryGroup (Basis n m) ℂ ∧
      ‖execute p * embed n m - embed n m * A‖ ≤ δ := by
  obtain ⟨p,U,hp,hu,_,_,he⟩ := h
  exact ⟨p,hp,legal _,(hu.error A).trans_le he⟩

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
