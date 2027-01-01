/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ExactWeight
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CleanMeasurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A concrete fixed-alphabet realization of the Hamming endpoint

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

namespace Example

open Cost

open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples

/-- An explicit simulation with no supplied circuit, oracle or phase evaluation.
The only adjustable parameters are the register size, elapsed time and tolerance. -/
theorem circuit (hn : 1 ≤ n) (ht : 1 ≤ T) (he : 0 < ε) :
    ∃ gs : List (Gate n (n+2)),
      (gs.length:ℝ) ≤ operations ε (n*T) (gridPolynomial 1 1 ε (n*T) 1) ((n:ℝ)+1) ∧
      ‖execute gs * embed n (n+2) -
        embed n (n+2) * target (weightPot (n := n)) weightPot T‖ ≤ ε := by
  have hp := evaluates n (lt_of_lt_of_le zero_lt_one ht) he
  have hx : ∀ x : Reg n, |weightPot x| ≤ 1*(n:ℝ) := by simpa using bounded (n := n)
  obtain ⟨_,gs,_,_,_,_,_,hl,_,_,_,hg⟩ := simulation (k := 1) hn ht he
    zero_le_one zero_le_one hx (by simpa using hx) hp hp (size n) (size n)
  exact ⟨gs,hl,hg⟩

/-- The very same fixed duration gives a polynomial-size simulation for
every register. The measured event includes all n+2 work bits at zero.
The extra n local gates prepare the uniform input from the all-zero string. -/
theorem compiled_endpoint :
    ∃ T ∈ Set.Ico (1:ℝ) 12, ∀ n : ℕ, 1 ≤ n → ∀ ε ∈ Set.Ioc (0:ℝ) 1,
      ∃ gs : List (Gate n (n+2)),
        (gs.length:ℝ) ≤ n + operations ε (n*T) (gridPolynomial 1 1 ε (n*T) 1) ((n:ℝ)+1) ∧
        execute gs ∈ unitaryGroup (Basis n (n+2)) ℂ ∧
        ‖execute gs * embed n (n+2) -
          embed n (n+2) * (target (weightPot (n := n)) weightPot T * HadamardN n)‖ ≤ ε ∧
        (1-ε)^2 ≤ BornProb (execute gs *ᵥ column (start (n+2) (ZeroStr n)))
          (start (n+2) (ZeroStr n)) := by
  obtain ⟨T,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 12 by norm_num)
    Bloch.continuous.continuousOn (show (0:ℝ) ∈ Set.Icc (Bloch.shoot 12) (Bloch.shoot 0)
      from ⟨Bloch.Witness.negative.le,by rw [Bloch.positive]; norm_num⟩)
  have hT : 0 < T := ht.1.lt_of_ne (by rintro rfl; linarith [Bloch.positive])
  have hu : T < 12 := ht.2.lt_of_ne (by rintro rfl; linarith [Bloch.Witness.negative])
  have h1 := one_le hT he
  refine ⟨T,⟨h1,hu⟩,?_⟩
  intro n hn ε hε
  obtain ⟨gs,hl,hg⟩ := circuit hn h1 hε.1
  have hm : BornProb (target (weightPot (n := n)) weightPot T *ᵥ Uniform (Reg n)) (ZeroStr n) = 1 :=
    by rw [actual]; exact Bloch.exact_run hT he n
  refine ⟨transform n (n+2) ++ gs,?_,legal _,?_,measurement gs _ _ hε.2 hm hg⟩
  · rw [List.length_append,Nat.cast_add,(transform_spec n (n+2)).1]
    exact add_le_add_right hl _
  · have hd := (transform_spec n (n+2)).2
    unfold Clean at hd
    rw [append,Matrix.mul_assoc,hd,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.sub_mul]
    have hh := Matrix.l2_opNorm_mul (execute gs * embed n (n+2) -
      embed n (n+2) * target weightPot weightPot T) (HadamardN n)
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_unitary_le_one
        (hadamardN_unitary n))).trans hg)

end Example

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
