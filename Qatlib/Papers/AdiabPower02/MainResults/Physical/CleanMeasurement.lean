/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CostTheorem
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.HalfInitial
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ReadoutMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the operator estimate to measurement on a clean compiled program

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

open Qatlib.Papers.AdiabLimit07.MainResults

/-- The clean initialized basis input is the data basis input with work appended. -/
theorem clean_input (m : ℕ) (x : Reg n) :
    embed n m *ᵥ Qatlib.Foundations.PureStateMath.Ket x = column (start m x) := by
  funext v
  simp [mulVec_apply_eq_sum,Qatlib.Foundations.PureStateMath.Ket,
    column,embed,mul_ite]

/-- At an output with zero work bits the amplitude is exactly the data amplitude. -/
theorem read (m : ℕ) (x : Reg n) (v : QState (Reg n)) :
    (embed n m *ᵥ v) (start m x) = v x := by
  rw [mulVec_apply_eq_sum]
  simp [embed,start,ite_mul]

/-- Start in the single all-zero basis state and prepare the uniform data input. -/
theorem preparation (gs : List (Gate n m)) :
    execute (transform n m ++ gs) *ᵥ column (start m (ZeroStr n)) =
      (execute gs * embed n m) *ᵥ Uniform (Reg n) := by
  have h : execute (transform n m) * embed n m = embed n m * HadamardN n :=
    (transform_spec n m).2
  have he : HadamardN n *ᵥ Qatlib.Foundations.PureStateMath.Ket (ZeroStr n) = Uniform (Reg n) :=
    applyGate_hadamardN_ket_zero n
  rw [append,← clean_input,← mulVec_mulVec,mulVec_mulVec (N := embed n m),h,
    ← mulVec_mulVec,he,mulVec_mulVec]

/-- The gain in Euclidean norm of the operator difference controls every
one-coordinate amplitude difference on the actual normalized uniform input. -/
theorem one_output (A B : Matrix (Basis n m) (Reg n) ℂ) (y : Basis n m)
    (h : ‖A - B‖ ≤ ε) :
    ‖(B *ᵥ Uniform (Reg n)) y‖ ≤ ‖(A *ᵥ Uniform (Reg n)) y‖ + ε := by
  let u := Uniform (Reg n)
  have ht := Motion.pointwise y (B *ᵥ u) (A *ᵥ u)
  have hs := Matrix.l2_opNorm_mulVec (B-A) (Tracking.ket u)
  rw [Tracking.unit_ket (v := u) (normalized_uniform Fintype.card_pos),mul_one,norm_sub_rev] at hs
  rw [← sub_mulVec] at ht
  exact ht.trans (add_le_add_right ((PiLp.norm_eq_of_L2 _).symm.le.trans (hs.trans h)) _)

/-- A perfect target yields success at least (1-ε)² after compilation,
including initialization and observation of all work bits. -/
theorem measurement (gs : List (Gate n m)) (U : Matrix (Reg n) (Reg n) ℂ)
    (x : Reg n) (he : ε ≤ 1) (hu : BornProb (U *ᵥ Uniform (Reg n)) x = 1)
    (hg : ‖execute gs * embed n m - embed n m * U‖ ≤ ε) :
    (1-ε)^2 ≤ BornProb (execute (transform n m ++ gs) *ᵥ column (start m (ZeroStr n)))
      (start m x) := by
  have hh := one_output _ _ (start m x) hg
  rw [← mulVec_mulVec (N := U),read] at hh
  have hv : ‖(U *ᵥ Uniform (Reg n)) x‖ = 1 := by
    unfold BornProb at hu
    nlinarith [norm_nonneg ((U *ᵥ Uniform (Reg n)) x)]
  rw [BornProb,preparation]
  exact pow_le_pow_left₀ (sub_nonneg.mpr he) (by linarith) 2

end Example

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
