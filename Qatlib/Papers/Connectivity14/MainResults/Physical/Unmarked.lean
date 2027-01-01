/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.ScheduleBound
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A schedule-independent lower bound from an unmarked eigenmode

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- Jumping Hamiltonian with its real rate convention and single mark. -/
def oracle (H : Matrix ι ι ℂ) (i : ι) (c : ℝ → ℝ) (γ : ℝ) :=
  (c γ:ℂ) • H - mark i

omit [Fintype ι] in
/-- Self-adjointness holds at each real rate. -/
theorem oracle_hermitian (hh : H.IsHermitian) (i : ι) (c : ℝ → ℝ) (γ : ℝ) :
    (oracle H i c γ).IsHermitian := by
  have hc : IsSelfAdjoint (c γ:ℂ) := by simp [IsSelfAdjoint,RCLike.star_def]
  exact (hh.smul hc).sub (mark_hermitian _)

/-- An eigenstate of the unmarked term retains a small residual governed
only by the marked amplitude, uniformly in the real jumping rate. -/
theorem oracle_error (i : ι) (c : ℝ → ℝ) (γ : ℝ) (he : op H v = (E:ℂ) • v) :
    ‖op (oracle H i c γ) v - ((c γ*E:ℝ):ℂ) • v‖ = ‖v i‖ := by
  have ha : op (oracle H i c γ) v = (c γ:ℂ) • op H v - op (mark i) v := by
    simp only [oracle,map_sub,map_smul]
    rfl
  rw [ha,he,← mul_smul,Complex.ofReal_mul,mark_value,sub_right_comm,sub_self,zero_sub,
    norm_neg,norm_smul,ket_norm,mul_one]

/-- The reference mode is shared by every piece of an arbitrary finite
schedule. The real rates may grow with the instance. -/
theorem oracle_bound (hh : H.IsHermitian) (i : ι) (c : ℝ → ℝ)
    (L : List Pulse) (u : EuclideanSpace ℂ ι) (he : op H v = (E:ℂ) • v) :
    ‖run (oracle H i c) L u i‖ ≤ ‖u-v‖ + (elapsed L+1)*‖v i‖ := by
  rw [add_mul,one_mul,← add_assoc]
  exact common_mode (oracle_hermitian hh i c) i L u v
    (fun p _ => ⟨_,(oracle_error i c p.1 he).le⟩)

end Qatlib.Papers.Connectivity14.MainResults.Physical
