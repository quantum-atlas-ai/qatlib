/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The even-potential form inequality used for the final number-state estimate
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


open scoped InnerProductSpace

/-- A moment inequality obtained by moving one power through the
inner product on the invariant domain. -/
theorem Symmetric.moments {X : End} (h : Symmetric X) (v : core) (n : ℕ) :
    ‖((X^(n+1)) v : State)‖^2 ≤ ‖((X^n) v : State)‖ * ‖((X^(n+2)) v : State)‖ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),pow_succ' X n,Module.End.mul_apply,h,
    pow_succ' X (n+1),pow_succ' X n,Module.End.mul_apply,Module.End.mul_apply]
  exact re_inner_le_norm _ _

/-- For any even degree 2k at least two, the quadratic moment is
controlled by the norm and the order-2k moment. -/
theorem Symmetric.even_bound {X : End} (h : Symmetric X) (v : core) {k : ℕ} (hk : 0 < k) :
    ‖(X v : State)‖^2 ≤ ‖(v : State)‖^2 + ‖((X^k) v : State)‖^2 := by
  by_cases he : ‖(X v : State)‖ ≤ ‖(v : State)‖
  · exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hi (n : ℕ) : ‖((X^n) v : State)‖ ≤ ‖((X^(n+1)) v : State)‖ ∧
      ‖(X v : State)‖ ≤ ‖((X^(n+1)) v : State)‖ := by
    induction n with
    | zero => simp [le_of_not_ge he]
    | succ n ih =>
      have h1 := (h.moments v n).trans
        (mul_le_mul_of_nonneg_right ih.1 (norm_nonneg _))
      have hp : 0 < ‖((X^(n+1)) v : State)‖ :=
        (lt_of_le_of_lt (norm_nonneg _) (lt_of_not_ge he)).trans_le ih.2
      rw [sq] at h1
      have hs := (mul_le_mul_iff_right₀ hp).mp h1
      exact ⟨hs,ih.2.trans hs⟩
  have hu := (hi (k-1)).2
  rw [Nat.sub_add_cancel hk] at hu
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The Hamiltonian (p²+x^(2k))/2 on finite number vectors. -/
def hamiltonian (k : ℕ) : End := (1/2:ℂ) • (momentum^2 + position^(2*k))

/-- Real part of the energy pairing. -/
def pairing (v w : State) := (⟪v,w⟫_ℂ).re

/-- A symmetric square gives the squared action norm as quadratic form. -/
theorem Symmetric.square {X : End} (h : Symmetric X) (v : core) :
    ⟪(v:State),((X^2) v : State)⟫_ℂ = (‖(X v : State)‖:ℂ)^2 := by
  rw [sq,Module.End.mul_apply,← h]
  exact inner_self_eq_norm_sq_to_K _

/-- The doubled energy is the sum of the squared kinetic and
potential action norms. -/
theorem energy_eq (k : ℕ) (v : core) :
    2 * pairing v (hamiltonian k v) =
      ‖(momentum v : State)‖^2 + ‖((position^k) v : State)‖^2 := by
  rw [pairing,hamiltonian,Nat.mul_comm 2 k,pow_mul,LinearMap.smul_apply,
    LinearMap.add_apply,Submodule.coe_smul_of_tower,Submodule.coe_add,
    inner_smul_right,inner_add_right,momentum_symmetric.square,(position_symmetric.pow k).square]
  simp [← Complex.ofReal_pow,← Complex.ofReal_add,Complex.mul_re]

/-- The operator comparison on page 5, as a quadratic-form inequality
on the common number domain. -/
theorem energy_comparison {k : ℕ} (hk : 0 < k) (v : core) :
    pairing v (hamiltonian 1 v) ≤ ‖(v : State)‖^2 + pairing v (hamiltonian k v) := by
  have h1 := energy_eq 1 v
  rw [pow_one] at h1
  linarith [energy_eq k v,position_symmetric.even_bound v hk,sq_nonneg ‖(v:State)‖]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
