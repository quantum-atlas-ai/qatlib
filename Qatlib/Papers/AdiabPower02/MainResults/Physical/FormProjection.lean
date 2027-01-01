/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp comparison of the erased and physical Rayleigh quotients

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}
open Crossing
variable {V : Type} [Fintype V] {A B : Matrix V V ℝ}


namespace Erasure

/-- The two opposite signs of the cross term are controlled by orthogonal squares. -/
theorem cross_term {v r : V → ℝ} (hv : v ⬝ᵥ v = 1) (ho : v ⬝ᵥ r = 0)
    {k : ℝ} (hk : 0 ≤ k) (hr : k ^ 2 = r ⬝ᵥ r) (x : V → ℝ) :
    |2 * (v ⬝ᵥ x) * (r ⬝ᵥ x)| ≤ k * (x ⬝ᵥ x) := by
  rcases hk.eq_or_lt with e | p
  · subst k
    have hz : r = 0 := dotProduct_self_eq_zero.mp (by simpa using hr.symm)
    simp [hz]
  have ht (a : ℝ) : 0 ≤ k^2 * ((x ⬝ᵥ x) - (v ⬝ᵥ x)^2)
      - 2*k*a*(r ⬝ᵥ x) + a^2*k^2 := by
    have h := sq_mass (k • (x - (v ⬝ᵥ x) • v) - a • r)
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm x v,dotProduct_comm x r,dotProduct_comm r v,ho,hv,← hr] at h
    linarith only [h]
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ p
  · linarith only [ht (-(v ⬝ᵥ x))]
  · linarith only [ht (v ⬝ᵥ x)]

/-- A simultaneous two-sided comparison valid on the full physical space. -/
theorem form_control (L : Matrix V V ℝ) {v : V → ℝ} (hv : v ⬝ᵥ v = 1)
    (x : V → ℝ) :
    |qform L x - qform (erased L v) x| ≤
      Real.sqrt (defect L v ⬝ᵥ defect L v) * (x ⬝ᵥ x) := by
  have h := cross_term hv (perpendicular L hv) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (sq_mass _)) x
  have e : qform L x - qform (erased L v) x =
      2 * (v ⬝ᵥ x) * (defect L v ⬝ᵥ x) := by
    rw [qform,qform,erased,sub_mulVec,dotProduct_sub,coupling_action,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm x (defect L v),dotProduct_comm x v]
    ring
  rwa [e]

/-- At every parameter the gap increases by at most twice the coupling norm. -/
theorem lost_gap [DecidableEq V] [Nontrivial V] (h : A.IsHermitian) {v : V → ℝ}
    (hv : v ⬝ᵥ v = 1) :
    second h - low h ≤ second (symmetric h v) - low (symmetric h v)
      + 2 * Real.sqrt (defect A v ⬝ᵥ defect A v) := by
  let k := Real.sqrt (defect A v ⬝ᵥ defect A v)
  have hl := low_compare (symmetric h v) h k
    (fun x => by unfold k; linarith only [(abs_le.mp (form_control A hv x)).1])
  have hu := second_compare h (symmetric h v) k
    (fun x => by unfold k; linarith only [(abs_le.mp (form_control A hv x)).2])
  linarith only [hl,hu]

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
