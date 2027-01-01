/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.OddModes
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.OddSupport
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cost evolution of the ordinary odd ring

On flipping a prefix, the physical cut becomes the marked cost
minus a parity, with that parity evaluated on the flipped label.
The two possible values separate the loss and its complement.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary

open Signed Signal Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {n : ℕ} (γ : ℝ) (ψ : Ket n)

/-- The actual cost evolution of the ordinary ring. -/
def costAction : Ket n := evolve γ (driver (plain n)) *ᵥ ψ

private theorem phase_change (j : Site n) (x : Site n → Bool) :
    let y := flip (mask j) x
    Complex.exp (-Complex.I * (γ:ℂ) * plain n y) =
      (if y j = y (j+1) then wave γ else star (wave γ)) *
        Complex.exp (-Complex.I * (γ:ℂ) * marked n x) := by
  intro y
  have he : plain n y = marked n x - sgn (y j) (y (j+1)) := by
    have ht := congrFun (move_cost j) y
    rw [Function.comp_apply,show flip (mask j) y = x from twice j x,cost_eq j,
      Pi.add_apply,parity_mk] at ht
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ht.symm))
  rw [he,sgn,← wave_neg]
  split <;> rw [wave,← Complex.exp_add] <;> congr 1 <;> push_cast <;> ring

private theorem loss_change (j : Site n) :
    difference j (costAction γ ψ) =
      wave γ • (evolve γ (driver (marked n)) *ᵥ difference j ψ) := by
  funext x
  simp only [difference,costAction,evolve_driver,Matrix.mulVec_diagonal,phase_change,
    Pi.smul_apply,smul_eq_mul]
  generalize flip (mask j) x = y
  split
  · ring
  · rename_i h
    have hz : (spin (y j):ℂ) + spin (y (j+1)) = 0 := by
      cases hu : y j <;> cases hv : y (j+1) <;> simp_all [spin]
    simp only [hz,neg_zero,zero_mul,mul_zero]

private theorem total_change (j : Site n) :
    total j (costAction γ ψ) =
      star (wave γ) • (evolve γ (driver (marked n)) *ᵥ total j ψ) := by
  funext x
  simp only [total,costAction,evolve_driver,Matrix.mulVec_diagonal,phase_change,
    Pi.smul_apply,smul_eq_mul]
  split
  · rename_i h
    simp only [h,sub_self,neg_zero,zero_mul,mul_zero]
  · ring

/-- The loss mode acquires the cost phase exp(iγ). -/
theorem oddP_cost (k : Site n) :
    oddP k (costAction γ ψ) = wave γ • (evolve γ (driver (marked n)) *ᵥ oddP k ψ) :=
  transport_scaled k _ (loss_change γ ψ)

/-- The other mode acquires the conjugate phase. -/
theorem oddQ_cost (k : Site n) :
    oddQ k (costAction γ ψ) =
      star (wave γ) • (evolve γ (driver (marked n)) *ᵥ oddQ k ψ) :=
  transport_scaled k _ (total_change γ ψ)

/-- The ordinary ring cost is invariant under complement. -/
theorem plain_flip (x : Site n → Bool) : plain n (fun i => !(x i)) = plain n x := by
  simp [plain,cut_eq]

/-- Global complement symmetry persists after the cost evolution. -/
theorem symmetric_cost (h : symmetric ψ) : symmetric (costAction γ ψ) := by
  intro x
  rw [costAction,evolve_driver,Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,plain_flip,h]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary
