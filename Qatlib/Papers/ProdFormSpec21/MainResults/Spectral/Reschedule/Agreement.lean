/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Compile
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform approximation to the prescribed unitary product

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

open PhaseCircuit

/-- Equality of the generator and signed commutator leaves only the cubic residual.
No commutation inside the given input layers is needed. -/
theorem step_agreement {K : ℝ} (hx : HermitianLayers xs) (hy : HermitianLayers ys)
    (hs : xs.sum = ys.sum) (hc : leading xs = leading ys)
    (ha : LinearSize xs N K) (hb : LinearSize ys N K) (ht : 0 ≤ δ) :
    ‖productStep δ xs - productStep δ ys‖ ≤ 6*δ^3*(K*N)^2 := by
  have he : productStep δ xs - productStep δ ys = corrected xs δ - corrected ys δ := by
    rw [corrected, corrected, errorTerm, errorTerm, hs, hc]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add
    (cubic_linear_mass hx ht ha.1 ha.2) (cubic_linear_mass hy ht hb.1 hb.2)).trans_eq ?_)
  ring

/-- Repeated uses accumulate at most the sum of the per-use operator discrepancies. -/
theorem unitary_distance (ha : A ∈ unitaryGroup (Fin D) ℂ)
    (hb : B ∈ unitaryGroup (Fin D) ℂ) (m : ℕ) :
    ‖A^m - B^m‖ ≤ m*‖A-B‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : A^(m+1) - B^(m+1) = A*(A^m-B^m) + (A-B)*B^m := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ ha,
      CStarRing.norm_mul_mem_unitary _ ((unitaryGroup (Fin D) ℂ).pow_mem hb m),
      Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih le_rfl

/-- All powers used by phase estimation approximate the corresponding powers
of the original product on every input, with one bound for the whole space. -/
theorem power_agreement {K : ℝ} (hx : HermitianLayers xs) (hy : HermitianLayers ys)
    (hs : xs.sum = ys.sum) (hc : leading xs = leading ys)
    (ha : LinearSize xs N K) (hb : LinearSize ys N K) (ht : 0 ≤ δ) (L m : ℕ) :
    ‖(productStep δ xs ^ L)^m - (productStep δ ys ^ L)^m‖ ≤
      m * (L * (6*δ^3*(K*N)^2)) := by
  have h₁ := product_step_unitary δ xs hx
  have h₂ := product_step_unitary δ ys hy
  exact (unitary_distance (step_power h₁ L).1 (step_power h₂ L).1 m).trans
    (mul_le_mul_of_nonneg_left ((unitary_distance h₁ h₂ L).trans
      (mul_le_mul_of_nonneg_left (step_agreement hx hy hs hc ha hb ht) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
