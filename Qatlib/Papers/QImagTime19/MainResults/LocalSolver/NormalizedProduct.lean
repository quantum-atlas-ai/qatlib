/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterScale
public import Qatlib.Papers.QImagTime19.MainResults.TimeProducts.ProductErrors

@[expose] public section

/-!
# Normalized imaginary-time evolution and matrix order

Equation (23) of arXiv:1901.07653v3 normalizes once at the end.
The QITE state recursion normalizes each factor. The exact identities
below also account for the rightmost matrix being applied first, while
the state recursion starts at index zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.FilterScale

namespace NormalizedProduct

open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open TimeProducts.ProductErrors

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

omit [DecidableEq ι] in
private theorem normalize_pos {c : ℝ} (hc : 0 < c) (x : State ι) :
    normalize ((c:ℂ) • x) = normalize x := by
  rw [normalize, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul,
    _root_.mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), mul_one]
  rfl

omit [DecidableEq ι] in
private theorem nested (A : Matrix ι ι ℂ) (x : State ι) :
    normalize (act A (normalize x)) = normalize (act A x) := by
  by_cases h : x = 0
  · simp [h, normalize, act]
  conv_lhs => rw [show normalize x = (‖x‖:ℂ)⁻¹ • x from rfl, act_smul, ← Complex.ofReal_inv]
  exact normalize_pos (inv_pos.mpr (norm_pos_iff.mpr h)) _

omit [DecidableEq ι] in
private theorem normalize_unit {x : State ι} (hx : ‖x‖ = 1) : normalize x = x := by
  simp [normalize, hx]

/-- Matrix list in multiplication order corresponding to the state
recursion `H 0` first, `H 1` second, and so on. -/
def factors (H : Fin m → Matrix ι ι ℂ) := (List.ofFn H).reverse

omit [Fintype ι] [DecidableEq ι] in
theorem factors_sum (H : Fin m → Matrix ι ι ℂ) :
    (factors H).sum = ∑ i, H i := by rw [factors, List.sum_reverse, List.sum_ofFn]

omit [Fintype ι] [DecidableEq ι] in
theorem printed_order (H : Fin m → Matrix ι ι ℂ) :
    factors (fun i => H i.rev) = List.ofFn H := by
  unfold factors
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    apply congrArg H
    apply Fin.ext
    simp only [Fin.rev, List.length_ofFn]
    simp only [List.length_ofFn] at hj
    omega

variable [NeZero m]

private theorem round_prefix (H : Fin m → Matrix ι ι ℂ) (τ : ℝ) {ψ : State ι}
    (hψ : ‖ψ‖ = 1) (r j : ℕ) (hj : j ≤ m) :
    trotterSeq H τ ψ (r*m+j) =
      normalize (act (suzukiExponentialWord ((List.ofFn H).take j).reverse (-τ))
        (trotterSeq H τ ψ (r*m))) := by
  induction j with
  | zero =>
    simpa only [Nat.add_zero, List.take_zero, List.reverse_nil,
      suzukiExponentialWord, List.map_nil, List.prod_nil, act_one] using
        (normalize_unit (trotterSeq_norm_eq_one H τ hψ (r*m))).symm
  | succ j ih =>
    have hlt : j < m := hj
    have hl : j < (List.ofFn H).length := by simpa
    have ht : trotterFactor H (r*m + j) = H ⟨j,hlt⟩ := by
      refine congrArg H (Fin.ext ?_)
      change (r*m+j) % m = j
      rw [Nat.mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [← Nat.add_assoc, trotterSeq, ht, ih hlt.le, List.take_succ_eq_append_getElem hl,
      List.getElem_ofFn, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, suzukiExponentialWord,
      List.map_cons, List.prod_cons, act_mul, imaginaryStep, nested]

/-- The normalized state at the end of any number of full rounds is
exactly the normalized action of the corresponding matrix power. -/
theorem rounds (H : Fin m → Matrix ι ι ℂ) (τ : ℝ) {ψ : State ι}
    (hψ : ‖ψ‖ = 1) (r : ℕ) :
    trotterSeq H τ ψ (r*m) =
      normalize (act (suzukiExponentialWord (factors H) (-τ) ^ r) ψ) := by
  induction r with
  | zero => rw [Nat.zero_mul, trotterSeq, pow_zero, act_one, normalize_unit hψ]
  | succ r ih =>
    rw [Nat.succ_mul, round_prefix H τ hψ r m le_rfl,
      List.take_of_length_le (by simp : (List.ofFn H).length ≤ m), ih, nested,
      pow_succ', act_mul, factors]

/-- Chronological term action uses the reversed list in the exact
product from the unnormalized error estimate. -/
theorem chronological (H : Fin m → Matrix ι ι ℂ) (β : ℝ) {ψ : State ι}
    (hψ : ‖ψ‖ = 1) (n : ℕ) :
    trotterSeq H (β/n) ψ (n*m) =
      normalize (act (product (factors H) β n) ψ) :=
  rounds H (β/n) hψ n

/-- In the matrix order printed in Eq. (23), index the terms of the
state recursion from right to left. -/
theorem printed (H : Fin m → Matrix ι ι ℂ) (β : ℝ) {ψ : State ι}
    (hψ : ‖ψ‖ = 1) (n : ℕ) :
    trotterSeq (fun i => H i.rev) (β/n) ψ (n*m) =
      normalize (act (product (List.ofFn H) β n) ψ) := by
  rw [chronological _ _ hψ, printed_order]

end NormalizedProduct

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
