/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.PairedLower

@[expose] public section

/-!
# A thermal test of the coefficient in Corollary 2.2

All examples have the same two populations, free Hamiltonian, matched
GKSL generator and total time. Varying the two interaction matrices
precludes a uniform constant in Eq. (28). Each fixed thermal model
still admits its own inverse-pass bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Paired

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

theorem reservoir_density (i : Fin 2) : IsDensityOperator (reservoir i) :=
  Thermal.state_density (by norm_num) (by norm_num)

/-- A boundedness certificate for two-label truncations on raw operators. -/
theorem test_two {D : ℕ} (G : GKSL D) (H : Fin 2 → Thermal.Joint D)
    {B : Fin 2 → Operator 2} (hb : ∀ i, IsDensityOperator (B i))
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {X : Operator D} (hx : X.traceNorm ≤ 1) :
    (lindbladSemigroup G t X - secondComposite H B t n X).traceNorm ≤
      secondError G H B t n := by
  obtain ⟨a,ha,hf⟩ := second_bounded (H 0) (hb 0) (t / n)
  obtain ⟨b,hb',hg⟩ := second_bounded (H 1) (hb 1) (t / n)
  have h (Y : Operator D) : (secondPass H B (t/n) Y).traceNorm ≤ b * a * Y.traceNorm := by
    rw [mul_assoc]
    exact (hg _).trans (mul_le_mul_of_nonneg_left (hf Y) hb')
  refine le_induced (f := fun Y => lindbladSemigroup G t Y - secondComposite H B t n Y)
    (c := 1 + (b*a)^n) ?_ hx
  intro Y hy
  refine (triangle _ _).trans (add_le_add ((flow_le G ht Y).trans hy) ?_)
  exact (iterate_le (mul_nonneg hb' ha) h n Y).trans
    (mul_le_of_le_one_right (by positivity) hy)

theorem error_lower {a : ℝ} (ha : 3 ≤ a ^ 2) {n : ℕ} (hn : 0 < n) :
    (a ^ 2 - 3) / (32 * n) ≤
      secondError generator (pair a ((1/4)/n)) reservoir (1/4) n := by
  refine le_trans ?_ (test_two generator _ reservoir_density (by norm_num) n lowering_norm.le)
  rw [flow_lowering, secondComposite, composite a (by positivity),
    ← sub_smul, ← Complex.ofReal_sub, Matrix.traceNorm_smul,
    Complex.norm_real, Real.norm_eq_abs, lowering_norm, mul_one, abs_sub_comm]
  exact (power_lower ha hn).trans (le_abs_self _)

/-- For any proposed constant, one fixed thermal example violates the
claimed coefficient at every positive pass count. -/
theorem uniform_failure (C : ℝ) :
    ∃ a : ℝ, Thermal.Matches generator (list a) (fun _ => 3/4) ∧
      ∀ n : ℕ, 0 < n →
      C * secondBudget generator.ham generator 2 n (1/4) <
        secondError generator (pair a ((1/4)/n)) reservoir (1/4) n := by
  let b := C * secondBudget generator.ham generator 2 1 (1/4)
  let a := Real.sqrt (32 * |b| + 4)
  have ha : a ^ 2 = 32 * |b| + 4 := Real.sq_sqrt (by positivity)
  refine ⟨a,matched a,?_⟩
  intro n hn
  refine lt_of_lt_of_le ?_ (error_lower (a := a) (by linarith [abs_nonneg b]) hn)
  have hh : C * secondBudget generator.ham generator 2 n (1/4) = b/n := by
    unfold b secondBudget
    push_cast
    ring
  rw [hh, ha]
  field_simp
  linarith [le_abs_self b]

end Qatlib.Papers.RepeatedLind23.MainResults.Paired
