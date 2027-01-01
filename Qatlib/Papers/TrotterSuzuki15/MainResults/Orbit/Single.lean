/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Taylor error for one supplied physical pulse

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Taylor's formula on the completion only requires the successive
derivatives at the starting algebraic vector. -/
theorem pulse_error (hU : Generated X U) (v : D) (n : ℕ) (ht : 0 ≤ t) :
    ‖U t v - polynomial (letter X) n t v‖ ≤ ‖(X^n) v‖ * Trajectory.weight t n := by
  let f := fun (j : ℕ) (s : ℝ) => U s ((X^j) v)
  have hd (j : ℕ) (s : ℝ) : HasDerivAt (f j) (f (j+1) s) s := by
    unfold f
    rw [pow_succ']
    exact velocity hU _ s
  have hr := vector_taylor f hd n ht (norm_nonneg ((X^n) v)) (by
    intro s _
    simp only [f, LinearIsometryEquiv.norm_map, Completion.norm_coe, le_refl])
  rw [Fin.sum_univ_eq_sum_range (fun j => Trajectory.weight t j • f j 0)] at hr
  simpa only [f,polynomial,letter,hU.zero,LinearMap.smul_apply,
    Completion.coe_smul,smul_smul,Trajectory.weight,div_eq_mul_inv,pow_zero,Module.End.one_apply]
    using! hr

/-- A convenient bound which does not charge the factorial saving. -/
theorem pulse_bound (hU : Generated X U) (v : D) (n : ℕ) (ht : 0 ≤ t)
    (hc : ‖(X^n) v‖ ≤ C) :
    ‖U t v - polynomial (letter X) n t v‖ ≤ C * t^n := by
  have hp : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  apply (pulse_error hU v n ht).trans
  exact mul_le_mul hc (div_le_self (by positivity) hp) (Trajectory.weight_nn ht n)
    ((norm_nonneg _).trans hc)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
