/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All three coefficients of the normalized tridiagonal matrix

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Layers

variable {n k : ℕ} {v w : JohnsonVertex n k} {i j : Fin (k+1)}

/-- Number of neighbors in the next distance layer. -/
theorem forward (i j : Fin (k+1)) (h : i.val + 1 = j.val) (n : ℕ) :
    entries n k i j = ((k:ℝ)-i.val)*(n-k-(i.val:ℝ)) := by
  simp [entries,h,show i.val-1 ≠ j.val by omega,show i.val ≠ j.val by omega]

/-- Number of neighbors in the preceding layer. -/
theorem backward (i j : Fin (k+1)) (h : i.val + 1 = j.val) (n : ℕ) :
    entries n k j i = (j.val:ℝ)^2 := by
  simp [entries,show j.val-1 = i.val by omega,show j.val ≠ i.val by omega,
    show j.val+1 ≠ i.val by omega]

/-- Same-layer entries are unchanged by normalization, including at zero. -/
theorem diagonal (hn : 2*k ≤ n) (w : JohnsonVertex n k) (i : Fin (k+1)) :
    coeff w i i = i.val*((n:ℝ)-2*i.val) := by
  have hp := positive hn w i
  rw [coeff,mul_div_cancel_right₀ _ (by positivity)]
  by_cases h : i.val = 0
  · simp [entries,h]
  simp [entries,show i.val-1 ≠ i.val by omega]

/-- The product of opposite entries is invariant under the basis rescaling. -/
theorem product (hn : 2*k ≤ n) (w : JohnsonVertex n k) (i j : Fin (k+1)) :
    (coeff w i j)^2 = entries n k i j * entries n k j i := by
  have hi := positive hn w i
  have hj := positive hn w j
  rw [sq,show coeff w i j * coeff w i j = coeff w i j * coeff w j i from
    congrArg (coeff w i j * ·) (symmetric hn w i j)]
  unfold coeff
  field_simp

/-- The superdiagonal entry is the geometric mean of the two directed
counts, giving the radical in Section 3. Symmetry gives the subdiagonal. -/
theorem coupling (hn : 2*k ≤ n) (w : JohnsonVertex n k)
    (i j : Fin (k+1)) (h : i.val+1 = j.val) :
    coeff w i j = ((i.val:ℝ)+1) * Real.sqrt (((k:ℝ)-i.val)*(n-k-(i.val:ℝ))) := by
  have ha : 0 ≤ (k:ℝ)-i.val := sub_nonneg.mpr (by exact_mod_cast (by omega : i.val ≤ k))
  have hb : 0 ≤ (n:ℝ)-k-i.val := by
    have h₁ : (k:ℝ) + i.val ≤ n := by exact_mod_cast (by omega : k+i.val ≤ n)
    linarith
  have hp : 0 ≤ coeff w i j := by
    rw [coeff,forward i j h]
    positivity
  apply (sq_eq_sq₀ hp (by positivity)).mp
  rw [product hn,forward i j h,backward i j h,mul_pow,Real.sq_sqrt (mul_nonneg ha hb),
    ← h,Nat.cast_add,Nat.cast_one,mul_comm]

/-- Nonconsecutive layers have no direct edge. -/
theorem far (w : JohnsonVertex n k) (i j : Fin (k+1))
    (h : i.val+1 < j.val ∨ j.val+1 < i.val) : coeff w i j = 0 := by
  simp [coeff,entries,show i.val-1 ≠ j.val by omega,show i.val ≠ j.val by omega,
    show i.val+1 ≠ j.val by omega]

end Layers

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
