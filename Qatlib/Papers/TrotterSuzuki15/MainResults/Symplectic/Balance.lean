/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.ModeScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corrected integer-order optimization for the physical list
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

open SourceTermCount
variable {vs : List (Pair M → ℝ)} {A C m t ε : ℝ}

/-- Recursion index k for order 2(k+1), obtained by rounding
the corrected scalar optimum at the coefficient-dependent scale. -/
def depth (M : ℕ) (C m t ε : ℝ) :=
  coupledOrder M (C*m) t ε - 1

/-- The actual Suzuki order parameter p=k+1 is the chosen
positive integer, including the small-ratio boundary p=1. -/
theorem order_eq (M : ℕ) (C m t ε : ℝ) :
    depth M C m t ε + 1 = coupledOrder M (C*m) t ε := by
  unfold depth coupledOrder qhoOptimalOrder
  omega

/-- One extra block can be absorbed into the scalar factor
with an explicit coefficient proportional to the active count. -/
theorem absorb_block {R L : ℝ} (hR : 1 ≤ R) (hL : 0 ≤ L) (p : ℕ) :
    sourceMacroCount L p ≤ 2*L*orderFactor p R := by
  have hx := Real.one_le_rpow hR (by positivity : (0:ℝ) ≤ 1/(2*(p:ℝ)))
  rw [sourceMacroCount,orderFactor]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5)
    (show p-1 ≤ 2*p by omega)).trans (le_mul_of_one_le_right (by positivity) hx)

/-- The natural ratio in the scalar optimization includes the
fourth power of M and the per-summand coefficient budget. -/
theorem effective_ratio (hM : 0 < M) (he : 0 < ε) (hr : ε ≤ C*m*t) :
    1 ≤ C*m*((M:ℝ)^4*t)/ε := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [one_le_div he,show C*m*((M:ℝ)^4*t) = (M:ℝ)^4*(C*m*t) by ring]
  exact hr.trans (le_mul_of_one_le_left (he.trans_le hr).le (one_le_pow₀ hm))

/-- The actual rounded recursive schedule at the chosen integer
order. All input, coefficient and mode dependencies stay visible. -/
theorem balanced (hM : 0 < M) (hl : 0 < vs.length) (ha : 1 ≤ A)
    (hL : (vs.length:ℝ) ≤ A*(M:ℝ)^2) (hc : 0 < C) (hv : Bounded vs C)
    (hm : 0 ≤ m) (ht : 0 < t) (he : 0 < ε) (hr : ε ≤ C*m*t) :
    ∃ w, Schedule vs (depth M C m t ε) C m t ε w ∧
      (w.length:ℝ) ≤ (40*C*A^3*((M:ℝ)^4*t)+2*vs.length) *
        orderFactor (coupledOrder M (C*m) t ε) (C*m*((M:ℝ)^4*t)/ε) := by
  obtain ⟨w,hw,hb⟩ := mode_scaling hM hl ha hL hc hv hm ht he hr (depth M C m t ε)
  rw [order_eq,shape_eq _ (by positivity) (by positivity) he] at hb
  refine ⟨w,hw,hb.trans ?_⟩
  rw [add_mul,mul_assoc (40*C*A^3)]
  exact add_le_add le_rfl (absorb_block (effective_ratio hM he hr) (by positivity) _)

/-- The corrected exponential estimate holds for the very same
physical list, with its signed summand gates and its common
error guarantee on the uncut height class. -/
theorem optimized (hM : 0 < M) (hl : 0 < vs.length) (ha : 1 ≤ A)
    (hL : (vs.length:ℝ) ≤ A*(M:ℝ)^2) (hc : 0 < C) (hv : Bounded vs C)
    (hm : 0 ≤ m) (ht : 0 < t) (he : 0 < ε) (hr : ε ≤ C*m*t) :
    ∃ w, Schedule vs (depth M C m t ε) C m t ε w ∧
      (w.length:ℝ) ≤ (40*C*A^3*((M:ℝ)^4*t)+2*vs.length) *
        (25 * Real.exp (2 * Real.sqrt (Real.log (C*m*((M:ℝ)^4*t)/ε) * Real.log 5))) := by
  obtain ⟨w,hw,hb⟩ := balanced hM hl ha hL hc hv hm ht he hr
  have ha' := zero_lt_one.trans_le ha
  exact ⟨w,hw,hb.trans (mul_le_mul_of_nonneg_left
    (integer_upper (effective_ratio hM he hr)) (by positivity))⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
