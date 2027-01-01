/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Boundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A total error estimate with no projected propagation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


/-- The complete accumulated product error before choosing r.
The pre-factor and the small dimensionless step are displayed
separately. -/
def localBudget (q k r : ℕ) (C s t : ℝ) :=
  C*t*s^(2*q) * ((t/r)*s^(q-2))^(2*(k+1))

/-- Exact conversion between r local bounds and the compact
total budget. -/
theorem budget_identity (hr : 0 < r) (q k : ℕ) (C s t : ℝ) :
    (r:ℝ)*(C*(t/r)^(2*(k+1)+1)*s^(2*q+2*(k+1)*(q-2))) = localBudget q k r C s t := by
  unfold localBudget
  rw [pow_add s,mul_pow (t/r),← pow_mul,Nat.mul_comm (q-2),pow_succ]
  calc
    _ = C*((r:ℝ)*(t/r))*s^(2*q)*((t/r)^(2*(k+1))*s^(2*(k+1)*(q-2))) := by ring
    _ = _ := by rw [show (r:ℝ)*(t/r) = t by field_simp]

/-- Uniform global error at each fixed order. All state,
time, level and precision dependence is outside the constant.
The tail hypothesis concerns only actual segment starts. -/
def Valid (q k : ℕ) (C : ℝ) :=
  ∀ (s t : ℝ) (m r : ℕ), 1 ≤ s → (m:ℝ) ≤ s^4 → 0 < r → Short q s (t/r) →
    ∀ U, Solves (generators q).sum U → ∀ z δ, TailBudget U z m r t δ →
      ‖U t z - product (word q k r t) z‖ ≤ localBudget q k r C s t + 2*δ

/-- The unprojected recursive word has the finite-order error
estimate on the physical infinite-dimensional Hilbert space.
No commutator series or total-domain invariance is assumed. -/
theorem global_bound (hq : 2 ≤ q) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Valid q k C := by
  obtain ⟨C,hC,hl⟩ := word_local hq k
  refine ⟨C,hC,?_⟩
  rintro s t m r hs hm hr hd U hu z δ ⟨e,he,hb⟩
  let W := C*(t/r)^(2*(k+1)+1)*s^(2*q+2*(k+1)*(q-2))
  have hh (j : ℕ) (hj : j < r) :
      ‖U (t/r) (U (j*(t/r)) z) - product (word q k 1 (t/r)) (U (j*(t/r)) z)‖ ≤
        W + 2*e j := by
    obtain ⟨v,hv,hn,ht⟩ := hb j hj
    exact perturbation _ _ (hl s hs _ hd m hm v hv hn U hu) ht
  refine (accumulate_errors hu hr _ hh).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum]
  unfold W
  rw [budget_identity hr]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num)) _

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
