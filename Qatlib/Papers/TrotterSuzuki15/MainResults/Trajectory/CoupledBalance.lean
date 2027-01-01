/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.PrintedOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The coupled scalar objective and the corrected dependence on mode count
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open SourceTermCount

/-- The exact effective time in the displayed coupled bound.
Keeping this factor inside the root gives M⁴ inside the logarithm. -/
theorem coupled_factor (p : ℕ) {M m t ε : ℝ}
    (hM : 0 < M) (hm : 0 ≤ m) (ht : 0 < t) (hε : 0 < ε) :
    eq5Bound p (M^2) 1 m t ε = M^4*t * orderFactor p (m*(M^4*t)/ε) := by
  rw [← shape_eq p hm (by positivity) hε,eq5Bound,Fock.shape,sq_rpow_eq_fourth_rpow hM.le,
    Real.div_rpow hm hε.le,Real.mul_rpow (by positivity : 0 ≤ M^4) ht.le]
  ring

/-- Positive integer order obtained by rounding the actual minimizer
of the coupled scalar bound. The source ledger remains available. -/
def coupledOrder (M m t ε : ℝ) := qhoOptimalOrder m (M^4*t) ε

/-- A uniform corrected exponential estimate for the coupled count
with one explicit macro of overhead. -/
theorem coupled_rounded {M m t ε : ℝ} (hM : 0 < M) (hm : 0 ≤ m) (ht : 0 < t)
    (hε : 0 < ε) (hR : 1 ≤ m*(M^4*t)/ε) :
    let p := coupledOrder M m t ε
    sourceNumTerms p (M^2) 1 m t ε ≤
      250 * M^4*t * Real.exp (2*Real.sqrt (Real.log (m*(M^4*t)/ε) * Real.log 5)) +
        sourceMacroCount (M^2) p := by
  let p := coupledOrder M m t ε
  have hp : 0 < p := by unfold p coupledOrder qhoOptimalOrder; omega
  have hu : orderFactor p (m*(M^4*t)/ε) ≤
      25 * Real.exp (2 * Real.sqrt (Real.log (m*(M^4*t)/ε) * Real.log 5)) := integer_upper hR
  have h := cost_rounded hp (L := M^2) (B := 1) (by positivity) (by norm_num) hm ht.le hε
  rw [coupled_factor p hM hm ht hε] at h
  refine h.trans (add_le_add_left ?_ _)
  calc
    _ ≤ 10 * (M^4*t * (25*Real.exp (2*Real.sqrt (Real.log (m*(M^4*t)/ε) * Real.log 5)))) := by
      gcongr
    _ = _ := by ring

/-- The coefficient-one exponential does not bound the stated
coupled ledger at any order. Even the single-mode specialization
M=t=ε=1 supplies arbitrarily large violations as m grows. -/
theorem coupled_factor_fails (C : ℝ) :
    ∀ᶠ m : ℝ in Filter.atTop, ∀ p : ℕ, 0 < p →
      C * Real.exp (Real.sqrt (Real.log m)) < sourceNumTerms p (1^2) 1 m 1 1 := by
  filter_upwards [factor_obstruction C,Filter.eventually_ge_atTop 1] with m hm hm' p hp
  have h := Fock.count_lower hp (L := (1:ℝ)^2) (B := 1) (y := m) (t := 1) (ε := 1)
    (by norm_num) (by norm_num)
  rw [coupled_factor p (by norm_num) (by linarith) (by norm_num) (by norm_num)] at h
  simp only [one_pow,mul_one,one_mul,div_one] at h ⊢
  have hm0 : 0 < m := by linarith
  have hn : 0 ≤ orderFactor p m := by unfold orderFactor; positivity
  exact (hm p hp).trans_le ((le_mul_of_one_le_left hn (by norm_num : (1:ℝ) ≤ 10)).trans h)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
