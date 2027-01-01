/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Subdivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Charging the actual subdivision and the discarded norms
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


variable {C : ℝ}

/-- The actual number of blocks keeps the accumulated error
of the finite-order approximation within half the precision. -/
theorem product_charge (hC : 0 < C) (hs : 1 ≤ s) (ht : 0 ≤ t)
    (he : 0 < ε) (hr : 0 < r) (hd : demand q k C s t ε ≤ (r:ℝ)) :
    localBudget q k r C s t ≤ ε/2 := by
  let a := 2*(C+1)*t*s^(2*q)/ε
  let d := (t/r)*s^(q-2)
  have hs₀ := zero_le_one.trans hs
  have ha : 0 ≤ a := by unfold a; positivity
  have hd₀ : 0 ≤ d := by unfold d; positivity
  have hu : d * orderRoot k a ≤ 1 := by
    unfold d
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact hd
  have hp : (d*orderRoot k a)^(2*(k+1)) ≤ 1 := pow_le_one₀ (mul_nonneg hd₀ (show 0 ≤ orderRoot k a by unfold orderRoot; positivity))
    hu
  rw [mul_pow,root_power k ha] at hp
  unfold a at hp
  rw [← mul_div_assoc,div_le_iff₀ he,one_mul] at hp
  unfold localBudget
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  change C*t*s^(2*q)*d^(2*(k+1))*2 ≤ ε
  calc
    _ = d^(2*(k+1))*(2*C*t*s^(2*q)) := by ring
    _ ≤ d^(2*(k+1))*(2*(C+1)*t*s^(2*q)) := by gcongr; linarith
    _ ≤ ε := hp

/-- A state of norm at most one requires no small-step
estimate at precision two or larger. -/
theorem large_precision (hz : ‖z‖ ≤ 1) (he : 2 ≤ ε) (G H : Gate (Hilbert 1)) :
    ‖G z - H z‖ ≤ ε := by
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  linarith

/-- The physical global estimate at every integer count above
the real demand. The sufficient tail budget may be distributed
arbitrarily among the actual segment starts. -/
theorem Valid.accuracy (h : Valid q k C) (hC : 0 < C)
    (hs : 1 ≤ s) (hm : (m:ℝ) ≤ s^4) (ht : 0 ≤ t) (he : 0 < ε)
    (hr : 0 < r) (hd : demand q k C s t ε ≤ (r:ℝ))
    (hu : Solves (generators q).sum U) (hz : ‖z‖ ≤ 1)
    (hb : TailBudget U z m r t (ε/4)) :
    ‖U t z - product (word q k r t) z‖ ≤ ε := by
  rcases le_total ε 2 with he'|he'
  · have hh := h s t m r hs hm hr (step_short hC hs ht he he' hr hd) U hu z _ hb
    exact hh.trans (by linarith [product_charge hC hs ht he hr hd])
  exact large_precision hz he' _ _

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
