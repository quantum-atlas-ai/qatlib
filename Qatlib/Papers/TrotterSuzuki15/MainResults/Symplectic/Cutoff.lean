/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Threshold
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two precise occupation hypotheses for general symplectic combinations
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

/-- The same recursive word has the advertised physical form
and is accurate on every orbit meeting the explicit tail budget. -/
def AtCutoff (vs : List (Pair M → ℝ)) (k n : ℕ) (C t ε : ℝ)
    (w : List (Gate (Hilbert M))) :=
  Schedule vs k C (allowance n) t (ε/2) w ∧
  ∀ U, Solves (terms vs).sum U → ∀ z,
    LowOrbit U z n t (ε/(4*segments vs k C (allowance n) t (ε/2))) →
    ‖U t z - product w z‖ ≤ ε

variable {vs : List (Pair M → ℝ)} {n k : ℕ} {C A t ε : ℝ}

/-- The polynomial count from page 4 with an explicit universal
coefficient, the cost of one rounded block, and a quantitative
interpretation of the trajectory cutoff assumption. -/
theorem at_cutoff (hM : 0 < M) (hn : 0 < n) (hl : 0 < vs.length)
    (ha : 1 ≤ A) (hL : (vs.length:ℝ) ≤ A*(M:ℝ)^2)
    (hc : 1 ≤ C) (hv : Bounded vs C) (ht : 0 < t) (he : 0 < ε)
    (hr : ε ≤ (n:ℝ)*t) (k : ℕ) :
    ∃ w, AtCutoff vs k n C t ε w ∧
      (w.length:ℝ) ≤ 1200*C^2*A^3 * Fock.shape (k+1) n ((M:ℝ)^4*t) ε +
        sourceMacroCount vs.length (k+1) := by
  have hc' := zero_lt_one.trans_le hc
  have ha' := zero_lt_one.trans_le ha
  have hy := cutoff_regime hc ht.le he hr
  obtain ⟨w,hw,hb⟩ := mode_scaling hM hl ha hL hc' hv (allowance_pos n).le
    ht (half_pos he) hy k
  refine ⟨w,⟨hw,fun _ hu _ hz => hw.cutoff hl hc' hv ht he hy hu hz⟩,hb.trans ?_⟩
  have hh := cutoff_shape (Nat.succ_pos k) hn hc
    (show 0 ≤ (M:ℝ)^4*t by positivity) he
  have hf := mul_le_mul_of_nonneg_left hh (show 0 ≤ 40*C*A^3 by positivity)
  linarith only [hf]

/-- If an orbit bound is unavailable, proximity to a low
initial vector alone suffices with a larger height allowance.
The tail norm is charged once, independently of the segment count. -/
theorem initial_cutoff (hl : 0 < vs.length) (hc : 0 < C) (hv : Bounded vs C)
    (ht : 0 < t) (he : 0 < ε) (hr : ε/2 ≤ C*(2*(n:ℝ)+3)*t) (k : ℕ) :
    let a := (2*(n:ℝ)+3)*inflation vs.length C t
    ∃ w, Schedule vs k C a t (ε/2) w ∧
      (w.length:ℝ) ≤ 10*eq5Bound (k+1) vs.length (4*C) (C*a) t (ε/2) +
        sourceMacroCount vs.length (k+1) ∧
      ∀ U, Solves (terms vs).sum U → ∀ z, NearLow n (ε/4) z → ‖U t z - product w z‖ ≤ ε := by
  obtain ⟨w,hw,hb,hv'⟩ := input_schedule hl hc hv (by positivity) ht.le (half_pos he) hr k
  refine ⟨w,hw,hb,fun U hu z hz => ?_⟩
  obtain ⟨v,hlow,hn,hd⟩ := hz
  have hm (a : Pair M) := low_height (canonical M) hlow hn a.1 a.2
  exact (perturbation _ _ (hv' U hu v hm) hd).trans (by linarith)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
