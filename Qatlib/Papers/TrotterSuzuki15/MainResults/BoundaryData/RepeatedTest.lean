/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.InitialState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Repeated initial-state and geometric tests at the claimed pulse charge
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Obstruction
open Population
variable {α β D E η δ : ℝ} {r : ℕ}


variable {c : ℝ}

/-- Exactly the two scalar tests used for the repeated word.
The geometric series converges and bounds the actual local
error on the initial state. Both r-fold quantities meet ε. -/
def Passes (q k n r : ℕ) (c t ε : ℝ) (U : ℝ → Gate (Hilbert 1)) (z : Hilbert 1) :=
  let h := t/r
  let b := majorant q k n c h
  Summable (series q k n c h) ∧ localError q k U h z ≤ b ∧
    (r:ℝ)*b ≤ ε ∧ (r:ℝ)*localError q k U h z ≤ ε

/-- Every sufficiently large cutoff yields both scalar
success criteria on the fixed input, for all small enough
precisions and all counts above the real demand. -/
theorem passes (hq : 2 ≤ q) (k m : ℕ) (hc : 1 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n → ∀ (t ε : ℝ), 0 < ε → ε ≤ t → ε ≤ 2 →
      ∀ r : ℕ, 0 < r → demand q k (calibration k c) (width n) t ε ≤ (r:ℝ) →
      ∀ U, Solves (generators q).sum U → Passes q k n r c t ε U (inclusion 1 (mode m)) := by
  obtain ⟨N,hN⟩ := initial_dominated hq k m hc
  refine ⟨N,fun n hn h₁ t ε he ht he₂ r hr hd U hu => ?_⟩
  have hw := width_ge (a := n) (by exact_mod_cast h₁)
  have hs := step_short (calibrated k hc).1 hw (he.le.trans ht) he he₂ hr hd
  obtain ⟨ha,hb,hd'⟩ := scalar_budget hq hc h₁ he ht hr hd
  have hi := (hN n hn _ hs U hu).trans hb
  exact ⟨ha,hi,hd',(mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg r)).trans hd'⟩

/-- Even a successful r-fold test on the initial state and
a convergent small series can miss the global error and a
shifted local error on the very same exact trajectory. -/
theorem Passes.violation (hu : Solves (generators q).sum U)
    (hr : 0 < r) (h : Passes q k n r c t ε U z)
    (hh : ε < ‖U t z - product (word q k r t) z‖) :
    (r:ℝ)*localError q k U (t/r) z < ‖U t z - product (word q k r t) z‖ ∧
      ∃ j : ℕ, 0 < j ∧ j < r ∧
        majorant q k n c (t/r) < localError q k U (t/r) (U (j*(t/r)) z) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := h
  obtain ⟨j,hj,hv⟩ := missed_input hu hr (h₂.trans_lt hh)
  refine ⟨h₃.trans_lt hh,j,?_,hj,hv⟩
  by_contra! hl
  have he : j = 0 := by omega
  rw [he,Nat.cast_zero,zero_mul,hu.1] at hv
  exact h₁.not_gt hv

/-- Pulse count and the (17) bound for the prescribed word.
This condition never compares a surrogate list with a
different physical implementation. -/
def Charged (q k n r : ℕ) (C t ε : ℝ) :=
  let w := word q k r t
  w.length = r*(4*5^k) ∧ (∀ G ∈ w, Allowed (generators q) G) ∧
    (w.length:ℝ) ≤ coefficient k C*eq17Bound (k+1) q n t ε + 4*5^k

/-- The prescribed count meets this charge for all positive
cutoffs, times and accuracies. -/
theorem charged (hq : 2 ≤ q) (hC : 0 < C) (hn : 1 ≤ n)
    (ht : 0 < t) (he : 0 < ε) (k : ℕ) :
    Charged q k n (subdivisions q k C (width n) t ε) C t ε :=
  ⟨word_length _ _ _ _,word_allowed _ _ _ _,(rounded_count k hq hC hn ht.le he).2⟩

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
