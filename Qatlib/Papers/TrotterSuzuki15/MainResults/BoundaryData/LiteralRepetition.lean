/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.FailedTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The literal repetition test fails on the very same physical product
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


/-- The real, full-space pulse word is exactly iteration of
the single block at t/r. -/
theorem iteration (q k r : ℕ) (t : ℝ) (z : Hilbert 1) :
    product (word q k r t) z = (product (word q k 1 (t/r)))^[r] z := by
  let h := t/r
  have hi (n : ℕ) :
      product (copies (pulses q) k n h) z = (product (word q k 1 h))^[n] z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copies_succ,product_append,Function.iterate_succ_apply',ih]
      rfl
  exact hi r

/-- Direct counterexample to using the r-fold initial-input
test as a sufficient condition. The scalar display converges,
dominates the true first-block norm and meets the r-fold budget.
The actual r-fold product violates the demanded accuracy. -/
theorem literal_repetition (hq : 2 < q) (ho : Odd q) (k : ℕ) :
    ∃ U, Solves (generators q).sum U ∧
      ∃ (m : ℕ) (t η : ℝ), 0 < t ∧ 0 < η ∧
      ∀ c : ℝ, 1 < c → ∀ E : ℝ, 0 < E → ∀ N : ℕ,
      ∃ (n r : ℕ) (ε : ℝ), N ≤ n ∧ 1 ≤ n ∧ 0 < r ∧
        0 < ε ∧ ε ≤ E ∧ ε < η ∧ 1 ≤ (n:ℝ)*t/ε ∧
        let h := t/r
        let z := inclusion 1 (mode m)
        let W := product (word q k 1 h)
        let b := anharmonicErrorBound (k+1) q c h (sourceMacroCount 2 (k+1)) n
        (∀ s ∈ Icc 0 t, tail mode (n+1) (U s z) ≤ (ε/4)^2) ∧
        Charged q k n r (calibration k c) t ε ∧
        Summable (series q k n c h) ∧
        ‖W.symm (U h z) - z‖ ≤ b ∧
        (r:ℝ)*b ≤ ε ∧ (r:ℝ)*‖W.symm (U h z) - z‖ ≤ ε ∧
        η < ‖U t z - W^[r] z‖ ∧
        ∃ j : ℕ, 0 < j ∧ j < r ∧ b < ‖U h (U (j*h) z) - W (U (j*h) z)‖ := by
  obtain ⟨U,hu,m,t,η,ht,hη,h⟩ := failed_test hq ho k
  refine ⟨U,hu,m,t,η,ht,hη,fun c hc E hE N => ?_⟩
  obtain ⟨n,ε,hn,h₁,he,hb,hl,hm,hz,hr,hw,⟨hs,h₄,h₅,h₆⟩,hx,_,h₇⟩ :=
    h c hc (fun x => x/4) (fun _ _ _ _ hxy => by dsimp only;linarith)
      (fun _ hy => by positivity) E hE N
  rw [inverse_error] at h₄ h₆
  rw [iteration] at hx
  exact ⟨n,_,ε,hn,h₁,hr,he,hb,hl,hm,
    (orbit_iff (number_mode m).norm.le (by positivity)).mp hz,hw,hs,h₄,h₅,h₆,hx,h₇⟩

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
