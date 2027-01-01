/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Repetition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One witness distinguishes three repetition hypotheses
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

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
open BoundaryData BoundaryData.Obstruction
variable {r : ℕ} {η c : ℝ}

namespace Repetition
open EvenCore.Population

/-- The counterexample with a uniform occupation-tail assumption
passes the initial-state and scalar tests but violates both of
the stronger sufficient hypotheses. Neither stronger implication
is contradicted. The targets here are odd Schwartz realizations. -/
theorem scopes (hq : 2 < q) (ho : Odd q) (k : ℕ) :
    ∃ U, Solves (generators q).sum U ∧
      ∃ (m : ℕ) (t η : ℝ), 0 < t ∧ 0 < η ∧
      ∀ c : ℝ, 1 < c → ∀ E : ℝ, 0 < E → ∀ N : ℕ,
      ∃ (n r : ℕ) (ε : ℝ), N ≤ n ∧ 1 ≤ n ∧ 0 < r ∧
        0 < ε ∧ ε ≤ E ∧ ε < η ∧
        let h := t/r
        let z := inclusion 1 (mode m)
        (∀ s ∈ Icc 0 t, tail mode (n+1) (U s z) ≤ (ε/4)^2) ∧
        Charged q k n r (calibration k c) t ε ∧ Passes q k n r c t ε U z ∧
        η < ‖U t z - product (word q k r t) z‖ ∧
        (r:ℝ)*localError q k U h z ≤ ε ∧
        (∃ j : ℕ, 0 < j ∧ j < r ∧ ε < (r:ℝ)*localError q k U h (U (j*h) z)) ∧
        ε < (r:ℝ)*deviation q k U h := by
  obtain ⟨U,hu,m,t,η,ht,hη,h⟩ := failed_test hq ho k
  refine ⟨U,hu,m,t,η,ht,hη,fun c hc E hE N => ?_⟩
  obtain ⟨n,ε,hn,h₁,he,hb,hl,_,hz,hw⟩ :=
    h c hc (fun x => x/4) (fun _ _ _ _ hxy => by dsimp only;linarith)
      (fun _ hy => by positivity) E hE N
  have hm := (number_mode m).norm.le
  exact ⟨n,_,ε,hn,h₁,hw.1,he,hb,hl,(orbit_iff hm (by positivity)).mp hz,
    hw.2.1,hw.2.2.1,hw.2.2.2.1,separates hu hm hl hw⟩

end Repetition

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
