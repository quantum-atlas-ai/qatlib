/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.RepeatedTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the paper's initial-state repetition test on an odd trajectory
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


/-- A physical instance of all scalar success tests followed
by a failed simulation at the same block count. The failure
also exhibits a noninitial exact input on which the geometric
bound is exceeded. -/
def Instance (q k n r : ℕ) (c t ε η : ℝ) (U : ℝ → Gate (Hilbert 1)) (z : Hilbert 1) :=
  0 < r ∧ Charged q k n r (calibration k c) t ε ∧ Passes q k n r c t ε U z ∧
  η < ‖U t z - product (word q k r t) z‖ ∧
  (r:ℝ)*localError q k U (t/r) z < ‖U t z - product (word q k r t) z‖ ∧
  ∃ j : ℕ, 0 < j ∧ j < r ∧
    majorant q k n c (t/r) < localError q k U (t/r) (U (j*(t/r)) z)

/-- The explicit r-fold initial error and scalar-series tests
can both hold but the actual list can miss a fixed accuracy by
a positive amount. This occurs at every fixed order on a single
odd realization per order, even at arbitrary positive monotone
trajectory tolerances. -/
theorem failed_test (hq : 2 < q) (ho : Odd q) (k : ℕ) :
    ∃ U, Solves (generators q).sum U ∧
      ∃ (m : ℕ) (t η : ℝ), 0 < t ∧ 0 < η ∧
      ∀ c : ℝ, 1 < c → ∀ ρ : ℝ → ℝ, MonotoneOn ρ (Ioi 0) →
        (∀ x : ℝ, 0 < x → 0 < ρ x) → ∀ (E : ℝ), 0 < E → ∀ N : ℕ,
      ∃ (n : ℕ) (ε : ℝ), N ≤ n ∧ 1 ≤ n ∧ 0 < ε ∧ ε ≤ E ∧ ε < η ∧
        1 ≤ (n:ℝ)*t/ε ∧
        let z := inclusion 1 (mode m)
        let r := subdivisions q k (calibration k c) (width n) t ε
        LowOrbit U z n t (ρ ε) ∧ Instance q k n r c t ε η U z := by
  obtain ⟨U,hu,m,t,η,ht,hη,hf⟩ := recurring hq ho k
  refine ⟨U,hu,m,t,η,ht,hη,fun c hc ρ hρ hp E hE N => ?_⟩
  obtain ⟨L,hL⟩ := passes hq.le k m hc
  have hC := (calibrated k hc).1
  obtain ⟨n,ε,hn,h₁,he,hb,hl,hz,hh⟩ := hf.scheme hu hq.le ht hη hC hρ hp
    (lt_min hE (lt_min ht (by norm_num : (0:ℝ) < 2))) (max N L)
  have hε := hb.trans (min_le_right _ _)
  have hr := subdivisions_pos q k (calibration k c) (width n) t ε
  have ha := hL n ((le_max_right _ _).trans hn) h₁ t ε he
    (hε.trans (min_le_left _ _)) (hε.trans (min_le_right _ _)) _ hr
    (demand_le _ _ _ _ _ _) U hu
  have hm : 1 ≤ (n:ℝ)*t/ε := by
    rw [le_div_iff₀ he,one_mul]
    exact (hε.trans (min_le_left _ _)).trans
      (le_mul_of_one_le_left ht.le (by exact_mod_cast h₁))
  exact ⟨n,ε,(le_max_left _ _).trans hn,h₁,he,hb.trans (min_le_left _ _),hl,hm,hz,hr,
    charged hq.le hC h₁ ht he k,ha,hh,ha.violation hu hr (hl.trans hh)⟩

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
