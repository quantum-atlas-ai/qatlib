/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Expansion
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Cancellation
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Subdivision
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.SeriesCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full state error of a repeated unbounded-generator Suzuki word
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

variable {hs : List (Flow D)} {V : Submodule ℝ (Operator D)}
  {X : Flow D} {v : D} {u d t : ℝ} {b : ℕ → ℝ}

/-- Sum the remainders in the left generator of a block. Its
lower-order polynomial has already been identified algebraically. -/
theorem Regular.left_bound (h : Regular hs V)
    (xs : List (Flow D)) (hx : ∀ g ∈ xs, Fraction hs g) (hn : 0 < xs.length)
    (hc : Controlled hs xs.length d) (hu : u ∈ Icc 0 d)
    (hm : Measured hs v b) (hb : ∀ j, 0 ≤ b j) (q : ℕ)
    (hsu : Summable fun i => rate xs.length d b (q+i)) :
    ‖(left xs u - partialGenerator (xs.map Flow.gen) q u) v‖ ≤
      xs.length * series q xs.length d b := by
  rw [left_sum,partialGenerator,List.length_map,LinearMap.sub_apply,LinearMap.sum_apply,
    LinearMap.sum_apply,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _j ∈ Finset.range xs.length, series q xs.length d b) ?_ ?_
  · refine Finset.sum_le_sum fun j hj => ?_
    have hlt := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hlt),
      List.getElem_map,← List.map_take]
    exact h.prefix_bound hc hn hu _ (fun g hg => hx g (List.mem_of_mem_take hg))
      (by simp) (hx _ (List.getElem_mem _)) hm hb q hsu
  · simp [nsmul_eq_mul]

/-- For the true order-2(k+1) physical block, only the stated
trajectory profile and the convergent source tail affect the bound. -/
theorem Regular.defect (h : Regular hs V) (hX : X.gen = (hs.map Flow.gen).sum)
    (k : ℕ) (hl : 0 < hs.length)
    (hc : Controlled hs (2*hs.length*5^k) d) (hu : u ∈ Icc 0 d)
    (hm : Measured hs v b) (hb : ∀ j, 0 ≤ b j)
    (hsu : Summable fun i => rate (2*hs.length*5^k) d b (2*(k+1)+i)) :
    ‖(left (block hs k) u - X.gen) v‖ ≤
      ((2*hs.length*5^k:ℕ):ℝ) * series (2*(k+1)) (2*hs.length*5^k) d b := by
  rw [hX,← cancellation hs k u,← block_length]
  rw [← block_length] at hc hsu
  exact h.left_bound _ (block_fraction hs k) (by rw [block_length]; positivity)
    hc hu hm hb _ hsu

/-- The budget of Eq. (4) controls the error of the r physical
blocks on the specified input vector. The exact orbit supplies
the shifted states at which the defect is measured. -/
theorem Regular.state_error (h : Regular hs V) (hX : X.gen = (hs.map Flow.gen).sum)
    (k : ℕ) (hl : 0 < hs.length) {r : ℕ} (ht : 0 ≤ t) (hr : 0 < r)
    (hc : Controlled hs (2*hs.length*5^k) (t/r))
    (hm : ∀ a ∈ Icc 0 t, Measured hs (X.act a v) b) (hb : ∀ j, 0 ≤ b j)
    (hsu : Summable fun i => rate (2*hs.length*5^k) (t/r) b (2*(k+1)+i)) :
    ‖X.act t v - run (repeatBlock (block hs k) r) (t/r) v‖ ≤
      budget (2*(k+1)) (2*hs.length*5^k) r t b := by
  rw [norm_sub_rev]
  refine le_trans ?_ (series_cost _ _ r ht hb)
  exact segmented _ X v ht hr fun a ha _ hu =>
    h.defect hX k hl hc hu (hm a ha) hb hsu

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
