/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Convergence
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation at the order of the actual five-part recursion
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The defect on the true state is bounded by one copy of the tail
per prefix. The lower-degree terms cancel by the coefficient
identities for the very same product word. -/
theorem Profile.defect_le {hs : List (Matrix I I ℂ)} {v : Space I} {t : ℝ} {b : ℕ → ℝ}
    (h : Profile hs v t b) (hb : ∀ j, 0 ≤ b j)
    (xs : List (Matrix I I ℂ)) (hn : 0 < xs.length)
    (hxs : ∀ X ∈ xs, Letter hs X) (hskew : ∀ X ∈ xs, Xᴴ = -X)
    {q : ℕ} (hq : 0 < q)
    (hc : ∀ n ≤ q, suzukiSeries xs n = ((n.factorial:ℝ)⁻¹) • hs.sum^n)
    {s u d : ℝ} (hs' : s ∈ Icc 0 t) (hu : u ∈ Icc 0 d)
    (hf : Summable fun i : ℕ => rate xs.length d b (q+i)) :
    ‖onState (orbit hs.sum v s) (pfLeftGenerator xs u - hs.sum)‖ ≤
      xs.length * series q xs.length d b := by
  have e := sub_eq_zero.mp (pf_defect_prefix_polynomial_zero xs hs.sum q hq hc u)
  have he : pfLeftGenerator xs u - hs.sum =
      ∑ j : Fin xs.length, (pfConjWord (xs.take j.val) (xs.getD j.val 0) u -
        pfConjTrunc (xs.take j.val) (xs.getD j.val 0) q u) := by
    rw [pfLeftGenerator_prefix_sum,← e,← Finset.sum_sub_distrib]
  rw [he,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin xs.length, series q xs.length d b := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hm : xs.getD j.val 0 ∈ xs := by
        rw [List.getD_eq_getElem _ _ j.isLt]
        exact List.getElem_mem _
      exact h.prefix_le hb hn _ (by simp [List.length_take]) (hxs _ hm)
        (fun Y hy => hxs Y (List.mem_of_mem_take hy))
        (fun Y hy => hskew Y (List.mem_of_mem_take hy)) q hs' hu hf
    _ = _ := by simp [nsmul_eq_mul]

/-- The exact β maximum and the actual five-block recursive order
supply every hypothesis of the general defect estimate. -/
theorem recursive_defect (hs : List (Matrix I I ℂ)) (v : Space I) (k : ℕ)
    (hl : 0 < hs.length) (hskew : ∀ X ∈ hs, Xᴴ = -X)
    {s t u d : ℝ} (hs' : s ∈ Icc 0 t) (hu : u ∈ Icc 0 d) :
    ‖onState (orbit hs.sum v s)
      (pfLeftGenerator (recursiveSuzukiGenerators hs k) u - hs.sum)‖ ≤
      ((2*hs.length*5^k : ℕ):ℝ) * series (2*(k+1)) (2*hs.length*5^k) d (beta hs v t) := by
  have hn := (recursive_suzuki_length_and_mass I hs k).1
  rw [← hn]
  exact (beta_profile hs v t).defect_le (beta_nn hs v t) _ (by rw [hn]; positivity)
    (letters hs k) (recursiveSuzukiGenerators_antiHermitian hs k hskew)
    (by positivity) (recursive_suzuki_all_even_order_coefficients I hs k)
    hs' hu (rate_summable hs v t hskew _ (by positivity) (hu.1.trans hu.2))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
