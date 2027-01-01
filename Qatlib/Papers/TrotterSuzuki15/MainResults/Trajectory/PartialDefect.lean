/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Partial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating the controlled bracket orders from the remaining Taylor tail
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- A source-style estimate for a prefix when the bracket bound
holds only through degree n−1. Higher orders are charged exactly once
via the factorial remainder of the conjugation word. -/
theorem bounded_prefix {hs : List (Matrix I I ℂ)} {v : Space I} {t s u d B y M : ℝ}
    (hs' : s ∈ Icc 0 t) (hu : u ∈ Icc 0 d) (hz : ‖orbit hs.sum v s‖ ≤ 1)
    {N : ℕ} (hN : 0 < N) (hB : 0 ≤ B) (hy : 0 ≤ y) (hr : ratio N d B ≤ 1/2)
    {q n : ℕ} (hn : q ≤ n) (hb : ∀ j, j < n → beta hs v t j ≤ B^j*y)
    (xs : List (Matrix I I ℂ)) (hlen : xs.length ≤ N) {X : Matrix I I ℂ}
    (hx : Letter hs X) (hX : ‖X‖ ≤ M)
    (hxs : ∀ Y ∈ xs, Letter hs Y) (hM : ∀ Y ∈ xs, Yᴴ = -Y ∧ ‖Y‖ ≤ M) :
    ‖onState (orbit hs.sum v s) (pfConjWord xs X u - pfConjTrunc xs X q u)‖ ≤
      residual M N n d + (ratio N d B)^q * 2 * y := by
  rw [← sub_add_sub_cancel _ (pfConjTrunc xs X n u),map_add]
  refine (norm_add_le _ _).trans (add_le_add (measured_residual xs hlen hM hX hz n hu) ?_)
  exact (measured_partial hs' hN xs hlen hx hxs hn hu).trans
    (partial_geometric (hu.1.trans hu.2) hB hy hr hb)

/-- The full matched-order left-generator defect inherits the
two-part bound from its prefixes. -/
theorem bounded_defect {hs : List (Matrix I I ℂ)} {v : Space I} {t s u d B y M : ℝ}
    (hs' : s ∈ Icc 0 t) (hu : u ∈ Icc 0 d) (hz : ‖orbit hs.sum v s‖ ≤ 1)
    (xs : List (Matrix I I ℂ)) (hN : 0 < xs.length)
    (hxs : ∀ X ∈ xs, Letter hs X) (hM : ∀ X ∈ xs, Xᴴ = -X ∧ ‖X‖ ≤ M)
    (hB : 0 ≤ B) (hy : 0 ≤ y) (hr : ratio xs.length d B ≤ 1/2)
    {q n : ℕ} (hq : 0 < q) (hn : q ≤ n)
    (hc : ∀ j ≤ q, suzukiSeries xs j = ((j.factorial:ℝ)⁻¹) • hs.sum^j)
    (hb : ∀ j, j < n → beta hs v t j ≤ B^j*y) :
    ‖onState (orbit hs.sum v s) (pfLeftGenerator xs u - hs.sum)‖ ≤
      xs.length * (residual M xs.length n d + (ratio xs.length d B)^q * 2 * y) := by
  have e := sub_eq_zero.mp (pf_defect_prefix_polynomial_zero xs hs.sum q hq hc u)
  have he : pfLeftGenerator xs u - hs.sum =
      ∑ j : Fin xs.length, (pfConjWord (xs.take j.val) (xs.getD j.val 0) u -
        pfConjTrunc (xs.take j.val) (xs.getD j.val 0) q u) := by
    rw [pfLeftGenerator_prefix_sum,← e,← Finset.sum_sub_distrib]
  rw [he,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin xs.length, (residual M xs.length n d + (ratio xs.length d B)^q * 2*y) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hm : xs.getD j.val 0 ∈ xs := by
        rw [List.getD_eq_getElem _ _ j.isLt]
        exact List.getElem_mem _
      exact bounded_prefix hs' hu hz hN hB hy hr hn hb _ (by simp [List.length_take])
        (hxs _ hm) (hM _ hm).2 (fun Y hy => hxs Y (List.mem_of_mem_take hy))
        (fun Y hy => hM Y (List.mem_of_mem_take hy))
    _ = _ := by simp [nsmul_eq_mul,mul_add]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
