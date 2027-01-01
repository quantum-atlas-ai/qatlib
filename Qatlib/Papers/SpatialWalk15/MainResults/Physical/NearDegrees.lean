/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HarmonicTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite anti-concentration estimate for pairs of sites

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Expected squared length of the harmonic sum at the random
degree difference. -/
theorem FrequencyTest.kernel_mean (h : FrequencyTest (Fintype.card V) m p t)
    {i j : V} (hij : i ≠ j) :
    mean p (fun G => kernel m t (valence G i-valence G j)) ≤ 5*(m:ℝ) := by
  simp_rw [kernel_sum,mean_sum]
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  refine (Finset.sum_le_sum fun k hk => ?_).trans (le_of_eq
    (show (∑ _ ∈ Finset.range m, (5:ℝ)) = 5*(m:ℝ) by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]))
  refine (Finset.sum_le_sum fun r hr =>
    h.term hij (Finset.mem_range.mp hk) (Finset.mem_range.mp hr)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq_of_mem _ k (fun _ => (1:ℝ)) hk,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hm]
  norm_num

/-- For two distinct fixed vertices, the probability that their
degrees fall within b of one another is at most 20/m. -/
theorem FrequencyTest.near (h : FrequencyTest (Fintype.card V) m p t)
    {i j : V} (hij : i ≠ j) (hb : (m:ℝ)*t*b ≤ 1/2) :
    chance p {G : SimpleGraph V | |valence G i-valence G j| ≤ b} ≤ 20/(m:ℝ) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast h.1
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (m:ℝ)^2/4 by positivity)
  refine (markov p _ (fun G => kernel m t (valence G i-valence G j))
    (fun G => kernel_nonneg _ _ _) (fun _ he => kernel_large m h.2.1.le he hb)).trans ?_
  refine (h.kernel_mean hij).trans_eq ?_
  field_simp
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
