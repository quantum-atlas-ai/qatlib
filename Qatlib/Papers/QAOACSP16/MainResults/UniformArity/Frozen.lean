/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Literal
public import Qatlib.Papers.QAOACSP16.MainResults.Section.AbsoluteMoment
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The frozen polynomial in (6.13)

At each fixed input and partition the centered derivative sum is a
Walsh polynomial of degree at most the arity bound. Its mean over
frozen assignments vanishes whether the active scopes intersect or not.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPFamily PredicateFour.CSPModel PredicateFour.Typicality
open Greedy Dependence Bonami

variable {V : Type} [Fintype V] [DecidableEq V] {P : Type} [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (r : V → Bool) (j : V) (ω : Fin F.m → P) {k : ℕ}

/-- The centered function of the frozen input in (6.11)–(6.14). -/
def frozen (x : V → Bool) := Centered.delta F r x j ω

/-- A sum of the deviations of the active tables. -/
theorem frozen_eq :
    frozen F r j ω = fun x =>
      ∑ i ∈ active F.scope r j, MeanRule.deviation (F.pred i (ω i)) j x :=
  funext fun x => MeanRule.add_deviations F j r x ω

/-- The mean vanishes over frozen assignments. -/
theorem frozen_zero : uniformCube.expect (frozen F r j ω) = 0 := by
  rw [frozen_eq,Avg.collect uniformCube (active F.scope r j)
    (fun i => MeanRule.deviation (F.pred i (ω i)) j)]
  exact Finset.sum_eq_zero fun i _ =>
    (Partition.normalized _).trans (MeanRule.mean_zero _ _)

/-- Centered second moment and frozen variance agree. -/
theorem frozen_variance :
    uniformCube.variance (frozen F r j ω) = moment (frozen F r j ω) 2 := by
  rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.variance,frozen_zero]
  simp only [sub_zero,Partition.normalized,moment]

/-- All coefficients of orders above k are zero. -/
theorem frozen_degree (hw : F.BoundedArity k) (T : Finset V) (ht : k < T.card) :
    Walsh.coeff (frozen F r j ω) T = 0 := by
  rw [frozen_eq,Walsh.sum (active F.scope r j)
    (fun i => MeanRule.deviation (F.pred i (ω i)) j)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MeanRule.projection _ _ (Finset.card_pos.mp (by omega : 0 < T.card))]
  split
  · rfl
  refine Walsh.outside _ fun he => ?_
  rw [F.pred_scope] at he
  exact ht.not_ge ((Finset.card_le_card ((Finset.subset_insert _ _).trans he)).trans (hw i))

/-- Equation (6.13) for the actual active sum, without using the false
bias cancellation in (6.12). -/
theorem equation613 (hw : F.BoundedArity k) :
    Real.sqrt (uniformCube.variance (frozen F r j ω)) / 3^k ≤
      uniformCube.expect (fun x => |frozen F r j ω x|) := by
  rw [frozen_variance,Partition.normalized]
  exact Bonami.absolute (frozen_degree F r j ω hw)

/-- Uniform Parseval identity, for projection onto many different
derivative supports in a single frozen register. -/
theorem parseval (f : (V → Bool) → ℝ) :
    moment f 2 = ∑ T, Walsh.coeff f T ^ 2 := by
  have he (x : V → Bool) :
      f x ^ 2 = ∑ T, Walsh.coeff f T * (f x * charFun T x) := by
    simp_rw [mul_left_comm (Walsh.coeff f _) (f x)]
    rw [← Finset.mul_sum,Walsh.inversion,sq]
  unfold moment
  rw [funext he,← Partition.normalized,Avg.collect uniformCube Finset.univ
    (fun T x => Walsh.coeff f T * (f x * charFun T x))]
  exact Finset.sum_congr rfl fun T _ => by
    rw [Avg.mul,Partition.normalized,sq]
    rfl

end Qatlib.Papers.QAOACSP16.MainResults.Arity
