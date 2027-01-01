/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Decomposition
public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Counts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Average advantage of the direct greedy comparison

This result replaces the centered sign rule of (6.9) by choosing
the bit with the higher total active score. The comparison needs
only an inspection of the two table slices. All averages below
are over finite random choices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The constant in the averaged gain, as a function of the arity bound. -/
def rate (k : ℕ) := floor k ^ 2 / 4 * (1 / (2:ℝ)^k)

/-- Explicit exponential dependence as in (6.19). -/
theorem rate_eq (k : ℕ) : rate k = 1/(64*8^k:ℝ) := by
  rw [rate,floor,show (8:ℝ) = 2^3 by norm_num,← pow_mul,Nat.mul_comm 3 k,pow_mul]
  ring

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} {k D : ℕ}
variable (ht : F.Typical) (hw : F.BoundedArity k)
variable (hb : ∀ i p z, (F.pred i p).val z = 0 ∨ (F.pred i p).val z = 1)
variable (he : ∀ i p j, j ∈ F.scope i → essential (F.pred i p) j)
include ht hw hb he

/-- Positive contribution of one greedy group averaged over the
independent clause draws and the frozen input bits. -/
theorem response_lower (r : V → Bool) (j : V) :
    floor k ^ 2 / 4 * Real.sqrt (active F.scope r j).card ≤
      uniformCube.expect (fun x =>
        F.instanceLaw.expect (fun ω => |response F r x j ω|)) := by
  refine absolute_sum uniformCube (fun _ => F.law) (gradient F j) (active F.scope r j)
    (by unfold floor;positivity : 0 ≤ floor k) ?_ ?_ ?_
  · exact fun x i => slope_centered j F.law (F.pred i) (ht i) x
  · intro x i p
    refine slope_bound (F.pred i p) j ?_ x
    intro y
    rcases hb i p y with h|h <;> rw [h] <;> exact ⟨by norm_num,by norm_num⟩
  · intro i hi
    rw [Avg.swap uniformCube F.law (fun x p => gradient F j x i p ^ 2)]
    refine le_trans (le_of_eq (Avg.constant F.law _).symm) (Avg.mono F.law ?_)
    intro p
    exact slope_floor (F.pred i p) j (hb i p)
      (by rw [F.pred_scope];exact hw i) (he i p j (site F.scope hi))

/-- Bound at each partition. The average here is over the frozen
inputs and the independently chosen predicates. -/
theorem partition_lower (r : V → Bool) :
    (∑ j, floor k ^ 2 / 4 * Real.sqrt (active F.scope r j).card) ≤
      uniformCube.expect (fun x => F.instanceLaw.expect (score F r x)) := by
  simp_rw [decomposition F ht]
  rw [Avg.collect uniformCube Finset.univ
    (fun j x => F.instanceLaw.expect fun ω => |response F r x j ω|)]
  exact Finset.sum_le_sum fun j _ => response_lower ht hw hb he r j

/-- The sum-of-square-roots guarantee for the corrected assignment
algorithm. No triangle condition enters this calculation. -/
theorem degree_sum :
    rate k * (∑ j, Real.sqrt (atVertex F.scope j).card) ≤
      F.instanceLaw.expect (fun ω =>
        uniformCube.expect fun r => uniformCube.expect fun x => score F r x ω) := by
  have h := Avg.mono uniformCube (partition_lower ht hw hb he)
  rw [Avg.collect uniformCube Finset.univ
    (fun j r => floor k ^ 2 / 4 * Real.sqrt (active F.scope r j).card)] at h
  rw [Avg.swap F.instanceLaw uniformCube
    (fun ω r => uniformCube.expect fun x => score F r x ω)]
  have hs (r) := Avg.swap F.instanceLaw uniformCube (fun ω x => score F r x ω)
  simp_rw [hs]
  refine le_trans ?_ h
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Avg.mul,rate,mul_assoc]
  exact mul_le_mul_of_nonneg_left (average_root F.scope hw j) (by positivity)

/-- The m/√D form of Eq. (6.19), with the source's full-scope
condition replaced by its consequence that each site is essential. -/
theorem average (hn : ∀ i, (F.scope i).Nonempty) (hd : F.BoundedDegree D) (hD : 0 < D) :
    (1/(64*8^k:ℝ)) * ((F.m:ℝ) / Real.sqrt D) ≤
      F.instanceLaw.expect (fun ω =>
        uniformCube.expect fun r => uniformCube.expect fun x => score F r x ω) := by
  rw [← rate_eq]
  exact le_trans (mul_le_mul_of_nonneg_left (root_count F.scope hn hd hD)
    (by rw [rate_eq];positivity)) (degree_sum ht hw hb he)

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
