/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Middle
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Measured

@[expose] public section

/-!
# The outward branch and both root factors

Once the branch contribution is known, the final measurement at a root
can be traced while retaining both cost-time indices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

variable (β γ : Fin 2 → ℝ)

/-- The exact branch sum for an arbitrary history at its inner endpoint. -/
theorem closed_branch (a : Bits 2) :
    branchSum (f β) (link γ) a =
      middleWeight (β 0) (γ 0) (γ 1) (before a) (after a) := by
  let F := fun c d =>
    factor (γ 0) (before a) c * factor (γ 1) (after a) d * endSum β γ c d ^ 2
  have he : branchSum (f β) (link γ) a =
      ∑ b : Bits 2, f β b * F (before b) (after b) := by
    simp only [branchSum,F,link_factors,leaf_sum,mul_assoc]
  rw [he,forget,← reduce_middle,transfer]
  refine congrArg ((1/2 : ℂ) * ·) (Finset.sum_congr rfl ?_)
  intro c _
  rw [← attached]
  simp only [F,end_same,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A single-root history factor after the final measurement is traced. -/
def root (a b : Index) :=
  mix (β 0) a b * readZ (β 1) b * (middleWeight (β 0) (γ 0) (γ 1) a b)^2

/-- Arbitrary interactions with the other root can be retained while
contracting the two branches incident to this root. -/
theorem reduce_root (F : Index → Index → ℂ) :
    (∑ a, rootTerm (f β) (link γ) result a * F (before a) (after a)) =
      (1/2 : ℂ) * ∑ a, ∑ b, root β γ a b * F a b := by
  let H := fun a b =>
    (middleWeight (β 0) (γ 0) (γ 1) a b)^2 * F a b
  simpa only [rootTerm,root,closed_branch,result,H,mul_assoc] using observe β H

/-- Sum over both central pairs at the second cost time, conditional on
the two first cost indices. -/
def lastBond (a c : Index) :=
  ∑ b, ∑ d, root β γ a b * root β γ c d * factor (γ 1) b d

/-- Only the two first cost indices remain in the final expression. -/
theorem root_formula :
    correlation β γ = (1/4 : ℂ) *
      ∑ a, ∑ c, factor (γ 0) a c * lastBond β γ a c := by
  let R := rootTerm (f β) (link γ) result
  have left (v : Bits 2) :
      (∑ w, R v * R w * link γ v w) =
        R v * ((1/2 : ℂ) * ∑ c, ∑ d, root β γ c d *
          (factor (γ 0) (before v) c * factor (γ 1) (after v) d)) := by
    simp only [mul_assoc,link_factors,← Finset.mul_sum]
    exact congrArg (R v * ·) (reduce_root β γ (fun c d =>
      factor (γ 0) (before v) c * factor (γ 1) (after v) d))
  let F := fun a b => (1/2 : ℂ) * ∑ c, ∑ d, root β γ c d *
    (factor (γ 0) a c * factor (γ 1) b d)
  rw [correlation_roots]
  change ∑ v, ∑ w, R v * R w * link γ v w = _
  simp_rw [left]
  rw [reduce_root β γ F]
  simp only [F,lastBond,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
