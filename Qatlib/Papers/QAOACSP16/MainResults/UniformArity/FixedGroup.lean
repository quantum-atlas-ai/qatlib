/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Ensemble
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All center clauses active in one prescribed partition

The number of clauses in this example is N/2. The scopes form a
single star when there is only one grid center. This is the fixed
partition experiment in (6.15), before sampling the random masks.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open PredicateFour.CSPFamily PredicateFour.Typicality Greedy Dependence

/-- Mark every center as greedy and every auxiliary variable as fixed. -/
def allCenters {h s d : ℕ} : Site h s d → Bool
  | .inl _ => true
  | .inr _ => false

variable {h s d m : ℕ} (e : Fin m ≃ Center h s × Fin d)

/-- The active set equals the full set of incident clauses. -/
theorem active_all (c : Center h s) :
    active (scope e) allCenters (Sum.inl c) = atVertex (scope e) (Sum.inl c) := by
  ext i
  simp only [active,Finset.mem_filter]
  refine and_iff_left_of_imp ?_
  intro hi v hv
  have he : c = (e i).1 := by
    simp only [atVertex,Finset.mem_filter] at hi
    exact (at_center e i c).mp hi.2
  rcases v with c'|x
  · have h := ((at_center e i c').mp hv).trans he.symm
    simp [h,allCenters]
  simp [allCenters]

variable (hm : 0 < m) (hh : 3 ≤ h)

/-- Average over the independently drawn tables and frozen inputs at
the prescribed partition. -/
theorem fixed_gain (c : Center h s) (b : Site h s d → Bool)
    (hd : 2*(d:ℝ) = Holes.size h) :
    uniformCube.expect (fun x => MeanRule.response (family e hm hh) (Sum.inl c)
      allCenters x b) ≤
      d * (2*Real.exp (-Holes.size h/1024)) := by
  let F := family e hm hh
  have he : active F.scope allCenters (Sum.inl c) = atVertex (scope e) (Sum.inl c) :=
    active_all e c
  have hc : (active F.scope allCenters (Sum.inl c)).card = d := he ▸ center_degree e c
  refine le_trans ?_ (Avg.constant (uniformCube (V := Site h s d)) _).le
  refine Avg.mono _ fun x => ?_
  have hw (i : Fin m) (hi : i ∈ active F.scope allCenters (Sum.inl c)) :
      Holes.Marked h (Sum.inl c) (F.pred i) := marked e hm hh c i (he ▸ hi)
  have h := Holes.response_bound hh F (Sum.inl c) allCenters x b (typical e hm hh)
    rfl hw (show ((active F.scope allCenters (Sum.inl c)).card:ℝ) ≤ d by rw [hc])
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Holes.fixed_envelope hh hd) (Nat.cast_nonneg _))

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
