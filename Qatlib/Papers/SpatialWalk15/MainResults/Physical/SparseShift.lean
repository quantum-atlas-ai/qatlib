/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparsePrincipal
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ShiftTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The narrow upper bound in equation (53) fails in the sparse range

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
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- At the sparse orders, averaging the independent edges still gives
a small drift. -/
theorem small_drift :
    Likely (fun m G => ‖drift (density m) G‖ ≤ ρ (order m)*spread (order m) (density m)) := by
  have hu : Tendsto (fun m => (depth (order m):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (depth_limit.comp order_limit)
  apply likely_of_bound (hu.const_div_atTop (1/32:ℝ))
  filter_upwards [eventually_gt_atTop 0,order_limit.eventually depth_eventually] with m hm hk
  have he := drift_tail (Site m) (density m) (by simpa only [Site,Fintype.card_fin] using order_pos hm)
    (by simpa only [Site,Fintype.card_fin] using hk) (by
      rw [show Fintype.card (Site m) = order m from Fintype.card_fin _,scale_eq hm]
      exact degree_pos hm)
  simpa only [Site,Fintype.card_fin] using he

/-- A lower bound on the principal value that separates the o(1)
statement from the much narrower error window 1/√n. -/
theorem Controls.missed_window (h : Controls G v a t) (hg : Dispersed G (1/2) (window m))
    (hd : ‖drift (density m) G‖ ≤ ρ (order m)*spread (order m) (density m)) :
    1+ρ (order m) < a := by
  have hu : Fintype.card (Site m) = order m := Fintype.card_fin _
  have hp := small_pos h.1
  have hn := order_pos h.1
  have he := level_lower h.aligned (radius_small h.1 h.2.1 h.2.2.1) (by rwa [hu])
    (by rw [hu,scale_eq h.1]; exact degree_pos h.1) hg (by unfold window; positivity)
  rw [hu,scale_eq h.1] at he
  have hw : window m/degree m = small m^11 := by
    have := h.1
    rw [window,degree,small_pow]
    field_simp
  have ht : spread (order m) (density m) ≤ 1 := by
    have hf := radius_small h.1 h.2.1 h.2.2.1
    unfold radius at hf
    linarith [show 0 ≤ 1/(order m:ℝ) by positivity]
  have hρ := (rho_pos hn).le
  have hv := hd.trans (mul_le_of_le_one_right hρ ht)
  have h₂ : 2/(order m:ℝ) = 2*(ρ (order m))^2 := by rw [rho_sq]; ring
  rw [hw,h₂,← pow_mul] at he
  apply (sq_lt_sq₀ (by positivity) (by linarith [h.aligned.levels.2.1])).mp
  have hb : ρ (order m) ≤ small m^22/100 := by
    rw [rho_order]
    have hx := mul_le_mul (h.lower_power (by decide : 22 ≤ 63)) h.2.1 hp.le
      (pow_nonneg hp.le 22)
    linarith
  have hs := mul_le_of_le_one_right hρ (rho_le hn)
  have hx : 0 < small m^22 := by positivity
  nlinarith

/-- In particular the scaled top eigenvalue is above 1+1/√n with
probability tending to one at the specified admissible orders. -/
theorem equation_53 :
    Likely (fun m G => ∃ v a, Principal (free (density m) G) v a ∧ 1+ρ (order m) < a) := by
  apply (controls.both ((dispersed (by norm_num : (0:ℝ)<1/2)).both small_drift)).mono
  refine Eventually.of_forall fun m G h => ?_
  obtain ⟨⟨v,a,t,hv⟩,hg,hd⟩ := h
  exact ⟨v,a,hv.principal,hv.missed_window hg hd⟩

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
