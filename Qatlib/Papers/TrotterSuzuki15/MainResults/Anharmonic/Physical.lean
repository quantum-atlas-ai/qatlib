/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variation of the unprojected product against a physical sum group
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}
open UniformSpace (Completion)
variable {U : ℝ → Gate (Completion D)}


/-- A strongly continuous isometry group is continuous along
a moving input in the ambient Hilbert space. -/
theorem moving_limit (h : Generated A U) {t : ℝ}
    {ι : Type} {l : Filter ι} {a : ι → ℝ} {z : ι → Completion D} {w : Completion D}
    (ha : Tendsto a l (𝓝 t)) (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => U (a i) (z i)) l (𝓝 (U t w)) := by
  have he : Tendsto (fun i => U (a i) (z i) - U (a i) w) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub,LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hz
  have hc : Tendsto (fun i => U (a i) w) l (𝓝 (U t w)) :=
    (h.continuous w).continuousAt.tendsto.comp ha
  simpa only [sub_add_cancel,zero_add] using he.add hc

/-- The target group needs its derivative only on D. This
variation formula does not require the target to preserve D. -/
theorem inverse_moving (h : Generated A U) {f : ℝ → D} {t : ℝ} {w : D}
    (hf : HasDerivAt f w t) :
    HasDerivAt (fun s => U (-s) (f s : Completion D))
      (U (-t) (↑(w - A (f t)) : Completion D)) t := by
  have hd : HasDerivAt (fun s => (f s : Completion D)) (w : Completion D) t :=
    (Completion.toComplL : D →L[ℝ] Completion D).hasFDerivAt.comp_hasDerivAt _ hf
  have ht : Tendsto (fun s : ℝ => -(t+s)) (𝓝[≠] 0) (𝓝 (-t)) := by
    have hc : ContinuousAt (fun s : ℝ => -(t+s)) 0 := by fun_prop
    simpa only [add_zero] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := {(0:ℝ)}ᶜ) hc.tendsto
  have ha := (hasDerivAt_iff_tendsto_slope_zero.mp hd).sub
    (hasDerivAt_iff_tendsto_slope_zero.mp (h.origin (f t)))
  rw [hasDerivAt_iff_tendsto_slope_zero,Completion.coe_sub]
  refine (moving_limit h ht ha).congr' (Eventually.of_forall fun s => ?_)
  have hm (a : ℝ) (z : Completion D) :
      U (-(t+s)) (a • z) = a • U (-(t+s)) z :=
    map_smul ((U (-(t+s))).toLinearEquiv.toLinearMap.restrictScalars ℝ) a z
  rw [zero_add,h.zero,← smul_sub,sub_sub_sub_cancel_right,hm,map_sub,
    ← h.add,show -(t+s)+s = -t by ring]

/-- The derivative of the actual pulse word acting on an
input in the common domain. -/
theorem run_derivative (gs : List (Flow D)) (v : D) (t : ℝ) :
    HasDerivAt (fun u => run gs u v) (left gs t (run gs t v)) t := by
  induction gs with
  | nil => exact hasDerivAt_const t v
  | cons g gs ih =>
    simp only [run,LinearIsometryEquiv.trans_apply,left,LinearMap.add_apply,
      conjugate_apply,g.cancel,g.commutes]
    rw [add_comm,← map_add]
    exact g.moving ih

/-- Exact physical derivative defect acting on the intermediate
state of the list, without an energy projection. -/
theorem product_variation (h : Generated A U) (gs : List (Flow D)) (v : D) (t : ℝ) :
    HasDerivAt (fun u => U (-u) (run gs u v : Completion D))
      (U (-t) (↑((left gs t - A) (run gs t v)) : Completion D)) t :=
  inverse_moving h (run_derivative gs v t)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
