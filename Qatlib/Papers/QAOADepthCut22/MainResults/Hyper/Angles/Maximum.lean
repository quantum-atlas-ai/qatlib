/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Attainment
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Outer
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.GapTransfer
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A global maximum over the unrestricted real angle plane

The two slope cases cover the entire plane, including points where
the cosine vanishes. The tested value is attained before passing to
the supremum in Eq. (8.24).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Message.OneLayer Sampling
namespace Shape
namespace Root

variable {F : Shape} {z : ℝ} (r : F.Root z) (h : F.Valid)
  (ho : (1+F.Z) * (4/27) ≤ F.Z * F.peak z)
include r h ho

/-- Uniform bound on the square of the actual one-layer response. -/
theorem global_sq (β γ : ℝ) : 2 * F.q * (F.value β γ)^2 ≤ F.peak z := by
  let t := 4*γ^2
  let x := Real.sin (2*β)^2
  let y := Real.cos (2*β)^2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  by_cases hz : F.Z*y ≤ Real.exp (-t)*x
  · exact le_of_mul_le_mul_left ((outer h β γ hz).trans ho) h.zpos
  have hy' : 0 < y := lt_of_le_of_ne hy (by
    intro hzero
    apply hz
    rw [← hzero,mul_zero]
    positivity)
  let w := Real.exp (-t)*x/y
  have hw : 0 ≤ w := div_nonneg (by positivity) hy
  have hw' : w ≤ F.Z := (div_le_iff₀ hy').mpr (le_of_not_ge hz)
  have he : Real.exp (-t)*x = w*y := (div_mul_cancel₀ _ hy'.ne').symm
  rw [F.model_eq h β γ w he]
  exact first_chart r h (by positivity) hx hy' (Real.sin_sq_add_cos_sq _) hw hw' he

/-- A uniform upper bound valid for every real pair of one-layer angles. -/
theorem upper (β γ : ℝ) : F.value β γ ≤ F.optimum z := by
  have hp := F.q_pos
  have he : F.value β γ ^ 2 ≤ F.peak z / (2 * F.q) :=
    (le_div_iff₀' (by positivity)).mpr (r.global_sq h ho β γ)
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt he))

/-- The actual two-angle response attains its global maximum. -/
theorem greatest : IsGreatest (Set.range (fun x : ℝ × ℝ => F.value x.1 x.2)) (F.optimum z) :=
  ⟨⟨(F.mixer z,F.phase z),r.attained h⟩,by
    rintro _ ⟨x,rfl⟩
    exact r.upper h ho _ _⟩

/-- Equality to the supremum in the paper's coefficient convention. -/
theorem best_eq [NeZero F.k] : best F.k 1 = F.optimum z := by
  let f (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) := (infiniteValue F.k x.1 x.2).re
  have hangle (x : Fin 1 → ℝ) : Message.OneLayer.angle (x 0) = x := by
    funext i
    exact congrArg x (Subsingleton.elim _ _)
  have hu (x) : f x ≤ F.optimum z := by
    have he := r.upper h ho (x.1 0) (x.2 0)
    rwa [value,hangle,hangle] at he
  refine le_antisymm (ciSup_le hu) ?_
  have hb : BddAbove (Set.range f) := by
    refine ⟨F.optimum z,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hu x
  exact (r.attained h).symm.le.trans (le_ciSup hb (Message.OneLayer.angle (F.mixer z),Message.OneLayer.angle (F.phase z)))

end Root
end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
