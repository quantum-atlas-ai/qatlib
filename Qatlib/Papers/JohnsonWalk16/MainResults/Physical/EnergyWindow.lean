/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Roots
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Corrections
public import Qatlib.Papers.JohnsonWalk16.MainResults.SearchTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absolute energies and gap of the exact quotient

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- The second-order term in the center of the physical pair. -/
def midpoint (n : ℝ) := -1 - 1/(2*n) + 13/(4*n^2)

/-- A joint estimate for the two energies, allowing cancellation of the
common shift only after taking their difference. -/
def located (n a b : ℝ) : Prop :=
  |a - (midpoint n - Basis.splitting n)| < 80/(n^2*Real.sqrt n) ∧
  |b - (midpoint n + Basis.splitting n)| < 80/(n^2*Real.sqrt n) ∧
  |(b-a) - SearchTime.reportedGap n| < 160/(n^2*Real.sqrt n)

/-- Conversion of the scale in the characteristic polynomial. -/
theorem conversion (hn : 0 < n) (hz : z = (Real.sqrt n)⁻¹) :
    axis z = midpoint n ∧ Real.sqrt 6*z^3 = Basis.splitting n ∧
    80*z^5 = 80/(n^2*Real.sqrt n) := by
  have h₂ : z^2 = n⁻¹ := by rw [hz,inv_pow,Real.sq_sqrt hn.le]
  have h₄ : z^4 = (n^2)⁻¹ := by rw [show z^4 = (z^2)^2 by ring,h₂,inv_pow]
  refine ⟨?_,?_,?_⟩
  · rw [axis,midpoint,h₂,h₄]
    ring
  · rw [show z^3 = z^2*z by ring,h₂,hz,Basis.splitting]
    ring
  · rw [show z^5 = z^4*z by ring,h₄,hz]
    ring

/-- The estimate concerns exact eigenvalues, with all couplings in (6)
retained. The bound is uniform in n. -/
theorem restriction (hn : 400 ≤ n) : ∃ a b, pair n (gammaC n) a b ∧ located n a b := by
  have hp : 0 < n := by linarith
  let z := (Real.sqrt n)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have hm : z ≤ 1/20 := by
    unfold z
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le (by linarith))
  obtain ⟨a,b,h,⟨ha,ha'⟩,⟨hb,hb'⟩⟩ := isolate hp (z := z) (by
    unfold z
    rw [inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']) hz hm
  obtain ⟨h₁,h₂,h₃⟩ := conversion hp (z := z) rfl
  have hg : SearchTime.reportedGap n = 2*Basis.splitting n := by
    rw [SearchTime.reportedGap,Basis.splitting];ring
  have hd : 160/(n^2*Real.sqrt n) = 2*(80/(n^2*Real.sqrt n)) := by ring
  refine ⟨a,b,h,?_⟩
  simp only [level,innerPoint,outerPoint] at ha ha' hb hb'
  rw [located,hg,hd,← h₁,← h₂,← h₃]
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [ha,ha',hb,hb']

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
