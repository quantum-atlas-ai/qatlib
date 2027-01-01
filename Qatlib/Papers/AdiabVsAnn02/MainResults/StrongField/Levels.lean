/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Representation
public import Qatlib.Papers.AdiabVsAnn02.MainResults.GroundEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two ordered energies away from the terminal window

Both variational comparisons use the same shifted reference in the
physical matrix. All size thresholds depend only on the fixed multiplier.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- The true ground energy lies at most two comparison units above
the common shifted reference. -/
theorem ground (hn : 0 < n) (hb : trialThreshold d ≤ (n:ℝ)) {v : Site n → ℝ}
    (hv : Ground (bushHLam n d s) v) :
    scale d*(mean v (bushHLam n d s)-(F.reference n-F.L*F.u)) ≤ 2 := by
  have hs : 0 < scale d := by linarith only [scale_le F.strong]
  have h₁ := ground_lower (bushHLam_isHermitian n d s) hv
    (F.physical n F.trialX (F.trialY n))
  rw [F.physical_norm,F.shifted_physical] at h₁
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (F.trial_norm n))
  linarith only [mul_le_mul_of_nonneg_left h₁ hs.le,F.trial_bound hn hb]

private theorem hyperplane (ht : threshold d ≤ (n:ℝ)*(1-s))
    (w : Site n → ℝ)
    (ho : F.physical n (fun j => if j=0 then 1 else 0) (fun _ => 0) ⬝ᵥ w = 0) :
    (F.reference n-F.L*F.u+6/scale d)*(∑ i, (w i)^2) ≤ mean w (bushHLam n d s) := by
  obtain ⟨x,y,rfl⟩ := F.full w
  rw [F.vacuum_dot] at ho
  rw [F.physical_norm,F.shifted_physical,add_mul]
  apply add_le_add_right
  have hs : 0 < scale d := by linarith only [scale_le F.strong]
  rw [div_mul_eq_mul_div,div_le_iff₀ hs,mul_comm (F.shifted n x y)]
  exact F.barrier ht ho y

/-- The true second level lies at least six comparison units above
the same reference, without assuming a particular second eigenvector. -/
theorem second (ht : threshold d ≤ (n:ℝ)*(1-s))
    {v : Site n → ℝ} (hv : Ground (bushHLam n d s) v) :
    6 ≤ scale d*(mean v (bushHLam n d s)+bushLamGapAt n d s-
      (F.reference n-F.L*F.u)) := by
  have h₁ := QuantumSpike.second_level (bushHLam_isHermitian n d s) (size n)
    _ _ (F.hyperplane ht) hv
  have hs : 0 < scale d := by linarith only [scale_le F.strong]
  rw [mul_comm,← div_le_iff₀ hs]
  exact le_sub_iff_add_le'.mpr h₁

include F in
/-- The difference of the two energy bounds gives a strictly positive
pointwise gap in the original, unscaled Hamiltonian. -/
theorem gap (hn : 0 < n) (hb : trialThreshold d ≤ (n:ℝ))
    (ht : threshold d ≤ (n:ℝ)*(1-s)) : 4/scale d ≤ bushLamGapAt n d s := by
  obtain ⟨v,hv,_⟩ := separated (bushHLam_isHermitian n d s) (size n)
  have hs : 0 < scale d := by linarith only [scale_le F.strong]
  apply (div_le_iff₀ hs).mpr
  linarith only [F.ground hn hb hv,F.second ht hv]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
