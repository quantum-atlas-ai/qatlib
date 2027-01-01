/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical finite correction to the scalar bush potential
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}

/-- The exact local ground ratio is comparable with its first-order prediction. -/
theorem ratio_change (hs : s ∈ Set.Ico (0:ℝ) 1) (u v : ℝ) :
    ratio s v/ratio s u-1+s*(v-u)/radial s u ∈
      Set.Icc (0:ℝ) (((v-u)/(1-s))^2) := by
  have hc := sub_pos.mpr hs.2
  have ht := ratio_pos hs.2 u
  have hh := hc.trans_le (radial_lower s u)
  let a := ratio s v/ratio s u-1+s*(v-u)/radial s u
  have he : radial s u*(1-s)*ratio s u*a = rest s u v := by
    rw [← ratio_residual hs.2]
    unfold a
    field_simp
  have h₁ : 0 ≤ a :=
    nonneg_of_mul_nonneg_right (he.symm ▸ (rest_bounds hs u v).1) (by positivity)
  refine ⟨h₁,?_⟩
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hc)]
  have h₂ : (1-s)^2 ≤ 2*(radial s u*(1-s)*ratio s u) := by
    have hp := (le_abs_self _).trans (radial_strict hs.2 u).le
    linarith only [congrArg (fun z => (1-s)*z) (ratio_identity hs.2 u),
      mul_le_mul_of_nonneg_right hp (mul_pos hc ht).le]
  exact (mul_le_mul_of_nonneg_left h₂ h₁).trans
    ((le_of_eq (by linarith only [he] : a*(2*(radial s u*(1-s)*ratio s u)) = 2*rest s u v)).trans
      (rest_bounds hs u v).2)

/-- Unscaled discrepancy of the exact two-component minimum from
the potential with just the first finite correction. -/
def correction (n i : ℕ) (s : ℝ) :=
  N n*(1-s+(s*pos n i-radial s (pos n i))/2)+shift s (pos n i)-block n i s

/-- Algebraic form of the discarded term, retaining its sign. -/
theorem correction_eq (n i : ℕ) (hs : s < 1) :
    2*radial s (pos n i)*correction n i s = N n*rest s (pos n i) (argument n i) := by
  have h := (sub_pos.mpr hs).trans_le (radial_lower s (pos n i))
  have ht : N n*(argument n i-pos n i) = -3/2 := by
    rw [argument,sub_right_comm,sub_self,zero_sub,mul_neg,mul_div_cancel₀ _ (size_pos n).ne']
    ring
  have he : radial s (pos n i)*bias s (pos n i) = s*pos n i := mul_div_cancel₀ _ h.ne'
  rw [correction,block_eq,shift,rest]
  linarith only [congrArg (fun z => s*s*pos n i*z) ht,congrArg (fun z => s*z) he]

/-- The correction is nonnegative and uniformly small in the inverse
total transverse field. -/
theorem correction_bound (n i : ℕ) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    correction n i s ∈ Set.Icc (0:ℝ) (1/(N n*(1-s))) := by
  have hc := sub_pos.mpr hs.2
  have hn := size_pos n
  have hr := hc.trans_le (radial_lower s (pos n i))
  obtain ⟨h₁,h₂⟩ := rest_bounds hs (pos n i) (argument n i)
  have he := correction_eq n i hs.2
  have hp : 0 ≤ correction n i s :=
    nonneg_of_mul_nonneg_right (he.symm ▸ mul_nonneg hn.le h₁) (by positivity)
  refine ⟨hp,(le_div_iff₀ (mul_pos hn hc)).mpr ?_⟩
  have ht : (N n)^2*(argument n i-pos n i)^2 = 9/4 := by
    rw [← mul_pow,argument,sub_right_comm,sub_self,zero_sub,mul_neg,
      mul_div_cancel₀ _ hn.ne']
    norm_num
  linarith only [ht,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (N n)),
    congrArg (fun z => N n*z) he,
    mul_le_mul_of_nonneg_right (radial_lower s (pos n i)) (mul_nonneg hp hn.le)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
