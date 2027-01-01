/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatDecay
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rayleigh comparison at a movable cut

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles

open Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

/-- Reuse the signed-cut identity at zero interpolation parameter, where the
problem disappears, to obtain the formula for an arbitrary diagonal. -/
theorem cut_price (hn : 3 ≤ n) (t : ℝ) (v : Fin (n+1) → ℝ) (i : Fin n) :
    mean (signed i.val v) (chain n t)-mean v (chain n t) =
      4*t*edge n i.val*(v i.castSucc*v i.succ) := by
  have hd : 0 < (Nat.choose (n-1) 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1)
  have h := signed_difference 3 0 v i
  simp only [symH,spinH0,mean_add,mean_smul,Inertia.driver,Inertia.mass,signed_sq,
    hopping,sub_zero,one_mul,zero_mul,add_zero] at h
  simp only [chain,problem,mean_add,mean_smul,mean_diag,signed_sq]
  apply mul_left_cancel₀ hd.ne'
  linarith only [congrArg (fun z : ℝ => 2*t*z) h]

/-- After a sign reversal, only the two neighbouring amplitudes enter the
energy increment. One boundary amplitude suffices for a one-sided estimate. -/
theorem cut_bound (hn : 3 ≤ n) (ht : 0 ≤ t) (i : Fin n) {l : Fin (n+1)}
    (hl : i.val < l.val) (hv : Ground (chain n t) v)
    (hp : ∀ u : Fin (n+1) → ℝ, (∑ j, (u j)^2) = 1 →
      mean v (chain n t)+gap n t*(1-(v ⬝ᵥ u)^2) ≤ mean u (chain n t)) :
    gap n t*(v 0*v l)^2 ≤ 2*t*n*|v i.castSucc| := by
  have ha := signed_deficit v hv.1 i.val 0 l (Nat.zero_le _) hl
  have hs := hp (signed i.val v) (by simp only [signed_sq,hv.1])
  have hw := cut_price hn t v i
  have hh := mul_le_mul_of_nonneg_left ha (gap_pos (by omega : 0 < n) ht).le
  have hq : v i.castSucc*v i.succ ≤ |v i.castSucc| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (component_bound hv.1 _)
  have he := edge_range i.isLt
  have hx : edge n i.val*(v i.castSucc*v i.succ) ≤ n*|v i.castSucc| :=
    (mul_le_mul_of_nonneg_left hq (zero_le_one.trans he.1)).trans
      (mul_le_mul_of_nonneg_right he.2 (abs_nonneg _))
  linarith only [hh,hs,hw,mul_le_mul_of_nonneg_left hx ht]

/-- If the two peaks are equal, their mass absorbs the polynomial denominator. -/
theorem absorb {l : Fin (n+1)} (hv : Ground (chain n t) v)
    (hp : ∀ i, |v i| ≤ |v 0|) (he : |v 0| = |v l|) :
    1 ≤ ((n:ℝ)+1)^2*(v 0*v l)^2 := by
  have h := one_le_pow₀ (n:=2) (peak_weight hv hp)
  have he' : (v l)^2 = (v 0)^2 := by rw [← sq_abs (v 0),he,sq_abs]
  rw [mul_pow (v 0),he',← sq ((v 0)^2),← mul_pow]
  exact h

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
