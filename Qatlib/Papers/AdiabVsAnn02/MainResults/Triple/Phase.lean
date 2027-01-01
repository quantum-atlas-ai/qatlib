/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Approximation by a normalized vector with a global phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution WeightSector Annealing
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open BushGap (ket ket_unit)
open scoped Matrix.Norms.L2Operator

private theorem phase {x y : Sector n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {c : ℂ} {ε : ℝ} (he : ε < 1) (h : ‖x-c • y‖ ≤ ε) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖x-z • y‖ ≤ 2*ε := by
  have hc : c ≠ 0 := by
    intro h₀
    rw [h₀,zero_smul,sub_zero,hx] at h
    exact he.not_ge h
  let z := c/(‖c‖:ℂ)
  have hp := norm_pos_iff.mpr hc
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      div_self hp.ne']
  have hcz : c = (‖c‖:ℂ)*z := (mul_div_cancel₀ _
    (show (‖c‖:ℂ) ≠ 0 by exact_mod_cast hp.ne')).symm
  have h₁ : |‖c • y‖-‖x‖| ≤ ε :=
    (abs_norm_sub_norm_le (c • y) x).trans ((norm_sub_rev _ _).trans_le h)
  rw [norm_smul,hy,hx,mul_one] at h₁
  refine ⟨z,hz,(norm_sub_le_norm_sub_add_norm_sub x (c • y) (z • y)).trans ?_⟩
  have h₂ : c • y-z • y = ((↑(‖c‖-1):ℂ)) • (z • y) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_smul,← hcz]
  rw [h₂,norm_smul,norm_smul,hz,hy,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
  linarith only [h,h₁]

/-- Uniformly small distance to any full complex ground vector, even
an unnormalized projection, suffices for sector state tracking. -/
theorem sector_distance (hq : 3 ≤ q) (hn : 3 ≤ n) (hs : s ≤ 1)
    {v : Whole n} (hv : InGround q n s v) {x : Sector n} (hx : ‖x‖ = 1)
    {ε : ℝ} (he : ε < 1) (h : ‖embed n x-v‖ ≤ ε) :
    ∃ u, Ground (symH q n s) u ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ‖x-z • ket u‖ ≤ 2*ε := by
  obtain ⟨u,hu,c,hc⟩ := reduce_error hq hn hs hv x
  exact ⟨u,hu,phase hx (ket_unit hu.1) he (hc.trans h)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
