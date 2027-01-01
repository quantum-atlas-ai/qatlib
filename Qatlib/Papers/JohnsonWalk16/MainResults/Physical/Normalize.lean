/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.ModeSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Existence and normalization of the near-root eigenvector

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

open Filter Topology

/-- A near-root eigenmode, with all hypotheses available after choosing its orientation. -/
def mode (n lam : ℝ) (v : Fin 3 → ℝ) :=
  near n lam ∧ Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam v ∧ oriented v

private theorem rescale {v : Fin 3 → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hv : Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam v) :
    Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam (a • v) := by
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff] at hv ⊢
  refine ⟨?_,smul_ne_zero ha hv.2⟩
  rw [map_smul,hv.1,smul_comm]

/-- The existing spectral theorem yields a genuine unit mode with positive
component at the mark. -/
theorem mode_exists (hn : 216 ≤ n) : ∃ lam v, mode n lam v := by
  obtain ⟨l,h,v,hv⟩ := nearby_native_eigenvalue (n:=n) (by linarith)
  have hl : near n l := h
  have hx := (nonzero hn hl hv).1
  let u := (v 0)⁻¹ • v
  have hu : u 0 = 1 := inv_mul_cancel₀ hx
  let p := (u 0)^2 + (u 1)^2 + (u 2)^2
  have hp : 0 < p := by unfold p; rw [hu]; positivity
  refine ⟨l,(Real.sqrt p)⁻¹ • u,hl,rescale (by positivity)
    (rescale (inv_ne_zero hx) hv),?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,hu,mul_one]
    positivity
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_add,inv_pow,Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

/-- The normalized marked component tends to one while both other
coordinates tend to zero, for any choice of near mode. -/
theorem mode_limits {l : ℕ → ℝ} {v : ℕ → Fin 3 → ℝ}
    (hm : ∀ᶠ m : ℕ in Filter.atTop, mode m (l m) (v m)) :
    Filter.Tendsto (fun m => v m 0) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun m => v m 1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => v m 2) Filter.atTop (nhds 0) := by
  have h := (hm.and (Filter.eventually_ge_atTop 216)).mono fun m h =>
    mode_error (by exact_mod_cast h.2 : (216:ℝ) ≤ m) h.1.1 h.1.2.1 h.1.2.2
  refine ⟨?_,?_,?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _
      (tendsto_natCast_atTop_atTop.const_div_atTop 11)
    exact h.mono fun _ e => by rw [Real.norm_eq_abs]; exact e.1
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _
      (tendsto_natCast_atTop_atTop.const_div_atTop 18)
    exact h.mono fun _ e => by rw [Real.norm_eq_abs]; exact e.2.1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 3)
  exact h.mono fun _ e => by rw [Real.norm_eq_abs]; exact e.2.2

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
