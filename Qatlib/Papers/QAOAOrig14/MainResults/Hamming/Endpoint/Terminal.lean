/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Collapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Equal complex amplitudes at the physical measurement time
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

open Evolution
variable {T : ℝ}

/-- The actual propagator has a continuous limit, irrespective of the
dimension change of the auxiliary eigenspace. -/
theorem evolution_continuous (n : ℕ) (T : ℝ) : Continuous (evolved n T) :=
  (continuous_U (actual_continuous n) T).clm_apply continuous_const

/-- Before the endpoint, compare an arbitrary reference state with
the terminal line using a ground vector at the intermediate time. -/
private theorem through (hr : Prepared n) (hd : δ ∈ Ioo (0:ℝ) 1) (ht : 0 < T)
    (hs : s ∈ Ioo (1-δ) 1) (i : Fin (n+1)) (hi : paired n i.val) (v : Sector n) :
    ‖v-twin n (v i)‖ ≤ 3*(‖v-evolved n T s‖+total n δ T+((n:ℝ)+1)*(16*(n:ℝ)^6*(1-s))) := by
  obtain ⟨u,hu,he,hx⟩ := continued hr hd ht ⟨hs.1.le,hs.2⟩
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨(sub_pos.mpr hd.2).le.trans hs.1.le,hs.2⟩
  have ha := collapse hr.large hs' he hu i hi
  have h₁ := dist_triangle v (evolved n T s) (side n u)
  have h₂ := dist_triangle v (side n u) (twin n (u i))
  rw [dist_comm (evolved n T s) (side n u)] at h₁
  simp only [dist_eq_norm] at h₁ h₂
  linarith only [h₁,h₂,hx,ha,recenter (v := v) hr.large i hi (u i)]

/-- The actual final vector is close to the equal-amplitude line.
The proof takes a limit only in the physical propagator. -/
theorem terminal (hr : Prepared n) (hd : δ ∈ Ioo (0:ℝ) 1) (ht : 0 < T)
    (i : Fin (n+1)) (hi : paired n i.val) :
    ‖evolved n T 1-twin n (evolved n T 1 i)‖ ≤ 3*total n δ T := by
  let v := evolved n T 1
  let f (t : ℝ) := 3*(‖v-evolved n T t‖+total n δ T+((n:ℝ)+1)*(16*(n:ℝ)^6*(1-t)))
  have hc : Continuous f := by
    have h := evolution_continuous n T
    unfold f
    fun_prop
  have h (t : ℝ) (hs : t ∈ Ioo (1-δ) 1) : ‖v-twin n (v i)‖ ≤ f t :=
    through hr hd ht hs i hi v
  have ha : 1-δ < 1 := by linarith [hd.1]
  have h₁ : (1:ℝ) ∈ closure (Ioo (1-δ) 1) := by
    rw [closure_Ioo ha.ne]
    exact right_mem_Icc.mpr ha.le
  have he := le_on_closure h continuousOn_const hc.continuousOn h₁
  simpa only [v,f,sub_self,norm_zero,mul_zero,zero_add,add_zero] using he

/-- A finite estimate on either of the two layer probabilities. -/
theorem half_error (hr : Prepared n) (hd : δ ∈ Ioo (0:ℝ) 1) (ht : 0 < T)
    (i : Fin (n+1)) (hi : paired n i.val) :
    |‖evolved n T 1 i‖^2-1/2| ≤ 9/2*total n δ T := by
  let v := evolved n T 1
  let z := v i
  have hv : ‖v‖ = 1 := evolved_norm _ _ _
  have hz : ‖z‖ ≤ 1 := (PiLp.norm_apply_le _ _).trans hv.le
  have hx : ‖twin n z‖^2 = 2*‖z‖^2 := twin_norm hr.large _
  have hy : ‖twin n z‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hx,pow_le_pow_left₀ (norm_nonneg _) hz 2]
  have hu : |‖v‖-‖twin n z‖| ≤ 3*total n δ T :=
    (abs_norm_sub_norm_le _ _).trans (terminal hr hd ht i hi)
  have hb := mul_le_mul hu (show ‖v‖+‖twin n z‖ ≤ 3 by linarith)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((abs_nonneg _).trans hu)
  rw [← abs_of_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg (twin n z))),
    ← abs_mul,hv] at hb
  change |‖z‖^2-1/2| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [hx,(abs_le.mp hb).1,(abs_le.mp hb).2]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
