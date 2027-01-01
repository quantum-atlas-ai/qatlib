/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Exterior
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reduced inverse on the orthogonal side of the terminal pair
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

/-- Projection on the lowest eigenspace of the unrescaled auxiliary path. -/
def band (n : ℕ) (s : ℝ) := proj (aux n s) (groundEnergy (aux n s))

/-- Reduced inverse for the unrescaled path. -/
def response (n : ℕ) (s : ℝ) := reduced (aux n s) (groundEnergy (aux n s))

/-- Isolation at the specific time at which the inverse is used. -/
theorem at_time (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) :
    Isolated (aux n s) (groundEnergy (aux n s)) (clearance n (1-s)) := by
  have hn := hr.large
  exact isolate (well_self n s) (by rw [Fintype.card_fin];omega)
    (clear_pos hr (sub_pos.mpr hs.2)).1
    (moving_gap hr ⟨sub_pos.mpr hs.2,by linarith [hs.1]⟩ ⟨hs.1.le,by linarith⟩)

/-- The ground projection contracts norm. -/
theorem band_bound (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) (v : Sector n) :
    ‖band n s v‖ ≤ ‖v‖ :=
  ((band n s).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _)
    (at_time hr hs).proj_norm.le)

/-- The full inverse can grow as the internal gap collapses. -/
theorem response_bound (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) (v : Sector n) :
    (1-s)*‖response n s v‖ ≤ 8*(n:ℝ)^3*‖v‖ := by
  have ht := sub_pos.mpr hs.2
  have hi : ‖response n s‖ ≤ invGap n (1-s) :=
    (at_time hr hs).reduced_le.trans_eq (clear_pos hr ht).2
  have hv := ((response n s).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg v))
  rw [invGap,div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ (1-s)] at hv
  exact hv

/-- Outside the two terminal layers there is no reciprocal endpoint-distance
loss in the response, even with an arbitrary complex source. -/
theorem off_response (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1) (v : Sector n)
    (i : Fin (n+1)) (hi : ¬paired n i.val) :
    ‖response n s v i‖ ≤ 66*(n:ℝ)^6*‖v‖ := by
  have hh : (aux n s-groundEnergy (aux n s) • (1 : Op n))*response n s = 1-band n s :=
    (at_time hr hs).shift_reduced
  have he : aux n s (response n s v) = groundEnergy (aux n s) • response n s v+
      (v-band n s v) := by
    have h := DFunLike.congr_fun hh v
    change aux n s (response n s v)-groundEnergy (aux n s) • response n s v =
      v-band n s v at h
    exact (sub_eq_iff_eq_add'.mp h)
  have ht := off_control hr.large ⟨hs.1.le,hs.2⟩ he i hi
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hr.large; omega)
  have hm := one_le_pow₀ hn (n := 6)
  linarith only [ht,norm_sub_le v (band n s v),band_bound hr hs v,
    mul_le_mul_of_nonneg_left (response_bound hr hs v) (show 0 ≤ 8*(n:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right hm (norm_nonneg v)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
