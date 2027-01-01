/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform tracking on a half-open terminal interval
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

/-- Undoing the physical unitary turns the transported distance into a
distance from a single fixed initial vector. -/
theorem compare (n : ℕ) (T s : ℝ) (w : Sector n) :
    ‖transport n T s w-QuantumSpike.initial n‖ =
    ‖side n (band n s (U (aux n) T s w))-evolved n T s‖ := by
  have hu := unitary_U (actual_continuous n) (actual_self n) T s
  have he : U (actual n) T s*transport n T s = side n*band n s*U (aux n) T s := by
    unfold transport
    simp only [← mul_assoc,hu.2,one_mul]
  rw [← ContinuousLinearMap.norm_map_of_mem_unitary hu,map_sub]
  have hm : U (actual n) T s (transport n T s w) =
      side n (band n s (U (aux n) T s w)) := DFunLike.congr_fun he w
  rw [hm]
  rfl

/-- Add the transport cost on the final interval to the prefix error. -/
def total (n : ℕ) (δ T : ℝ) :=
  tracking n δ T+(T*leak n+2640*(n:ℝ)^10)*δ

/-- Extend the comparison to every later time strictly before one.
The auxiliary projection becomes two-dimensional at one and is never
continued there as a rank-one projection. -/
theorem continued (hr : Prepared n) (hd : δ ∈ Ioo (0:ℝ) 1) (ht : 0 < T)
    (hs : s ∈ Ico (1-δ) 1) :
    ∃ u : Sector n, ‖u‖ ≤ 1 ∧ aux n s u = groundEnergy (aux n s) • u ∧
      ‖side n u-evolved n T s‖ ≤ total n δ T := by
  let a := 1-δ
  have ha : a ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hd.2,by unfold a;linarith [hd.1]⟩
  have hb : s ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_le hs.1,hs.2⟩
  obtain ⟨z,hz,he,hz'⟩ := tracked hr hd ht
  have hp : band n a z = z := ((at_time hr ha).fixes_iff z).mpr he
  let w := star (U (aux n) T a) z
  have hu := unitary_U (aux_continuous n) (aux_self n) T a
  have hw : ‖w‖ ≤ 1 :=
    (ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hu) z).trans_le hz
  have heq : U (aux n) T a w = z := DFunLike.congr_fun hu.2 z
  have hw' : ‖transport n T a w-QuantumSpike.initial n‖ ≤ tracking n δ T := by
    rw [compare,heq,hp]
    exact hz'
  let v := U (aux n) T s w
  have hv : ‖v‖ ≤ 1 := (ContinuousLinearMap.norm_map_of_mem_unitary
    (unitary_U (aux_continuous n) (aux_self n) T s) w).trans_le hw
  refine ⟨band n s v,(band_bound hr hb v).trans hv,?_,?_⟩
  · apply ((at_time hr hb).fixes_iff _).mp
    exact DFunLike.congr_fun (at_time hr hb).idempotent v
  have hi := (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t hh => (transport_derivative hr hh T).differentiableAt)
    (fun _ hh => transport_bound hr hh ht) ha hb
  have hk : 0 ≤ T*leak n+2640*(n:ℝ)^10 :=
    add_nonneg (mul_nonneg ht.le (leak_nonneg n)) (by positivity)
  have hh : ‖s-a‖ ≤ δ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  have ht' := hi.trans (mul_le_mul_of_nonneg_left hh hk)
  have ht'' : ‖transport n T s w-transport n T a w‖ ≤
      (T*leak n+2640*(n:ℝ)^10)*δ :=
    ((transport n T s-transport n T a).le_opNorm w).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ht')
  unfold v total
  rw [← compare,add_comm (tracking n δ T)]
  have hi' := dist_triangle (transport n T s w) (transport n T a w) (QuantumSpike.initial n)
  simp only [dist_eq_norm] at hi'
  exact hi'.trans (add_le_add ht'' hw')

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
