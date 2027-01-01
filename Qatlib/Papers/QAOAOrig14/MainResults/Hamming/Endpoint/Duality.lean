/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Forcing
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint cancellation in the derivative of the spectral projection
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

open ContinuousLinearMap
open scoped InnerProductSpace
variable {u : Sector n}

/-- In a dual pairing the inverse loss and the forcing vanish on
complementary parts of the chain. -/
theorem term (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1)
    (he : aux n s u = groundEnergy (aux n s) • u) (v : Sector n) (i : Fin (n+1)) :
    ‖response n s v i‖*‖forcing n u i‖ ≤ 660*(n:ℝ)^9*‖u‖*‖v‖ := by
  have ht := sub_nonneg.mpr hs.2.le
  by_cases hi : paired n i.val
  · have h₁ := mul_le_mul (PiLp.norm_apply_le (response n s v) i)
      (forcing_pair hr.large ⟨hs.1.le,hs.2⟩ he i hi) (norm_nonneg _) (norm_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_right (response_bound hr hs v)
      (show 0 ≤ 16*(n:ℝ)^6*‖u‖ by positivity)
    linarith only [h₁,h₂,show 0 ≤ (n:ℝ)^9*‖u‖*‖v‖ by positivity]
  have h₁ := off_response hr hs v i hi
  have h₂ := (PiLp.norm_apply_le (forcing n u) i).trans (forcing_bound hr.large u)
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Inner product estimate uniform in time, including arbitrarily short
remaining distances to the terminal crossing. -/
theorem dual_bound (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1)
    (he : aux n s u = groundEnergy (aux n s) • u) (v : Sector n) :
    ‖⟪response n s v,forcing n u⟫_ℂ‖ ≤ 1320*(n:ℝ)^10*‖u‖*‖v‖ := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hr.large; omega)
  have h (i : Fin (n+1)) : ‖⟪response n s v i,forcing n u i⟫_ℂ‖ ≤
      660*(n:ℝ)^9*‖u‖*‖v‖ :=
    (norm_inner_le_norm _ _).trans (term hr hs he v i)
  rw [PiLp.inner_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 660*(n:ℝ)^9*‖u‖*‖v‖ by positivity)]

/-- An inverse on the derivative source has polynomial norm independent
of the gap collapse at the endpoint. -/
theorem stable_response (hr : Prepared n) (hs : s ∈ Ioo (0:ℝ) 1)
    (he : aux n s u = groundEnergy (aux n s) • u) :
    ‖response n s (velocity n u)‖ ≤ 1320*(n:ℝ)^10*‖u‖ := by
  have hp : band n s u = u := ((at_time hr hs).fixes_iff u).mpr he
  have h₀ : response n s u = 0 := by
    have h : response n s*band n s = 0 := (at_time hr hs).reduced_proj
    have hz : response n s (band n s u) = 0 := DFunLike.congr_fun h u
    rwa [hp] at hz
  have hf : response n s (forcing n u) = response n s (velocity n u) := by
    rw [forcing,map_sub,map_smul_of_tower,h₀,smul_zero,sub_zero]
  let v := response n s (velocity n u)
  have hself : IsSelfAdjoint (response n s) := IsSelfAdjoint.cfc
  have h := dual_bound hr hs he v
  rw [← hself.star_eq,star_eq_adjoint,adjoint_inner_left,hf] at h
  change ‖⟪v,v⟫_ℂ‖ ≤ _ at h
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [Complex.norm_pow,RCLike.norm_ofReal,abs_norm] at h
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv,norm_zero]
    positivity
  exact le_of_mul_le_mul_right (by rw [← sq];exact h) (norm_pos_iff.mpr hv)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
