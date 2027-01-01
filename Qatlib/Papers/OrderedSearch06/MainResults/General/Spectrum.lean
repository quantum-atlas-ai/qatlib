/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Coordinates
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The input Fourier power depends only on pairwise state overlaps
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}


variable [Fintype ι]

/-- Average power of the inverse Fourier sum over all inputs. -/
def power (F : Fin n → QState ι) (z : ℂ) : ℂ :=
  (n:ℂ)⁻¹ * Inner (wave F z) (wave F z)

/-- A scalar form of the input Gram data, independent of the workspace basis. -/
theorem expansion (F : Fin n → QState ι) (z : ℂ) :
    power F z = (n:ℂ)⁻¹ * ∑ j : Fin n, ∑ l : Fin n,
      star ((z^j.val)⁻¹) * (z^l.val)⁻¹ * Inner (F j) (F l) := by
  rw [power,inner_apply]
  congr 1
  simp only [wave,map_sum,map_mul]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [inner_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def]
  ring

/-- Input-independent unitaries may change the address and every
workspace label while preserving this scalar at all frequencies. -/
theorem power_gate [DecidableEq ι] (F : Fin n → QState ι)
    {U : Matrix ι ι ℂ} (hu : U ∈ Matrix.unitaryGroup ι ℂ) (z : ℂ) :
    power (fun j => ApplyGate U (F j)) z = power F z := by
  simp only [expansion,inner_applyGate hu]

/-- Exact distinguishability stated as orthonormality of the output states. -/
def Exact (F : Fin n → QState ι) : Prop :=
  ∀ j l, Inner (F j) (F l) = if j = l then 1 else 0

/-- The final power is identically one on the unit circle for any
orthonormal family, including one with arbitrary unobserved workspace. -/
theorem power_exact [NeZero n] {F : Fin n → QState ι} (h : Exact F)
    {z : ℂ} (hz : ‖z‖ = 1) : power F z = 1 := by
  have he (j : Fin n) : star ((z^j.val)⁻¹) * (z^j.val)⁻¹ = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [hz]
  rw [expansion]
  unfold Exact at h
  simp only [h,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,he,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)]

/-- The scalar visible to the real Laurent coefficients. -/
def profile (F : Fin n → QState ι) (z : ℂ) : ℂ :=
  (power F z + power F (star z)) / 2

/-- The real Laurent terminal condition follows from exact readout. -/
theorem profile_exact [NeZero n] {F : Fin n → QState ι} (h : Exact F)
    {z : ℂ} (hz : ‖z‖ = 1) : profile F z = 1 := by
  rw [profile,power_exact h hz,power_exact h (by simpa using hz : ‖star z‖ = 1)]
  norm_num

end Qatlib.Papers.OrderedSearch06.MainResults.General
