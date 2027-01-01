/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OracleIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Total occupation and a driver-independent search lower bound

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral


/-- Pointwise conservation in the unmarked evolution. -/
theorem free_mass (hh : H.IsHermitian) (hs : ‖s‖ = 1) (t : ℝ) :
    ∑ i, ‖⟪ket i,walk H t s⟫_ℂ‖^2 = 1 := by
  simp only [read_ket,← EuclideanSpace.norm_sq_eq,walk_norm hh,hs,one_pow]

/-- A nonnegative clock gives a nonnegative integrated occupation. -/
theorem occupation_nonneg (H : Matrix V V ℂ) (s : EuclideanSpace ℂ V) (i : V)
    (ht : 0 ≤ T) : 0 ≤ occupation H s i T :=
  intervalIntegral.integral_nonneg_of_forall ht fun _ => sq_nonneg _

/-- At any common time the free occupations sum to the elapsed time. -/
theorem occupation_total (hh : H.IsHermitian) (hs : ‖s‖ = 1) (T : ℝ) :
    ∑ i, occupation H s i T = T := by
  have hu (i : V) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun r => ‖⟪ket i,walk H r s⟫_ℂ‖^2) volume 0 T :=
    ((continuous_const.inner (trajectory H s)).norm.pow 2).intervalIntegrable 0 T
  unfold occupation
  rw [← intervalIntegral.integral_finsetSum hu]
  simp_rw [free_mass hh hs]
  simp

/-- The integrated return probability cannot exceed elapsed time. -/
theorem response_le (hh : H.IsHermitian) (i : V) (ht : 0 ≤ T) :
    response H i (ket i) T ≤ T := by
  have he : IntervalIntegrable (fun r => ‖⟪ket i,walk H r (ket i)⟫_ℂ‖^2) volume 0 T :=
    ((continuous_const.inner (trajectory H (ket i))).norm.pow 2).intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on ht he
    ((continuous_const (y := (1:ℝ))).intervalIntegrable (μ := volume) _ _) ?_).trans_eq (by simp)
  intro r _
  apply pow_le_one₀ (norm_nonneg _)
  exact (norm_inner_le_norm (𝕜 := ℂ) (ket i) _).trans_eq
    (by rw [walk_norm hh,ket_norm,mul_one])

/-- Difference in the marked amplitudes, in a quadratic form valid
also for vanishing source mass. -/
theorem change_square (hh : H.IsHermitian) (s : EuclideanSpace ℂ V) (i : V) (ht : 0 ≤ T) :
    ‖changeAt H i s (ket i) T‖^2 ≤ T*occupation H s i T := by
  by_cases hz : T = 0
  · simp [changeAt,hz,start]
  have hp := ht.lt_of_ne (Ne.symm hz)
  let d := ‖changeAt H i s (ket i) T‖
  by_cases hd : d = 0
  · change d^2 ≤ _
    rw [hd,zero_pow (by decide : 2 ≠ 0)]
    have := occupation_nonneg H s i ht
    positivity
  have hd' : 0 < d := (norm_nonneg _).lt_of_ne (Ne.symm hd)
  have hu : 2*(T/d)*d ≤ (T/d)^2*occupation H s i T + T :=
    (change_bound hh i s (ket i) ht (div_pos hp hd').le).trans
      (add_le_add le_rfl (response_le (hh.sub (mark_hermitian i)) i ht))
  change d^2 ≤ _
  field_simp at hu
  linarith

/-- Squared success summed over all hidden marks is bounded by
2+2T², for any mark-independent driver and normalized initial state. -/
theorem search_cost (hh : H.IsHermitian) (hs : ‖s‖ = 1) (ht : 0 ≤ T) :
    ∑ i, ‖⟪ket i,walk (H-mark i) T s⟫_ℂ‖^2 ≤ 2+2*T^2 := by
  have he (i : V) (_ : i ∈ Finset.univ) :
      ‖⟪ket i,walk (H-mark i) T s⟫_ℂ‖^2 ≤ 2*‖⟪ket i,walk H T s⟫_ℂ‖^2 +
        2*T*occupation H s i T := by
    have hu := change_square hh s i ht
    rw [changeAt,inner_sub_right] at hu
    have hv := (abs_norm_sub_norm_le ⟪ket i,walk (H-mark i) T s⟫_ℂ ⟪ket i,walk H T s⟫_ℂ)
    have hw := (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans hu
    rw [sq_abs] at hw
    nlinarith [sq_nonneg (‖⟪ket i,walk (H-mark i) T s⟫_ℂ‖-2*‖⟪ket i,walk H T s⟫_ℂ‖)]
  refine (Finset.sum_le_sum he).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,free_mass hh hs,occupation_total hh hs]
  ring

/-- With constant success for every hidden vertex the required time
is at least sqrt(p n)/2 once p n is at least four. -/
theorem common_lower (hh : H.IsHermitian) (hs : ‖s‖ = 1) (ht : 0 ≤ T)
    (hp : ∀ i : V, p ≤ ‖⟪ket i,walk (H-mark i) T s⟫_ℂ‖^2)
    (hn : 4 ≤ p*(Fintype.card V:ℝ)) :
    Real.sqrt (p*Fintype.card V)/2 ≤ T := by
  have hu := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)).trans
    (search_cost hh hs ht)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith⟩

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
