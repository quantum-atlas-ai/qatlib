/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutSignal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy differences and the two retained sources of readout bias

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Readout

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {α β γ η ξ : ℂ}
variable {v₀ v₁ w₀ w₁ r₀ r₁ : EuclideanSpace ℂ (Fin D)}
variable {j k₀ k₁ : Fin D}


/-- The residual on either matched eigenline is controlled by the generator distance. -/
theorem remainder_bound (he : Energies F e u) (hr : Energies G f r)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) (hk : |r k₀-u i| ≤ gap/2) :
    ‖remainder (f k₀) (e i)‖ ≤ 2*‖F-G‖/gap := by
  rw [DirectPhase.reversed (e.orthonormal.1 i) (f.orthonormal.1 k₀)]
  exact nearby_remainder he hg hs (f.orthonormal.1 _) (hr _) hk

/-- The distance of the measured pair from the effective phase involves the sum
of two squared errors, even in the presence of additional energy levels. -/
theorem matched (hG : G.IsHermitian) (he : Energies F e u) (hr : Energies G f r)
    (hg : 0 < gap) (hij : i ≠ j) (hi : EnergyGap u {i} gap) (hj : EnergyGap u {j} gap)
    (hk : |r k₀-u i| ≤ gap/2) (hl : |r k₁-u j| ≤ gap/2) (t : ℝ) :
    ‖signal (HamiltonianEvolution G t) (e i) (e j) - phase (t*(r k₁-r k₀))‖ ≤
      128*(‖F-G‖/gap)^2 := by
  have hh := signal_error (hamiltonianEvolution_unitary hG t)
    (e.orthonormal.1 i) (e.orthonormal.1 j) (e.inner_eq_zero hij)
    (phase_norm _) (phase_norm _) (eigenphase (hr k₀) t) (eigenphase (hr k₁) t)
  rw [orientation] at hh
  have hu := pow_le_pow_left₀ (norm_nonneg _) (remainder_bound he hr hg hi hk) 2
  have hv := pow_le_pow_left₀ (norm_nonneg _) (remainder_bound he hr hg hj hl) 2
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hh,hu,hv]

/-- Compare to the true energy difference on the circle. This handles the branch cut
by taking the argument of the relative phase. -/
theorem relative {a : ℂ} {d : ℝ} (h : ‖a-phase (t*x)‖ ≤ d) (hd : d < 1) (y : ℝ) :
    a ≠ 0 ∧ |(a*phase (-(t*y))).arg| ≤ 4*(d+|t| * |x-y|) := by
  have hh : ‖a-phase (t*y)‖ ≤ d+|t| * |x-y| := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (phase (t*x)) _).trans (add_le_add h ?_)
    exact (phase_lipschitz _ _).trans_eq (by rw [← mul_sub,abs_mul])
  refine ⟨(circle h hd).1,(argument_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  have hp : phase (t*y)*phase (-(t*y)) = 1 := by
    rw [← phase_add,add_neg_cancel]
    simp [phase]
  rwa [← hp,← sub_mul,norm_mul,phase_norm,mul_one]

/-- A deterministic error budget in radians, before division by the base duration. -/
theorem true_angle (hG : G.IsHermitian) (he : Energies F e u) (hr : Energies G f r)
    (hg : 0 < gap) (hij : i ≠ j) (hi : EnergyGap u {i} gap) (hj : EnergyGap u {j} gap)
    (hk : |r k₀-u i| ≤ gap/2) (hl : |r k₁-u j| ≤ gap/2) (hb : ‖F-G‖ ≤ gap/16)
    (t : ℝ) :
    let a := signal (HamiltonianEvolution G t) (e i) (e j)
    a ≠ 0 ∧ |(a*phase (-(t*(u j-u i)))).arg| ≤
      4*(128*(‖F-G‖/gap)^2 + |t| * (|r k₀-u i|+|r k₁-u j|)) := by
  have hh : ‖F-G‖/gap ≤ 1/16 := (div_le_iff₀ hg).mpr (by linarith only [hb])
  have hu : 128*(‖F-G‖/gap)^2 < 1 := by
    linarith only [pow_le_pow_left₀ (by positivity) hh 2]
  have ha : |r k₁-r k₀-(u j-u i)| ≤ |r k₀-u i|+|r k₁-u j| := by
    rw [sub_sub_sub_comm,add_comm]
    exact abs_sub _ _
  have ht := relative (matched hG he hr hg hij hi hj hk hl t) hu (u j-u i)
  exact ⟨ht.1,ht.2.trans (by gcongr)⟩

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
