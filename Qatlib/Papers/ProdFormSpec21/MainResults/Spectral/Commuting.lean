/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Power-independent leakage from a one-step commutator
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- Commuting with an approximant forces near commutation with
the original operator, without a factor counting repetitions. -/
theorem commute_error (hv : V ∈ unitaryGroup ι ℂ) (hc : W*V = V*W)
    (U : Matrix ι ι ℂ) :
    ‖U*V - V*U‖ ≤ 2*‖U-W‖ := by
  have he : U*V - V*U = (U-W)*V - V*(U-W) := by
    rw [sub_mul,mul_sub,hc]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans_eq (by
    rw [CStarRing.norm_mul_mem_unitary _ hv,CStarRing.norm_mem_unitary_mul _ hv,two_mul])

/-- An eigenstate of the original operator stays an
approximate eigenstate after any unitary commuting with a
one-step approximant, with error at most twice the step error. -/
theorem evolved_residual (hv : V ∈ unitaryGroup ι ℂ) (hc : W*V = V*W)
    (hu : ‖u‖ = 1) (he : act U u = a • u) :
    ‖act U (act V u) - a • act V u‖ ≤ 2*‖U-W‖ := by
  have hh := act_le (U*V - V*U) u
  rw [act_sub,act_mul,act_mul,he,map_smul,hu,mul_one] at hh
  exact hh.trans (commute_error hv hc _)

/-- Powers of the same physical step need no approximation
in the commutation identity. -/
theorem step_power (hw : W ∈ unitaryGroup ι ℂ) (L : ℕ) :
    W^L ∈ unitaryGroup ι ℂ ∧ W*W^L = W^L*W :=
  ⟨(unitaryGroup ι ℂ).pow_mem hw L,(show Commute W W from rfl).pow_right L⟩

/-- A uniform-in-time leakage amplitude on a single initial
eigenvector, for arbitrary powers of the step W. -/
theorem Diagonalizes.evolved {d : ι → ℂ} (h : Diagonalizes U e d)
    (hg : 0 < gap) (hs : ∀ i ∈ J, gap ≤ ‖d i-a‖)
    (hw : W ∈ unitaryGroup ι ℂ) (hu : ‖u‖ = 1) (he : act U u = a • u) (L : ℕ) :
    ‖act (region e J) (act (W^L) u)‖ ≤ 2*‖U-W‖/gap := by
  obtain ⟨hv,hc⟩ := step_power hw L
  rw [le_div_iff₀ hg,mul_comm]
  exact (h.residual hg hs _).trans (evolved_residual hv hc hu he)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
