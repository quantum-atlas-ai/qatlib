/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An effective projector with a checkable sufficient closeness condition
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


/-- A branch-free estimate of projector distance in terms
of the two directed transitions. -/
theorem two_transitions (hp : Projector P) (hq : Projector Q) :
    ‖P-Q‖ ≤ ‖(1-Q)*P‖ + ‖(1-P)*Q‖ := by
  have he : P-Q = ((1-Q)*P)ᴴ - (1-P)*Q := by
    rw [conjTranspose_mul,hp.1.eq,hq.complement.1.eq,mul_sub,sub_mul,mul_one,one_mul]
    abel
  calc
    _ = ‖((1-Q)*P)ᴴ - (1-P)*Q‖ := congrArg norm he
    _ ≤ _ := (norm_sub_le _ _).trans_eq (by rw [← star_eq_conjTranspose,norm_star])

/-- Taking square roots in a dimension-dependent column estimate. -/
theorem root_estimate (hx : 0 ≤ x) (h : y^2 ≤ (m:ℝ)*x^2) :
    y ≤ Real.sqrt m * x := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact h

/-- A sufficient numerical condition for the effective region
to obey the strict projector-distance premise in Theorem 1. -/
theorem cluster_close {d r : ι → ℂ} (ha : Diagonalizes A e d)
    (hb : Diagonalizes B f r) (hg : 0 < gap) (hs : Separated d J gap)
    (hx : (Real.sqrt J.card + Real.sqrt (cluster d r J gap).card) *
      (‖A-B‖ / (gap/2)) < 1) :
    ‖region e J - region f (cluster d r J gap)‖ < 1 := by
  have hh : 0 < gap/2 := by positivity
  have h₁ := region_transfer ha hb hh (outside_cluster d r J gap)
  have h₂ := region_transfer hb ha hh (inside_cluster hs r)
  rw [norm_sub_rev B] at h₂
  rw [add_mul] at hx
  have hn : 0 ≤ ‖A-B‖/(gap/2) := by positivity
  exact (two_transitions (region_projector e J)
    (region_projector f (cluster d r J gap))).trans_lt
    ((add_le_add (root_estimate hn h₁) (root_estimate hn h₂)).trans_lt hx)

/-- The effective spectral projector estimate with the
paper's rank factor and no loss from the complement rank. -/
theorem cluster_bound {d r : ι → ℂ} (ha : Diagonalizes A e d)
    (hb : Diagonalizes B f r) (hg : 0 < gap) (hρ : Density ρ) (h : trace (ρ*region e J) = 1)
    (hd : ‖region e J-region f (cluster d r J gap)‖ < 1) :
    ‖region e J-region f (cluster d r J gap)‖^2 ≤
      (J.card:ℝ)*(2*‖A-B‖/gap)^2 := by
  refine (region_distance ha hb (half_pos hg) (outside_cluster _ _ _ _) hρ h hd).trans_eq ?_
  rw [show ‖A-B‖/(gap/2) = 2*‖A-B‖/gap by ring]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
