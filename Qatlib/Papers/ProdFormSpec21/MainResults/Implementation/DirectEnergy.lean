/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.DirectRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual principal argument with the unmatched state contribution retained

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


namespace DirectPhase

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}


/-- The physical overlap error carries a matched phase term and a product
of two quantities that vanish with the step. -/
theorem overlap (hf : F.IsHermitian) (hg : G.IsHermitian)
    (he : Energies F e u) (hr : Energies G f r) (ht : 0 ≤ t) (i l : Fin D) :
    ‖coherence F G (e i) t-1‖ ≤ t*|r l-u i| + t*‖F-G‖*‖remainder (e i) (f l)‖ := by
  rw [coherence,remove_phase (e.orthonormal.1 i) (phase_norm _) (eigenphase (he i) t)]
  refine (first_order (e.orthonormal.1 i) (f.orthonormal.1 l) (eigenphase (hr l) t)
    ((he.evolution t).coeff (f l) i)).trans (add_le_add ?_ ?_)
  · change ‖phase (-t*r l) - phase (-t*u i)‖ ≤ _
    exact (phase_lipschitz _ _).trans_eq (by rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg ht])
  have hh := hermitian_evolution_noncommuting_stability_fintype F G t hf hg
  rw [abs_of_nonneg ht] at hh
  rw [norm_sub_rev]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- The argument has a uniform bound. The second term need not vanish
even when the matched energies coincide. -/
theorem argument (hf : F.IsHermitian) (hg : G.IsHermitian)
    (he : Energies F e u) (hr : Energies G f r) (ht : 0 ≤ t)
    (hp : 0 < gap) (hs : EnergyGap u {i} gap) (hl : |r l-u i| ≤ gap/2) :
    |(coherence F G (e i) t).arg| ≤ 4*t*(|r l-u i|+2*‖F-G‖^2/gap) := by
  have hh := nearby_remainder he hp hs (f.orthonormal.1 l) (hr l) hl
  have hu := (overlap hf hg he hr ht i l).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hh (by positivity)))
  exact (argument_le _).trans ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans_eq (by ring))

end DirectPhase

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
