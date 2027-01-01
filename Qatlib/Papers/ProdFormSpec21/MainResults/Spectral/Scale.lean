/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LayerStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The explicit one-step scale of equations (14) and (15)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace


/-- The pairwise commutator sum α of (15), in the order
with the larger index on the left. -/
def pairs (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) :=
  ∑ j : Fin m, ∑ i : Fin m, if j < i then ‖pfComm (layers i) (layers j)‖ else 0

/-- The nested commutator sum β of (15), with the paper's
weak outer and strict inner index inequalities. -/
def triples (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) :=
  ∑ j : Fin m, ∑ i : Fin m, ∑ l : Fin m,
    if i ≤ l ∧ j < i then ‖pfComm (layers l) (pfComm (layers i) (layers j))‖ else 0

/-- The paper's explicit parameter h at a given step length. -/
def scale (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :=
  pairs layers/2 + 4/3 * (triples layers + 128*pairs layers*‖∑ i, layers i‖)*t

/-- Reversal of the inner commutator changes only the sign. -/
theorem pairs_eq (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) :
    pairs layers = pfCommutatorSum layers := by
  unfold pairs pfCommutatorSum pfComm
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [norm_sub_rev]

/-- Every summand in α is nonnegative. -/
theorem pairs_nonneg (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) :
    0 ≤ pairs layers := by
  unfold pairs
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split <;> positivity))

/-- Every summand in β is nonnegative. -/
theorem triples_nonneg (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) :
    0 ≤ triples layers := by
  unfold triples
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by split <;> positivity)))

/-- The simpler pairwise coefficient never exceeds h at
nonnegative times. -/
theorem scale_lower (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (ht : 0 ≤ t) :
    0 ≤ pairs layers/2 ∧ pairs layers/2 ≤ scale layers t := by
  have := pairs_nonneg layers
  have := triples_nonneg layers
  exact ⟨by positivity,le_add_of_nonneg_right (by positivity)⟩

/-- The physical single step has the required O(h t²) error
with unit constant. This estimate requires no logarithm. -/
theorem one_step (hl : ∀ i, (layers i).IsHermitian) (ht : 0 ≤ t) :
    ‖HamiltonianEvolution (∑ i, layers i) t - step layers t‖ ≤ scale layers t*t^2 := by
  have hh := step_error hl t
  rw [← pairs_eq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (scale_lower layers ht).2 (sq_nonneg _))

/-- The ordinary full operator error of the same repeated
word, used for the short-time branch in (17). -/
theorem total_error (hl : ∀ i, (layers i).IsHermitian) (ht : 0 ≤ t) (L : ℕ) :
    ‖HamiltonianEvolution (∑ i, layers i) (L*t) - step layers t ^ L‖ ≤
      L * scale layers t * t^2 := by
  rw [← pf_evolution_pow]
  have hu := hamiltonianEvolution_unitary (sum_hermitian hl) t
  exact (pf_unitary_power_error _ _ hu (step_unitary hl t) L).trans
    ((mul_le_mul_of_nonneg_left (one_step hl ht) (Nat.cast_nonneg L)).trans_eq (mul_assoc ..).symm)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
