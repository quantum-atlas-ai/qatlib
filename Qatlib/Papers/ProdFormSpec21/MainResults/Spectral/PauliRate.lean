/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PauliBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed-duration inverse-linear Trotter error in a single spin
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The actual projector distance (29) between the unsplit and split
right-endpoint sweeps from Z to X, starting on rank i of Z. -/
def spinError (t : ℝ) (M : ℕ) (i : Fin 2) :=
  totalTrotterError (idealSweep pauliZ pauliX t M) (splitSweep pauliZ pauliX t M)
    (level (show pauliZ.IsHermitian from pauliZ_conjTranspose) i)

/-- A fixed positive time as small as desired gives inverse-linear
error in the number of steps. The bounds hold for every M≥2 and
either initial eigenstate, in particular for the ground state. -/
theorem spin_bounds (ht : 0 < t) (h' : t ≤ 1/256) (hm : 2 ≤ M) (i : Fin 2) :
    t^2/(16*M) ≤ spinError t M i ∧ spinError t M i ≤ t^2/(4*M) := by
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hx : pauliX.IsHermitian := pauliX_conjTranspose
  have ha := (CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary).le
  have hb := (CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary).le
  have hp : ‖level hz i‖ ≤ 1 := region_contracts _ _
  have hl := rate_lower hz hx ha hb hp ht.le hm
  have hu := rate_upper hz hx ha hb hp ht.le hm
  rw [transverse_z] at hl hu
  have hM : 0 < (M:ℝ) := by positivity
  constructor
  · refine le_trans ?_ hl
    field_simp
    linarith only [h']
  refine hu.trans ?_
  field_simp
  linarith only [h']

/-- No constant times the inverse square of the sample count can
bound (29) at any one fixed time in this interval. -/
theorem spin_exceeds_square (ht : 0 < t) (h' : t ≤ 1/256)
    (i : Fin 2) (C : ℝ) (L : ℕ) :
    ∃ M ≥ L, 2 ≤ M ∧ C/(M:ℝ)^2 < spinError t M i := by
  obtain ⟨k,hk⟩ := exists_nat_gt (16*C/t^2)
  let M := k+L+2
  have hm : 2 ≤ M := by unfold M;omega
  have hM : 0 < (M:ℝ) := by positivity
  have hmk : (k:ℝ) ≤ M := by exact_mod_cast (show k ≤ M by unfold M;omega)
  refine ⟨M,by unfold M;omega,hm,lt_of_lt_of_le ?_ (spin_bounds ht h' hm i).1⟩
  have hq := (div_lt_iff₀ (by positivity : 0 < t^2)).mp (hk.trans_le hmk)
  field_simp
  linarith only [hq]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
