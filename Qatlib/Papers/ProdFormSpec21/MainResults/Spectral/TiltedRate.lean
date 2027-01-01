/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TiltedBracket
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed-time rate for every positive gap parameter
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

/-- The physical distance in equation (29) for the tilted final generator. -/
def tiltedError (x t : ℝ) (M : ℕ) (i : Fin 2) :=
  totalTrotterError (idealSweep pauliZ (tiltedSpin x) t M)
    (splitSweep pauliZ (tiltedSpin x) t M)
    (level (show pauliZ.IsHermitian from pauliZ_conjTranspose) i)

/-- The same inverse-linear rate persists for every fixed positive
tilt. Both constants refer to the very same two right-endpoint sweeps. -/
theorem tilted_rate (hx : 0 < x) (hx' : x ≤ 1)
    (ht : 0 < t) (h' : t ≤ x/256) (hm : 2 ≤ M) (i : Fin 2) :
    x*t^2/(16*M) ≤ tiltedError x t M i ∧ tiltedError x t M i ≤ x*t^2/(4*M) := by
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hg := tilted_hermitian x
  have ha := (CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary).le
  have hb := tilted_contraction hx.le hx'
  have hp : ‖level hz i‖ ≤ 1 := region_contracts _ _
  have hl := rate_lower hz hg ha hb hp ht.le hm
  have hu := rate_upper hz hg ha hb hp ht.le hm
  rw [tilted_transverse hz hx.le] at hl hu
  have hM : 0 < (M:ℝ) := by positivity
  constructor
  · refine le_trans ?_ hl
    field_simp
    linarith only [h']
  refine hu.trans ?_
  field_simp
  linarith only [h',hx]

/-- Fix the tilt and duration first. Every sufficiently large grid
meets the original relative and smooth spectral requirements, with
a common positive gap x/2 on both actual paths. -/
theorem tilted_tail (hz : pauliZ.IsHermitian) (hx : 0 < x) (hx' : x ≤ 1)
    (ht : 0 < t) (h' : t ≤ x/256) (i : Fin 2) :
    ∃ U L, 2 ≤ L ∧ ∀ M ≥ L, AdiabaticConditions hz (tilted_hermitian x) U t M i (x/2) := by
  refine adiabatic_tail hz (tilted_hermitian x)
    (l2_norm_unitary_le_one QubitPauli.pauliZ_unitary) (tilted_contraction hx.le hx')
    ht (by linarith only [h',hx']) ?_ (half_pos hx) ?_ ?_
  · linarith only [h',tilted_lines hz hx.le hx' i i,hx]
  · linarith only [hx',tilted_distance hx']
  rw [show 2*(x/2) = x by ring]
  exact fun s _ => tilted_gap hz hx.le hx' i s

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
