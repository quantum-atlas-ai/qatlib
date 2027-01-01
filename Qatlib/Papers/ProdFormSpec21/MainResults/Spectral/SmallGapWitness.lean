/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TiltedCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual small-gap counterexamples to fixed-duration inverse-square error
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
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The actual difference of the two ordered energies at the
midpoint of the tilted drive. -/
def midpointGap (x : ℝ) :=
  let h := drive_hermitian (show pauliZ.IsHermitian from pauliZ_conjTranspose)
    (tilted_hermitian x) (1/2)
  |h.eigenvalues 0-h.eigenvalues 1|

/-- An arbitrarily large endpoint-distance to true minimum-gap
ratio is possible, since even the midpoint gap is small enough. -/
theorem small_gap_example (R : ℝ) (hR : 0 ≤ R) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ x ≤ midpointGap x ∧
      R*midpointGap x < ‖pauliZ-tiltedSpin x‖ := by
  let x := 1/(2*R+1)
  have hx : 0 < x := by unfold x;positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hR])
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hl : x ≤ midpointGap x := tilted_gap hz hx.le hx' 1 (1/2)
    1 (by simp) 0 (by simp)
  have hu : midpointGap x ≤ 2*x := tilted_gap_upper hz hx.le
  have he : (2*R+1)*x = 1 := by
    unfold x
    field_simp
  refine ⟨x,hx,hx',hl,?_⟩
  linarith only [he,hx,mul_le_mul_of_nonneg_left hu hR,tilted_distance hx']

/-- For each required size of the distance-to-gap ratio, first
fix one drive and one positive duration. The full physical
conditions then hold along the tail of grids. No inverse-square
constant exists for the entire projector distance under either
of the two ways of counting the implemented sweep. -/
theorem small_gap_counterexample (R : ℝ) (hR : 0 ≤ R) (i : Fin 2) :
    ∃ x t : ℝ, 0 < x ∧ x ≤ 1 ∧ x ≤ midpointGap x ∧
    R*midpointGap x < ‖pauliZ - tiltedSpin x‖ ∧ 0 < t ∧ t ≤ x/256 ∧
    ∃ U L, 2 ≤ L ∧
      (∀ M ≥ L, AdiabaticConditions (show pauliZ.IsHermitian from pauliZ_conjTranspose)
          (tilted_hermitian x) U t M i (x/2) ∧
        GateCount (tiltedProgram x t M) = 2*M-1 ∧
        x*t^2/(16*M) ≤ tiltedError x t M i ∧ tiltedError x t M i ≤ x*t^2/(4*M)) ∧
      ∀ C : ℝ, 0 ≤ C → ∀ N : ℕ, ∃ M ≥ N, L ≤ M ∧ M ≤ GateCount (tiltedProgram x t M) ∧
        C/(M:ℝ)^2 < tiltedError x t M i ∧
        C/(GateCount (tiltedProgram x t M):ℝ)^2 < tiltedError x t M i := by
  obtain ⟨x,hx,hx',hl,hu⟩ := small_gap_example R hR
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  let t := x/256
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨U,L,hL,hw⟩ := tilted_tail hz hx hx' ht le_rfl i
  refine ⟨x,t,hx,hx',hl,hu,ht,le_rfl,U,L,hL,?_,?_⟩
  · exact fun M hm => ⟨hw M hm,(tilted_program x t (by omega : 0 < M)).2.1,
      tilted_rate hx hx' ht le_rfl (hL.trans hm) i⟩
  intro C hc N
  obtain ⟨M,hm,_,hh⟩ := tilted_exceeds_square hx hx' ht le_rfl i C hc (N+L)
  exact ⟨M,by omega,by omega,hh⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
