/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The three-site network and Charlie's revised couplings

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- The three local on-site potentials. -/
def threeSites (w i j : V) := mark w + mark i + mark j

/-- Change in the two off-diagonal blocks incident with Charlie. -/
def starEdit (H : Matrix V V ℂ) (w : V) := mark w * H + H * mark w

/-- Factor taking 1/d to √2/D_C. -/
def boost (G : SimpleGraph V) (w : V) (d : ℝ) := Real.sqrt 2*d / valence G w

/-- The free matrix after applying the coupling modification. -/
def tunedStar (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (d : ℝ) :=
  scaledGraph G d + ((boost G w d - 1:ℝ):ℂ) • starEdit (scaledGraph G d) w

/-- Physical Hamiltonian at the three sites of the Bell protocol. -/
def bellMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (w i j : V) (d : ℝ) :=
  -(tunedStar G w d + threeSites w i j)

/-- Desired symmetric single excitation of Alice and Bob. -/
def bell (i j : V) := signedPair (ket i) (ket j) 1

/-- Fidelity with the whole target vector when the input excitation
is at Charlie, as required to start the proposed transfer. -/
def bellHit (G : SimpleGraph V) [DecidableRel G.Adj] (w i j : V) (d t : ℝ) :=
  ‖⟪bell i j,walk (bellMatrix G w i j d) t (ket w)⟫_ℂ‖^2

omit [Fintype V] in
/-- Hermiticity of the sum of site energies. -/
theorem three_hermitian (w i j : V) : (threeSites w i j).IsHermitian :=
  (ends_hermitian _ _).add (mark_hermitian _)

/-- The coupling edit affects a row and the conjugate column together. -/
theorem starEdit_hermitian (hh : H.IsHermitian) (w : V) :
    (starEdit H w).IsHermitian := by
  unfold Matrix.IsHermitian starEdit
  rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,hh.eq,(mark_hermitian w).eq,add_comm]

/-- Hermiticity of the revised free operator. -/
theorem star_hermitian (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (d : ℝ) :
    (tunedStar G w d).IsHermitian :=
  (scaled_hermitian G d).add ((starEdit_hermitian (scaled_hermitian G d) w).smul
    (show IsSelfAdjoint ((boost G w d-1:ℝ):ℂ) from Complex.conj_ofReal _))

/-- The physical edit has weight √2/D_C on Charlie's neighbors,
retains weight 1/d on every other edge and adds no new edges. -/
theorem star_entry (G : SimpleGraph V) [DecidableRel G.Adj] (w i j : V) (hd : 0 < d) :
    tunedStar G w d i j =
      if G.Adj i j then
        (if i = w ∨ j = w then ((Real.sqrt 2 / valence G w:ℝ):ℂ) else ((d⁻¹:ℝ):ℂ))
      else 0 := by
  have hr : (boost G w d:ℂ) * ((d⁻¹:ℝ):ℂ) = ((Real.sqrt 2/valence G w:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,boost]
    congr 1
    field_simp
  rw [tunedStar,starEdit,mark,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,graph_entry]
  by_cases he : G.Adj i j
  · have hn := he.ne
    rw [ite_eq_left he,ite_eq_left he,Complex.ofReal_sub,Complex.ofReal_one,← hr]
    split_ifs <;> grind
  simp [he]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
