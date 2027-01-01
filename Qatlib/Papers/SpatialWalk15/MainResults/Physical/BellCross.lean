/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TripleRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Degree imbalance in the antisymmetric Bell channel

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

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- The antisymmetric combination of the two receiver sites. -/
def antisymmetric (i j : V) := signedPair (ket i) (ket j) (-1)

/-- Actual matrix element from the center to either signed pair. -/
theorem Triple.crossing (ht : Triple G l i j) (hd : 0 < d) (hw : 0 < valence G l)
    (σ : ℝ) :
    ⟪signedPair (ket i) (ket j) σ,op (bellMatrix G l i j d) (outside {l,i,j})⟫_ℂ =
      ((ρ 2 * ρ (Fintype.card V - 3) * (-d⁻¹) * (valence G i + σ*valence G j):ℝ):ℂ) := by
  obtain ⟨_,hi,hj⟩ := ht.rows hd hw
  rw [signedPair,inner_smul_left,inner_add_left,inner_smul_left,Complex.conj_ofReal,
    Complex.conj_ofReal,hi,hj]
  push_cast
  ring

/-- Coupling to the symmetric Bell target. -/
theorem Triple.bright (ht : Triple G l i j) (hd : 0 < d) (hw : 0 < valence G l) :
    ⟪bell i j,op (bellMatrix G l i j d) (outside {l,i,j})⟫_ℂ =
      ((ρ 2 * ρ (Fintype.card V - 3) * (-d⁻¹) * (valence G i + valence G j):ℝ):ℂ) := by
  rw [bell,ht.crossing hd hw,one_mul]

/-- Equation for the entry discussed in note 23, with the center
in the bra as in the source. -/
theorem Triple.dark (ht : Triple G l i j) (hd : 0 < d) (hw : 0 < valence G l) :
    ⟪outside {l,i,j},op (bellMatrix G l i j d) (antisymmetric i j)⟫_ℂ =
      ((ρ 2 * ρ (Fintype.card V - 3) * (-d⁻¹) * (valence G i - valence G j):ℝ):ℂ) := by
  apply reflect_real (H := bellMatrix G l i j d) (((star_hermitian G l d).add (three_hermitian l i j)).neg)
  rw [antisymmetric,ht.crossing hd hw,neg_one_mul,sub_eq_add_neg]

/-- For equal receiver degrees the entry is exactly zero. -/
theorem Triple.equal_degrees (ht : Triple G l i j) (hd : 0 < d) (hw : 0 < valence G l)
    (he : valence G i = valence G j) :
    ⟪outside {l,i,j},op (bellMatrix G l i j d) (antisymmetric i j)⟫_ℂ = 0 := by
  rw [ht.dark hd hw,he,sub_self,mul_zero,Complex.ofReal_zero]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
