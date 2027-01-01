/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainApprox
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A full-graph criterion for the three-site approximation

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

/-- The deviation of the free operator from its principal approximation. -/
def remainder (D : Matrix V V ℂ) (s : EuclideanSpace ℂ V) := D-target s

/-- The energy frame of the actual network with a local potential. -/
def networkFrame (D P : Matrix V V ℂ) := shifted (-(D+P)) (-1)

/-- Conditions on one endpoint ray, which may be a Bell combination.
No closure of the compressed space is assumed. -/
def Port (D P : Matrix V V ℂ) (s x : EuclideanSpace ℂ V) (b : ℝ) :=
  ‖x‖ = 1 ∧ op P x = x ∧ op P (op D x) = 0 ∧ ‖⟪s,x⟫_ℂ‖ ≤ b

/-- A sufficient condition for a two-endpoint network. The incident
column on s and the mean energy must be accurate on the squared error
scale, whereas the full operator may have first-order error. -/
def Network (D P : Matrix V V ℂ) (s x y : EuclideanSpace ℂ V) (a b : ℝ) :=
  NearProjector D s b ∧ P.IsHermitian ∧ Port D P s x b ∧ Port D P s y b ∧
    ⟪x,y⟫_ℂ = 0 ∧ |a| ≤ b ∧ ‖op P s‖ ≤ b ∧
    ‖⟪s,op D s⟫_ℂ - 1‖ ≤ b^2 ∧ ‖op P (op D s) - (a:ℂ) • (x+y)‖ ≤ b^2

/-- Changing the order of endpoints preserves the criterion. -/
theorem Network.symm (h : Network H A s x y a b) : Network H A s y x a b := by
  rcases h with ⟨hd,hp,hx,hy,ho,ha,hu,he,hv⟩
  rw [add_comm x y] at hv
  exact ⟨hd,hp,hy,hx,by rw [← inner_conj_symm,ho,map_zero],ha,hu,he,hv⟩

/-- Norm bound on the whole deviation. -/
theorem NearProjector.remainder_bound (h : NearProjector H s b) (x : EuclideanSpace ℂ V) :
    ‖op (remainder H s) x‖ ≤ b*‖x‖ := by
  rw [remainder,map_sub,_root_.sub_apply,apply_target]
  exact h.2.2.2 x

/-- The second-order operator contribution for a corrected unit vector. -/
theorem NearProjector.quadratic (h : NearProjector H s b) (hx : ‖x‖ = 1) :
    ‖op (remainder H s) (op (remainder H s) x)‖ ≤ b^2 := by
  have hv := h.remainder_bound x
  rw [hx,mul_one] at hv
  rw [sq]
  exact (h.remainder_bound _).trans (mul_le_mul_of_nonneg_left hv h.2.2.1)

/-- Identity giving the remaining component along the input. -/
theorem input_form (H : Matrix V V ℂ) (hs : ‖s‖ = 1) (x : EuclideanSpace ℂ V) :
    ⟪s,trial (remainder H s) x⟫_ℂ = ⟪s,op H x⟫_ℂ := by
  rw [trial,remainder,map_sub,_root_.sub_apply,apply_target,inner_add_right,
    inner_sub_right,inner_smul_right,unit_inner hs,mul_one]
  ring

/-- Exact residual identity for an arbitrary corrected ray. -/
theorem network_action (H A : Matrix V V ℂ) (hs : ‖s‖ = 1) (x : EuclideanSpace ℂ V) :
    op (networkFrame H A) (trial (remainder H s) x) =
      x-op A (trial (remainder H s) x)-⟪s,op H x⟫_ℂ • s-
        op (remainder H s) (op (remainder H s) x) := by
  have he (y : EuclideanSpace ℂ V) :
      op H y = ⟪s,y⟫_ℂ • s + op (remainder H s) y := by
    rw [remainder,map_sub,_root_.sub_apply,apply_target,add_sub_cancel]
  rw [networkFrame,shifted_eval,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,
    map_neg,_root_.neg_apply,map_add,_root_.add_apply,he (trial _ _),input_form _ hs]
  rw [trial,map_add (op (remainder H s))]
  abel

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
