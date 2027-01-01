/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BellNote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Deleting two sites from the uniform direction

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

/-- Deleting two sites while keeping all other coefficients fixed. -/
theorem delete_two (hi : i ≠ j) :
    fieldState {i,j} (ρ (Fintype.card V)) =
      initial V - (ρ (Fintype.card V):ℂ) • (ket i + ket j) := by
  ext k
  rw [field_at,PiLp.sub_apply,initial_at,PiLp.smul_apply,PiLp.add_apply,ket_at,ket_at]
  by_cases h : k = i
  · subst k
    simp [hi]
  by_cases he : k = j
  · subst k
    simp [hi.symm]
  simp [h,he]

omit [DecidableEq V] in
/-- Normalizing after a deletion costs at most the original deletion
error in addition to that error. -/
theorem normalize_cost (hu : ‖u‖ = 1) (hs : ‖s‖ = 1) (ha : 0 ≤ a)
    (he : ‖(a:ℂ) • u - s‖ ≤ b) : ‖u-s‖ ≤ 2*b := by
  have hv := (abs_norm_sub_norm_le _ _).trans he
  rw [scale_norm,hu,mul_one,abs_of_nonneg ha,hs] at hv
  have hh : ‖u - (a:ℂ) • u‖ ≤ b := by
    have hf : u - (a:ℂ) • u = ((1-a:ℝ):ℂ) • u := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    rw [hf,scale_norm,hu,mul_one,abs_sub_comm]
    exact hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh he).trans_eq (by ring))

/-- Uniform vector error for the actual normalized complement of a pair. -/
theorem deleted_close (hi : i ≠ j) (hn : 2 < Fintype.card V) :
    ‖outside {i,j} - initial V‖ ≤ 4 * ρ (Fintype.card V) := by
  let S : Finset V := {i,j}
  have hp := rho_pos (show 0 < Fintype.card V by omega)
  have hc : 0 < Sᶜ.card := by
    simp [S,Finset.card_compl,hi]
    omega
  have hr := rho_pos hc
  let a := ρ (Fintype.card V) / ρ Sᶜ.card
  have ha : 0 ≤ a := (div_pos hp hr).le
  have he : (a:ℂ) • outside S = fieldState S (ρ (Fintype.card V)) := by
    rw [outside,fieldState,smul_smul,← Complex.ofReal_mul,show a * ρ Sᶜ.card =
      ρ (Fintype.card V) from div_mul_cancel₀ _ hr.ne']
    rfl
  have hv : ‖(a:ℂ) • outside S - initial V‖ ≤ 2*ρ (Fintype.card V) := by
    rw [he,show S = {i,j} from rfl,delete_two hi,sub_right_comm,sub_self,zero_sub,norm_neg,
      scale_norm,abs_of_pos hp,mul_comm]
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact (norm_add_le _ _).trans (by rw [ket_norm,ket_norm]; norm_num)
  exact (normalize_cost (outside_norm hc) (initial_norm (by omega)) ha hv).trans_eq (by ring)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
