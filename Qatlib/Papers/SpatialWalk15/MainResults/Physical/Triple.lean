/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Far endpoints and the Bell-state measurement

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

variable {G : SimpleGraph V} {i j l : V}

/-- The Bell target is a unit vector on distinct sites. -/
theorem bell_unit (he : i ≠ j) : ‖bell i j‖ = 1 := by
  have hp := rho_pos (by decide : 0 < 2)
  have hf : ⟪ket i,ket j⟫_ℂ = 0 := by rw [read_ket,ket_at,ite_eq_right he]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [bell,signedPair,Complex.ofReal_one,one_smul,scale_norm,abs_of_pos hp,mul_pow,
    norm_add_sq (𝕜 := ℂ),hf,map_zero,ket_norm,ket_norm,rho_sq]
  norm_num

/-- The two receivers contribute their complex amplitudes coherently. -/
theorem bell_amplitude (i j : V) (x : EuclideanSpace ℂ V) :
    ⟪bell i j,x⟫_ℂ = (ρ 2:ℂ)*(x i+x j) := by
  rw [bell,signedPair,Complex.ofReal_one,one_smul,inner_smul_left,Complex.conj_ofReal,
    inner_add_left,read_ket,read_ket]

/-- Suppressing the two separate receiver amplitudes also suppresses
the overlap with the desired coherent superposition. -/
theorem bell_upper (hi : ‖⟪ket i,x⟫_ℂ‖ ≤ b) (hj : ‖⟪ket j,x⟫_ℂ‖ ≤ b) :
    ‖⟪bell i j,x⟫_ℂ‖^2 ≤ (2*b)^2 := by
  rw [bell_amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos (by decide : 0 < 2))]
  rw [read_ket] at hi hj
  have hp := rho_pos (by decide : 0 < 2)
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  exact (mul_le_of_le_one_left (norm_nonneg _) (rho_le (by decide : 0 < 2))).trans
    ((norm_add_le _ _).trans (by linarith))

/-- All three local trial identities follow from actual graph separation. -/
theorem triple_local (hh : H.IsHermitian) (hs : Supported G H)
    (ht : TriangleFreeAt G l) (hi : TriangleFreeAt G i) (hj : TriangleFreeAt G j)
    (hl : Far G l i) (hr : Far G l j) (hf : Far G i j) :
    LocalPotential H (threeSites l i j) (ket l) ∧
      LocalPotential H (threeSites l i j) (ket i) ∧
      LocalPotential H (threeSites l i j) (ket j) := by
  refine ⟨((single_local hh hs ht).add_mark hs hl).add_mark hs hr,?_,?_⟩
  · rw [threeSites,add_comm (mark l) (mark i)]
    exact ((single_local hh hs hi).add_mark hs hl.symm).add_mark hs hf
  rw [threeSites,add_comm _ (mark j),← add_assoc]
  exact ((single_local hh hs hj).add_mark hs hr.symm).add_mark hs hf.symm

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
