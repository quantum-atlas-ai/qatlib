/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularBound
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing the negative endpoint of the graph spectrum

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}

/-- Add a holding probability of one half, preserving the top eigenvector. -/
def holding (H : Matrix V V ℂ) := (2:ℂ)⁻¹ • (1+H)

omit [Fintype V] in
/-- A real affine change of the Hamiltonian preserves Hermiticity. -/
theorem holding_hermitian (hh : H.IsHermitian) : (holding H).IsHermitian := by
  exact (Matrix.isHermitian_one.add hh).smul
    (show IsSelfAdjoint (2:ℂ)⁻¹ by simp [IsSelfAdjoint])

/-- Eigenvalues are sent to (1+λ)/2. -/
theorem holding_level (he : op H x = (a:ℂ) • x) :
    op (holding H) x = (((1+a)/2:ℝ):ℂ) • x := by
  rw [holding,map_smul,map_add,map_one,_root_.smul_apply,_root_.add_apply,he,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]
  change (2:ℂ)⁻¹ • (x + (a:ℂ) • x) = _
  rw [div_eq_inv_mul]
  module

/-- A contraction with eigenvalue a on a unit vector has |a| at most one. -/
theorem level_abs (hk : ∀ y, ‖op H y‖ ≤ ‖y‖) (hx : ‖x‖ = 1)
    (he : op H x = (a:ℂ) • x) : |a| ≤ 1 := by
  have hu := hk x
  rwa [he,scale_norm,hx,mul_one] at hu

/-- The one-sided spectral condition on a regular graph suffices after
the affine change. In particular eigenvalue −1 is permitted. -/
theorem holding_gap {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (i : ι) (E : ι → ℝ) (hh : H.IsHermitian) (hk : ∀ x, ‖op H x‖ ≤ ‖x‖)
    (hv : ∀ j, op H (e j) = (E j:ℂ) • e j)
    (hi : E i = 1) (hc : 0 ≤ c) (hl : c < 1) (hb : ∀ j, j ≠ i → E j ≤ c) :
    Gap (holding H) (e i) ((1+c)/2) := by
  refine spectral_gap e i (fun j => (1+E j)/2) (holding_hermitian hh)
    (fun j => holding_level (hv j)) (by norm_num [hi]) (by positivity) (by linarith) ?_
  intro j hj
  have hn := (abs_le.mp (level_abs hk (e.orthonormal.norm_eq_one j) (hv j))).1
  rw [abs_le]
  constructor <;> linarith [hb j hj]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
