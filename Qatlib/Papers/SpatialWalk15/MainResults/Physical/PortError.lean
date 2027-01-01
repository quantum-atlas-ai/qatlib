/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Network
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corrected endpoint estimates on the physical network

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

/-- The reverse matrix element inherits the quadratic precision by
Hermiticity of both operators and orthogonality of the two ports. -/
theorem Network.coupling (h : Network H A s x y a b) :
    ‖(a:ℂ)-⟪s,op H x⟫_ℂ‖ ≤ b^2 := by
  rcases h with ⟨hd,hp,hx,_,ho,_,_,_,hv⟩
  have ht := norm_inner_le_norm (𝕜 := ℂ) x (op A (op H s) - (a:ℂ) • (x+y))
  rw [hx.1,one_mul,inner_sub_right,inner_smul_right,inner_add_right,unit_inner hx.1,
    ho,add_zero,mul_one,← test_hermitian hp,hx.2.1,← test_hermitian hd.1] at ht
  have hu := ht.trans hv
  rw [norm_sub_rev,← Complex.norm_conj,map_sub,Complex.conj_ofReal,inner_conj_symm]
  exact hu

/-- The correction sees a residual potential proportional to the
small initial port overlap. -/
theorem Port.potential (h : Port H A s x b) :
    op A (trial (remainder H s) x) = x - ⟪s,x⟫_ℂ • op A s := by
  rw [trial,remainder,map_sub op,_root_.sub_apply,apply_target,
    map_add,map_sub,map_smul,h.2.1,h.2.2.1,zero_sub,sub_eq_add_neg]

/-- The first two terms in the corrected action have quadratic size. -/
theorem Network.port_effect (h : Network H A s x y a b) :
    ‖(⟪s,x⟫_ℂ • op A s + ((a:ℂ)-⟪s,op H x⟫_ℂ) • s)‖ ≤ b^2+b^2 := by
  have hu := h.coupling
  rcases h with ⟨hd,_,hx,_,_,_,hs,_⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hd.2.1,mul_one]
  refine add_le_add ?_ hu
  rw [sq]
  exact mul_le_mul hx.2.2.2 hs (norm_nonneg _) hd.2.2.1

/-- Acting on a corrected endpoint and adding the desired coupling
to the corrected central ray has small norm. -/
theorem Network.endpoint (h : Network H A s x y a b) :
    ‖op (networkFrame H A) (trial (remainder H s) x) +
      (a:ℂ) • trial (remainder H s) s‖ ≤ 4*b^2 := by
  have he := h.port_effect
  rcases h with ⟨hd,_,hx,_,_,ha,_⟩
  have ht : ‖(a:ℂ) • op (remainder H s) s‖ ≤ b^2 := by
    rw [scale_norm,sq]
    have hu := hd.remainder_bound s
    rw [hd.2.1,mul_one] at hu
    exact mul_le_mul ha hu (norm_nonneg _) hd.2.2.1
  have hu := (norm_sub_le _ _).trans (add_le_add he (hd.quadratic hx.1))
  have hv := (norm_add_le _ _).trans (add_le_add hu ht)
  rw [network_action H A hd.2.1,hx.potential,trial]
  rw [sub_smul] at hv
  convert hv.trans_eq (show b^2+b^2+b^2+b^2 = 4*b^2 by ring) using 2
  module

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
