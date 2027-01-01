/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NecessaryRate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing two resonance centers without diagonalizing the graph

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

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}

/-- Self-adjoint symmetry of the two complementary solutions. -/
theorem symmetry (h : Prepared H s w z c ε) (g : Prepared H s v u c ε) :
    ⟪w,u⟫_ℂ = ⟪z,v⟫_ℂ := by
  have he : ⟪z,s⟫_ℂ = 0 := by rw [← inner_conj_symm,h.normal,map_zero]
  have ht := dual h.gap.hermitian z u
  rwa [h.image,g.image,rest,rest,inner_sub_left,inner_smul_left,g.normal,mul_zero,sub_zero,
    inner_sub_right,inner_smul_right,he,mul_zero,sub_zero] at ht

/-- It suffices to solve the complementary equation for a difference
of the two marked kets. Its support may be much smaller. -/
theorem difference (h : Prepared H s w z c ε) (g : Prepared H s v u c ε)
    (hy : ⟪s,y⟫_ℂ = 0) (he : loss H y = w-v) :
    form H z-form H u = (⟪w+v,y⟫_ℂ).re := by
  have hn : ⟪s,z-u-y⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_sub_right,h.normal,g.normal,hy,sub_zero,sub_zero]
  have ht : loss H (z-u-y) = 0 := by
    have hf : loss H (z-u-y) = loss H z-loss H u-loss H y := by
      simp only [loss,map_sub]
      abel
    rw [hf,h.image,g.image,he,rest,rest]
    abel
  have hz := (h.gap.inverse_bound hn).1
  rw [ht,norm_zero] at hz
  have hf : z-u = y := sub_eq_zero.mp
    (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hz (sub_pos.mpr h.gap.bounds.2)))
  have hh : (⟪w,u⟫_ℂ).re = (⟪v,z⟫_ℂ).re := by
    rw [symmetry h g,← inner_conj_symm v z,Complex.conj_re]
  rw [← hf,inner_add_left,inner_sub_right,inner_sub_right,h.energy_inner,g.energy_inner,
    Complex.add_re,Complex.sub_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  linarith

variable {G : SimpleGraph V} {γ : ℝ}

/-- The interval from energy conservation in the original graph
parameters and time convention. -/
theorem graph_window (h : Prepared (scaledGraph G d) (initial V) (ket i) z
    (17/18) (ρ (Fintype.card V))) (hd : 0 < d) (hr : ρ (Fintype.card V) ≤ δ/2)
    (ha : δ^2 ≤ hit G i γ t) :
    |form (scaledGraph G d) z-γ*d| * δ ≤ 72*ρ (Fintype.card V) := by
  have hh := graphWalk_eq G i d (γ*d)
  rw [mul_div_cancel_right₀ _ hd.ne',Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] at hh
  rw [hit,hh,reverse_clock,← read_ket] at ha
  apply resonance_window (a := γ*d) (t := -t) h hr
  exact (le_abs_self δ).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    (by rw [sq_abs]; exact ha))

/-- If two marks succeed at the same rate, even with different clocks,
the corresponding complementary responses must be close. -/
theorem pair_window (h : Gap (scaledGraph G d) (initial V) (17/18)) (hd : 0 < d)
    (hs : 0 ≤ δ) (hr : ρ (Fintype.card V) ≤ δ/2) (hu : ρ (Fintype.card V) ≤ 1/2)
    (hy : ⟪initial V,y⟫_ℂ = 0) (he : loss (scaledGraph G d) y = ket i-ket j)
    (h₁ : δ^2 ≤ hit G i γ a) (h₂ : δ^2 ≤ hit G j γ b) :
    (⟪ket i+ket j,y⟫_ℂ).re * δ ≤ 144*ρ (Fintype.card V) := by
  have hp := rho_pos (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩))
  obtain ⟨z,hz⟩ := h.prepare (ket_norm i) (initial_overlap i) hp hu
  obtain ⟨u,hw⟩ := h.prepare (ket_norm j) (initial_overlap j) hp hu
  rw [← difference hz hw hy he]
  have ht := abs_sub_le (form (scaledGraph G d) z) (γ*d) (form (scaledGraph G d) u)
  rw [abs_sub_comm (γ*d)] at ht
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ht) hs).trans ?_
  linarith [graph_window hz hd hr h₁,graph_window hw hd hr h₂]

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
