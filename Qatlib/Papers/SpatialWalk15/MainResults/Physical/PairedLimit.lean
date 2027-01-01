/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LiftColumn
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quantitative obstruction to one rate working on both marked types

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
variable {q l : ℕ} {γ : ℝ}
variable {G : SimpleGraph V} {α β : Label} {f : V × Label → ℂ}

/-- The inverse response difference requires only one fiber, at every
base size and independently of the edges of the base graph. -/
theorem witness (G : SimpleGraph V) (i : V) (hd : 2 < D) :
    ∃ y : EuclideanSpace ℂ (V × Label),
      ⟪initial (V × Label),y⟫_ℂ = 0 ∧
      loss (scaledGraph (expanded G) D) y = ket (i,first)-ket (i,second) ∧
      (⟪ket (i,first)+ket (i,second),y⟫_ℂ).re = 2/denominator D := by
  have hp := (denominator_bounds hd).1
  have hn : (denominator D:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨(denominator D:ℂ)⁻¹ • liftColumn i D,?_,?_,?_⟩
  · rw [inner_smul_right,lift_normal,mul_zero]
  · rw [loss,map_smul,← smul_sub]
    exact (congrArg (fun x => (denominator D:ℂ)⁻¹ • x)
      (lift_equation G i hd)).trans (inv_smul_smul₀ hn _)
  rw [inner_smul_right,lift_read,← div_eq_inv_mul,
    ← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.ofReal_re]

/-- If both marked vertices are detectable at one rate, their common
amplitude threshold is at most a constant times D³/√n. -/
theorem simultaneous (hg : Gap (scaledGraph (expanded G) D) (initial (V × Label)) (17/18))
    (hd : 2 < D) (hs : 0 ≤ δ) (hr : ρ (Fintype.card (V × Label)) ≤ δ/2)
    (hu : ρ (Fintype.card (V × Label)) ≤ 1/2)
    (ha : δ^2 ≤ hit (expanded G) (i,first) γ a)
    (hb : δ^2 ≤ hit (expanded G) (i,second) γ b) :
    δ ≤ 144*D^3*ρ (Fintype.card (V × Label)) := by
  obtain ⟨y,hy,hz,he⟩ := witness G i hd
  have hp := rho_pos (Fintype.card_pos_iff.mpr (show Nonempty (V × Label) from ⟨(i,first)⟩))
  have ht := pair_window hg (by linarith) hs hr hu hy hz ha hb
  obtain ⟨h₁,h₂⟩ := denominator_bounds hd
  rw [he,div_mul_eq_mul_div,div_le_iff₀ h₁] at ht
  linarith [mul_le_mul_of_nonneg_right h₂ hp.le]

/-- At least one of the two targets is hard at every time, even
though the particular choice may depend on the rate. -/
theorem incompatible (hg : Gap (scaledGraph (expanded G) D) (initial (V × Label)) (17/18))
    (hd : 2 < D) (hs : 0 < δ) (hr : ρ (Fintype.card (V × Label)) ≤ δ/2)
    (hu : ρ (Fintype.card (V × Label)) ≤ 1/2)
    (hw : 144*D^3*ρ (Fintype.card (V × Label)) < δ) (i : V) (γ : ℝ) :
    ∃ a : Label, ∀ t, hit (expanded G) (i,a) γ t < δ^2 := by
  by_contra! he
  obtain ⟨t,ht⟩ := he first
  obtain ⟨t',ht'⟩ := he second
  exact hw.not_ge (simultaneous hg hd hs.le hr hu ht ht')

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
