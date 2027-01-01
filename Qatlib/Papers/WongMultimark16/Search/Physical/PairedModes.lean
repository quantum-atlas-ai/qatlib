/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SingleDirection
public import Qatlib.Papers.WongMultimark16.Search.Physical.LevelPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovery of both physical eigenvectors from the exchange equations

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {μ ν η : ℝ} {S : Submodule ℂ (EuclideanSpace ℂ V)} {h : H.IsHermitian}


open Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual


/-- The two approximate exchange directions lie near real, nonzero
eigenstates with energies in disjoint intervals. -/
def Directions (H : Matrix V V ℂ) (E δ η a : ℝ) (x y : EuclideanSpace ℂ V) :=
  Mode H (E-δ) η a (x+y) ∧ Mode H (E+δ) η a (x-y)

/-- The two bands are centered at E−δ and E+δ. -/
theorem detect_pair (hl : Detected h S (E-δ) η) (hu : Detected h S (E+δ) η)
    (hS : ∀ z ∈ S, op H z ∈ S) (hx : x ∈ S)
    (hs : 1/2 ≤ ‖x+y‖ ∧ 1/2 ≤ ‖x-y‖) (hp : 0 < η) (hd : η ≤ δ)
    (hi : ‖op H x - (E:ℂ) • x + (δ:ℂ) • y‖ ≤ ε)
    (ho : ‖op H y - (E:ℂ) • y + (δ:ℂ) • x‖ ≤ ε)
    (ha : 4*ε ≤ η*a) (hb : a < 1/2) : Directions H E δ η a x y := by
  have he : 2*η ≤ |E-δ-(E+δ)| :=
    le_trans (by linarith : 2*η ≤ -(E-δ-(E+δ))) (neg_le_abs _)
  have hv : 2*(ε+ε) ≤ η*a := by linarith
  have h₁ : ‖op H (x+y) - ((E-δ:ℝ):ℂ) • (x+y)‖ ≤ ε+ε := by
    convert (norm_add_le _ _).trans (add_le_add hi ho) using 2
    rw [map_add,Complex.ofReal_sub]
    module
  have h₂ : ‖op H (x-y) - ((E+δ:ℝ):ℂ) • (x-y)‖ ≤ ε+ε := by
    convert (norm_sub_le _ _).trans (add_le_add hi ho) using 2
    rw [map_sub,Complex.ofReal_add]
    module
  refine ⟨hl.select_mode (x := x) (y := y) (ν := E+δ) (ε := ε+ε) (a := a)
    hS hx hp he h₁ h₂ hv (hb.trans_le hs.1),?_⟩
  rw [abs_sub_comm] at he
  have ht : ‖op H (x + -y) - ((E+δ:ℝ):ℂ) • (x + -y)‖ ≤ ε+ε := by
    simpa only [sub_eq_add_neg] using h₂
  have hm : ‖op H (x - -y) - ((E-δ:ℝ):ℂ) • (x - -y)‖ ≤ ε+ε := by
    rwa [sub_neg_eq_add]
  have hn : a < ‖x + -y‖ := by rw [← sub_eq_add_neg]; exact hb.trans_le hs.2
  have hd' := hu.select_mode (x := x) (y := -y) (ν := E-δ) (ε := ε+ε) (a := a)
    hS hx hp he ht hm hv hn
  rwa [← sub_eq_add_neg] at hd'

/-- The eigenstate conclusions are stable under perturbing both reference states. -/
theorem Directions.change (h : Directions H E δ η a x y) (hx : ‖x-u‖ ≤ b)
    (hy : ‖y-v‖ ≤ c) : Directions H E δ η (a+(b+c)) u v := by
  constructor
  · apply h.1.change
    rw [show x+y-(u+v) = (x-u)+(y-v) by module]
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  · apply h.2.change
    rw [show x-y-(u-v) = (x-u)-(y-v) by module]
    exact (norm_sub_le _ _).trans (add_le_add hx hy)

/-- An upper bound on the same pair of direction errors. -/
theorem Directions.mono (h : Directions H E δ η a x y) (ha : a ≤ b) :
    Directions H E δ η b x y := by
  constructor
  · obtain ⟨e,z,he,hz,hs,ht⟩ := h.1
    exact ⟨e,z,he,hz,hs,ht.trans ha⟩
  · obtain ⟨e,z,he,hz,hs,ht⟩ := h.2
    exact ⟨e,z,he,hz,hs,ht.trans ha⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
