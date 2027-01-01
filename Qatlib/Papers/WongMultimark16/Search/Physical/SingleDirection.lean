/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BandFilter
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One search direction in an interval, even with other dark states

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


/-- Within the invariant search subspace a linear functional detects all
nonzero components in a spectral band. -/
def Detected (h : H.IsHermitian) (S : Submodule ℂ (EuclideanSpace ℂ V)) (μ η : ℝ) :=
  ∃ g : EuclideanSpace ℂ V →ₗ[ℂ] ℂ, ∀ x ∈ S, InBand h μ η x → g x = 0 → x = 0

/-- A detected nonzero component is a genuine eigenvector. -/
theorem Detected.mode (hd : Detected h S μ η) (hS : ∀ v ∈ S, op H v ∈ S)
    (hx : x ∈ S) (hb : InBand h μ η x) (hn : x ≠ 0) :
    ∃ e : ℝ, |e-μ| < η ∧ op H x = (e:ℂ) • x := by
  obtain ⟨g,hg⟩ := hd
  let z := g (op H x)/g x
  have hz : g x ≠ 0 := fun he => hn (hg _ hx hb he)
  have he : op H x = z • x := by
    apply sub_eq_zero.mp
    apply hg _ (S.sub_mem (hS _ hx) (S.smul_mem z hx)) (hb.action.difference hb z)
    rw [map_sub,map_smul,smul_eq_mul,show z*g x = g (op H x) from div_mul_cancel₀ _ hz,sub_self]
  obtain ⟨i,hi⟩ := positive_mass h (norm_pos_iff.mpr hn)
  have hc : h.eigenvectorBasis.repr x i ≠ 0 := by
    intro hu
    simp [hu] at hi
  have ha := action_at h x i
  rw [he,map_smul,PiLp.smul_apply,smul_eq_mul] at ha
  exact ⟨h.eigenvalues i,lt_of_not_ge (fun hl => hc (hb i hl)),by
    rw [he,mul_right_cancel₀ hc ha]⟩

/-- An actual, possibly unnormalized, eigenvector close to the stated
direction, with an explicit energy interval. -/
def Mode (H : Matrix V V ℂ) (μ η a : ℝ) (x : EuclideanSpace ℂ V) :=
  ∃ (e : ℝ) (u : EuclideanSpace ℂ V),
    |e-μ| < η ∧ u ≠ 0 ∧ op H u = (e:ℂ) • u ∧ ‖u-x‖ ≤ a

/-- Select a real eigenstate from the common input. Membership of the
common input in the invariant subspace suffices. -/
theorem Detected.select_mode (hd : Detected h S μ η) (hS : ∀ v ∈ S, op H v ∈ S)
    (hx : x ∈ S) (hp : 0 < η) (hs : 2*η ≤ |μ-ν|)
    (hi : ‖op H (x+y) - (μ:ℂ) • (x+y)‖ ≤ ε)
    (ho : ‖op H (x-y) - (ν:ℂ) • (x-y)‖ ≤ ε)
    (ha : 2*ε ≤ η*a) (hb : a < ‖x+y‖) : Mode H μ η a (x+y) := by
  have he := (mul_le_mul_iff_right₀ hp).mp ((isolate_error h hp hs hi ho).trans ha)
  have hn : isolate h μ η x ≠ 0 := by
    intro hz
    rw [hz,zero_sub,norm_neg] at he
    exact hb.not_ge he
  obtain ⟨e,h₁,h₂⟩ := hd.mode hS (select_mem h hS hx _) (isolated h μ η x) hn
  exact ⟨e,isolate h μ η x,h₁,hn,h₂,he⟩

/-- Changing the reference vector adds exactly the reference error bound. -/
theorem Mode.change (h : Mode H μ η a x) (he : ‖x-y‖ ≤ b) : Mode H μ η (a+b) y := by
  obtain ⟨e,u,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨e,u,h₁,h₂,h₃,(norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add h₄ he)⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
