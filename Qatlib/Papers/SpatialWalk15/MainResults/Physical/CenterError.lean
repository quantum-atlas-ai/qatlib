/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PortError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Central-ray error and dynamics of the network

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

/-- The central corrected ray is exactly D applied to the input. -/
theorem central_trial (H : Matrix V V ℂ) (hs : ‖s‖ = 1) :
    trial (remainder H s) s = op H s := by
  rw [trial,remainder,map_sub,_root_.sub_apply,apply_target,unit_inner hs,one_smul,
    add_sub_cancel]

/-- Norm bound on the coupling to an endpoint correction. -/
theorem endpoint_remainder (h : NearProjector H s b) (ha : |a| ≤ b) (hx : ‖x‖ = 1) :
    ‖(a:ℂ) • op (remainder H s) x‖ ≤ b^2 := by
  have hu := h.remainder_bound x
  rw [hx,mul_one] at hu
  rw [scale_norm,sq]
  exact mul_le_mul ha hu (norm_nonneg _) h.2.2.1

/-- The corrected central state couples to the sum of the two ports
with quadratic error. -/
theorem Network.center (h : Network H A s x y a b) :
    ‖op (networkFrame H A) (trial (remainder H s) s) +
      (a:ℂ) • (trial (remainder H s) x + trial (remainder H s) y)‖ ≤ 5*b^2 := by
  rcases h with ⟨hd,_,hx,hy,_,ha,_,he,hu⟩
  have hi : ‖-((⟪s,op H s⟫_ℂ-1) • s)‖ ≤ b^2 := by
    rwa [norm_neg,norm_smul,hd.2.1,mul_one]
  have h₀ := (norm_sub_le _ _).trans (add_le_add hi hu)
  have h₁ := (norm_sub_le _ _).trans (add_le_add h₀ (hd.quadratic hd.2.1))
  have h₂ := (norm_add_le _ _).trans (add_le_add h₁ (endpoint_remainder hd ha hx.1))
  have h₃ := (norm_add_le _ _).trans (add_le_add h₂ (endpoint_remainder hd ha hy.1))
  rw [network_action H A hd.2.1,central_trial H hd.2.1,trial,trial]
  convert h₃.trans_eq (show b^2+b^2+b^2+b^2+b^2 = 5*b^2 by ring) using 2
  module

/-- The three corrected trial states satisfy a common error budget. -/
theorem Network.chain (h : Network H A s x y a b) :
    ChainTest (shifted (-(H+A)) (-1)) (trial (remainder H s) x) (trial (remainder H s) s)
      (trial (remainder H s) y) a (5*b^2) := by
  have he : 4*b^2 ≤ 5*b^2 := by linarith [sq_nonneg b]
  exact ⟨h.endpoint.trans he,h.symm.endpoint.trans he,h.center⟩

/-- Phase-resolved transfer on the original network at the predicted
time. -/
theorem Network.arrival (h : Network H A s x y a b) (ht : 0 ≤ t)
    (he : Real.sqrt 2*a*t = Real.pi) :
    ‖walk (-(H+A)) t x - (-phase (-1) t) • y‖ ≤ 4*b + 15*t*b^2 := by
  have hu := h.chain
  rcases h with ⟨hd,hp,hx,hy,_⟩
  have hr := hd.remainder_bound
  exact (hu.arrive (hd.1.add hp).neg ht (trial_close hr hx.1) (trial_close hr hy.1)
    (trial_close hr hd.2.1) he).trans_eq (by ring)

/-- Uniform trajectory of the measured probability. -/
theorem Network.curve (h : Network H A s x y a b) (ht : 0 ≤ t) :
    |‖⟪y,walk (-(H+A)) t x⟫_ℂ‖^2 - Real.sin (Real.sqrt 2*a*t/2)^4| ≤
      10*b + 30*t*b^2 := by
  have hu := h.chain
  rcases h with ⟨hd,hp,hx,hy,ho,_⟩
  have hr := hd.remainder_bound
  have hf : ⟪y,x⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have hv : ‖⟪y,s⟫_ℂ‖ ≤ b := by rw [← inner_conj_symm,Complex.norm_conj]; exact hy.2.2.2
  exact (hu.weight (hd.1.add hp).neg ht (trial_close hr hx.1) (trial_close hr hy.1)
    (trial_close hr hd.2.1) hx.1 hy.1 hf hv).trans_eq (by ring)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
