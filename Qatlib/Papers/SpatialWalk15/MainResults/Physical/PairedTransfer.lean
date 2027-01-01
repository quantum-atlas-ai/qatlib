/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SearchCompression
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A dynamical test for the two printed eigenvectors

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

/-- Opposite phases at some real time for any two distinct energies. -/
theorem opposite_time (he : a ≠ b) : ∃ t : ℝ, phase b t = -phase a t := by
  let d := (b-a)/2
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr he.symm) (by norm_num)
  let t := (Real.pi/2)/d
  have ht : d*t = Real.pi/2 := mul_div_cancel₀ _ hd
  obtain ⟨hx,hy⟩ := phases ((a+b)/2) ht
  rw [show (a+b)/2-d = a by unfold d; ring] at hx
  rw [show (a+b)/2+d = b by unfold d; ring] at hy
  exact ⟨t,by rw [hx,hy]⟩

omit [Fintype V] [DecidableEq V] in
/-- Inverting the symmetric and antisymmetric change of coordinates. -/
theorem pair_inverse (w u : EuclideanSpace ℂ V) :
    signedPair (signedPair w u 1) (signedPair w u (-1)) 1 = w ∧
    signedPair (signedPair w u 1) (signedPair w u (-1)) (-1) = u := by
  have he : (ρ 2:ℂ)*(ρ 2:ℂ) = 1/2 := by
    rw [← sq,← Complex.ofReal_pow,rho_sq]
    norm_num
  simp only [signedPair,Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_one_smul]
  constructor
  · rw [← smul_add,smul_smul,he]
    module
  rw [← smul_neg,← smul_add,smul_smul,he]
  module

/-- Opposite phase evolution swaps the two real pair combinations. -/
theorem swap_at (hx : op H x = (a:ℂ) • x) (hy : op H y = (b:ℂ) • y)
    (ht : phase b t = -phase a t) :
    walk H t (signedPair x y (-1)) = phase a t • signedPair x y 1 := by
  rw [signedPair,signedPair,map_smul,map_add,map_smul,eigen hx,eigen hy,ht,
    Complex.ofReal_neg,Complex.ofReal_one]
  module

/-- Two distinct true levels whose states match the printed formula
force large success at some time, irrespective of their precise spacing. -/
theorem pair_implies_success (hh : H.IsHermitian) (hs : ‖s-u‖ ≤ 1/8)
    (hw : ‖w‖ = 1) (hx : op H x = (a:ℂ) • x) (hy : op H y = (b:ℂ) • y)
    (he : a ≠ b) (hu : ‖x-signedPair w u 1‖ ≤ 1/16)
    (hv : ‖y-signedPair w u (-1)‖ ≤ 1/16) :
    ∃ t : ℝ, 1/4 ≤ ‖⟪w,walk H t s⟫_ℂ‖^2 := by
  obtain ⟨r,hr⟩ := opposite_time he
  have hl := signed_close hu hv (σ := -1) (by norm_num)
  have hk := signed_close hu hv (σ := 1) (by norm_num)
  rw [(pair_inverse w u).1] at hk
  rw [(pair_inverse w u).2,norm_sub_rev] at hl
  have hi := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hs hl)
  have hf : ‖walk H r (signedPair x y (-1)) - phase a r • w‖ ≤ 1/16+1/16 := by
    rw [swap_at hx hy hr,← smul_sub,phase_action]
    exact hk
  have ho := (norm_inner_le_norm (𝕜 := ℂ) w (walk H r s - phase a r • w))
  rw [hw,one_mul,inner_sub_right,inner_smul_right,unit_inner hw,mul_one] at ho
  have hm := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (ho.trans (propagate hh r hi hf)))
  rw [phase_norm] at hm
  exact ⟨r,by nlinarith [hm.1]⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
