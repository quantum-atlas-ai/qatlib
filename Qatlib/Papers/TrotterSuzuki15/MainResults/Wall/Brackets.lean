/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Gap
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A Heisenberg Lie algebra on the punctured test space
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}
open Trajectory

/-- Every common Lie-domain map commutes with the scalar i. -/
theorem ad_central (A : Operator (Test δ)) : ad A (central δ) = 0 := by
  apply LinearMap.ext
  intro w
  change A (Complex.I • w) - Complex.I • A w = 0
  rw [map_smul,sub_self]

/-- The bracket has the reverse sign when its arguments are exchanged. -/
theorem reversed (A B : Operator (Test δ)) : ad A B = -ad B A := (neg_sub _ _).symm

/-- The commutator of the two active generators is the central
direction i. This uses the literal derivative on the punctured domain. -/
theorem bracket (δ : ℝ) : ad (forward δ) (backward δ) = central δ := by
  rw [backward,map_sub,show ad (forward δ) (forward δ) = 0 from sub_self _,sub_zero]
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change (ad diff (potential id contDiff_id)) w.val = Complex.I • w.val
  rw [diff_potential]
  apply Packet.ext
  intro x
  rw [potential_eval,complex_eval,show deriv (id : ℝ → ℝ) x = 1 from (hasDerivAt_id x).deriv,Complex.ofReal_one,one_mul]

/-- The commutator acts nontrivially through
the central direction on a domain containing a normalized packet. -/
theorem central_nonzero (hd : 0 < δ) (hb : δ ≤ 1) : central δ ≠ 0 := by
  intro hz
  have h := congrArg (fun A : Operator (Test δ) => A (initial hd hb)) hz
  change Complex.I • initial hd hb = 0 at h
  have he := (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  have hn : ‖initial hd hb‖ = 1 := initial_norm hd hb
  rw [he,norm_zero] at hn
  exact zero_ne_one hn

/-- The three-dimensional real Lie basis consists of the
two active generators and their nonzero bracket. -/
def basis (δ : ℝ) : Fin 3 → Operator (Test δ) := ![forward δ,backward δ,central δ]

/-- The finite family is an actual real basis of its span. -/
theorem independent (hd : 0 < δ) (hb : δ ≤ 1) : LinearIndependent ℝ (basis δ) := by
  have h := central_nonzero hd hb
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_three] at hc
  change c 0 • forward δ + c 1 • backward δ + c 2 • central δ = 0 at hc
  have h₀ : c 0 = 0 := by
    have hh := congrArg (ad (backward δ)) hc
    rw [map_add,map_add,map_smul,map_smul,map_smul,reversed (backward δ) (forward δ),
      bracket,show ad (backward δ) (backward δ) = 0 from sub_self _,ad_central,
      smul_zero,smul_zero,add_zero,add_zero,map_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_right (neg_ne_zero.mpr h)
  have h₁ : c 1 = 0 := by
    have hh := congrArg (ad (forward δ)) hc
    rw [map_add,map_add,map_smul,map_smul,map_smul,bracket,
      show ad (forward δ) (forward δ) = 0 from sub_self _,ad_central,
      smul_zero,smul_zero,zero_add,add_zero,map_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_right h
  rw [h₀,h₁,zero_smul,zero_smul,zero_add,zero_add] at hc
  have h₂ := (smul_eq_zero.mp hc).resolve_right h
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
