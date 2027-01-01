/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.EnergyLevel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common exact search plane for the complete graph and Figure 7a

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
variable {β r ω : ℝ}


/-- The two coupled states are the normalized input and the accepted
superposition. E includes any common diagonal shift. -/
def Binary (H : Matrix V V ℂ) (F : Finset V) (x y : EuclideanSpace ℂ V) (E β c : ℝ) :=
  op H x = (E:ℂ) • x - (c:ℂ) • y ∧
  op H y = ((E+β-1:ℝ):ℂ) • y - ((β*c:ℝ):ℂ) • x ∧
  op (oracle F) x = (c:ℂ) • y ∧ op (oracle F) y = y ∧ ‖x‖ = 1 ∧ ‖y‖ = 1

/-- Half of the energy difference of the two diagonal terms. -/
def bias (β : ℝ) := (β-1)/2

/-- Physical half-gap of the invariant search plane. -/
def frequency (β c : ℝ) := Real.sqrt ((bias β)^2 + β*c^2)

/-- Linear combination exchanged with the input after centering the generator. -/
def partner (β c : ℝ) (x y : EuclideanSpace ℂ V) :=
  ((frequency β c:ℂ)⁻¹) • ((bias β:ℂ) • x + (c:ℂ) • y)

/-- Positive frequency at positive hopping rate with nonempty marked support. -/
theorem frequency_pos (hb : 0 < β) (hc : 0 < c) : 0 < frequency β c := by
  unfold frequency
  positivity

/-- The squared frequency is the quarter-discriminant. -/
theorem frequency_sq (hb : 0 < β) (c : ℝ) :
    (frequency β c)^2 = (bias β)^2 + β*c^2 :=
  Real.sq_sqrt (by positivity)

/-- The input and its partner are exchanged exactly by the centered Hamiltonian. -/
theorem Binary.exchange (h : Binary H F x y E β c) (hb : 0 < β) (hc : 0 < c) :
    op H x = ((E+bias β:ℝ):ℂ) • x - (frequency β c:ℂ) • partner β c x y ∧
    op H (partner β c x y) =
      ((E+bias β:ℝ):ℂ) • partner β c x y - (frequency β c:ℂ) • x := by
  have hn : (frequency β c:ℂ) ≠ 0 := by exact_mod_cast (frequency_pos hb hc).ne'
  have hs : (frequency β c:ℂ)^2 = (bias β:ℂ)^2 + (β:ℂ)*(c:ℂ)^2 := by
    exact_mod_cast frequency_sq hb c
  constructor
  · rw [partner,← mul_smul,mul_inv_cancel₀ hn,one_smul,h.1,Complex.ofReal_add]
    module
  apply smul_right_injective (EuclideanSpace ℂ V) hn
  dsimp only
  rw [smul_sub,smul_comm (frequency β c:ℂ) (_ : ℂ) (partner _ _ _ _),partner,
    ← map_smul,← mul_smul,mul_inv_cancel₀ hn,one_smul,← mul_smul (frequency β c:ℂ),
    ← sq,hs,map_add,map_smul,map_smul,h.1,h.2.1]
  unfold bias
  push_cast
  module

/-- Both signed combinations satisfy actual eigenvalue equations. -/
theorem Binary.pair (h : Binary H F x y E β c) (hb : 0 < β) (hc : 0 < c) :
    op H (x+partner β c x y) =
      ((E+bias β-frequency β c:ℝ):ℂ) • (x+partner β c x y) ∧
    op H (x-partner β c x y) =
      ((E+bias β+frequency β c:ℝ):ℂ) • (x-partner β c x y) := by
  obtain ⟨hi,ho⟩ := h.exchange hb hc
  constructor
  · rw [map_add,hi,ho,Complex.ofReal_sub]
    module
  rw [map_sub,hi,ho,Complex.ofReal_add]
  module

end Qatlib.Papers.WongMultimark16.Search.Physical
