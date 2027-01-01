/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm-based time lower bounds for arbitrary jump schedules

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- A trial eigenstate within distance d of the starting state
controls the motion of that starting state for the entire step. -/
theorem slow_step (hh : H.IsHermitian) (ht : 0 ≤ t) (hd : ‖u-v‖ ≤ d)
    (he : ‖op H v - (E:ℂ) • v‖ ≤ ε) :
    ‖walk H t u - phase E t • u‖ ≤ 2*d+t*ε := by
  have ha := propagate hh t hd (approximate hh ht he)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (phase E t • v) _).trans ?_
  rw [← smul_sub,phase_action,norm_sub_rev v u]
  linarith

/-- Displacement and elapsed-time budget for a schedule all of whose
pieces admit a reference mode close to the same initial state. The mode
and its predicted energy can vary with the jumping rate. -/
theorem finite_switches {G : ℝ → Matrix ι ι ℂ} (hh : ∀ γ, (G γ).IsHermitian)
    (i : ι) (L : List Pulse) (u : EuclideanSpace ℂ ι)
    (h : ∀ γ, ∃ (v : EuclideanSpace ℂ ι) (E : ℝ), ‖u-v‖ ≤ d ∧
      ‖op (G γ) v - (E:ℂ) • v‖ ≤ ε) :
    ‖run G L u i‖ ≤ (L.length:ℝ)*(2*d) + elapsed L*ε + ‖u i‖ := by
  have hs : ∀ p ∈ L, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖walk (G p.1) p.2.val u-z • u‖ ≤ 2*d+p.2.val*ε := by
    intro p _
    obtain ⟨v,E,hd,he⟩ := h p.1
    exact ⟨phase E p.2.val,phase_norm _ _,slow_step (hh p.1) p.2.property hd he⟩
  have hi := amplitude hh i L u u (fun p => 2*d+p.2.val*ε) hs
  rwa [sub_self,norm_zero,zero_add,affine_charge] at hi

/-- If all rates share a fixed reference mode, arbitrary many switches
can be allowed. The evolution time counts every pulse. -/
theorem common_mode {G : ℝ → Matrix ι ι ℂ} (hh : ∀ γ, (G γ).IsHermitian)
    (i : ι) (L : List Pulse) (u v : EuclideanSpace ℂ ι)
    (h : ∀ p ∈ L, ∃ E : ℝ, ‖op (G p.1) v - (E:ℂ) • v‖ ≤ ε) :
    ‖run G L u i‖ ≤ ‖u-v‖ + elapsed L*ε + ‖v i‖ := by
  have hs : ∀ p ∈ L, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖walk (G p.1) p.2.val v-z • v‖ ≤ 0+p.2.val*ε := by
    intro p hp
    obtain ⟨E,he⟩ := h p hp
    exact ⟨phase E p.2.val,phase_norm _ _,by rw [zero_add];exact approximate (hh _) p.2.property he⟩
  have hi := amplitude hh i L u v (fun p => 0+p.2.val*ε) hs
  rwa [affine_charge,mul_zero,zero_add] at hi

/-- Durations of a physical schedule have nonnegative sum. -/
theorem elapsed_nonneg (L : List Pulse) : 0 ≤ elapsed L := by
  induction L with
  | nil => simp [elapsed,charge]
  | cons p L ih =>
    rw [show elapsed (p::L) = p.2.val + elapsed L by simp [elapsed,charge]]
    exact add_nonneg p.2.property ih

end Qatlib.Papers.Connectivity14.MainResults.Physical
