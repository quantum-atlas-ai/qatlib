/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical walk schedules and comparison with a common reference state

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

/-- Jumping rate followed by nonnegative duration. Rates can be arbitrary
real numbers, independently selected for each piece. -/
abbrev Pulse := ℝ × {t : ℝ // 0 ≤ t}

/-- Order of execution is left to right. -/
def run (G : ℝ → Matrix ι ι ℂ) :
    List Pulse → EuclideanSpace ℂ ι → EuclideanSpace ℂ ι
  | [], u => u
  | p::L, u => run G L (walk (G p.1) p.2.val u)

/-- Total of a specified scalar quantity over the time pieces. -/
def charge (f : Pulse → ℝ) (L : List Pulse) := (L.map f).sum

/-- Total physical evolution time. -/
def elapsed (L : List Pulse) := charge (fun p => p.2.val) L

/-- Total absolute jumping rate integrated over time. -/
def action (L : List Pulse) := charge (fun p => p.2.val * |p.1|) L

variable {G : ℝ → Matrix ι ι ℂ} {L : List Pulse}

/-- Error sum for a per-switch allowance and a time-dependent part. -/
theorem affine_charge (L : List Pulse) (a b : ℝ) :
    charge (fun p => a + p.2.val*b) L = (L.length:ℝ)*a + elapsed L*b := by
  induction L with
  | nil => simp [elapsed,charge]
  | cons p L ih =>
    rw [show charge (fun p => a+p.2.val*b) (p::L) =
      a + p.2.val*b + charge (fun p => a+p.2.val*b) L by simp [charge],ih]
    simp [elapsed,charge]
    ring

/-- Preservation of global phases. -/
theorem run_smul (G : ℝ → Matrix ι ι ℂ) (L : List Pulse)
    (z : ℂ) (u : EuclideanSpace ℂ ι) : run G L (z • u) = z • run G L u := by
  induction L generalizing u with
  | nil => rfl
  | cons p L ih => rw [run,run,map_smul,ih]

/-- Initial norm error is preserved for every piecewise-constant schedule. -/
theorem stable (hh : ∀ γ, (G γ).IsHermitian) (L : List Pulse)
    (u v : EuclideanSpace ℂ ι) : ‖run G L u - run G L v‖ = ‖u-v‖ := by
  induction L generalizing u v with
  | nil => rfl
  | cons p L ih => rw [run,run,ih,← map_sub,walk_norm (hh _)]

/-- One reference state may be rephased after each piece. The total
deviation is bounded by the sum of the individual deviations. -/
theorem scheduled (hh : ∀ γ, (G γ).IsHermitian) (L : List Pulse)
    (v : EuclideanSpace ℂ ι) (price : Pulse → ℝ)
    (hs : ∀ p ∈ L, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖walk (G p.1) p.2.val v-z • v‖ ≤ price p) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖run G L v - z • v‖ ≤ charge price L := by
  induction L with
  | nil => exact ⟨1,norm_one,by simp [run,charge]⟩
  | cons p L ih =>
    obtain ⟨z,hz,hp⟩ := hs p (by simp)
    obtain ⟨w,hw,ht⟩ := ih fun q hq => hs q (List.mem_cons_of_mem _ hq)
    refine ⟨z*w,by rw [norm_mul,hz,hw,one_mul],?_⟩
    rw [run,show charge price (p::L) = price p + charge price L by simp [charge]]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run G L (z • v)) _).trans (add_le_add ?_ ?_)
    · rwa [stable hh]
    · rwa [run_smul,mul_smul,← smul_sub,norm_smul,hz,one_mul]

/-- A single coordinate bound is enough to lower-bound elapsed time
whenever the desired measurement probability is fixed. -/
theorem amplitude (hh : ∀ γ, (G γ).IsHermitian) (i : ι)
    (L : List Pulse) (u v : EuclideanSpace ℂ ι) (price : Pulse → ℝ)
    (hs : ∀ p ∈ L, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖walk (G p.1) p.2.val v-z • v‖ ≤ price p) :
    ‖run G L u i‖ ≤ ‖u-v‖ + charge price L + ‖v i‖ := by
  obtain ⟨z,hz,he⟩ := scheduled hh L v price hs
  have ha : ‖run G L u - z • v‖ ≤ ‖u-v‖ + charge price L :=
    (norm_sub_le_norm_sub_add_norm_sub _ (run G L v) _).trans (add_le_add (stable hh L u v).le he)
  have hb := vertex_error (run G L u) (z • v) i
  refine (norm_le_norm_sub_add (run G L u i) ((z • v) i)).trans (add_le_add (hb.trans ha) ?_)
  rw [PiLp.smul_apply,norm_smul,hz,one_mul]

end Qatlib.Papers.Connectivity14.MainResults.Physical
