/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Quadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A calculus of finite Fourier bands for exact quadrature

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

variable {k l : ℕ} {f g : Torus d → ℂ}

/-- Finite linear combinations of Fourier characters with all coordinate
frequencies of absolute value at most k. -/
inductive Limited (k : ℕ) : (Torus d → ℂ) → Prop
  | tone {m : Fin d → ℤ} (h : ∀ j, (m j).natAbs ≤ k) : Limited k (mon m)
  | scale {u} (a : ℂ) (h : Limited k u) : Limited k (fun z => a * u z)
  | add {u v} (hu : Limited k u) (hv : Limited k v) : Limited k (fun z => u z + v z)

theorem Limited.continuous (h : Limited k f) : Continuous f := by
  induction h with
  | tone => exact mon_continuous _
  | scale _ _ ih => exact continuous_const.mul ih
  | add _ _ h1 h2 => exact h1.add h2

theorem Limited.integrable (h : Limited k f) : Integrable f (angular d) :=
  h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem Limited.widen (h : Limited k f) (hkl : k ≤ l) : Limited l f := by
  induction h with
  | tone h => exact .tone fun j => (h j).trans hkl
  | scale a _ ih => exact .scale a ih
  | add _ _ h1 h2 => exact h1.add h2

theorem Limited.average [NeZero n] (h : Limited k f) (hkn : k < n) :
    grid n f = ∫ z, f z ∂angular d := by
  induction h with
  | tone h => exact mon_exact fun i => (h i).trans_lt hkn
  | scale a _ ih =>
    rw [integral_const_mul,← ih]
    simp only [grid,← mul_sum,mul_left_comm a]
  | add h1 h2 ih1 ih2 =>
    rw [integral_add h1.integrable h2.integrable,← ih1,← ih2]
    simp only [grid,sum_add_distrib,mul_add]

theorem limited_const (k : ℕ) (c : ℂ) : Limited k (fun _ : Torus d => c) := by
  have h : Limited k (mon (0 : Fin d → ℤ)) := .tone fun _ => by simp
  simpa only [mon_zero,mul_one] using h.scale c

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
