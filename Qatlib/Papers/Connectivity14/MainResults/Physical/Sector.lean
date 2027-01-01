/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Restriction
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform input and the marked projector in normalized coordinates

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

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {f : ι → κ} {d : κ → ℝ} {J : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι}

/-- Normalized cell coordinates of a state with the same amplitude
on every vertex. -/
def groupedInput (d : κ → ℝ) (z : ℂ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun k => (Real.sqrt (d k):ℂ)*z

omit [DecidableEq ι] [DecidableEq κ] in
/-- The embedded initial state is precisely constant. -/
theorem initial {z : ℂ} (f : ι → κ) (hd : ∀ k, 0 < d k) (hu : ∀ v, u v = z) :
    colors f d (groupedInput d z) = u := by
  ext1 v
  have hp := hd (f v)
  rw [hu]
  exact inv_mul_cancel_left₀ (by positivity : (Real.sqrt (d (f v)):ℂ) ≠ 0) _

/-- A singleton cell gives the marked ket at its unique vertex. -/
theorem singleton {i : ι} {k : κ} (hc : ∀ v, f v = k ↔ v = i) (hk : d k = 1) :
    colors f d (ket k) = ket i := by
  ext1 v
  change (Real.sqrt (d (f v)):ℂ)⁻¹ * ket k (f v) = _
  rw [ket_at,ket_at]
  by_cases h : v = i
  · rw [(hc v).mpr h,hk]
    simp [h]
  simp [hc,h]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The singleton amplitude is exact before taking a squared norm. -/
theorem singleton_at {i : ι} {k : κ} (hc : f i = k)
    (hk : d k = 1) (g : EuclideanSpace ℂ κ) : colors f d g i = g k := by
  change (Real.sqrt (d (f i)):ℂ)⁻¹ * g (f i) = _
  rw [hc,hk]
  simp

/-- The action of a singleton oracle agrees in both spaces. -/
theorem mark_sector {i : ι} {k : κ} (hc : ∀ v, f v = k ↔ v = i)
    (hk : d k = 1) (g : EuclideanSpace ℂ κ) :
    op (mark i) (colors f d g) = colors f d (op (mark k) g) := by
  have he : colors f d g i = g k := singleton_at ((hc i).mpr rfl) hk g
  rw [mark_value,mark_value,map_smul,he,singleton hc hk]

/-- Combine a scaled driver and the physical marking term. -/
theorem sector {B C : Matrix κ κ ℂ} (γ : ℂ) (hA : ∀ g, op A (J g) = J (op B g))
    (hH : ∀ g, op H (J g) = J (op C g)) (g : EuclideanSpace ℂ κ) :
    op (γ • A-H) (J g) = J (op (γ • B-C) g) := by
  simp only [map_sub,map_smul]
  change γ • op A (J g) - op H (J g) = J (γ • op B g - op C g)
  rw [hA,hH,map_sub,map_smul]

end Qatlib.Papers.Connectivity14.MainResults.Physical
