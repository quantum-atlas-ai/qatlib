/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Drift
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact dynamics in an explicitly embedded invariant subspace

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
variable {J : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι}
variable {G : Matrix κ κ ℂ}

/-- Weighted pullback from cell coordinates to physical amplitudes. -/
def colors (f : ι → κ) (d : κ → ℝ) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => WithLp.toLp 2 fun v => (Real.sqrt (d (f v)):ℂ)⁻¹*w (f v)
    map_add' := by
      intro v w
      ext1 i
      change (Real.sqrt (d (f i)):ℂ)⁻¹ * (v (f i) + w (f i)) = _
      rw [mul_add]
      rfl
    map_smul' := by
      intro z v
      ext1 i
      change (Real.sqrt (d (f i)):ℂ)⁻¹ * (z*v (f i)) =
        z*((Real.sqrt (d (f i)):ℂ)⁻¹*v (f i))
      ring }

/-- An intertwining relation holds for all matrix powers. -/
theorem powers (h : ∀ w, op H (J w) = J (op G w)) (n : ℕ) (w : EuclideanSpace ℂ κ) :
    op (H^n) (J w) = J (op (G^n) w) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,map_one,map_one]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' G,map_mul,map_mul]
    change op H (op (H^n) (J w)) = J (op G (op (G^n) w))
    rw [ih,h]

/-- A rectangular embedding intertwines matrix exponentials without
a choice of eigenbasis. -/
theorem exponential (h : ∀ w, op H (J w) = J (op G w)) (w : EuclideanSpace ℂ κ) :
    op (NormedSpace.exp H) (J w) = J (op (NormedSpace.exp G) w) := by
  have ha := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) H).mapL (sample (J w))
  have hb := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) G).mapL (J.comp (sample w))
  have he : (fun n : ℕ => sample (J w) ((n.factorial:ℂ)⁻¹ • H^n)) =
      (fun n : ℕ => (J.comp (sample w)) ((n.factorial:ℂ)⁻¹ • G^n)) := by
    funext n
    rw [map_smul,map_smul]
    exact congrArg ((n.factorial:ℂ)⁻¹ • ·) (powers h n w)
  rw [he] at ha
  exact ha.unique hb

/-- Every real evolution time agrees exactly. -/
theorem restricted_walk (h : ∀ w, op H (J w) = J (op G w)) (t : ℝ)
    (w : EuclideanSpace ℂ κ) : walk H t (J w) = J (walk G t w) := by
  unfold walk HamiltonianEvolution
  apply exponential
  intro v
  rw [map_smul,map_smul]
  change (-Complex.I*(t:ℂ)) • op H (J v) = J ((-Complex.I*(t:ℂ)) • op G v)
  rw [h,map_smul]

/-- The same identity holds when the rate changes according to any
finite chronological list. -/
theorem restricted_run {U : ℝ → Matrix ι ι ℂ} {V : ℝ → Matrix κ κ ℂ}
    (h : ∀ γ w, op (U γ) (J w) = J (op (V γ) w)) (L : List Pulse)
    (w : EuclideanSpace ℂ κ) : run U L (J w) = J (run V L w) := by
  induction L generalizing w with
  | nil => rfl
  | cons p L ih => rw [run,run,restricted_walk (h p.1),ih]

end Qatlib.Papers.Connectivity14.MainResults.Physical
