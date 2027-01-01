/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.ColorTable
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equal-sized colors and their normalized sum

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}
variable {D : Diagram s d} {r : Label m → Fin s} {f : Vertex m → Fin d}


/-- Combining two disjoint colors uses their sum of indicators. -/
theorem pair_indicator {i j : Fin d} (hij : i ≠ j) (f : Vertex m → Fin d) :
    indicator (classes f {i,j}) = indicator (classes f {i}) + indicator (classes f {j}) := by
  ext1 v
  by_cases hi : f v = i
  · simp [classes,ind_at,hi,hij]
  simp [classes,ind_at,hi]

/-- Two equal-sized cells give the normalized sum with coefficient 1/√2. -/
theorem Realized.double (h : Realized D r f) {i j : Fin d} (hij : i ≠ j)
    (hs : D.size i = D.size j) :
    uniform (classes f {i,j}) = (ρ 2:ℂ) • (D.embed f (ket i) + D.embed f (ket j)) := by
  rw [h.basis,h.basis]
  have hc : (classes f {i,j}).card = 2*D.size j := by
    rw [h.event_size]
    simp [hij,hs,two_mul]
  rw [uniform,hc,rho_product,pair_indicator hij,uniform,uniform,h.event_size,h.event_size]
  simp only [Finset.sum_singleton,hs,Complex.ofReal_mul]
  module

/-- A literal sum of distinct normalized colors has squared norm two. -/
theorem Realized.double_norm (h : Realized D r f) {i j : Fin d} (hij : i ≠ j)
    (hs : D.size i = D.size j) :
    ‖D.embed f (ket i) + D.embed f (ket j)‖^2 = 2 := by
  have hp : 0 < (classes f {i,j}).card := by
    rw [h.event_size]
    simpa only [Finset.sum_insert (by simpa using hij : i ∉ ({j} : Finset (Fin d))),
      Finset.sum_singleton] using Nat.add_pos_left (h.2.2.2.2 i) (D.size j)
  have he := congrArg (fun t : ℝ => t^2) (uniform_norm hp)
  simp only [h.double hij hs,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,rho_sq,one_pow] at he
  norm_num at he
  linarith

end Qatlib.Papers.WongMultimark16.Search.Physical
