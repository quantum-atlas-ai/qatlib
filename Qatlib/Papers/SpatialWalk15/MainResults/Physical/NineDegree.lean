/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NineLetters
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact degree and eigenvalue equation for the seven-coordinate sums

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

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}
open Function

/-- All base degrees are 9(q−1). -/
theorem base_regular (q : ℕ) : (base q).IsRegularOfDegree (9*(q-1)) := by
  intro u
  have hp : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (u 0).isLt
  have ht := line_sums (fun _ => 1) u
  simp [neighbors] at ht
  have hu : ((base q).degree u:ℂ) = ((9*(q-1):ℕ):ℂ) := by
    rw [Nat.cast_mul,Nat.cast_sub hp]
    push_cast
    linear_combination ht
  exact_mod_cast hu

/-- All seven types have identical full degree. -/
theorem regular (q : ℕ) : (graph q).IsRegularOfDegree (valency q) :=
  expanded_regular (base_regular q)

/-- Real expression for the degree at positive orders. -/
theorem valency_eq (hq : 0 < q) : (valency q:ℝ) = 63*q-61 := by
  rw [valency,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq]
  push_cast
  ring

/-- All degree denominators in the local solution are nonzero. -/
theorem valency_large (hq : 2 ≤ q) : 2 < (valency q:ℝ) := by
  rw [valency_eq (by omega)]
  linarith [show (2:ℝ) ≤ q by exact_mod_cast hq]

/-- Weighted degree comparison for the spectral estimate. -/
theorem degree_margin (hq : 40 ≤ q) :
    56*(q:ℝ)+61 ≤ 17/18*valency q := by
  rw [valency_eq (by omega)]
  linarith [show (40:ℝ) ≤ q by exact_mod_cast hq]

variable {f : Base q × Label → ℂ}

/-- Summing over the seven labels preserves the eigenvector equation
with a scalar contribution from the local graph. -/
theorem sum_level (he : (graph q).adjMatrix ℂ *ᵥ f = (a:ℂ) • f) (u : Base q) :
    (a:ℂ)*totals f u = 7*neighbors (base q) (totals f) u + 2*totals f u := by
  have ht (l : Label) : (a:ℂ)*f (u,l) =
      neighbors (base q) (totals f) u + internal (fun j => f (u,j)) l := by
    have hx := congrFun he (u,l)
    rw [graph,expanded_action,Pi.smul_apply,smul_eq_mul] at hx
    exact hx.symm
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun l _ => ht l
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,seven,
    nsmul_eq_mul,Nat.cast_ofNat,total_internal] at hh
  exact hh

/-- A line equation directly over all nine coordinates. -/
theorem full_lines (he : (graph q).adjMatrix ℂ *ᵥ f = (a:ℂ) • f) (u : Base q) :
    ((a+61:ℝ):ℂ)*totals f u =
      7*∑ i : Fin 9, ∑ b : Fin q, totals f (update u i b) := by
  rw [← line_sums,Complex.ofReal_add,Complex.ofReal_ofNat]
  linear_combination sum_level he u

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
