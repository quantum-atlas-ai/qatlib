/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OrbitReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging the contrast cost over all unknown marked vertices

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
variable {V : Type} [Fintype V] [DecidableEq V] {u v w i j : V} {G : SimpleGraph V}
variable {n k r m : ℕ} {γ t a b c d ε δ η σ : ℝ}
variable {H : Matrix V V ℂ} {ψ x y s : EuclideanSpace ℂ V}
variable {S : Finset V} {z : EuclideanSpace ℂ V} {w₀ : ℂ}


namespace Orbit

/-- A symmetric exceptional relation and one orbit outside each fiber. -/
structure Large (G : SimpleGraph V) (F : V → Finset V) (k : ℕ) : Prop where
  /-- Symmetry exchanges averages over marked and input vertices. -/
  symm : ∀ i j, j ∈ F i ↔ i ∈ F j
  /-- Bound on the number of exceptional coordinates in a row. -/
  bound : ∀ i, (F i).card ≤ k
  /-- At least half the register belongs to the other orbit. -/
  half : 2*k ≤ Fintype.card V
  /-- A transitive action on that other orbit. -/
  orbit : ∀ i, Outside G i (F i)

variable {F : V → Finset V}

/-- Reindex a sum of coordinate costs over the exceptional sets. -/
theorem Large.cost (h : Large G F k) (y : EuclideanSpace ℂ V) :
    ∑ i, portion (F i) y ≤ (k:ℝ)*‖y‖^2 := by
  have he (i : V) : portion (F i) y =
      ∑ j, if i ∈ F j then ‖y j‖^2 else 0 := by
    rw [← Finset.sum_filter]
    have hs : Finset.univ.filter (fun j => i ∈ F j) = F i := by
      ext j
      simp [h.symm j i]
    rw [hs,portion]
  simp_rw [he]
  rw [Finset.sum_comm,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter,show Finset.univ.filter (fun j => j ∈ F i) = F i by ext; simp,
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.bound i)) (sq_nonneg _)

/-- A probability bound for any common input, uniform in the
individual measurement times. -/
theorem Large.mean (h : Large G F k) (hn : 0 < Fintype.card V) (hψ : ‖ψ‖ = 1)
    (γ : ℝ) (τ : V → ℝ) (hh : ∀ i, hit G i γ (τ i) ≤ b) :
    (∑ i, fromInput G i γ (τ i) ψ)/(Fintype.card V:ℝ) ≤
      2*b+32*(k:ℝ)/(Fintype.card V:ℝ) := by
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  have hs (i : V) : fromInput G i γ (τ i) ψ ≤ 2*b+8*portion (F i) (contrast ψ) := by
    have ht : (F i).card ≤ ((F i)ᶜ).card := by
      rw [Finset.card_compl]
      have hu := h.half
      have hv := h.bound i
      omega
    exact ((h.orbit i).transfer ht hψ γ (τ i)).trans (by linarith [hh i])
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at he
  have hx := (h.cost (contrast ψ)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (contrast_norm hn hψ) 2) (Nat.cast_nonneg _))
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

end Orbit

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
