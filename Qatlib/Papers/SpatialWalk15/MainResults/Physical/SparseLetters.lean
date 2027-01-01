/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BasePermutations
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing a letter of small mass for an arbitrary common input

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

/-- Each word contains at most nine distinct letters. -/
theorem appears (w : Base q × Label) :
    (Finset.univ.filter (fun a => w ∈ exceptional a)).card ≤ 9 := by
  have he : Finset.univ.filter (fun a => w ∈ exceptional a) ⊆ Finset.univ.image w.1 := by
    intro a ha
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  exact (Finset.card_le_card he).trans
    (Finset.card_image_le.trans_eq (by rw [Finset.card_univ,Fintype.card_fin]))

variable {ψ : EuclideanSpace ℂ (Base q × Label)}

/-- Summing the mass of all exceptional sets charges each coordinate
at most nine times. -/
theorem counted (ψ : EuclideanSpace ℂ (Base q × Label)) :
    ∑ a : Fin q, Orbit.portion (exceptional a) ψ ≤ 9*‖ψ‖^2 := by
  have ht (a : Fin q) : Orbit.portion (exceptional a) ψ =
      ∑ w, if w ∈ exceptional a then ‖ψ w‖^2 else 0 := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun w => w ∈ exceptional a) =
      exceptional a by ext; simp,Orbit.portion]
  simp_rw [ht]
  rw [Finset.sum_comm,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast appears w) (sq_nonneg _)

/-- An exceptional set of uniform mass at most one half occupies at
most half the register. -/
theorem small_set (a : Fin q)
    (h : Orbit.portion (exceptional a) (initial (Base q × Label)) ≤ 1/2) :
    (exceptional a).card ≤ ((exceptional a)ᶜ).card := by
  have hq := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hn : 0 < Fintype.card (Base q × Label) := by rw [card]; exact size_pos hq
  unfold Orbit.portion at h
  simp only [initial_at,Complex.norm_real,Real.norm_eq_abs,sq_abs,rho_sq,
    Finset.sum_const,nsmul_eq_mul,mul_one_div] at h
  rw [div_le_iff₀ (by positivity)] at h
  have ht : 2*(exceptional a).card ≤ Fintype.card (Base q × Label) := by
    exact_mod_cast (show (2:ℝ)*(exceptional a).card ≤ Fintype.card (Base q × Label) by linarith)
  rw [Finset.card_compl]
  omega

/-- A single base word makes both the cardinality of the exception
and its initial contrast small, before either target label is chosen. -/
theorem light_letter (hq : 90 ≤ q) (hx : ‖ψ‖ = 1) :
    ∃ a : Fin q, (exceptional a).card ≤ ((exceptional a)ᶜ).card ∧
      Orbit.portion (exceptional a) (Orbit.contrast ψ) ≤ 45/q := by
  have hp : 0 < q := by omega
  have hn : 0 < Fintype.card (Base q × Label) := by rw [card]; exact size_pos hp
  let s := initial (Base q × Label)
  let z := Orbit.contrast ψ
  have hl : ∃ a : Fin q, Orbit.portion (exceptional a) s + Orbit.portion (exceptional a) z
      ≤ 45/q := by
    by_contra! he
    have ht := Finset.sum_lt_sum_of_nonempty (show (Finset.univ : Finset (Fin q)).Nonempty
      from ⟨⟨0,hp⟩,Finset.mem_univ _⟩) (fun i _ => he i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity),Finset.sum_add_distrib] at ht
    have hs := counted s
    rw [show ‖s‖ = 1 from initial_norm hn] at hs
    have hu : ‖z‖^2 ≤ 2^2 := pow_le_pow_left₀ (norm_nonneg _) (Orbit.contrast_norm hn hx) 2
    linarith [counted z]
  obtain ⟨a,ha⟩ := hl
  have he : (45:ℝ)/q ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (90:ℝ) ≤ q by exact_mod_cast hq]
  exact ⟨a,small_set a ((le_add_of_nonneg_right (Orbit.portion_nonneg _ _)).trans
    (ha.trans he)),(le_add_of_nonneg_left (Orbit.portion_nonneg _ _)).trans ha⟩

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
