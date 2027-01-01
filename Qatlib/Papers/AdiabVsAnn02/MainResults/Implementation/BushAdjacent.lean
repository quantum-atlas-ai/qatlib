/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting short-range pairs at either boundary of a spin

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- Physical sites at most four steps away. -/
def around (n i : ℕ) := (range (n+1)).filter fun j => i ≤ j+4 ∧ j ≤ i+4

/-- The neighborhood is symmetric when both sites lie on the spin. -/
theorem in_around : j ∈ around n i ↔ j ≤ n ∧ Close i j := by
  rw [around,mem_filter,mem_range,Nat.lt_succ_iff]
  rfl

/-- The cap of nine neighbors includes the center. -/
theorem around_size (n i : ℕ) : (around n i).card ≤ 9 := by
  have hh : around n i ⊆ Icc (i-4) (i+4) := by
    intro j hj
    obtain ⟨_,h₁,h₂⟩ := in_around.mp hj
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  refine (card_le_card hh).trans ?_
  rw [Nat.card_Icc]
  omega

/-- Reversing all pairs leaves the double sum unchanged. -/
theorem around_reverse (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ j ∈ around n i, f i j) =
      ∑ i ∈ range (n+1), ∑ j ∈ around n i, f j i := by
  simp only [around,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [and_comm]

/-- Pair products on the band are bounded by a fixed multiple of the mass.
No factor depending on the number of spin sites is lost. -/
theorem around_products (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ j ∈ around n i, |f i| * |f j|) ≤ 9*mass₁ n f := by
  have hh : (∑ i ∈ range (n+1), ∑ _j ∈ around n i, f i^2) ≤ 9*mass₁ n f := by
    rw [mass₁,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast around_size n i) (sq_nonneg _)
  have ht : (∑ i ∈ range (n+1), ∑ j ∈ around n i, 2*(|f i| * |f j|)) ≤
      ∑ i ∈ range (n+1), ∑ j ∈ around n i, (f i^2+f j^2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h := sq_nonneg (|f i|-|f j|)
    rw [sub_sq,sq_abs,sq_abs] at h
    linarith only [h]
  simp only [← mul_sum,sum_add_distrib] at ht
  have he := around_reverse n (fun i _ => f i^2)
  simp only [← mul_sum]
  linarith only [ht,he,hh]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
