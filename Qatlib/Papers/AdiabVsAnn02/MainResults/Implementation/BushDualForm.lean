/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushOccupation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weak equations and linear confinement of the occupation Hamiltonian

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

/-- A decomposition of the occupation form into its diagonal and finite-band parts. -/
theorem act_dot (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) :
    dot n f (act n a g) =
      (∑ i ∈ range (n+1), base i*f i*g i)+dot n f (remainder n a g) := by
  rw [dot,dot,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [act];ring

/-- Matrix symmetry in the occupation representation. -/
theorem act_symm (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) :
    dot n f (act n a g) = dot n g (act n a f) := by
  rw [act_dot,act_dot]
  refine congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) ?_
  simp only [remainder,dot_add,dot_scale,power_symm n _ f g]

/-- Additivity without any support restriction. -/
theorem act_add (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) :
    act n a (f+g) = act n a f+act n a g := by
  have ht := remainder_combo n a 1 1 f g
  simp only [one_smul] at ht
  funext i
  simp only [act,ht,Pi.add_apply]
  ring

/-- Rotation identifies both mixed forms, hence also their weak eigenstate equations. -/
theorem act_mix (hf : Dual n f F) (hg : Dual n g G) (a : ℝ) :
    dot n f (act n a g) = mix n a F G := by
  have he := hf.combo hg 1 1
  rw [one_smul,one_smul,one_smul,one_smul] at he
  have ht := act_energy he a
  rw [act_add,add_dot,dot_add,dot_add,act_energy hf,act_energy hg,
    act_symm n a g f,bench_add] at ht
  linarith only [ht]

/-- No regularity assumptions on a test sequence are needed for the
occupation equation of a rotated low eigenstate. -/
theorem act_weak (hf : Dual n f F) (h : State n a E F) (g : ℕ → ℝ) :
    dot n g (act n a f) = E*dot n g f := by
  obtain ⟨G,hg⟩ := dual_exists n g
  rw [act_mix hg hf,h.2,dot_dual hg hf]

/-- A linear occupation penalty with constants independent of the spin cutoff. -/
theorem act_ge (ha : Band a) (n : ℕ) (f : ℕ → ℝ) :
    0.4*weighted n mark f-mass₁ n f ≤ dot n f (act n a f) := by
  obtain ⟨g,h⟩ := dual_exists n f
  rw [act_energy h]
  refine le_trans ?_ (ladder_bound h ha)
  simp only [weighted,mass₁,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← sub_one_mul,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [number,mark]
  linarith only [slope_range.1,mul_le_mul_of_nonneg_right slope_range.1
    (Nat.cast_nonneg (α := ℝ) i),Nat.cast_nonneg (α := ℝ) i]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
