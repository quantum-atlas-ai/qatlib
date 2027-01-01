/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact quadratic form and a codimension-one estimate

For a vector perpendicular to the ground state of the linear
comparison, the binomial Poincaré inequality already implies the
desired lower bound. The spike can only increase that energy.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Finset Matrix Set
variable {n : ℕ} {d s : ℝ}

private theorem single (n : ℕ) (p s : ℝ) (f : ℕ → ℝ) :
    average n p (fun w => f w*(wall n s w*f w)) =
      wall n s (n/4)*mass n p (n/4)*(f (n/4))^2 := by
  simp only [average]
  rw [sum_eq_single_of_mem (n/4) (mem_range.mpr (by omega))]
  · ring
  · intro w _ h
    simp [wall,h]

/-- Exact quadratic identity for every comparison coordinate vector.
The added positive potential depends on just one coordinate. -/
theorem energy (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    mean (dress n (bias d s) f) (spikeField n d s) =
      offset n d s * average n (bias d s) (fun w => (f w)^2) +
      scale d s * form n (bias d s) f +
      wall n s (n/4) * mass n (bias d s) (n/4) * (f (n/4))^2 := by
  change dress n (bias d s) f ⬝ᵥ (spikeField n d s *ᵥ dress n (bias d s) f) = _
  rw [transform hd hs,inner (interior hd hs),← generator_form,← single]
  simp only [operator,average,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The comparison vector with constant coordinate function. -/
def base (n : ℕ) (p : ℝ) := dress n p (fun _ => 1)

/-- Quadratic lower bound on the subspace orthogonal to the linear
ground state, uniform over all physical input vectors. -/
theorem perpendicular (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1)
    (v : Fin (n+1) → ℝ) (hv : base n (bias d s) ⬝ᵥ v = 0) :
    (offset n d s+scale d s)*(∑ i, (v i)^2) ≤ mean v (spikeField n d s) := by
  have hp := interior hd hs
  obtain ⟨f,rfl⟩ := represent hp v
  rw [base,inner hp] at hv
  simp only [one_mul] at hv
  have he := poincare hp n f
  rw [hv,sq,zero_mul,sub_zero] at he
  have hh : 0 ≤ wall n s (n/4) := by
    rw [wall,ite_eq_left rfl]
    exact mul_nonneg hs.1 (sub_nonneg.mpr (by exact_mod_cast Nat.div_le_self n 4))
  have hb := mass_pos hp (Nat.div_le_self n 4)
  rw [norm hp,energy hd hs,add_mul]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (scale_pos hd hs).le))
    (le_add_of_nonneg_right (by positivity))

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
