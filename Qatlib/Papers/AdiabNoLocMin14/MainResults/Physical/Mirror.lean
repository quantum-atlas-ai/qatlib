/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ZeroEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reflection, odd trial state and its exact mass lower bound

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

/-- Even reflection about the middle trimer, fixing all three central vertices. -/
def reflect : Tree k → Tree k
  | .inl b => .inl b
  | .inr (s,c) => .inr (!s,c)

/-- Reflection exchanges the two copies of each noncentral site. -/
theorem twice (x : Tree k) : reflect (reflect x) = x := by
  rcases x with b|⟨s,c⟩
  · rfl
  · simp [reflect]

/-- Reflection as a permutation, for changing variables in the full dot product. -/
def mirror (k : ℕ) : Equiv.Perm (Tree k) := ⟨reflect,reflect,twice,twice⟩

/-- Mirror symmetry of both the potential and the unnormalized ground vector. -/
theorem even (x : Tree k) : cost (reflect x) = cost x ∧ wave (reflect x) = wave x := by
  induction x using sites <;> exact ⟨rfl,rfl⟩

/-- Left branch positive, right branch negative. -/
def phase (s : Bool) : ℝ := if s then -1 else 1

/-- The left and right pieces meet at a node of the trial vector. -/
def sign : Tree k → ℝ
  | .inl _ => 0
  | .inr (s,_) => phase s

/-- Odd trial direction from page five. -/
def trial (x : Tree k) : ℝ := sign x*wave x

/-- The unnormalized trial state's squared norm η. -/
def eta (k : ℕ) := (trial : Tree k → ℝ) ⬝ᵥ trial

/-- Reflection changes only the sign of the trial state. -/
theorem odd (x : Tree k) : trial (reflect x) = -trial x := by
  rw [trial,trial,(even x).2]
  rcases x with b|⟨s,c⟩
  · simp [reflect,sign]
  · cases s <;> simp [reflect,sign,phase]

/-- Cancellation between the two branches gives the variational orthogonality. -/
theorem ortho (k : ℕ) : (trial : Tree k → ℝ) ⬝ᵥ wave = 0 := by
  have h := Equiv.sum_comp (mirror k) (fun x => trial x*wave x)
  change ∑ x : Tree k, trial (reflect x)*wave (reflect x) =
      ∑ x : Tree k, trial x*wave x at h
  simp only [odd,fun x => (even x).2,neg_mul,Finset.sum_neg_distrib] at h
  unfold dotProduct
  linarith

/-- The two tips and first two spine sites alone already have squared norm 16/9. -/
theorem eta_lower (k : ℕ) : 16/9 ≤ eta k := by
  let S : Finset (Tree k) := {tip false,tip true,beam false 0,beam true 0}
  calc
    16/9 = ∑ x ∈ S, trial x*trial x := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [tip,beam]),Finset.sum_insert (by simp [tip,beam]),
        Finset.sum_insert (by simp [beam]),Finset.sum_singleton]
      norm_num [trial,wave,sign,phase]
    _ ≤ eta k :=  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun x _ _ => mul_self_nonneg (trial x))

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
