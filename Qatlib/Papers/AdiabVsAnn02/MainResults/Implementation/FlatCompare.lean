/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing the two lowest physical levels

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles

open Annealing WeightSector

/-- The positive lift is a full eigenvector. Evaluating its ground form
shows that no other spin sector can lower the reference energy. -/
theorem lower (hn : 3 ≤ n) (hs : s < 1) (hu : Ground (path n s) u)
    (he : path n s *ᵥ u = mean u (path n s) • u)
    {y : Bits n → ℝ} (hy : ∑ j, (y j)^2 = 1) :
    mean u (path n s) ≤ mean y (cube n s) := by
  let q := fun i => |u i|
  let z := basis n *ᵥ q
  have hp (w : Bits n) : 0 < z w := by
    dsimp [z]
    rw [expand]
    have hc := Nat.choose_pos (weight_le w)
    exact mul_pos (by positivity) (abs_pos.mpr (support hn hs hu he _))
  have hz : cube n s *ᵥ z = mean u (path n s) • z := by
    have hh : path n s *ᵥ q = mean u (path n s) • q :=
      abs_eigen (physical n s) (connected hn hs).1 hu he
    unfold z
    rw [mulVec_mulVec,link,← mulVec_mulVec,hh,mulVec_smul]
  let w : Bits n := fun _ => false
  have h := edge_form (cube_self n s) (cube_off hn hs) hp hz hy w w
  simp [formTerm] at h
  linarith only [h]

/-- The comparison at s=1 follows directly from the integer diagonal. -/
theorem terminal_lower (hu : Ground (path n 1) u)
    {y : Bits n → ℝ} : mean u (path n 1) ≤ mean y (cube n 1) := by
  have h := ground_lower (physical n 1) hu (Pi.single (0 : Fin (n+1)) (1:ℝ))
  have h₁ : mean u (path n 1) ≤ 0 := by
    simpa [path,problem,mean_diag,Pi.single_apply,cost_zero] using h
  apply h₁.trans
  simp only [cube,full,sub_self,zero_smul,zero_add,one_smul,diagonalCost,mean_diag]
  exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by unfold cost;positivity)

/-- The full second eigenvalue cannot exceed the energy of the lifted
first excitation. Both operators have the same bottom energy. -/
theorem compare (hn : 3 ≤ n) (hs : s ≤ 1) : cube_split n s ≤ split n s := by
  obtain ⟨x,y,hx,hy,ho,he,hf⟩ := ground_pair (physical n s) (by rw [Fintype.card_fin];omega)
  have hc := enough (show 0 < n by omega)
  obtain ⟨z,hz,_⟩ := separated (cube_self n s) hc
  have hl : mean x (path n s) ≤ mean z (cube n s) := by
    rcases hs.eq_or_lt with h|h
    · subst s;exact terminal_lower hx
    exact lower hn h hx he hz.1
  have ha := pair_bound (cube_self n s) hc hz ((norm_lift x).trans hx.1)
    ((norm_lift y).trans hy) ((StrongField.basis_dot _ _).trans ho)
  rw [energy_lift,energy_lift,mean_of_eigen hf hy] at ha
  unfold cube_split split
  linarith only [hl,ha]

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
