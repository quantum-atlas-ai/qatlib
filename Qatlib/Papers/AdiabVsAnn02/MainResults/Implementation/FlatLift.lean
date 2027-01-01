/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatCubeGap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Sector
public import Qatlib.Papers.AdiabVsAnn02.MainResults.GroundForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lifting the reduced energy comparison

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

/-- The original finite weights intertwine with the physical bit matrix. -/
theorem link (n : ℕ) (s : ℝ) :
    cube n s * basis n = basis n * path n s :=
  intertwines n (cost n) (Nat.choose (n-1) 2) s

/-- The weight isometry preserves the norm on real vectors. -/
theorem norm_lift (v : Fin (n+1) → ℝ) :
    ∑ z, ((basis n *ᵥ v) z)^2 = ∑ i, (v i)^2 := by
  simpa only [dotProduct,sq] using StrongField.basis_dot v v

/-- Trial energies in the reduced calculation are exact full-space energies. -/
theorem energy_lift (s : ℝ) (v : Fin (n+1) → ℝ) :
    mean (basis n *ᵥ v) (cube n s) = mean v (path n s) := by
  change (basis n *ᵥ v) ⬝ᵥ (cube n s *ᵥ (basis n *ᵥ v)) = _
  rw [mulVec_mulVec,link,← mulVec_mulVec,StrongField.basis_dot]
  rfl

/-- The off-diagonal data are independent of the profile. -/
theorem field_entries {i j : Fin (n+1)} (h : i ≠ j) :
    path n s i j = (1-s)*(Nat.choose (n-1) 2:ℝ)*unitDriver n i j := by
  simp [path,problem,spinH0,h,mul_assoc]

/-- Connectivity of the reduced chain below the terminal time. -/
theorem connected (hn : 3 ≤ n) (hs : s < 1) :
    OffNonpos (path n s) ∧ ∀ i : Fin n, path n s i.castSucc i.succ < 0 := by
  have hh : 0 < (1-s)*(Nat.choose (n-1) 2:ℝ) := by linarith [coupling hn hs]
  constructor
  · intro i j hij
    rw [field_entries hij]
    exact mul_nonpos_of_nonneg_of_nonpos hh.le (driver_off n i j hij)
  intro i
  have h : i.castSucc ≠ i.succ := by intro e;have := congrArg Fin.val e;simp at this
  rw [field_entries h]
  exact mul_neg_of_pos_of_neg hh (driver_step i)

/-- Each component of the reduced ground eigenvector is nonzero. -/
theorem support (hn : 3 ≤ n) (hs : s < 1) (hu : Ground (path n s) u)
    (he : path n s *ᵥ u = mean u (path n s) • u) (k : Fin (n+1)) : u k ≠ 0 := by
  obtain ⟨ho,hh⟩ := connected hn hs
  have h₀ : u 0 ≠ 0 := by
    intro h
    have hz (i : Fin (n+1)) : u i = 0 := by
      induction i using Fin.induction with
      | zero => exact h
      | succ j ih => exact propagate (physical n s) ho hu he ih (hh j)
    have hx := hu.1
    simp [hz] at hx
  induction k using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    intro h
    have hy : path n s i.succ i.castSucc = path n s i.castSucc i.succ := by
      simpa using (physical n s).apply i.castSucc i.succ
    exact ih (propagate (physical n s) ho hu he h (hy.trans_lt (hh i)))

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
