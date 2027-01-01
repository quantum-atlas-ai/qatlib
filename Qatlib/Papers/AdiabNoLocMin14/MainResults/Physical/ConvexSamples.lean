/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainBound
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Descent
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The strict inclusion between convex restrictions and single-basin paths

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ}

namespace Samples

/-- Values at the integer sites 1,…,n of some real convex function. -/
def ConvexRestriction (W : Fin n → ℝ) :=
  ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ ∀ i : Fin n, W i = f (i.val+1)

/-- Each strict sublevel of a convex restriction is an interval in the path. -/
theorem basin {W : Fin n → ℝ} (h : ConvexRestriction W) :
    IsSingleBasin (SimpleGraph.pathGraph n) W := by
  obtain ⟨f,hf,he⟩ := h
  intro c
  have hconv (x y z : Fin n) (hxy : x ≤ y) (hyz : y ≤ z)
      (hx : W x < c) (hz : W z < c) : W y < c := by
    rw [he] at hx hz ⊢
    have hu : (x.val:ℝ)+1 ∈ {i ∈ (Set.univ : Set ℝ) | f i < c} := ⟨Set.mem_univ _,hx⟩
    have hv : (z.val:ℝ)+1 ∈ {i ∈ (Set.univ : Set ℝ) | f i < c} := ⟨Set.mem_univ _,hz⟩
    have hy : (y.val:ℝ)+1 ∈ Icc ((x.val:ℝ)+1) ((z.val:ℝ)+1) :=
      ⟨by exact_mod_cast Nat.add_le_add_right (Fin.le_def.mp hxy) 1,
        by exact_mod_cast Nat.add_le_add_right (Fin.le_def.mp hyz) 1⟩
    exact ((hf.convex_lt c).ordConnected.out hu hv hy).2
  intro i j
  rcases le_total i.val j.val with h|h
  · exact reachable_induce_of_convex hconv h
  · exact (reachable_induce_of_convex hconv h).symm

/-- A strictly increasing but downward-bending list of three costs. -/
def bent : Fin 3 → ℝ := ![0,2,3]

/-- The converse fails already on three sites. -/
theorem strict : IsSingleBasin (SimpleGraph.pathGraph 3) bent ∧ ¬ConvexRestriction bent := by
  constructor
  · apply Descent.basin (z := 0)
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact ⟨0,by decide,by norm_num [bent]⟩
    · exact ⟨1,by decide,by norm_num [bent]⟩
  · rintro ⟨f,hf,h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [bent] at h0 h1 h2
    have he := hf.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (3:ℝ))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num [smul_eq_mul] at he
    linarith

end Samples

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
