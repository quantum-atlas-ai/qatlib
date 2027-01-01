/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Radical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform O(1/n) errors for both adjacent entries in the scaled matrix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- Single bound for both lattice edge errors. -/
def edgeConstant (c : ℝ) := 6+2*(1/c)

private theorem edge_error (hn : 1000000 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hc : 0 < c) (hu : u ∈ band c) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |2*(1-s)*factor n*√(u*(1-u)+v/n)-bond s u| ≤ edgeConstant c/n := by
  obtain ⟨h₁,h₂⟩ := corrected_root hc hu hv hn
  have ht : 0 ≤ 2*(1-s) := by linarith only [hs.2]
  have ht' : 2*(1-s) ≤ 2 := by linarith only [hs.1]
  have h₃ := mul_le_mul_of_nonneg_left h₁ ht
  have h₄ := mul_le_mul_of_nonneg_left h₂ ht
  have hx : 0 ≤ (1/c)/n := by positivity
  have hy : 0 ≤ 3/(n:ℝ) := by positivity
  rw [bond,edgeConstant,add_div,
    show 6/(n:ℝ) = 2*(3/n) by ring,mul_div_assoc 2 (1/c) (n:ℝ),abs_le]
  constructor
  · linarith only [h₃,mul_le_mul_of_nonneg_right ht' hy,hx]
  · linarith only [h₄,mul_le_mul_of_nonneg_right ht' hx,hy]

/-- The next layer coefficient is a first-order approximation to the bond. -/
theorem next_error (hn : 1000000 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hc : 0 < c) (hu : position n i ∈ band c) :
    |nextBond n i s-bond s (position n i)| ≤ edgeConstant c/n := by
  have ht := interior hc hu
  rw [next_position (by omega : 1 ≤ n),
    show (position n i+1/(n:ℝ))*(1-position n i) =
      position n i*(1-position n i)+(1-position n i)/n by ring]
  exact edge_error hn hs hc hu ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩

/-- The previous layer coefficient satisfies the same bound. -/
theorem prev_error (hn : 1000000 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hc : 0 < c) (hu : position n i ∈ band c) :
    |prevBond n i s-bond s (position n i)| ≤ edgeConstant c/n := by
  rw [prev_position (by omega : 1 ≤ n),
    show position n i*(1-position n i+1/(n:ℝ)) =
      position n i*(1-position n i)+position n i/n by ring]
  exact edge_error hn hs hc hu (Set.Ioo_subset_Icc_self (interior hc hu))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
