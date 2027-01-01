/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushAlignedField
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushAlignedEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact sums on the embedded interval and its complement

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

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Shifted indices of r consecutive sites or edges. -/
def window (n r : ℕ) := (range r).image fun i => anchor n+i

/-- Membership in the window is an interval condition, including its left end. -/
theorem in_window : i ∈ window n m ↔ anchor n ≤ i ∧ i < anchor n+m := by
  rw [window,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [mem_range] at hj
    omega
  exact fun h => ⟨i-anchor n,mem_range.mpr (by omega),by omega⟩

/-- Translation from a shorter interval to the longer one. -/
def inside (n : ℕ) (g : ℕ → ℝ) (i : ℕ) := g (anchor n+i)

/-- Zero outside the physical interval, retaining both physical end sites. -/
def extend (n : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  if j ∈ window n (n+1) then f (j-anchor n) else 0

/-- Restriction after extension fixes every physical site. -/
theorem inside_extend (hi : i ≤ n) (f : ℕ → ℝ) :
    inside n (extend n f) i = f i := by
  have hh : anchor n+i ∈ window n (n+1) := in_window.mpr ⟨by omega,by omega⟩
  rw [inside,extend,ite_eq_left hh,Nat.add_sub_cancel_left]

/-- The embedding is linear even across the cutoff. -/
theorem extend_combo (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    extend n (a • f+b • g) = a • extend n f+b • extend n g := by
  funext i
  by_cases hi : i ∈ window n (n+1) <;> simp [extend,hi]

/-- The restriction map is linear. -/
theorem inside_combo (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    inside n (a • f+b • g) = a • inside n f+b • inside n g := rfl

/-- Translation has no multiplicity. -/
theorem window_sum (n m : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ window n m, g j) = ∑ i ∈ range m, g (anchor n+i) := by
  exact sum_image (fun _ _ _ _ hh => Nat.add_left_cancel hh)

/-- The window fits below the long cutoff on the indicated sizes. -/
theorem window_subset (hn : anchor n+m ≤ l) : window n m ⊆ range l :=
  fun _ h => mem_range.mpr ((in_window.mp h).2.trans_le hn)

/-- Splitting off the complement keeps every boundary contribution visible. -/
theorem window_split (hn : anchor n+m ≤ l) (g : ℕ → ℝ) :
    (∑ j ∈ range l, g j) = (∑ i ∈ range m, g (anchor n+i))+
      ∑ j ∈ range l \ window n m, g j := by
  rw [← window_sum,add_comm,sum_sdiff (window_subset hn)]

/-- A positive sum on the window is bounded above by the full long sum. -/
theorem window_le (hn : anchor n+m ≤ l) (hg : ∀ i, i < l → 0 ≤ g i) :
    (∑ i ∈ range m, g (anchor n+i)) ≤ ∑ j ∈ range l, g j := by
  rw [← window_sum]
  exact sum_le_sum_of_subset_of_nonneg (window_subset hn) fun _ hi _ => hg _ (mem_range.mp hi)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
