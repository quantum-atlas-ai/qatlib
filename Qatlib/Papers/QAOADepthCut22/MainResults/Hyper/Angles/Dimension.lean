/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Optimize
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.GapTransfer

@[expose] public section

/-!
# Exact 2p−1 dimensional reduction of Eq. (5.2)

Each reduced score is attainable by the given construction. Every
full score is bounded by a reduced one. This holds over all real
angles, regardless of attainment in the other coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Sampling

namespace Terminal

variable {p : ℕ}

/-- Every original point is weakly improved by optimizing just the final mixer. -/
theorem improve (β γ : Fin (p+1) → ℝ) :
    (nuPInf β γ).re ≤ peak (Fin.init β) γ := by
  have h := upper (Fin.init β) γ (β (Fin.last p))
  rwa [score,append,Fin.snoc_init_self] at h

/-- Any proposed upper bound needs to be checked only on the reduced family. -/
theorem check_upper (p : ℕ) (b : ℝ) :
    (∀ β γ : Fin (p+1) → ℝ, (nuPInf β γ).re ≤ b) ↔
    ∀ (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ), peak β γ ≤ b := by
  constructor
  · intro h β γ
    rw [← attained]
    exact h _ _
  · exact fun h β γ => (improve β γ).trans (h _ γ)

/-- The full graph supremum equals the supremum over the remaining
parameters, with no assumption of a maximizer. -/
theorem reduced (p : ℕ) :
    best 1 (p+1) = ⨆ a : (Fin p → ℝ) × (Fin (p+1) → ℝ), peak a.1 a.2 := by
  simp only [best,binary_infinite]
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨⟨β,γ⟩,rfl⟩
    exact ⟨_,Set.mem_range_self (Fin.init β,γ),improve β γ⟩
  · rintro _ ⟨⟨β,γ⟩,rfl⟩
    exact ⟨_,Set.mem_range_self (append β (optimizer β γ),γ),(attained β γ).symm.le⟩

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
