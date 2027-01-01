/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTriple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quantitative gap above the whole two-dimensional low subspace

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

variable (P : Doublet n a)

/-- The harmonic barrier also holds on the orthogonal complement of the
*actual* two low eigenstates. No infinite-spin spectral assumption enters. -/
theorem Doublet.above (ha : Band a) (hl : P.val true < 0.71)
    (hf : ∀ q, dot n (P.vec q) f = 0) : 0.71*mass₁ n f ≤ bench n a f := by
  obtain ⟨F,hF⟩ := dual_exists n (P.vec false)
  obtain ⟨G,hG⟩ := dual_exists n (P.vec true)
  obtain ⟨g,hg⟩ := dual_exists n f
  obtain ⟨x,y,z,hp,h₀,h₁⟩ := triple (F 0) (G 0) (g 0) (F 1) (G 1) (g 1)
  have hm := (hF.symm.combo hG.symm x y).combo hg.symm 1 z
  rw [one_smul,one_smul] at hm
  have ht := third_bound hm ha (show _ from h₀) (show _ from h₁)
  rw [P.three_mass hf,P.three_energy hf] at ht
  by_contra! hh
  have hu := P.ordered.trans_lt hl
  have h : 0 < x^2*(0.71-P.val false)+y^2*(0.71-P.val true)+
      z^2*(0.71*mass₁ n f-bench n a f) := by
    have h₀' := sub_pos.mpr hu
    have h₁' := sub_pos.mpr hl
    have h₂' := sub_pos.mpr hh
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · have hz : z ≠ 0 := by intro he; simp [hx,hy,he] at hp
        positivity
      positivity
    positivity
  linarith only [ht,h]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
