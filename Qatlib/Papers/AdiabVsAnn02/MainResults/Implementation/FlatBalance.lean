/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatFlow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Crossing of the two well amplitudes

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

open Set

/-- Field strengths with a low point on either side have a common boundary. -/
theorem cross (hn : 0 < n) (ht : 0 ≤ t) {f : (Fin (n+1) → ℝ) → ℝ}
    (hf : Continuous f) (h₀ : 0 ∈ side t f) (h₁ : t ∈ side t (-f)) :
    ∃ s ∈ Icc (0:ℝ) t, (∃ u, Ground (chain n s) u ∧ f u ≤ 0) ∧
      (∃ v, Ground (chain n s) v ∧ 0 ≤ f v) := by
  have hcover : Icc (0:ℝ) t ⊆ side t f ∪ side t (-f) := by
    intro s hs
    obtain ⟨v,hv,_⟩ := separated (hermitian n s) (by rw [Fintype.card_fin];omega)
    rcases le_total (f v) 0 with h|h
    · exact Or.inl ⟨hs,v,hv,h⟩
    · exact Or.inr ⟨hs,v,hv,neg_nonpos.mpr h⟩
  obtain ⟨s,hs,ha,_,v,hv,he⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (closed t hf) (closed t hf.neg) hcover
    ⟨0,left_mem_Icc.mpr ht,h₀⟩ ⟨t,right_mem_Icc.mpr ht,h₁⟩
  exact ⟨s,hs,ha.2,v,hv,neg_nonpos.mp he⟩

/-- The right-well weight as compared with the empty string. -/
def tilt (i : Fin (n+1)) (v : Fin (n+1) → ℝ) := (v i)^2-(v 0)^2

/-- Simplicity allows the two limiting witnesses to be identified in modulus. -/
theorem balance (hn : 0 < n) (ht : 0 ≤ t) {i : Fin (n+1)}
    (h₀ : 0 ∈ side t (tilt i)) (h₁ : t ∈ side t (-tilt i)) :
    ∃ s ∈ Icc (0:ℝ) t, ∀ v, Ground (chain n s) v → |v 0| = |v i| := by
  have hc : Continuous (tilt i) := by unfold tilt;fun_prop
  obtain ⟨s,hs,⟨x,hx,h₁⟩,y,hy,h₂⟩ := cross hn ht hc h₀ h₁
  obtain ⟨u,_,_,he,_⟩ := rigid (hermitian n s) (by rw [Fintype.card_fin];omega)
    (gap_pos hn hs.1)
  refine ⟨s,hs,?_⟩
  intro v hv
  unfold tilt at h₁ h₂
  rw [← he x hx,← he x hx] at h₁
  rw [← he y hy,← he y hy] at h₂
  apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs,sq_abs,← he v hv,← he v hv]
  linarith

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
