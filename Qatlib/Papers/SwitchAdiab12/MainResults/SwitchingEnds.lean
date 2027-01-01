/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Coefficients

@[expose] public section

/-!
# Vanishing corrections at both switching times

The compact support condition in [ElgartHagedorn2012SwitchAdiab,
Definition I.3] forces all the positive-order corrections to vanish on
the two closed tails. The same reasoning applies to their derivatives.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Hierarchy Finset

variable (hs : Function.support (deriv A.H) ⊆ Icc (0 : ℝ) 1)

omit [CompleteSpace E] in
private theorem deriv_outside (F : ℝ → (E →L[ℂ] E)) (h : ∀ t ∉ Icc (0 : ℝ) 1, F t = 0)
    (s : ℝ) (ht : s ∉ Icc (0 : ℝ) 1) : deriv F s = 0 := by
  have he : F =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with t hm
    exact h t hm
  rw [he.deriv_eq, deriv_const]

include hs

private theorem P_outside (s : ℝ) (ht : s ∉ Icc (0 : ℝ) 1) :
    deriv A.P s = 0 := by
  have hd : deriv A.H s = 0 := by
    by_contra h
    exact ht (hs h)
  rw [(A.projection_derivative s).deriv, hd]
  simp

private theorem B_outside (n : ℕ) : ∀ t ∉ Icc (0 : ℝ) 1, A.B (n + 1) t = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    cases n with
    | zero => simp [A.first, A.P_outside hs t ht]
    | succ n =>
      have hd := deriv_outside _ (ih n (by omega)) t ht
      have hz : interiorSum (fun j => A.B j t) (n + 1) = 0 := by
        unfold interiorSum
        refine sum_eq_zero fun i hi => ?_
        dsimp only
        rw [ih i (mem_range.mp hi) t ht, zero_mul]
      rw [A.B_succ, hd, hz]
      simp [correction]

private theorem outside (n k : ℕ) (hne : 0 < n + k) :
    ∀ t ∉ Icc (0 : ℝ) 1, iteratedDeriv k (A.B n) t = 0 := by
  induction k with
  | zero =>
    obtain _ | n := n
    · omega
    simpa using A.B_outside hs n
  | succ k ih =>
    rw [iteratedDeriv_succ]
    by_cases h : 0 < n + k
    · exact deriv_outside _ (ih h)
    have hn : n = 0 := by omega
    have hk : k = 0 := by omega
    simpa [hn, hk] using A.P_outside hs

/-- For a switching Hamiltonian all derivatives of every positive-order
correction vanish at and beyond both endpoints. The assertion also holds
for every positive derivative of the leading projection. -/
theorem flat (n k : ℕ) (hne : 0 < n + k) (s : ℝ) (ht : s ≤ 0 ∨ 1 ≤ s) :
    iteratedDeriv k (A.B n) s = 0 := by
  let Z := {t | iteratedDeriv k (A.B n) t = 0}
  have hz : IsClosed Z := isClosed_eq ((A.smooth_B n).continuous_iteratedDeriv k
    (by simp)) continuous_const
  have he := A.outside hs n k hne
  change s ∈ Z
  rcases ht with hl | hr
  · have hs₀ : Iio (0 : ℝ) ⊆ Z := fun t h => he t fun hm => (not_lt.mpr hm.1) h
    exact closure_minimal hs₀ hz (by rw [closure_Iio]; exact hl)
  · have hs₁ : Ioi (1 : ℝ) ⊆ Z := fun t h => he t fun hm => (not_lt.mpr hm.2) h
    exact closure_minimal hs₁ hz (by rw [closure_Ioi]; exact hr)

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
