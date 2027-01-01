/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapObservable
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapWindowDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of the right-side low-energy norm through the endpoint
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Evolution
variable {T : ℝ}

/-- The auxiliary path is continuous beyond the interpolation interval. -/
theorem aux_continuous (n : ℕ) : Continuous (aux n) := by
  simp only [show aux n = fun t => lift (spinH0 n)+t • velocity n from funext (aux_eq n)]
  fun_prop

/-- The generators intertwine through the restricted filter
up to an exponentially small residual. -/
theorem filter_defect (hn : 10000 ≤ n) (hs : s ∈ Icc (9/10:ℝ) 1) :
    ‖aux n s*(window n s*side n)-(window n s*side n)*actual n s‖ ≤ leak n := by
  have h : s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  have he := (window_action (by omega : 0 < n) s).2
  have ha : IsSelfAdjoint (aux n s) := lift_self (well_self _ _)
  have hu : aux n s*(window n s*side n)-(window n s*side n)*actual n s =
      -star (defect n s*window n s) := by
    rw [defect,star_mul,star_sub (actual n s*side n) (side n*aux n s),star_mul,star_mul,(window_self n s).star_eq,
      ha.star_eq,(actual_self n s).star_eq,(side_self n).star_eq,← mul_assoc,he]
    rw [mul_sub,neg_sub,mul_assoc,mul_assoc]
  rw [hu,norm_neg,norm_star (defect n s*window n s)]
  simpa only [mul_one] using (window_local hn hs).leakage zero_le_one hn h

/-- Loss of the observed low-energy norm on the final interval.
The length δ multiplies a size-independent constant plus the
duration times an exponentially small boundary term. -/
theorem filter_motion (hn : 10000 ≤ n) (hδ : δ ∈ Ioc (0:ℝ) (1/10)) (ht : 0 < T) :
    ‖window n (1-δ) (side n (evolved n T (1-δ)))‖ - (3+T*leak n)*δ ≤
      ‖window n 1 (side n (evolved n T 1))‖ := by
  let P (t : ℝ) := window n t*side n
  have hf : ∀ t, IsSelfAdjoint (aux n t) := fun _ => lift_self (well_self _ _)
  have h₀ (t : ℝ) (h : t ∈ Icc (1-δ) 1) : t ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [h.1,hδ.2],h.2⟩
  have hl (t : ℝ) (ht : t ∈ Icc (1-δ) 1) (s : ℝ) (hs : s ∈ Icc (1-δ) 1) :
      ‖P t-P s‖ ≤ 3*‖t-s‖ := by
    unfold P
    rw [← sub_mul]
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (side_bound n))).trans (window_change (by omega) (h₀ _ ht) (h₀ _ hs))
  have hm (t : ℝ) (hs : t ∈ Icc (1-δ) 1) :
      ‖aux n t*P t-P t*actual n t‖ ≤ leak n :=
    filter_defect hn ⟨by linarith [hs.1,hδ.2],hs.2⟩
  have he := observable_state (aux_continuous n) hf (actual_continuous n) (actual_self n)
    (show 1-δ ≤ 1 by linarith [hδ.1]) ht hl hm (QuantumSpike.initial_norm n)
  rw [sub_sub_cancel] at he
  exact he

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
