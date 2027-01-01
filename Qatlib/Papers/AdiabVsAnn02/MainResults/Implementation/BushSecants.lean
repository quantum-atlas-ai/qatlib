/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushBend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second divided differences of the ordered splitting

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

/-- The gap on the translated finite spin. -/
def delta (P : Doublet n a) := P.val true-P.val false

/-- First-order change in the gap, with the common centering shift canceled. -/
def speed (P : Doublet n a) := tangent P true-tangent P false

/-- The remaining coefficient at a nonzero step. -/
def bend (P : Doublet n a) (Q : Doublet n b) := curvature P Q true-curvature P Q false

variable {P : Doublet n a} {Q : Doublet n b} {D : Doublet n c}

/-- Exact real quadratic expansion, without differentiating an eigenvector. -/
theorem Regular.gap_eq (h : Regular P) (h' : Regular Q) (hb : b ≠ a) :
    delta Q = delta P+(b-a)*speed P+(b-a)^2*bend P Q := by
  rw [delta,delta,speed,bend,h.expansion h' hb true,h.expansion h' hb false]
  ring

/-- Both finite directional expectation values have a fixed common bound. -/
theorem Regular.tangent_bound (h : Regular P) (q : Bool) : |tangent P q| ≤ 0.75 := by
  simpa [tangent] using dot_le (by norm_num) zero_le_one (h.probe_bound q)
    (by simpa using (P.unit q).le)

/-- All slopes at a fixed detuning belong to a compact interval. -/
theorem Regular.speed_bound (h : Regular P) : speed P ∈ Set.Icc (-1.5:ℝ) 1.5 := by
  apply abs_le.mp
  rw [speed]
  exact (abs_sub _ _).trans ((add_le_add (h.tangent_bound true)
    (h.tangent_bound false)).trans (by norm_num))

/-- The quadratic coefficients remain bounded at arbitrarily short steps. -/
theorem Regular.bend (h : Regular P) (h' : Regular Q) (hb : b ≠ a) :
    Correction.bend P Q ∈ Set.Icc (-6:ℝ) 6 := by
  apply abs_le.mp
  rw [Correction.bend]
  exact (abs_sub _ _).trans ((add_le_add (h.bend_bound h' hb true)
    (h.bend_bound h' hb false)).trans (by norm_num))

/-- A lower bound at one test step transfers to every other step across the band. -/
theorem Regular.transfer (h : Regular P) (h' : Regular Q) (h'' : Regular D)
    (hb : b ≠ a) (hc : c ≠ a) :
    Correction.bend P Q-0.0106 ≤ Correction.bend P D := by
  have hf := h.bend_variation h' h'' hb hc false
  have ht := h.bend_variation h' h'' hb hc true
  unfold Correction.bend
  linarith only [(abs_le.mp hf).1,(abs_le.mp ht).2]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
