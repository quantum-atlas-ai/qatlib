/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Extension
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Readout
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original score on the enlarged circuit

The measured observable sums only the old clause labels. Auxiliary
ports occur in the phases but contribute no new terms to the readout.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Circuit Regular Sampling

section Local

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : E → Finset V} {r : E} {k D p : ℕ}
variable [Fintype V] (J : E → Bool) (β γ : Fin p → ℝ)

variable [NeZero k] (hu : uniform H k) (hd : full H r D p) (hD : 0 < D)
include hu hd hD

/-- One local term already has the value in Eq. (8.4). -/
theorem full_mean (ht : TreeAt H r p) :
    (∑ x, probability β γ (cost H J D) x * reward H J r x) =
      target k D (finiteValue k β γ D).re := by
  have hs : Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) * scale k D = 1/2 := by
    rw [scale,← Real.sqrt_mul (by positivity),
      show (D:ℝ) / (2 * ((k:ℝ)+1)) * (((k:ℝ)+1) / (2 * (D:ℝ))) = (1/2:ℝ)^2 by field_simp,
      Real.sqrt_sq (by norm_num)]
  rw [target,← readout_coefficient J β γ ht hu hd,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul_right_comm _ _ (scale k D),hs]
  simp only [reward,← mul_div_assoc,
    ← Finset.sum_div,mul_add,mul_one,Finset.sum_add_distrib,probability_total]
  ring

end Local

namespace Kit

variable {V E W F : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] {k D p : ℕ}
variable (K : Kit V E W F k D p) (H : E → Finset V) (J : E → Bool)
variable (β γ : Fin p → ℝ)

/-- Actual joint circuit measurement on the full register. -/
def law := probability β γ (cost (K.graph H) (K.signs J) D)

/-- The score of the old graph, computed from the old wires. -/
def tally (x : W → Bool) := score H J (x ∘ K.sites)

/-- The unnormalized mean score of the old clauses. -/
def mean := ∑ x, K.law H J β γ x * K.tally H J x

omit [Fintype W] in
/-- Reading the old clauses as part of the larger graph gives the
same score, with no extra terms. -/
theorem tally_eq (x : W → Bool) :
    K.tally H J x = ∑ e, reward (K.graph H) (K.signs J) (K.labels e) x := by
  unfold tally score reward signedSpin parity
  simp only [K.same,K.original,Finset.prod_map,Function.comp_apply]

/-- A good original edge has the exact finite-degree coefficient,
regardless of the adjacent deficits before adding auxiliary branches. -/
theorem old_mean [NeZero k] (hu : uniform H k) (hd : capped H D) (hD : 0 < D)
    (r : E) (ht : TreeAt H r p) :
    (∑ x, K.law H J β γ x * reward (K.graph H) (K.signs J) (K.labels r) x) =
      target k D (finiteValue k β γ D).re :=
  full_mean _ β γ (K.width H hu) (K.inside H hd r) hD (K.tree H r p ht)

end Kit

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
