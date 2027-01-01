/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.GrowingWork
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.SignedPerformance

@[expose] public section

/-!
# Theorem 2 evaluated by the two counted programs

The finite algorithm uses a packed path index and binary powering.
At infinite degree the displayed q-independent work bound counts
scalar powers as single operations. A separate bound charges the
individual multiplications for those powers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Message.Loops Filter Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {H : E → Finset V} {k D p : ℕ} [NeZero k]

/-- The actual fraction in the signed alternating circuit, the two
computed coefficients, their limit and the work and table bounds.
The depth is positive for the asymptotic work estimates. -/
theorem counted_performance (J : E → Bool) (β γ : Fin p → ℝ)
    (hu : uniform H k) (hd : regular H D) (hg : largeGirth H p) (hD : 0 < D) (hp : 0 < p) :
    let f := Scan.evaluate k β γ
    let g := Growing.evaluate false k β γ
    (fraction H J D β γ : ℂ) = 1/2 + (f D).1 *
        (Real.sqrt (((k:ℝ)+1) / (2 * (D:ℝ))) : ℂ) ∧
      (∀ J' : E → Bool, fraction H J D β γ = fraction H J' D β γ) ∧
      (f D).2 ≤ (6*k+24)*2^(k+1)*p*4^(p*(k+1)) + 4*p*digits D*4^p ∧
      Fintype.card (DegreeAddress p) = 10 * 4^p ∧
      Tendsto (fun d => (f d).1) atTop (𝓝 g.1) ∧
      g.1 = infiniteValue k β γ ∧ g.2 ≤ 202*p^2*4^p ∧
      Fintype.card (Growing.MatrixAddress p) ≤ 36*p^2 := by
  intro f g
  obtain ⟨hf,hw,hs⟩ := Scan.evaluate_bound k β γ D hp
  obtain ⟨h₁,_,h₂,_,h₃⟩ := Growing.algorithm_bounds k β γ hp
  refine ⟨?_,sign_independent J β γ hu hd hg,hw,hs,
    Growing.limit_program false k β γ,h₁,h₂,h₃⟩
  rw [finite_formula J β γ hu hd hg hD]
  exact congrArg (fun v => 1/2 + v * (Real.sqrt (((k:ℝ)+1) / (2 * (D:ℝ))) : ℂ)) hf.symm

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
