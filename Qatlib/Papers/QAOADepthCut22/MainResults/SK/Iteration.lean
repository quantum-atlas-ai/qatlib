/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Phase
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Readout
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The SK-coordinate iteration and observable

First use the center degeneracy for the normalized weights. For the
final pair sum apply the same change twice, including the readout signs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


variable (β γ : Fin p → ℝ)

/-- The edge change of variables pushes the path weights forward to R. -/
theorem weighted (m : ℕ) (g : Edges p → ℂ) :
    ∑ a, weight β γ m a * g (hat a) = ∑ u, R β γ m u * g u := by
  simp only [weight_hat,mul_assoc,← Finset.mul_sum]
  rw [sum_edges (fun u => R β γ m u * g u)]
  ring

/-- Eq. (6.17) after cancellation of the two center choices. -/
theorem message (m : ℕ) (u : Edges p) :
    H β γ (m+1) (path u) = Complex.exp (-(1/2:ℂ) *
      ∑ v, R β γ m v * (phase γ u v : ℂ)^2) := by
  rw [H,← weighted β γ m (fun v => (phase γ u v : ℂ)^2)]
  have he (b : Bits p) : (phase γ u (hat b) : ℂ)^2 = (dot (Gamma γ) (path u) b : ℂ)^2 :=
    by simpa only [hat_path] using phase_square γ (path u) b
  simp only [he,weight]

theorem iterate (m : ℕ) (u : Edges p) :
    R β γ (m+1) u = Q β u * Complex.exp (-(1/2:ℂ) *
      ∑ v, R β γ m v * (phase γ u v : ℂ)^2) := by rw [R,message]

/-- The depth p answer is a fixed point even for p = 0. -/
theorem fixed (u : Edges p) :
    R β γ p u = Q β u * Complex.exp (-(1/2:ℂ) *
      ∑ v, R β γ p v * (phase γ u v : ℂ)^2) := by
  rw [← iterate,R,R,H_stable β γ (depth_bound (path u))
    ((depth_bound (path u)).trans (Nat.le_succ p))]

/-- The bilinear expression at the end of Eq. (6.31). -/
def observable (γ : Fin p → ℝ) (W : Edges p → ℂ) :=
  (Complex.I / 2) * ∑ u, ∑ v, (phase γ u v : ℂ) * W u * W v

theorem edge_readout : nuPInf β γ = observable γ (R β γ p) := by
  rw [infinite_readout,observable]
  congr 1
  let g (u : Edges p) := ∑ v, R β γ p v * (phase γ u v : ℂ)
  calc
    _ = ∑ a, weight β γ p a * g (hat a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show g (hat a) = _ from
        (weighted β γ p (fun v => (phase γ (hat a) v : ℂ))).symm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [phase_hat,Complex.ofReal_mul,zz]
      ring
    _ = ∑ u, R β γ p u * g u := weighted β γ p g
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show g u = ∑ v, R β γ p v * (phase γ u v : ℂ) from rfl,Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
