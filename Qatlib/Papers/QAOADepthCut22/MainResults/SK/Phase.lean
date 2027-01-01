/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Factors
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interaction phases under the edge change of variables

The product of the two center spins is essential in the readout.
It disappears only in the squared phase of the iteration.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


def times (u v : Edges p) : Edges p :=
  (fun r => u.1 r ^^ v.1 r,fun r => u.2 r ^^ v.2 r)

private theorem cross (x y z w : Bool) :
    ((x ^^ y) ^^ (z ^^ w)) = ((x ^^ z) ^^ (y ^^ w)) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem hat_times (a b : Bits p) :
    hat (fun j => a j ^^ b j) = times (hat a) (hat b) := by
  apply Prod.ext <;> funext r <;> exact cross _ _ _ _

theorem path_times (u v : Edges p) :
    path (times u v) = fun j => path u j ^^ path v j := by
  apply coordinates_injective
  simp only [hat_path,hat_times,path_middle,Bool.xor_false]

/-- Eq. (6.11), using the suffix signs restored from the two halves. -/
def phi (γ : Fin p → ℝ) (u : Edges p) :=
  ∑ r, γ r * (sgn (path u (left r)) false - sgn (path u (right r)) false)

def phase (γ : Fin p → ℝ) (u v : Edges p) := phi γ (times u v)

theorem phase_eq (γ : Fin p → ℝ) (u v : Edges p) :
    phase γ u v = dot (Gamma γ) (path u) (path v) := by
  have hs (x y : Bool) : sgn (x ^^ y) false = sgn x y := by
    cases x <;> cases y <;> rfl
  simp only [phase,phi,path_times,hs,dot_layers,layer]

theorem phase_hat (γ : Fin p → ℝ) (a b : Bits p) :
    phase γ (hat a) (hat b) =
      sgn (a (middle p)) (b (middle p)) * dot (Gamma γ) a b := by
  have he (x y z w : Bool) :
      sgn (x ^^ z) (y ^^ w) = sgn z w * sgn x y := by
    cases x <;> cases y <;> cases z <;> cases w <;> simp [sgn]
  simp only [phase_eq,dot,path_hat,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem phase_square (γ : Fin p → ℝ) (a b : Bits p) :
    (phase γ (hat a) (hat b) : ℂ)^2 = (dot (Gamma γ) a b : ℂ)^2 := by
  have hs (x y : Bool) : (sgn x y : ℂ)^2 = 1 := by
    cases x <;> cases y <;> simp [sgn]
  rw [phase_hat,Complex.ofReal_mul,mul_pow,hs,one_mul]

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
