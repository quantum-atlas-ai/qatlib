/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Bijection
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The SK mixer factor in the two sign conventions

The four branches expand the integer exponents of Eq. (6.9).
The two mixed branches have opposite signs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


/-- The four possible values of one factor in Eq. (6.9). -/
def mixer (θ : ℝ) : Bool → Bool → ℂ
  | false,false => (Real.cos θ:ℂ)^2
  | true,true => (Real.sin θ:ℂ)^2
  | true,false => Complex.I * Real.sin θ * Real.cos θ
  | false,true => -Complex.I * Real.sin θ * Real.cos θ

def Q (β : Fin p → ℝ) (u : Edges p) := ∏ r, mixer (β r) (u.1 r) (u.2 r)

theorem mixer_eq (θ : ℝ) (x y u v : Bool) :
    q θ x y * q (-θ) v u = mixer θ (x ^^ y) (u ^^ v) := by
  cases x <;> cases y <;> cases u <;> cases v <;>
    simp [q,mixer,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- Eq. (6.8), including the sign of the backward mixer. -/
theorem factor_hat (β : Fin p → ℝ) (a : Bits p) :
    f β a = (1/2:ℂ) * Q β (hat a) := by
  rw [paired,Q]
  refine congrArg ((1/2:ℂ) * ·) (Finset.prod_congr rfl fun r _ => ?_)
  exact mixer_eq _ _ _ _ _

theorem factor_path (β : Fin p → ℝ) (u : Edges p) :
    f β (path u) = (1/2:ℂ) * Q β u := by rw [factor_hat,hat_path]

/-- Eq. (6.18) in the path notation. -/
def R (β γ : Fin p → ℝ) (m : ℕ) (u : Edges p) := Q β u * H β γ m (path u)

theorem initial (β γ : Fin p → ℝ) (u : Edges p) : R β γ 0 u = Q β u := by
  simp only [R,H,mul_one]

theorem weight_hat (β γ : Fin p → ℝ) (m : ℕ) (a : Bits p) :
    weight β γ m a = (1/2:ℂ) * R β γ m (hat a) := by
  rw [R,H_hat,weight,factor_hat,mul_assoc]

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
