/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Axis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The local Perron pair and the exact finite row energy
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}

/-- Constant diagonal from the transverse driver, in unscaled units. -/
def localBase (n : ℕ) (s : ℝ) := drive s*(N n+n)

/-- Unscaled root off-diagonal magnitude. -/
def rootHop (n : ℕ) (s : ℝ) := drive s*N n

/-- Branch zero is the spin selected at the end of the path. -/
def toll (n i : ℕ) (s : ℝ) (b : Fin 2) :=
  localBase n s+s*(if b = 0 then (n:ℝ)-i else 1)

/-- Minimum energy of the two root entries over one weight layer. -/
def block (n i : ℕ) (s : ℝ) := localBase n s+s*((n:ℝ)-i+1)/2-
  N n*radial s (argument n i)/2

/-- A positive reference state for the two root coordinates at a given weight. -/
def axis (n i : ℕ) (s : ℝ) (b : Fin 2) :=
  if b = 0 then ratio s (argument n i) else 1

/-- Strictly positive at both root indices before the terminal time. -/
theorem axis_pos (n i : ℕ) (hs : s < 1) (b : Fin 2) : 0 < axis n i s b := by
  rw [axis]
  split
  · exact ratio_pos hs _
  exact zero_lt_one

/-- Conjugate product of the root coefficients. -/
theorem ratio_identity (hs : s < 1) (u : ℝ) :
    (radial s u+s*u)*ratio s u = 1-s := by
  rw [ratio,← mul_div_assoc,← sq_sub_sq,
    radial_sq,add_sub_cancel_right,sq,mul_div_cancel_right₀ _ (sub_pos.mpr hs).ne']

/-- Exact minimizing eigenvector equation in each root block. -/
theorem block_action (n i : ℕ) (hs : s < 1) (b : Fin 2) :
    (toll n i s b-block n i s)*axis n i s b = rootHop n s*axis n i s b.rev := by
  have he := argument_eq n i
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> decide
  rcases hb with rfl|rfl
  · simp only [axis,toll,ite_true,show (0 : Fin 2).rev = 1 from rfl,
      ite_eq_right (by decide : (1:Fin 2) ≠ 0),mul_one,block,rootHop,drive]
    linarith only [congrArg (fun v => N n*v) (ratio_identity hs (argument n i)),
      congrArg (fun v => s*ratio s (argument n i)*v) he]
  · simp only [axis,toll,ite_eq_right (by decide : (1:Fin 2) ≠ 0),
      show (1 : Fin 2).rev = 0 from rfl,ite_true,mul_one,block,rootHop,drive]
    have hh : (1-s)*ratio s (argument n i) = radial s (argument n i)-s*argument n i :=
      mul_div_cancel₀ _ (sub_pos.mpr hs).ne'
    linarith only [congrArg (fun v => N n*v) hh,congrArg (fun v => s*v) he]

/-- Decomposition retaining the exact finite shift of the local discriminant. -/
theorem block_eq (n i : ℕ) (s : ℝ) :
    block n i s =
      N n*(1-s+(s*pos n i-radial s (pos n i))/2)+s/4-(1-s)/2+
        N n*(radial s (pos n i)-radial s (argument n i))/2 := by
  have he : N n*pos n i = (n:ℝ)-i+1/2 := mul_div_cancel₀ _ (size_pos n).ne'
  have hn : N n = (n:ℝ)+1 := rfl
  unfold block localBase drive
  linarith only [hn,congrArg (fun v => s*v) hn,congrArg (fun v => s*v) he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
