/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicTube
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicRatio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scaled Jacobi action and the uniform relative residual of the two waves

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

variable {J : Set ℝ} {L M R ζ : ℝ}

/-- Actual interpolation time corresponding to a finite detuning. -/
def whenAt (n : ℕ) (t κ : ℝ) := t+step n*κ

/-- Diagonal of the exact scaled Hamiltonian. -/
def height (q n : ℕ) (s : ℝ) (i : ℕ) := scale n*Tunneling.onsite q n i s

/-- The tridiagonal operator with zero external bonds. -/
def applyRow (q n : ℕ) (s : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  height q n s i*f i-nextBond n i s*f (i+1)-prevBond n i s*f (i-1)

/-- Quotient of the row by the value of the function at that site. -/
def localValue (q n : ℕ) (s : ℝ) (f : ℕ → ℝ) (i : ℕ) := applyRow q n s f i/f i

/-- Sample a comparison profile at the physical grid. -/
def sample (q n : ℕ) (t a b κ ζ : ℝ) (i : ℕ) := wave q n t a b κ ζ (position n i)

/-- The sampled wave is everywhere strictly positive. -/
theorem sample_pos (q n : ℕ) (t a b κ ζ : ℝ) (i : ℕ) :
    0 < sample q n t a b κ ζ i := exp_pos _

/-- Grid points on both sides stay on the selected compact interval. -/
def Within (J : Set ℝ) (n i : ℕ) :=
  0 < i ∧ position n (i-1) ∈ J ∧ position n i ∈ J ∧ position n (i+1) ∈ J

/-- Exact spacing to the left. -/
theorem prev_spacing (n : ℕ) (hi : 0 < i) : position n (i-1)-position n i = -step n := by
  rw [position,position,Nat.cast_sub hi,Nat.cast_one,step]
  ring

/-- Exact spacing to the right. -/
theorem next_spacing (n i : ℕ) : position n (i+1)-position n i = step n := by
  rw [position,position,Nat.cast_succ,step]
  ring

/-- Uniform relative error at every interior stencil, in physical lattice
variables. The constant allows both signs of a bounded exponential tilt. -/
theorem Wing.relative (hw : Wing q t a b) (hJ : Zone a b J) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M →
      ∀ ζ : ℝ, |ζ| ≤ 1 → ∀ i : ℕ, Within J n i →
        |localValue q n (whenAt n t κ) (sample q n t a b κ ζ) i-bottom q t-
          step n*tiltShift q t a b κ ζ (position n i)| ≤ C*step n^2 := by
  obtain ⟨L,_,hl⟩ := hw.neighbor hJ M
  obtain ⟨δ,C,hd,hc,he⟩ := hw.stencil_error hJ M L
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1,step_limit.eventually (gt_mem_nhds hd)] with n hn hs
  intro κ hk ζ hz i hi
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hi
  obtain ⟨u,hu,hp⟩ := hl n hn κ hk ζ 1 (by norm_num) _ h₂ _ h₃
    (by rw [one_mul,next_spacing])
  obtain ⟨v,hv,hm⟩ := hl n hn κ hk ζ (-1) (by norm_num) _ h₂ _ h₁
    (by rw [neg_one_mul,prev_spacing n h₀])
  have h := he _ h₂ κ hk ζ hz u hu v hv (step n) (by rw [abs_of_pos (step_pos hn)]; exact hs.le)
  suffices localValue q n (whenAt n t κ) (sample q n t a b κ ζ) i =
      rowAt q t a b (position n i) κ ζ u v (step n) by rwa [this]
  rw [localValue,div_eq_iff (sample_pos _ _ _ _ _ _ _ _).ne']
  unfold applyRow height sample whenAt rowAt
  rw [hp,hm,middle_exact q hn,forward_exact hn,backward_exact hn,one_mul,neg_one_mul,neg_neg]
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
