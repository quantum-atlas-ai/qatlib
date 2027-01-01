/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicDeterminant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the lattice current to the physical energy gap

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

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}
variable {e τ ρ ξ η : ℝ}

/-- Polynomial-exponential scale in the units of the original Hamiltonian. -/
def gapScale (n : ℕ) (s : ℝ) := (n:ℝ)^2*√(n:ℝ)*exp (-(n*s))

/-- This is exactly the real power five halves. -/
theorem gap_scale_eq (n : ℕ) (s : ℝ) :
    gapScale n s = (n:ℝ)^(5/2:ℝ)*exp (-(n*s)) := by
  have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rw [gapScale,show (5/2:ℝ) = (2:ℕ)+(1/2:ℝ) by norm_num,rpow_add_of_nonneg h
    (by positivity) (by positivity),rpow_natCast,← sqrt_eq_rpow]

/-- Positivity of the physical scale at all positive sizes. -/
theorem gap_scale_pos (hn : 0 < n) (s : ℝ) : 0 < gapScale n s := by
  unfold gapScale
  positivity

/-- Removing the common exponential and polynomial factors from a physical gap. -/
def reduced (n : ℕ) (s g : ℝ) := g/gapScale n s

/-- Unit normalization of the Gaussian coordinate. -/
theorem width_size (hn : 0 < n) : widthAt n*√(n:ℝ) = 1 := by
  rw [widthAt,step,← sqrt_mul (by positivity),div_mul_cancel₀ _ (by positivity),sqrt_one]

/-- The cubic energy scale and the amplitude scale leave a factor eight. -/
theorem scale_factor (hn : 0 < n) (s : ℝ) :
    exp (n*(s/2))^2/widthAt n*scale n = 8/gapScale n s := by
  have ht := sqrt_pos.mpr (by positivity : (0:ℝ) < n)
  rw [sq,← exp_add,show (n:ℝ)*(s/2)+n*(s/2) = n*s by ring,gapScale,exp_neg,
    scale,show widthAt n = (√(n:ℝ))⁻¹ from eq_inv_of_mul_eq_one_left (width_size hn)]
  field_simp
  exact sq_sqrt (Nat.cast_nonneg _)

/-- Exact current identity in the physical scaling. -/
theorem measured_eq (hn : 0 < n) (hf : State q n t E f)
    (hg : State q n t (E+smallGap q n t) g) (hi : i ≤ n) (s : ℝ) :
    measured n t (s/2) f g i = 8*reduced n s (symGapAt q n t)*overlap i f g := by
  have he := wronskian hf hg hi
  rw [add_sub_cancel_left,smallGap] at he
  calc
    _ = exp (n*(s/2))^2/widthAt n*current n t f g i := by
      unfold measured observed current
      rw [← unit_sq]
      ring
    _ = _ := by
      rw [← he,← mul_assoc,← mul_assoc,scale_factor hn,reduced]
      ring

/-- Taking absolute values only changes the projection. -/
theorem measured_abs (hn : 0 < n) (hf : State q n t E f)
    (hg : State q n t (E+smallGap q n t) g) (hi : i ≤ n)
    (hp : 0 < symGapAt q n t) (s : ℝ) :
    |measured n t (s/2) f g i| = 8*reduced n s (symGapAt q n t)*|overlap i f g| := by
  have hr : 0 < reduced n s (symGapAt q n t) := div_pos hp (gap_scale_pos hn s)
  rw [measured_eq hn hf hg hi,abs_mul,abs_of_pos
    (mul_pos (by norm_num : (0:ℝ) < 8) hr)]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
