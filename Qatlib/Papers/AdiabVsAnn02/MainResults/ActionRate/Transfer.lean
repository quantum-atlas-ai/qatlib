/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directional exponential tests for a single row
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- Sum of the two neighboring terms with positive coefficients. -/
def neighborsAt (n : ℕ) (s : ℝ) (i : ℕ) (f : ℕ → ℝ) :=
  prevBond n i s*f (i-1)+nextBond n i s*f (i+1)

/-- The exponential test, normalized to one at site a. -/
def wave (f : ℕ → ℝ) (d : ℝ) (a i : ℕ) := exp (d*(f i-f a))

/-- Ratio of the off-diagonal term of the exponential test to its central value. -/
def transfer (n : ℕ) (s : ℝ) (i : ℕ) (f : ℕ → ℝ) (d : ℝ) :=
  neighborsAt n s i (wave f d i)

/-- Normalizing at a different site leaves the local transfer ratio unchanged. -/
theorem transfer_eq (n : ℕ) (s : ℝ) (i a : ℕ) (f : ℕ → ℝ) (d : ℝ) :
    neighborsAt n s i (wave f d a) = transfer n s i f d*wave f d a i := by
  unfold transfer neighborsAt wave
  rw [add_mul,mul_assoc,mul_assoc (nextBond _ _ _),← exp_add,← exp_add]
  ring_nf

/-- The previous increment in the reverse direction tends to minus the slope. -/
theorem decrement (q : ℕ) (δ : ℝ) (hs : s < 1) (hl : l ≤ atTop)
    (hp : u ∈ Set.Ioo (0:ℝ) 1) (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => profile q s δ n (I n-1)-profile q s δ n (I n)) l (𝓝 (-(momentum q s u+δ))) := by
  refine (increment q δ hs hl hp (left_limit hl hp.1 hu)).neg.congr' ?_
  filter_upwards [interior_left hp.1 hu] with n hn
  simp only [Nat.sub_add_cancel hn,neg_sub]

/-- The two directional exponential tests have the same limiting transfer. -/
theorem transfer_limit (q : ℕ) (δ : ℝ) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hl : l ≤ atTop) (hs : Tendsto S l (𝓝 s)) (ht : s < 1)
    (hp : u ∈ Set.Ioo (0:ℝ) 1) (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => transfer n (S n) (I n) (profile q s δ n) d)
      l (𝓝 (2*bond s u*cosh (momentum q s u+δ))) := by
  have h₁ := (prev_limit hl hs hu).mul ((decrement q δ ht hl hp hu).const_mul d).rexp
  have h₂ := (next_limit hl hs hu).mul ((increment q δ ht hl hp hu).const_mul d).rexp
  rw [show 2*bond s u*cosh (momentum q s u+δ) =
    bond s u*exp (d* -(momentum q s u+δ))+bond s u*exp (d*(momentum q s u+δ)) by
      rcases hd with rfl|rfl <;> rw [cosh_eq] <;> ring_nf]
  exact h₁.add h₂

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
