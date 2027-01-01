/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conjugation by the exact positive local root vector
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
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

/-- Positive amplitude after removing the lower eigenvector of the local root block. -/
def amplitude (n : ℕ) (s : ℝ) (X : Shape) (b : Fin 2) (i : ℕ) :=
  X b i/axis n i s b

/-- Recover the original amplitude without requiring a physical layer index. -/
theorem recover (n i : ℕ) (hs : s < 1) (X : Shape) (b : Fin 2) :
    axis n i s b*amplitude n s X b i = X b i :=
  mul_div_cancel₀ _ (axis_pos n i hs b).ne'

/-- All transformed amplitudes are positive. -/
theorem Band.positive (h : Band n s X) (b : Fin 2) (i : ℕ) :
    0 < amplitude n s X b i := div_pos (h.pos b i) (axis_pos n i h.path.time.2 b)

/-- Directed left coupling agrees with the true physical action. -/
theorem left_action (n i : ℕ) (hs : s < 1) (X : Shape) (b : Fin 2) :
    axis n i s b*(leftHop n i s b*amplitude n s X b (i-1)) = drive s*prevEdge n i*X b (i-1) := by
  cases i with
  | zero => simp [leftHop,prevEdge]
  | succ i =>
    have ht := tilt_link n (i+1) i hs b (show (1:ℝ) = (↑(i+1:ℕ):ℝ)-i by push_cast;ring)
    rw [Nat.add_sub_cancel,leftHop]
    linarith only [congrArg (fun w => drive s*prevEdge n (i+1)*amplitude n s X b i*w) ht,
      congrArg (fun w => drive s*prevEdge n (i+1)*w) (recover n i hs X b)]

/-- Directed right coupling agrees with the true physical action. -/
theorem right_action (n i : ℕ) (hs : s < 1) (X : Shape) (b : Fin 2) :
    axis n i s b*(rightHop n i s b*amplitude n s X b (i+1)) = drive s*edge n i*X b (i+1) := by
  have ht := tilt_link n i (i+1) hs b (show (-1:ℝ) = (i:ℝ)-↑(i+1:ℕ) by push_cast;ring)
  rw [rightHop]
  linarith only [congrArg (fun w => drive s*edge n i*amplitude n s X b (i+1)*w) ht,
    congrArg (fun w => drive s*edge n i*w) (recover n (i+1) hs X b)]

/-- The full transformed equation, with diagonal and three directed terms. -/
theorem Band.transformed (h : Band n s X) (hi : i ≤ n) (b : Fin 2) :
    (toll n i s b-energy n s X)*amplitude n s X b i =
      (toll n i s b-block n i s)*amplitude n s X b.rev i+
      leftHop n i s b*amplitude n s X b (i-1)+rightHop n i s b*amplitude n s X b (i+1) := by
  have hs := h.path.time.2
  apply mul_left_cancel₀ (axis_pos n i hs b).ne'
  rw [mul_add,mul_add,left_action _ _ hs,right_action _ _ hs,
    mul_left_comm _ (toll n i s b-energy n s X),recover _ _ hs]
  linarith only [h.row hi b,congrArg (fun w => amplitude n s X b.rev i*w) (block_action n i hs b),
    congrArg (fun w => rootHop n s*w) (recover n i hs X b.rev)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
