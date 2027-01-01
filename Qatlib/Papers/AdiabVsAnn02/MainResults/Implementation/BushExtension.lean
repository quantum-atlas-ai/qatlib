/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushRestore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zero extension in the aligned interval preserves all required moments

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- A physical sequence embedded in the longer spin. -/
def pushSpin (V : ℕ → ℕ → ℝ) (n : ℕ) := extend n (V n)

/-- Restricting the embedding preserves the density and the discrete derivative. -/
theorem SmoothChain.recover (h : SmoothChain V) :
    SmoothChain (restrictSpin (pushSpin V)) := by
  constructor
  · refine h.mass.le (Eventually.of_forall fun n i hi => ⟨sq_nonneg _,?_⟩)
    rw [restrictSpin,pushSpin,inside_extend (Nat.le_of_lt_succ hi)]
  refine h.edges.le (Eventually.of_forall fun n i hi => ⟨sq_nonneg _,?_⟩)
  change i < n at hi
  rw [slopeAt,slopeAt,restrictSpin,pushSpin,inside_extend (Nat.succ_le_of_lt hi),inside_extend hi.le]

/-- Exact identity of arbitrary weighted masses under the embedding. -/
theorem extend_sum (hn : anchor n+n < long n) (g f : ℕ → ℝ) :
    (∑ j ∈ range (long n+1), g j*extend n f j^2) =
      ∑ i ∈ range (n+1), g (anchor n+i)*f i^2 := by
  rw [window_split (show anchor n+(n+1) ≤ long n+1 by omega)]
  have hz : (∑ j ∈ range (long n+1) \ window n (n+1), g j*extend n f j^2) = 0 := by
    exact sum_eq_zero fun j hj => by simp [extend,(mem_sdiff.mp hj).2]
  rw [hz,add_zero]
  exact sum_congr rfl fun _ hi => congrArg (g _ * ·^2)
    (inside_extend (Nat.le_of_lt_succ (mem_range.mp hi)) f)

/-- Unit normalization transfers with no error in this direction. -/
theorem extend_mass (hn : anchor n+n < long n) (f : ℕ → ℝ) :
    mass₁ (long n) (extend n f) = mass₁ n f := by
  simpa only [one_mul,mass₁] using extend_sum hn (fun _ => 1) f

/-- The full longer chain of an embedded vector, including both exterior
edges at the short-chain endpoints, has controlled moments. -/
theorem SmoothChain.extend (h : SmoothChain V) : SmoothSpin long (pushSpin V) := by
  refine restore_spin ?_ h.recover
  refine ⟨Eventually.of_forall fun _ _ _ => sq_nonneg _,fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.mass.inner_sum (fun _ => le_rfl) k
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,aligned_fits] with n hn ht
  rw [pushSpin,extend_sum ht (fun i => weightAt (coord n i)^k)]
  exact hn

/-- Every scalar physical energy depends only on the occupied interval. -/
theorem inside_energy (n : ℕ) (s : ℝ) (f : ℕ → ℝ) :
    scalarCost n s (inside n (extend n f)) = scalarCost n s f := by
  rw [scalarCost,scalarCost]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · rw [inside_extend (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [inside_extend (Nat.succ_le_of_lt (mem_range.mp hi)),inside_extend (mem_range.mp hi).le]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
