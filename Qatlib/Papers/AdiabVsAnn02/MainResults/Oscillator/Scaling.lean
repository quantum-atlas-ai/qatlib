/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Lower
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Minimum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# True spectral splitting along arbitrary moving critical times
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- The physical time corresponding to a scalar detuning. -/
def windowAt (n : ℕ) (α : ℝ) := critical+mesh n*α

/-- Actual splitting at detuning α in inverse cube-root energy units. -/
def scaled (n : ℕ) (α : ℝ) := bushGapAt n (windowAt n α)/core n

/-- Round-trip identity for the detuning. -/
theorem offset_window (n : ℕ) (α : ℝ) : offset n (windowAt n α) = α := by
  rw [offset,windowAt,add_sub_cancel_left,mul_div_cancel_left₀ _ (mesh_pos _).ne']

/-- Every finite detuning gives admissible physical times eventually. -/
theorem admissible (α : ℝ) :
    ∀ᶠ n in atTop, windowAt n α ∈ Set.Icc (0:ℝ) 1 := by
  apply ActionRate.all_limits
  intro U hU
  have h : Window U (fun n => windowAt n α) α (shiftBy α) :=
    ⟨hU,by simpa only [offset_window] using
      (tendsto_const_nhds (x := α) (f := (U : Filter ℕ))),shift_high _⟩
  exact h.inside.mono fun _ hn => Set.Ioo_subset_Icc_self hn

/-- Continuous convergence on the zoomed coordinate, including arbitrary
bounded moving choices of time with the specified limiting detuning. -/
theorem moving (hU : (U : Filter ℕ) ≤ atTop) (ha : Tendsto S U (𝓝 α)) :
    Tendsto (fun n => scaled n (S n)) U (𝓝 (splitting α)) :=
  split_limit (S := fun n => windowAt n (S n)) hU
    (ha.congr' (Eventually.of_forall fun _ => (offset_window _ _).symm))

/-- Convert convergence along all ultrafilters to ordinary convergence. -/
theorem at_infinity (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    Tendsto S U (𝓝 α)) : Tendsto S atTop (𝓝 α) :=
  tendsto_def.mpr fun _ hs =>
    ActionRate.all_limits (fun _ hU => (h _ hU).eventually hs)

/-- The physical gap tends to the scalar splitting at every fixed detuning. -/
theorem fixed_offset (α : ℝ) :
    Tendsto (fun n => scaled n α) atTop (𝓝 (splitting α)) :=
  at_infinity fun _ hU => moving hU tendsto_const_nhds

/-- The scaled gap along any sequence with converging detuning. -/
theorem sequence (ha : Tendsto (fun n => offset n (S n)) atTop (𝓝 α)) :
    Tendsto (fun n => bushGapAt n (S n)/core n) atTop (𝓝 (splitting α)) :=
  at_infinity fun _ hU => split_limit hU (ha.mono_left hU)

/-- No optimization over nearby times is used for the fixed split. -/
theorem fixed_split : Tendsto (fun n => bushGapAt n critical/core n) atTop (𝓝 (splitting 0)) := by
  simpa [scaled,windowAt] using fixed_offset 0

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
