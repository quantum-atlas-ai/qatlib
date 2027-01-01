/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Conjugation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local comparison principles on the physical two-chain ground state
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

/-- All three off-diagonal coefficients of the moving reference equation are nonnegative. -/
theorem Regular.hops (h : Regular n s) (b : Fin 2) (i : ℕ) :
    0 ≤ toll n i s b-block n i s ∧ 0 ≤ leftHop n i s b ∧ 0 ≤ rightHop n i s b := by
  have hp : 0 < drive s := half_pos (sub_pos.mpr h.time.2)
  have hh := hop_lower i h.time b h.field
  refine ⟨?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_left _ (axis_pos n i h.time.2 b)
    rw [block_action n i h.time.2]
    exact (mul_pos (mul_pos hp (size_pos n)) (axis_pos n i h.time.2 b.rev)).le
  · exact (div_nonneg (mul_nonneg hp.le (show 0 ≤ prevEdge n i from sqrt_nonneg _)) zero_le_two).trans hh.1
  exact (div_nonneg (mul_nonneg hp.le (show 0 ≤ edge n i from sqrt_nonneg _)) zero_le_two).trans hh.2

/-- A local maximum on both root and leaf edges. -/
def Peak (n : ℕ) (s : ℝ) (X : Shape) (b : Fin 2) (i : ℕ) :=
  i ≤ n ∧ amplitude n s X b.rev i ≤ amplitude n s X b i ∧
    amplitude n s X b (i-1) ≤ amplitude n s X b i ∧
    (i < n → amplitude n s X b (i+1) ≤ amplitude n s X b i)

/-- At either endpoint or an interior maximum, the local row energy
is bounded above by the true ground energy. -/
theorem Band.peak (h : Band n s X) (hp : Peak n s X c i) :
    site n i s c ≤ energy n s X := by
  obtain ⟨hi,h₁,h₂,h₃⟩ := hp
  obtain ⟨ha,hb,hc⟩ := h.path.hops c i
  have hh : rightHop n i s c*amplitude n s X c (i+1) ≤
      rightHop n i s c*amplitude n s X c i := by
    rcases hi.eq_or_lt with rfl|hi
    · simp [rightHop,edge]
    exact mul_le_mul_of_nonneg_left (h₃ hi) hc
  apply le_of_mul_le_mul_right _ (h.positive c i)
  unfold site
  linarith only [h.transformed hi c,mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left h₂ hb,hh]

/-- At a contact point the trial function divided by the transformed mode
is at least as large as at all three neighbors. -/
def Contact (n : ℕ) (s : ℝ) (X : Shape) (f : ℕ → ℝ) (b : Fin 2) (i : ℕ) :=
  f i*amplitude n s X b i ≤ f i*amplitude n s X b.rev i ∧
  f (i-1)*amplitude n s X b i ≤ f i*amplitude n s X b (i-1) ∧
  f (i+1)*amplitude n s X b i ≤ f i*amplitude n s X b (i+1)

/-- Pointwise energy comparison without dividing by the test value.
The formula remains useful as a contact approaches the edge of its support. -/
theorem Band.contact (h : Band n s X) (hi : i ≤ n) {f : ℕ → ℝ}
    (hf : Contact n s X f c i) :
    (energy n s X-site n i s c)*f i ≤
      leftHop n i s c*(f i-f (i-1))+rightHop n i s c*(f i-f (i+1)) := by
  obtain ⟨ha,hb,hc⟩ := h.path.hops c i
  apply le_of_mul_le_mul_right _ (h.positive c i)
  unfold site
  linarith only [congrArg (fun w => f i*w) (h.transformed hi c),
    mul_le_mul_of_nonneg_left hf.1 ha,mul_le_mul_of_nonneg_left hf.2.1 hb,
    mul_le_mul_of_nonneg_left hf.2.2 hc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
