/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moments of the two physical transverse couplings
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

/-- Left coupling at a layer, extended by zero at layer zero. -/
def prevEdge (n i : ℕ) := √((i:ℝ)*((n:ℝ)-i+1))

/-- Midpoint transverse scale at a layer. -/
def middle (n i : ℕ) := N n*span (pos n i)

/-- Both orientations of the same link agree. -/
theorem prev_next (n i : ℕ) : prevEdge n (i+1) = edge n i := by
  unfold prevEdge edge
  rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)-(i+1)+1 = n-i by ring]

/-- Weight-layer transverse amplitude is at most one half. -/
theorem span_le (hu : u ∈ Set.Icc (0:ℝ) 1) : span u ≤ 1/2 :=
  (sq_le_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    (by change span u ^ 2 ≤ _;rw [span_sq hu]; nlinarith only [sq_nonneg (u-1/2)])

/-- Actual squared transverse matrix entries at both orientations. -/
theorem edge_squares (hi : i ≤ n) :
    prevEdge n i ^2 = (i:ℝ)*((n:ℝ)-i+1) ∧
    edge n i ^2 = ((i:ℝ)+1)*((n:ℝ)-i) := by
  have hh : 0 ≤ (n:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hi)
  exact ⟨sq_sqrt (by positivity),sq_sqrt (by positivity)⟩

/-- Square of the centered transverse scale. -/
theorem middle_sq (hi : i ≤ n) :
    middle n i^2 = ((n:ℝ)-i+1/2)*(i+1/2) := by
  have he : N n*pos n i = (n:ℝ)-i+1/2 := mul_div_cancel₀ _ (size_pos n).ne'
  have hf : N n*(1-pos n i) = (i:ℝ)+1/2 := by
    rw [mul_one_sub,he,N];ring
  have hu := pos_range hi
  rw [middle,mul_pow,span_sq (Set.Ioo_subset_Icc_self hu),sq (N n),mul_mul_mul_comm,he,hf]

/-- The mean of the squared links has an exact constant correction. -/
theorem link_moments (hi : i ≤ n) :
    prevEdge n i ^ 2+edge n i ^ 2 = 2*middle n i ^ 2-1/2 ∧
      |prevEdge n i ^ 2-edge n i ^ 2| ≤ N n := by
  obtain ⟨h₁,h₂⟩ := edge_squares hi
  rw [h₁,h₂,middle_sq hi,N]
  have hh : (i:ℝ) ≤ n := by exact_mod_cast hi
  exact ⟨by ring,abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α := ℝ) i],
    by linarith only [hh]⟩⟩

/-- The midpoint scale is comparable to the sum of the two adjacent edges. -/
theorem link_comparison (hn : 1 ≤ n) (hi : i ≤ n) :
    middle n i ≤ prevEdge n i+edge n i ∧ prevEdge n i+edge n i ≤ 2*middle n i := by
  have hm := (link_moments hi).1
  have hp : 0 < middle n i := mul_pos (size_pos n) (span_pos (pos_range hi))
  have ha : 0 ≤ prevEdge n i := sqrt_nonneg _
  have hb : 0 ≤ edge n i := sqrt_nonneg _
  have he : 1/2 ≤ middle n i^2 := by
    rw [middle_sq hi]
    have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have ht : (i:ℝ) ≤ n := by exact_mod_cast hi
    linarith only [hh,mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr ht)]
  constructor
  · apply (sq_le_sq₀ hp.le (add_nonneg ha hb)).mp
    linarith only [hm,he,mul_nonneg ha hb]
  apply (sq_le_sq₀ (add_nonneg ha hb) (by positivity : 0 ≤ 2*middle n i)).mp
  linarith only [hm,sq_nonneg (prevEdge n i-edge n i)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
