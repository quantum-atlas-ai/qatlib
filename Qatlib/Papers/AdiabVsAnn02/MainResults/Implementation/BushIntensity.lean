/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushCenteredGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Aligned auxiliary stiffness and the finite edge correction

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

/-- The edge deficit is controlled uniformly by a second-degree position weight. -/
theorem edge_deficit (hi : i < n) :
    N n-2*Coherent.edge n i ≤ 2*(Hermite.node n i^2+1) := by
  have hp := size_pos n
  have he : Hermite.node n i^2*N n = (2*(i:ℝ)-n)^2 := by
    rw [Hermite.node,div_pow,radius_sq,div_mul_cancel₀ _ hp.ne']
  have hx : N n^2-4*Coherent.edge n i^2 = (2*(i:ℝ)-n+1)^2 := by
    rw [(edge_squares hi.le).2,N]
    ring
  have hz : 0 ≤ N n-2*Coherent.edge n i := by
    have hh : Coherent.edge n i ≤ N n/2 := by
      unfold N
      linarith only [StrongField.edge_half hi]
    linarith only [hh]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hx,he,mul_nonneg hz (show 0 ≤ Coherent.edge n i from sqrt_nonneg _),
    sq_nonneg (2*(i:ℝ)-n-1),show 1 ≤ N n from mark_ge n]

/-- Use the scaled coordinate rather than a uniform approximation at the spin ends. -/
theorem intensity_error (hi : i < n) :
    |intensity n i-kineticRate| ≤
      (2*kineticRate*(Hermite.node n i^2+1))*(1/N n) := by
  have hn := size_pos n
  rw [abs_of_nonpos (sub_nonpos.mpr (intensity_upper hi)),intensity,← div_eq_mul_one_div,
    le_div_iff₀ hn]
  have ht := mul_le_mul_of_nonneg_left (edge_deficit hi) kinetic_pos.le
  rw [← mul_div_assoc,neg_mul,sub_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [ht]

/-- Uniform comparison of the auxiliary stiffness to fourth order across
the matched sites. -/
theorem intensity_rate :
    Spread 4 (fun n i => intensity (long n) (anchor n+i)-kineticRate) := by
  have ht := (node_bound.pow 2).add (const_spread 1)
  refine ((ht.left (2*kineticRate)).mul long_rate.spread).le ?_
  filter_upwards [aligned_fits] with n hn i hi
  exact (intensity_error (show anchor n+i < long n by omega)).trans (le_abs_self _)

/-- Re-express the long chain's edge in the physical mesh units. -/
def alignedEdge (n i : ℕ) := stiffness (long n) (anchor n+i)*Oscillator.mesh n^2

/-- Exact effect of the mesh change on a squared first difference. -/
theorem alignedEdge_eq (n i : ℕ) :
    alignedEdge n i*stepRatio n^2 = intensity (long n) (anchor n+i) := by
  rw [alignedEdge,stiffness,← intensity_eq width_pos,mul_assoc,← mul_pow,
    mul_comm (Oscillator.mesh n),← matched,div_mul_cancel₀ _
      (sq_pos_of_pos (spacing_pos _ width_pos)).ne']

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
