/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPredictLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform first moment controls differences of neighboring kinetic weights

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

/-- The auxiliary radius is bounded by twice the total size of the
neighboring ladder steps, including both extreme weights. -/
theorem radius_links (hn : 1 ≤ n) (hi : i ≤ n) :
    Hermite.radius n ≤ 2*(prevEdge n i+Coherent.edge n i) := by
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hp : 0 ≤ prevEdge n i := sqrt_nonneg _
  have hq : 0 ≤ Coherent.edge n i := sqrt_nonneg _
  apply (sq_le_sq₀ (radius_pos n).le (by positivity)).mp
  obtain ⟨hl,hr⟩ := edge_squares hi
  rw [radius_sq,N]
  linarith only [hh,hl,hr,mul_nonneg hp hq,
    mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr ht)]

/-- Difference of the two positive links has linear growth in the scaled
coordinate uniformly in the spin length. -/
theorem link_difference (hn : 1 ≤ n) (hi : i ≤ n) :
    |prevEdge n i-Coherent.edge n i| ≤ 2* |Hermite.node n i| := by
  have hp := radius_pos n
  have hh : 0 < prevEdge n i+Coherent.edge n i := by
    linarith only [hp,radius_links hn hi]
  have hx : |prevEdge n i-Coherent.edge n i| * (prevEdge n i+Coherent.edge n i) =
      |Hermite.node n i| * Hermite.radius n := by
    have ht : (prevEdge n i-Coherent.edge n i)*(prevEdge n i+Coherent.edge n i) =
        2*(i:ℝ)-n := by linarith only [(edge_squares hi).1,(edge_squares hi).2]
    rw [← abs_of_pos hh,← abs_mul,ht,Hermite.node,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_right _ hh
  rw [hx,mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (radius_links hn hi) (abs_nonneg _)

/-- The divergence of the discrete link coefficient in oscillator units. -/
def imbalance (m i : ℕ) := Hermite.slope width*(prevEdge m i-Coherent.edge m i)

/-- Its first moment suffices uniformly, even at the end sites. -/
theorem imbalance_growth : Growth (fun n => imbalance (long n)) := by
  have hp := slope_pos width_pos
  refine ⟨1,10*Hermite.slope width,by positivity,Eventually.of_forall fun n i hi => ?_⟩
  change |imbalance (long n) i| ≤ _
  rw [imbalance,abs_mul,abs_of_pos hp,pow_one,coord]
  have ht := (link_difference (long_pos n) hi).trans (mul_le_mul_of_nonneg_left
    (node_weight (long n) i) zero_le_two)
  linarith only [mul_le_mul_of_nonneg_left ht hp.le]

/-- Summation by parts on the whole spin has no unaccounted boundary term. -/
theorem summation (n : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range n, stiffness n i*(g (i+1)^2-g i^2)) = weighted n (imbalance n) g := by
  have hp : (∑ i ∈ range (n+1), prevEdge n i*g i^2) =
      ∑ i ∈ range n, Coherent.edge n i*g (i+1)^2 := by
    rw [sum_range_succ']
    simp only [prev_next,show prevEdge n 0 = 0 by simp [prevEdge],zero_mul,add_zero]
  have he : (∑ i ∈ range (n+1), Coherent.edge n i*g i^2) =
      ∑ i ∈ range n, Coherent.edge n i*g i^2 := by
    rw [sum_range_succ]
    simp [Coherent.edge]
  simp only [weighted,imbalance,stiffness,mul_assoc,← mul_sum,sub_mul,mul_sub,sum_sub_distrib,hp,he]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
