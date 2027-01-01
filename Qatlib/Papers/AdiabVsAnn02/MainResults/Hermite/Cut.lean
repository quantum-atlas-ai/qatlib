/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Uniform
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mass control for the reverse transfer on the auxiliary spin
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Scalar cutoff applied to a spin vector. -/
def cut (n : ℕ) (σ ε : ℝ) (f : ℕ → ℝ) (i : ℕ) := tent ε (location n σ i)*f i

/-- Linearity of the cutoff preserves the selected dimension. -/
theorem cut_linear (n : ℕ) (σ ε : ℝ) (f g : ℕ → ℝ) (x y : ℝ) :
    cut n σ ε (x • f+y • g) = x • cut n σ ε f+y • cut n σ ε g := by
  funext i
  simp only [cut,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Every cutoff vanishes outside its prescribed radius. -/
theorem cut_zero (he : 0 < ε) (hi : 1/ε ≤ |location n σ i|) (f : ℕ → ℝ) :
    cut n σ ε f i = 0 := by rw [cut,tent_zero he hi,zero_mul]

/-- For fixed cutoff radius the two endpoints of the chain have zero values eventually. -/
theorem cut_ends (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ f, Dirichlet n (cut n σ ε f) := by
  filter_upwards [ends hU hs (-(1/ε)) (1/ε)] with n hn f
  exact ⟨cut_zero he (by linarith only [hn.1,neg_le_abs (location n σ 0)]) f,
    cut_zero he (hn.2.le.trans (le_abs_self _)) f⟩

/-- Mass loss is controlled by the shifted diagonal. -/
theorem cut_mass (hs : 0 < σ) (hn : 1 ≤ n) (he : 0 ≤ ε) (a : ℝ) (f : ℕ → ℝ) :
    mass₁ n f-mass₁ n (cut n σ ε f) ≤ ε*positiveCost n σ a f := by
  refine le_trans (b := ε*weighted n (shiftedField n σ a) f) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (kinetic_nonneg hs _ _)) he)
  rw [mass₁,mass₁,weighted,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hv := shifted_ge hs hn (Nat.le_of_lt_succ (mem_range.mp hi)) a
  have ht : location n σ i^2+1 ≤ shiftedField n σ a i := by linarith only [hv]
  have hu := (tent_loss he _).trans (mul_le_mul_of_nonneg_left ht he)
  rw [cut,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (f i))]

/-- The kinetic mesh as a scalar trial grid. -/
def trialGrid (n : ℕ) (σ : ℝ) (hs : 0 < σ) : Grid :=
  ⟨n,location n σ 0,spacing n σ,spacing_pos n hs⟩

/-- Nodal identification for the auxiliary spin. -/
theorem trial_node (hs : 0 < σ) (n i : ℕ) :
    (trialGrid n σ hs).atIndex i = location n σ i := by
  simpa [trialGrid,Grid.atIndex] using (location_add n 0 i σ).symm

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
