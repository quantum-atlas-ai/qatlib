/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The continued branch of directed search

[Tulsi et al., Sections 2–3](https://arxiv.org/abs/quant-ph/0505007)
use the plane spanned by the marked joint state and its normalized
orthogonal remainder. The outcome-zero measurement projects onto the
second coordinate before the source reflection. The unnormalized
state carries the entire probability of reaching that branch.
-/

set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace Qatlib.Papers.FixedPntSrch05.MainResults

/-- The reflection about the joint initialization with real coordinates a and b. -/
noncomputable def jointSourceReflection (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * a^2 - 1, 2*a*b; 2*a*b, 2*b^2 - 1]

/-- Outcome zero of the target flag projects the state onto the second
coordinate before applying joint diffusion. -/
noncomputable def continueSearch (a b : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (jointSourceReflection a b).mulVec ![0,v 1]

/-- Actual diffusion has the printed two coordinates on the continued plane. -/
theorem continued_branch_amplitudes (a b : ℝ) (v : Fin 2 → ℝ) :
    continueSearch a b v = ![2*a*b*v 1,(2*b^2-1)*v 1] := by
  funext i
  fin_cases i <;> simp [continueSearch, jointSourceReflection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The second coordinate retains the product of all recorded continue amplitudes. -/
theorem continued_branch_amplitude_iterate (a b : ℝ) (q : ℕ) :
    ((continueSearch a b)^[q] ![a,b]) 1 = b*(2*b^2-1)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', continued_branch_amplitudes]
    change (2*b^2-1) * ((continueSearch a b)^[q] ![a,b]) 1 = _
    rw [ih, pow_succ]
    ring

/-- The initial remainder carries the original unmarked mass ε, so its
normalized unmarked fraction is ε/b². The actual branch diffusion and
projection yield the paper's failure probability for any query count. -/
theorem directed_search_failure_from_projection (a b ε : ℝ) (q : ℕ)
    (hε : 0 ≤ ε) (hb : b^2 = (1+ε)/2) :
    (ε/b^2) * (((continueSearch a b)^[q] ![a,b]) 1)^2 = ε^(2*q+1) := by
  have hb0 : b^2 ≠ 0 := by rw [hb]; linarith
  have hbn : b ≠ 0 := fun h => hb0 (by simp [h])
  have hεmul : 2*b^2-1 = ε := by rw [hb]; ring
  rw [continued_branch_amplitude_iterate, hεmul, mul_pow]
  calc
    (ε/b^2) * (b^2 * (ε^q)^2) = ε * (ε^q)^2 := by field_simp [hbn]
    _ = ε^(2*q+1) := by rw [← pow_mul, Nat.mul_comm q, pow_succ, mul_comm]

/-- The positive exponential printed in Equation (7) of arXiv v1 and v2
cannot converge to zero, since its values are at least one. -/
theorem printed_positive_exponential_not_small {I : Type} (l : Filter I) [l.NeBot]
    (f : I → ℝ) (q : I → ℕ) (hf : ∀ i, 0 ≤ f i) :
    ¬ Tendsto (fun i => Real.exp ((2*(q i : ℝ)+1)*f i)) l (𝓝 0) := by
  intro h
  have hbound : (1 : ℝ) ≤ 0 := ge_of_tendsto h (Eventually.of_forall fun i => by
    apply Real.one_le_exp
    exact mul_nonneg (by positivity) (hf i))
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hbound

end Qatlib.Papers.FixedPntSrch05.MainResults
