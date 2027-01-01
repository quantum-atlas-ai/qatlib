/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Subpolynomial growth in the actual local occupation cutoff
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

variable {vs : List (Pair M → ℝ)} {C t ε : ℝ}

/-- The rounded optimized recursive word with a precise
sufficient tail condition. The coefficient inside the exponential
and the fourth power of M in the logarithm are retained. -/
theorem optimized_cutoff {A : ℝ} {n : ℕ} (hM : 0 < M) (hl : 0 < vs.length)
    (ha : 1 ≤ A) (hL : (vs.length:ℝ) ≤ A*(M:ℝ)^2)
    (hc : 1 ≤ C) (hv : Bounded vs C) (ht : 0 < t) (he : 0 < ε)
    (hr : ε ≤ (n:ℝ)*t) :
    ∃ w, AtCutoff vs (depth M C (allowance n) t (ε/2)) n C t ε w ∧
      (w.length:ℝ) ≤ (40*C*A^3*((M:ℝ)^4*t)+2*vs.length) *
        (25*Real.exp (2*Real.sqrt (Real.log (C*allowance n*((M:ℝ)^4*t)/(ε/2)) *
          Real.log 5))) := by
  have hc' := zero_lt_one.trans_le hc
  have hy := cutoff_regime hc ht.le he hr
  obtain ⟨w,hw,hb⟩ := optimized hM hl ha hL hc' hv (allowance_pos n).le ht (half_pos he) hy
  exact ⟨w,⟨hw,fun _ hu _ hz => hw.cutoff hl hc' hv ht he hy hu hz⟩,hb⟩

/-- An actual sequence of recursive words, subpolynomial in
the local level cutoff n for every positive power. At every
sufficiently large cutoff, one word works simultaneously for
all exact orbits meeting the displayed discarded-norm allowance. -/
theorem local_dimension (hM : 0 < M) (hl : 0 < vs.length)
    (hc : 1 ≤ C) (hv : Bounded vs C) (ht : 0 < t) (he : 0 < ε) :
    ∃ w : ℕ → List (Gate (Hilbert M)),
      (∀ᶠ n : ℕ in atTop, AtCutoff vs (depth M C (allowance n) t (ε/2)) n C t ε (w n)) ∧
      ∀ α : ℝ, 0 < α → Tendsto (fun n : ℕ => ((w n).length:ℝ)/(n:ℝ)^α) atTop (𝓝 0) := by
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨u,hu,hlim⟩ := recursive_limit hM hl hc' hv ht (half_pos he)
  let j := fun n : ℕ => (2*n+3)*3
  have hj : Tendsto j atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by change n ≤ (2*n+3)*3;omega) tendsto_id
  have heq (n) : (j n:ℝ) = allowance n := by unfold j allowance;push_cast;rfl
  refine ⟨fun n => u (j n),?_,fun α hα => ?_⟩
  · filter_upwards [hj.eventually hu,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (ε/t))] with n hn hr
    rw [heq] at hn
    have hy := cutoff_regime hc ht.le he ((div_le_iff₀ ht).mp hr)
    exact ⟨hn,fun _ hU _ hz => hn.cutoff hl hc' hv ht he hy hU hz⟩
  have hh := ((hlim α hα).comp hj).const_mul ((15:ℝ)^α)
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < j n := by unfold j;positivity
  simp only [Function.comp_apply,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((15:ℝ)^α),mul_assoc,
    ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 15) (Nat.cast_nonneg n),heq]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (allowance_pos n).le (allowance_le hn) hα.le) (Nat.cast_nonneg _)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
