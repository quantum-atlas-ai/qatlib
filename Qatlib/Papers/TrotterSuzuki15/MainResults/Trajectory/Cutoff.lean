/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.PartialDefect
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.ExactProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform finite simulation estimates and the vanishing boundary error
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- Number of exponentials in one order-2(k+1) oscillator block,
using the two physical summands. -/
def blockLength (k : ℕ) := 2*2*5^k

/-- The original block has this length independently of the
dimension of the Galerkin approximation. -/
theorem generator_length (D k : ℕ) :
    (recursiveSuzukiGenerators (oscillatorGenerators D) k).length = blockLength k := by
  rw [(recursive_suzuki_length_and_mass _ _ _).1]
  rfl

/-- The original segmented pulse list has an explicit finite-state
error bound at cutoff D, retaining n bracket orders. -/
theorem cutoff_error {m D : ℕ} {v : State} (hv : Low m v) (hn : ‖v‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {r : ℕ} (hr : 0 < r)
    (hρ : ratio (blockLength k) (t/r) 2 ≤ 1/2)
    {n : ℕ} (hq : 2*(k+1) ≤ n) (hd : m+2*n ≤ D) :
    ‖onState (cut D v) (recursiveSuzukiWord (oscillatorGenerators D) k t r).prod -
      orbit (oscillatorGenerators D).sum (cut D v) t‖ ≤
      blockLength k * (residual D (blockLength k) n (t/r) +
        (ratio (blockLength k) (t/r) 2)^(2*(k+1))*2*((m:ℝ)+2)) * t := by
  let hs := oscillatorGenerators D
  let xs := recursiveSuzukiGenerators hs k
  have hw : (recursiveSuzukiWord hs k t r).prod = suzukiExponentialWord xs (t/r)^r :=
    pf_segment_word_prod _ _ _
  have hl : xs.length = blockLength k := generator_length D k
  have hskew := recursiveSuzukiGenerators_antiHermitian hs k (oscillator_generators_skew D)
  rw [hw,← hl]
  rw [← hl] at hρ
  apply segmented xs _ _ hskew hr ht
  intro s hs' u hu
  have hz : ‖orbit hs.sum (cut D v) s‖ ≤ 1 :=
    (contract _ (general_trotter_exp_unitary _ _
      (SourceMainTheorem.source_sum_antiHermitian hs (oscillator_generators_skew D)))).trans
      ((norm_cut D v).trans hn)
  exact bounded_defect hs' hu hz xs (by rw [hl,blockLength]; positivity) (letters hs k)
    (fun X hx => ⟨hskew X hx,letter_norm (letters hs k _ hx)⟩)
    (by norm_num) (by positivity) hρ (by positivity) hq
    (recursive_suzuki_all_even_order_coefficients _ hs k)
    (fun j hj => beta_low hv hn ht j (by omega))

/-- The orders protected from the top boundary may grow with the
cutoff. The remaining factorial error vanishes at exactly the step
sizes furnished by Eq. (14). -/
theorem residual_limit (m N : ℕ) {d : ℝ} (hd : 0 ≤ d) (hr : ratio N d 2 ≤ 12/125) :
    Tendsto (fun n : ℕ => residual (m+2*n:ℕ) N n d) atTop (𝓝 0) := by
  have ht := (tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 3
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ ht
  · unfold residual weight
    positivity
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with n hn hn'
  have hD : ((m+2*n:ℕ):ℝ) ≤ 3 * n := by exact_mod_cast (show m+2*n ≤ 3*n by omega)
  have harg : 6*(N*(2*((m+2*n:ℕ):ℝ)*d)) ≤ n := by
    calc
      _ = ratio N d 2 * ((m+2*n:ℕ):ℝ) := by unfold ratio; ring
      _ ≤ 12/125 * (3*n) := mul_le_mul hr hD (by positivity) (by norm_num)
      _ ≤ _ := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  unfold residual
  rw [mul_comm _ (((m+2*n:ℕ):ℝ)),← mul_assoc (3:ℝ)]
  exact mul_le_mul hD (geometric_weight hn' (by positivity) harg)
    (weight_nn (by positivity) _) (by positivity)

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
