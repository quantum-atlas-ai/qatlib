/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Families
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two reported oscillation laws at physical observation times

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open ScalarModels
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : (i : ℕ) → SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
variable {N K L M : ℕ → ℕ} {T γ p : ℕ → ℝ}

/-- Uniform approximation of the measured oscillation on any bounded
multiple of the square-root time scale. The time and mark can vary. -/
theorem path_limit (h : family G N K L M) (w : (i : ℕ) → V i) {B : ℝ}
    (ht : ∀ᶠ i in atTop, T i ∈ Icc 0 (B*Real.sqrt (N i)))
    (he : Tendsto (fun i => loss (N i) (K i) (M i) (γ i)) atTop (𝓝 0)) :
    Tendsto (fun i => success (G i) (w i) (γ i) (T i) -
      Real.sin (T i/Real.sqrt (N i))^2) atTop (𝓝 0) := by
  have hu : Tendsto (fun i => 2*(B*loss (N i) (K i) (M i) (γ i)+ρ (N i))) atTop (𝓝 0) := by
    simpa using ((he.const_mul B).add (rho_limit.comp h.1)).const_mul 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [ht,h.2] with i ht' hi
  rw [Real.norm_eq_abs]
  exact curve hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 (w i) _ ht'.1 ht'.2 le_rfl

/-- The time curve for the second prescription on every feasible
growing family, in particular all the connected examples on page four. -/
theorem second_curve (h : family G N K L M) (w : (i : ℕ) → V i) {B : ℝ}
    (ht : ∀ᶠ i in atTop, T i ∈ Icc 0 (B*Real.sqrt (N i))) :
    Tendsto (fun i => success (G i) (w i) (gammaC2 (K i) (N i) (M i)) (T i) -
      Real.sin (T i/Real.sqrt (N i))^2) atTop (𝓝 0) :=
  path_limit h w ht (second_limit h)

/-- The analogous curve under the first prescription in Case 1. -/
theorem first_curve (h : family G N K L M) (hc : positive_density N K)
    (w : (i : ℕ) → V i) {B : ℝ}
    (ht : ∀ᶠ i in atTop, T i ∈ Icc 0 (B*Real.sqrt (N i))) :
    Tendsto (fun i => success (G i) (w i) (gammaC1 (K i)) (T i) -
      Real.sin (T i/Real.sqrt (N i))^2) atTop (𝓝 0) :=
  path_limit h w ht (first_limit h (density_limit h hc))

/-- The runtime on any successful sequence of fixed rates has a
positive lower constant in square-root units. -/
theorem time_needed (h : family G N K L M) (w : (i : ℕ) → V i)
    (ht : ∀ᶠ i in atTop, 0 ≤ T i)
    (hp : Tendsto (fun i => success (G i) (w i) (γ i) (T i)) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, Real.sqrt (N i)/8 ≤ T i := by
  filter_upwards [h.2,h.1.eventually (eventually_ge_atTop 4),ht,hp.eventually
    (le_mem_nhds (show 1/2 < (1:ℝ) by norm_num))] with i hi hn ht' hp'
  exact lower_bound hi.1 hn (w i) _ ht' hp'

omit [∀ i, DecidableEq (V i)] in
/-- The stated duration divided by √N is exactly π/2 on the tail. -/
theorem time_scale (h : family G N K L M) :
    ∀ᶠ i in atTop, stop (N i)/Real.sqrt (N i) = Real.pi/2 := by
  filter_upwards [h.1.eventually (eventually_gt_atTop 0)] with i hi
  rw [stop,mul_div_cancel_right₀ _ (by positivity)]

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
