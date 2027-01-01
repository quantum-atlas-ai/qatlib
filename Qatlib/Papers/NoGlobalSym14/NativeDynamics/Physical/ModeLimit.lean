/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Evolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The projected eigenphases and their range of validity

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

namespace Cells

/-- For either sign the projected eigenphase has vanishing trajectory
error over the full search time scale in the retained three-state model. -/
theorem phase_limit (h : family G N K L M) {s B : ℝ} (hs : s^2 = 1)
    (ht : ∀ᶠ i in atTop, T i ∈ Icc 0 (B*Real.sqrt (N i))) :
    Tendsto (fun i =>
      let v := amplitudes (pair (K i) (L i) (M i) s)
      let H := model (N i) (K i) (L i) (M i) (gammaC2 (K i) (N i) (M i))
      ‖walk (cx H) (T i) v - phase (level (N i) (K i) (L i) (M i) s) (T i) • v‖)
        atTop (𝓝 0) := by
  have hl := (leakage_limit h).const_mul B
  rw [mul_zero] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [h.2,ht] with i hi hh
  obtain ⟨hg,hk,hb,hm⟩ := hi
  have hp : 0 < strength (N i) (K i) (M i) * coefficient (K i) (L i) (M i) := by
    have hz := (leakage (n:=N i) (by omega) hk hm (L i)).2.2.2
    linarith only [hz]
  exact (tracking hg hk hb hm hs hh.1).trans
    ((mul_le_mul_of_nonneg_right hh.2 hp.le).trans_eq (mul_assoc _ _ _))

/-- The effective splitting and the exact compression agree to a
vanishing phase even at times of order √N. -/
theorem accumulated_phase (h : family G N K L M) :
    Tendsto (fun i => (splitting (N i) (K i) (L i) (M i) -
      case2HalfGap (gammaC2 (K i) (N i) (M i))
        (coefficient (K i) (L i) (M i)) (N i) (K i) (M i)) * Real.sqrt (N i))
        atTop (𝓝 0) := by
  simpa only [sub_mul,sub_self] using (split_limit h).sub (frequency_limit h)

/-- Squared norm of each signed coordinate column, without early
asymptotic replacement of its normalization. -/
theorem unit_pair {k l m : ℕ} {s : ℝ} (hk : 0 < k) (hs : s^2 = 1) :
    ‖((Real.sqrt 2:ℂ)⁻¹) • amplitudes (pair k l m s)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_smul,mul_pow,square,pair_norm hk l m hs,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,inv_pow,sq_abs,Real.sq_sqrt (by norm_num)]
  norm_num

/-- Correct common factor after taking the difference of the two
phases, in the adjacency convention. -/
theorem sign (γ k d t : ℝ) :
    phase (-γ*k-d) t - phase (-γ*k+d) t =
      Complex.exp (Complex.I * γ * k * t) *
        (Complex.exp (Complex.I * d * t) - Complex.exp (-(Complex.I * d * t))) := by
  rw [mul_sub,← Complex.exp_add,← Complex.exp_add,phase,phase]
  push_cast
  congr 2 <;> ring

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
