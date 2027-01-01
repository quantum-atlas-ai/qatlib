/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Counterexample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Per-string terminal probabilities and the positive polynomial example
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

open Filter
open scoped Topology
variable {T : ℕ → ℝ}

/-- The entire mass at each weight is shared equally over its strings. -/
theorem equal_strings (z : Fin n → Bool) (T : ℝ) :
    (Nat.choose n (hammingWeight z):ℝ)*Slow.mass n T 1 z = layer n (hammingWeight z) T := by
  let i := WeightSector.index z
  change (Nat.choose n i.val:ℝ)*Slow.mass n T 1 z = layer n i.val T
  rw [layer_eq,Slow.mass,run_eq,WeightSector.embed_apply]
  have hp := Nat.choose_pos (show i.val ≤ n by omega)
  change (Nat.choose n i.val:ℝ)*‖((√(Nat.choose n i.val:ℝ):ℝ):ℂ)⁻¹*evolved n T 1 i‖^2 = _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,inv_pow,sq_sqrt (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

/-- The top layer is a singleton. -/
theorem ones (n : ℕ) (T : ℝ) :
    Slow.mass n T 1 (fun _ => true) = layer n n T := by
  have h := equal_strings (n := n) (fun _ => true) T
  have he : hammingWeight (fun _ : Fin n => true) = n := by simp [hammingWeight,bitToNat]
  simpa only [he,Nat.choose_self,Nat.cast_one,one_mul] using h

/-- Each of the n strings one flip away carries one nth of the other layer. -/
theorem one_flip (hn : 1 ≤ n) {z : Fin n → Bool} (hz : hammingWeight z=n-1) (T : ℝ) :
    (n:ℝ)*Slow.mass n T 1 z = layer n (n-1) T := by
  have h := equal_strings z T
  rwa [hz,Nat.choose_symm hn,Nat.choose_one_right] at h

/-- Adding one to the size yields a runtime positive even at size zero. -/
theorem shifted_window {k : ℕ} (hk : 45 < k) :
    Window (fun n : ℕ => ((n:ℝ)+1)^k) := by
  constructor
  · refine tendsto_atTop_mono ?_ (power_window hk).1
    intro n
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) k) (by positivity)
  have h := ((tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    size_limit).const_mul (k:ℝ)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change k*(log ((n:ℝ)+1)^1/(1*((n:ℝ)+1)+ -1))=log (((n:ℝ)+1)^k)/(n:ℝ)
  rw [log_pow,pow_one,one_mul,add_neg_cancel_right,mul_div_assoc]

/-- The exact all-ones probability fails to tend to one even if the clock
must be strictly positive at every size, divergent and subexponential. -/
theorem not_all_ones :
    ¬∀ T : ℕ → ℝ, (∀ n, 0 < T n) → SlowDuration T →
      Tendsto (fun n => Slow.mass n (T n) 1 (fun _ => true)) atTop (𝓝 1) := by
  intro h
  have hw := shifted_window (by decide : 45 < 46)
  have ha := h _ (fun n => by positivity) hw.slow
  simp only [ones] at ha
  have hf := tendsto_nhds_unique hw.split.1 ha
  norm_num at hf

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
