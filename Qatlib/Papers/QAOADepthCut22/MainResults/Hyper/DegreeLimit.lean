/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Normalization
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Moments
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.KernelLimit
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed-depth large-degree limit for q-XORSAT

Theorem for the message recurrence in Eqs. (8.7)–(8.10) of
arXiv:2110.14206v3. The angles are held fixed as D increases.
The pointwise result does not interchange a limit and optimization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message Filter Topology

variable {p : ℕ} (k : ℕ) (β γ : Fin p → ℝ)

/-- The limiting single-path table in Eqs. (8.17)–(8.19). -/
def limiting : ℕ → Bits p → ℂ
  | 0, _ => 1
  | m+1, a => Complex.exp (exponent k γ (correlation k β γ m) a)

/-- The moments of the limiting single-path table are precisely
the recursively computed matrices of Eq. (8.9). -/
theorem limiting_moment (m : ℕ) :
    moment β (limiting k β γ m) = correlation k β γ m := by
  cases m <;> rfl

private theorem weight_limit {m r : ℕ}
    (h : ∀ a, Tendsto (fun D => message k β γ D m a) atTop (𝓝 (limiting k β γ m a)))
    (b : Paths p r) :
    Tendsto (fun D => weight β (message k β γ D m) b)
      atTop (𝓝 (weight β (limiting k β γ m) b)) :=
  tendsto_finsetProd _ fun i _ => (h (b i)).const_mul _

variable [NeZero k]

/-- Pointwise convergence of the incoming messages for q = k+1 ≥ 2,
with no lower bound on the depth and no restriction on the angles. -/
theorem message_limit (m : ℕ) (a : Bits p) :
    Tendsto (fun D => message k β γ D m a) atTop (𝓝 (limiting k β γ m a)) := by
  induction m generalizing a with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    have h := cosine_kernel_limit
      (fun D => weight β (message k β γ D m)) (weight β (limiting k β γ m))
      (fun b : Paths p k => attached γ a b) (weight_limit k β γ ih)
      (fun D => weight_sum k β (message_total k β γ D m))
    rw [quadratic k β γ _ a,limiting_moment] at h
    exact h

/-- Convergence of each finite-degree pair correlation, Eq. (8.20). -/
theorem correlation_limit (m : ℕ) (j l : Pos p) :
    Tendsto (fun D => moment β (message k β γ D m) j l)
      atTop (𝓝 (correlation k β γ m j l)) := by
  rw [← limiting_moment]
  exact tendsto_finsetSum _ fun a _ =>
    ((message_limit k β γ m a).const_mul _).mul_const _

/-- The finite-degree objective of Eq. (8.8) tends to Eq. (8.10) at
fixed q = k+1 ≥ 2 and depth p, including p = 0. -/
theorem degree_limit :
    Tendsto (finiteValue k β γ) atTop (𝓝 (infiniteValue k β γ)) := by
  have hs : Tendsto (fun D : ℕ => ∑ b : Paths p (k+1),
      ((Real.sqrt D : ℂ) * (Real.sin (phase γ b / Real.sqrt D) : ℂ)) *
      ((product b (middle p) : ℂ) * weight β (message k β γ D p) b))
      atTop (𝓝 (∑ b : Paths p (k+1), (phase γ b : ℂ) *
        ((product b (middle p) : ℂ) * weight β (limiting k β γ p) b))) := by
    exact tendsto_finsetSum _ fun b _ => (sine_kernel_limit_complex _).mul
      ((weight_limit k β γ (message_limit k β γ p) b).const_mul _)
  rw [readout _ β γ _ (middle p),limiting_moment] at hs
  apply (hs.const_mul (Complex.I / (Real.sqrt (2 * ((k:ℝ)+1)) : ℂ))).congr
  intro D
  rw [finiteValue,Real.sqrt_div (Nat.cast_nonneg D),Complex.ofReal_div,Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
