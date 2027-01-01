/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Increment
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Exponential
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform transfer estimates through the moving transition
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

/-- Coefficient of the first-order error in the sum of the two
off-diagonal terms. It does not depend on the smoothing coefficient H. -/
def transferConstant (q : ℕ) (a b c L : ℝ) :=
  2*((bondConstant q a b c+2*(L+2))*exp (L+2))

private theorem cosh_sum {e : ℝ} (he : e = 1 ∨ e = -1) (B p : ℝ) :
    2*B*cosh p = B*exp (-e*p)+B*exp (e*p) := by
  rcases he with rfl|rfl <;> rw [cosh_eq] <;> norm_num <;> ring

/-- At every interior row, both directional transfer tests approximate
the hyperbolic cosine with the same scale-independent error. -/
theorem Frame.transfer_error (hw : Wells q t θ φ)
    (hf : Frame q n s t (weight θ) (weight φ) x) (hc : 0 < c)
    (hr : Regularity q t (weight θ) (weight φ) c L) (h : Scale H n d)
    (hσ : |σ| = 1) (hn : 1/(n:ℝ) ≤ c) (hu : position n i ∈ band (2*c))
    {e : ℝ} (he : e = 1 ∨ e = -1) :
    let f := travel q t (weight θ) (weight φ) d σ n
    let u := position n i
    let p := incline q t (weight θ) (weight φ) d σ u
    |transfer n s i f e-2*bond t u*cosh p| ≤
      transferConstant q (weight θ) (weight φ) c L/n := by
  intro f u p
  obtain ⟨hi,h₀,h₁,h₂⟩ := neighbors hc hn hu
  have hp : |p| ≤ L+2 := incline_bound hw.1.2 hc hr h hσ h₁
  have hb : |bond t u| ≤ 2 := by
    rw [abs_of_pos (bond_pos hw.1.2 (interior hc h₁))]
    apply (mul_le_of_le_one_right (by linarith only [hw.1.2] : 0 ≤ 2*(1-t))
      (root_range hc h₁).2).trans
    linarith only [hw.1.1]
  have he' : |e| = 1 := by rcases he with rfl|rfl <;> norm_num
  have h₃ : position n (i-1+1) ∈ band c := by rwa [Nat.sub_add_cancel hi]
  have h₄ := increment_bound hw.1.2 hc hr h hσ h₀ h₃
  simp only [Nat.sub_add_cancel hi] at h₄
  have h₅ := increment_bound hw.1.2 hc hr h hσ h₁ h₂
  have hl := neighbor_signed (hf.left hc h₁) hb h₄.1 hp h₄.2.2
    (show |-e| = 1 by rwa [abs_neg])
  have hx := neighbor_signed (hf.right hc h₁) hb h₅.1 hp h₅.2.1 he'
  rw [transfer,neighborsAt,wave,wave,cosh_sum he,
    show e*(f (i-1)-f i) = -e*(f i-f (i-1)) by ring,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hl hx).trans_eq (by unfold transferConstant; ring))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
