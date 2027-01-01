/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error control for an approximate Bloch curve by its differential residual

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

variable {u v : Curve}

/-- Componentwise residual certificate at one time. -/
def Fits (v : Curve) (T d s : ℝ) :=
  ∃ i j k : ℝ, |i| ≤ d ∧ |j| ≤ d ∧ |k| ≤ d ∧
    HasDerivAt v.x (T*s*v.y s + i) s ∧
    HasDerivAt v.y (T*((1-s)*v.z s - s*v.x s) + j) s ∧
    HasDerivAt v.z (-T*(1-s)*v.y s + k) s

/-- Squared Euclidean distance, with no normalization factors. -/
def separation (u v : Curve) (s : ℝ) :=
  (u.x s-v.x s)^2 + (u.y s-v.y s)^2 + (u.z s-v.z s)^2

/-- The homogeneous generator drops out of the derivative. -/
theorem balance (hu : Flows u T) (hs : s ∈ Ioo (0:ℝ) 1) (hv : Fits v T d s) :
    HasDerivAt (separation u v) (deriv (separation u v) s) s ∧
    deriv (separation u v) s ≤ 2 * Real.sqrt (separation u v s) * (3*d) := by
  obtain ⟨i,j,k,hi,hj,hk,hx,hy,hz⟩ := hv
  obtain ⟨hx',hy',hz'⟩ := hu.2 s hs
  let D := Real.sqrt (separation u v s)
  have hd : HasDerivAt (separation u v)
      (-2*((u.x s-v.x s)*i + (u.y s-v.y s)*j + (u.z s-v.z s)*k)) s := by
    refine ((((hx'.sub hx).pow 2).add ((hy'.sub hy).pow 2)).add
      ((hz'.sub hz).pow 2)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have h (a b : ℝ) (ha : a^2 ≤ separation u v s) (hb : |b| ≤ d) : -(a*b) ≤ D*d := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (Real.abs_le_sqrt ha) hb (abs_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
  rw [hd.deriv]
  have hx0 := sq_nonneg (u.x s-v.x s)
  have hy0 := sq_nonneg (u.y s-v.y s)
  have hz0 := sq_nonneg (u.z s-v.z s)
  have h1 := h (u.x s-v.x s) i (by unfold separation; linarith) hi
  have h2 := h (u.y s-v.y s) j (by unfold separation; linarith) hj
  have h3 := h (u.z s-v.z s) k (by unfold separation; linarith) hk
  unfold D at h1 h2 h3
  linarith only [h1,h2,h3]

/-- The worst residual controls the entire trajectory, including endpoints. -/
theorem compare (hu : Flows u T) (hv : Regular v)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (hd : 0 ≤ d)
    (he : ∀ s ∈ Ioo a b, Fits v T d s) :
    Real.sqrt (separation u v b) ≤ Real.sqrt (separation u v a) + (b-a)*(3*d) := by
  have hi := Ioo_subset_Ioo ha hb
  apply growth (u := deriv (separation u v)) hab (by positivity)
  · have hc : ContinuousOn (separation u v) (Icc (0:ℝ) 1) :=
      (((hu.1.1.sub hv.1).pow 2).add ((hu.1.2.1.sub hv.2.1).pow 2)).add
        ((hu.1.2.2.sub hv.2.2).pow 2)
    exact hc.mono (Icc_subset_Icc ha hb)
  · intro t _
    unfold separation
    positivity
  · exact fun t ht => (balance hu (hi ht) (he t ht)).1
  · exact fun t ht => (balance hu (hi ht) (he t ht)).2

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
