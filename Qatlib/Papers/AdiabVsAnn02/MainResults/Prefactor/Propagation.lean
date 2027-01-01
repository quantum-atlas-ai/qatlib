/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Tests
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial loss in the two-sided amplitude comparison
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

/-- Going from the smaller band to the larger one. -/
theorem wider (hc : 0 < c) (hu : u ∈ band (2*c)) : u ∈ band c :=
  ⟨by linarith only [hu.1,hc],by linarith only [hu.2,hc]⟩

/-- Every intermediate index lies in the same band. -/
theorem intermediate (hu : position n i ∈ band c) (hv : position n j ∈ band c)
    (hik : i ≤ k) (hkj : k ≤ j) : position n k ∈ band c :=
  ⟨hu.1.trans (position_mono n hik),(position_mono n hkj).trans hv.2⟩

/-- Propagating from the two sides to the edge costs just one
difference of lattice exponents and a factor of at most n³. -/
theorem Frame.propagate (hw : Wells q t θ φ)
    (hf : Frame q n s t (weight θ) (weight φ) x) (hc : Admissible (weight θ) (weight φ) c)
    (hr : Regularity q t (weight θ) (weight φ) c L)
    (hh : Suitable q t (weight θ) (weight φ) c L H) (h : Scale H n d)
    (hn : 1/(n:ℝ) ≤ c) (hj : j ≤ n) (hik : i ≤ k) (hkj : k < j)
    (hu : position n i ∈ band (2*c)) (hv : position n j ∈ band (2*c)) :
    let f := travel q t (weight θ) (weight φ) d 1 n
    x i*x j ≤ (n:ℝ)^3*exp (f j-f i)*(x k*x (k+1)) := by
  intro f
  have ht : ∀ m, i ≤ m ∧ m ≤ j → LowerTest q n s x f m := fun _ h₁ =>
    hf.outward hw hc.1 hr hh h hn (intermediate hu hv h₁.1 h₁.2)
  have hm : ∀ l m, i ≤ l → l ≤ m → m ≤ j → f l ≤ f m := by
    intro l m h₁ h₂ h₃
    exact travel_mono q hw.1.2 hc h
      (wider hc.1 (intermediate hu hv h₁ (h₂.trans h₃)))
      (wider hc.1 (intermediate hu hv (h₁.trans h₂) h₃)) h₂
  have hx := hf.2.1
  have hs := hf.1
  have he := hx.product hj hik hkj ht hm (show 0 < 1/(2*(n:ℝ)) by positivity)
    (step_on_band q hw.1.2 hc h (wider hc.1 hu) (wider hc.1 hv) hik hkj)
  have hp := mul_pos (hx.pos (hik.trans (hkj.le.trans hj))) (hx.pos hj)
  apply (le_mul_of_one_le_left hp.le (cut_factor (by omega : 16 ≤ n))).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
