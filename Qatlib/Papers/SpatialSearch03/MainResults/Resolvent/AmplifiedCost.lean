/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AmplifiedReadout
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CriticalWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform resource bounds for the amplification in footnote 5

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open Qatlib.Foundations.PureStateMath
open scoped InnerProductSpace


variable {γ B D g : ℝ}

/-- One time unit per instruction, including one controlled phase for
each mark reflection, plus the duration of every forward or inverse walk. -/
def coherentCost (n d : ℕ) [NeZero n] (γ t : ℝ) :=
  let L := (walkDesign n d γ t).2
  (ExactAmplification.calls L : ℝ) * t + (L.length : ℝ)

def callFactor (B D : ℝ) := (Real.pi/2+2) * Real.sqrt (loss B ^ 2 * D^3)

def coherentFactor (B D : ℝ) := callFactor B D * ((5*B+4) * Real.pi * D^2 + 3)

theorem callFactor_pos (hb : 0 ≤ B) (hd : 0 < D) : 0 < callFactor B D := by
  have hp := loss_pos hb
  unfold callFactor
  positivity

theorem guaranteed_calls {t : ℝ} (hd : 0 < D) (hg : 1 ≤ g)
    (h : 1 ≤ loss B ^ 2 * D^3 * g * success γ (0 : V n d) t) :
    let u := walkDesign n d γ t
    0 ≤ u.1 ∧ u.1 ≤ 1 ∧ u.2.length ≤ 3 * ExactAmplification.calls u.2 ∧
    (ExactAmplification.calls u.2 : ℝ) ≤ callFactor B D * Real.sqrt g := by
  have hgp := zero_lt_one.trans_le hg
  have hp : 0 < success γ (0 : V n d) t :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)
  obtain ⟨h1,h2,h3,h4⟩ := design_resources hp (success_le_one _ _ _)
  refine ⟨h1,h2,h3,h4.trans ?_⟩
  have hu := Real.sqrt_le_sqrt h
  rw [Real.sqrt_one,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)] at hu
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp),callFactor]
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Real.pi/2+2)]

theorem amplification_clock (n d : ℕ) [NeZero n] (hg : 1 ≤ g) :
    1 ≤ clock n d g ∧
    Real.sqrt g * clock n d g = Real.sqrt ((n:ℝ)^d) * g := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hp := zero_le_one.trans hg
  unfold clock
  refine ⟨Real.le_sqrt_of_sq_le ?_,?_⟩
  · rw [one_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) hg
  · rw [Real.sqrt_mul (by positivity),mul_left_comm,← sq,Real.sq_sqrt hp]

/-- The actual program reaches success one at the common trial time and
uses O(√g) walk calls. Counting all instructions as well gives O(√N g). -/
theorem Guarantee.amplify (h : Guarantee n d γ g B D)
    (hb : 0 ≤ B) (hd : 0 < D) (hg : 1 ≤ g) :
    ∃ t : ℝ, 0 < t ∧
      let u := walkDesign n d γ t
      0 ≤ u.1 ∧ u.1 ≤ 1 ∧ (∀ w : V n d, ExactReadout γ w t) ∧
      (ExactAmplification.calls u.2 : ℝ) ≤ callFactor B D * Real.sqrt g ∧
      coherentCost n d γ t ≤ coherentFactor B D * Real.sqrt ((n:ℝ)^d) * g := by
  obtain ⟨t,ht,_,hu,hp,_⟩ := h
  have hgp := zero_lt_one.trans_le hg
  obtain ⟨h1,h2,hl,hc⟩ := guaranteed_calls hd hg (hp 0)
  refine ⟨t,ht,h1,h2,?_,hc,?_⟩
  · intro w
    exact amplified_exact _ (pos_of_mul_pos_right (zero_lt_one.trans_le (hp w)) (by positivity))
  · let L := (walkDesign n d γ t).2
    have he : (L.length:ℝ) ≤ 3 * (ExactAmplification.calls L:ℝ) := by exact_mod_cast hl
    obtain ⟨hx,hy⟩ := amplification_clock n d hg
    have hz : t+3 ≤ ((5*B+4) * Real.pi * D^2 + 3) * clock n d g := by linarith
    calc
      _ ≤ (ExactAmplification.calls L:ℝ) * (t+3) := by
        change (ExactAmplification.calls L:ℝ) * t + (L.length:ℝ) ≤ _
        linarith
      _ ≤ (callFactor B D * Real.sqrt g) * (((5*B+4) * Real.pi * D^2 + 3) *
          clock n d g) := mul_le_mul hc hz (by positivity)
            (mul_nonneg (callFactor_pos hb hd).le (by positivity))
      _ = _ := by
        rw [coherentFactor,mul_assoc _ (Real.sqrt ((n:ℝ)^d)),← hy]
        ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
