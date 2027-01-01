/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushWeightedSums
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushRealTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform weighted sums for sequences of eigenstates and trial combinations

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Both nodal and gradient moments are available for arbitrary families
of chains with a common spectral bound. -/
theorem chain_moments (hK : 0 < K)
    (h : ∀ᶠ n in atTop, ChainState (I n) (U n) (V n) (F₁ n) (X n) K) :
    Moments (fun n => I n+1) U (fun n i => mass₂ (F₁ n i)) ∧
    Moments I U (fun n i => V n i*mass₂ (F₁ n (i+1)-F₁ n i)) := by
  constructor
  · exact moments_of (Eventually.of_forall fun _ _ _ => mass₂_nonneg _)
      fun k => ⟨massCap K k,h.mono fun _ hh => hh.nodal hK k⟩
  exact moments_of (h.mono fun _ hh i hi =>
    mul_nonneg (hh.links i hi).1 (mass₂_nonneg _))
    fun k => ⟨gradientCap K k,h.mono fun _ hh => hh.gradients hK k⟩

/-- Cauchy inequality on the coefficient circle for scalar entries. -/
theorem mode_entry (h : Mode q x y) (a b : ℝ) : (x*a+y*b)^2 ≤ a^2+b^2 := by
  linarith only [sq_nonneg (x*b-y*a),congrArg (fun t => t*(a^2+b^2)) h.1]

/-- The two-component analogue has exactly the same coefficient. -/
theorem mode_pair (h : Mode q x y) (v w : ℝ × ℝ) :
    mass₂ (x • v+y • w) ≤ mass₂ v+mass₂ w := by
  simp only [mass₂,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [mode_entry h v.1 w.1,mode_entry h v.2 w.2]

/-- Energy in an arbitrary normalized superposition of the two chains. -/
theorem combo_moments
    (h₀ : Moments (fun n => I n+1) U (fun n i => mass₂ (F₁ n i)))
    (h₁ : Moments (fun n => I n+1) U (fun n i => mass₂ (F₂ n i)))
    (g₀ : Moments I U (fun n i => V n i*mass₂ (F₁ n (i+1)-F₁ n i)))
    (g₁ : Moments I U (fun n i => V n i*mass₂ (F₂ n (i+1)-F₂ n i)))
    (hv : ∀ᶠ n in atTop, ∀ i, i < I n → 0 ≤ V n i)
    (hm : ∀ᶠ n in atTop, Mode q (X n) (Y n)) :
    let f := fun n => X n • F₁ n+Y n • F₂ n
    Moments (fun n => I n+1) U (fun n i => mass₂ (f n i)) ∧
    Moments I U (fun n i => V n i*mass₂ (f n (i+1)-f n i)) := by
  dsimp only
  constructor
  · refine (h₀.add h₁).le ?_
    filter_upwards [hm] with n hn i _
    exact ⟨mass₂_nonneg _,mode_pair hn _ _⟩
  refine (g₀.add g₁).le ?_
  filter_upwards [hv,hm] with n hn hx i hi
  refine ⟨mul_nonneg (hn i hi) (mass₂_nonneg _),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (mode_pair hx _ _) (hn i hi)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
