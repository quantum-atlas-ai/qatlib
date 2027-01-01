/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.PeakFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform treatment of local maxima and cut-adjacent maxima
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

/-- A peak strictly to the right of a cut can be reached with subexponential
loss if the limiting time is the terminal time. A cut-adjacent site needs
no propagation for any limiting time. -/
theorem right_flux (hU : (U : Filter ℕ) ≤ atTop)
    (hm : ∀ᶠ n in U, Mode q n (S n) (X n)) (hj : ∀ᶠ n in U, J n ≤ n)
    (hp : ∀ᶠ n in U, I n ≤ P n ∧ P n < J n) (hε : 0 < ε)
    (hr : (∀ᶠ n in U, J n = P n+1) ∨
      Tendsto S U (𝓝 1) ∧ ∀ᶠ n in U, Peak n (X n) (J n)) :
    ∀ᶠ n in U, (X n (I n)*X n (J n))^2 ≤ exp (n*ε)*flux n (S n) (X n) (P n) := by
  have hk : ∀ᶠ n in U, P n < n := (hp.and hj).mono fun _ h => h.1.2.trans_le h.2
  have hh : ∀ᶠ n in U, X n (J n) ≤ exp (n*(ε/4))*X n (P n+1) := by
    rcases hr with he|⟨ht,he⟩
    · filter_upwards [hm,hk,he] with n h hg hb
      rw [hb]
      exact le_mul_of_one_le_left (h.pos hg).le (one_le_exp_iff.mpr (by positivity))
    have hv := short_limit hU hm (terminal_peak hU ht hm he) (by positivity : 0 < ε/4)
    filter_upwards [hp,hv] with n hi h₁
    exact h₁ _ hi.2
  filter_upwards [hm,hj,hk,hp,right_square hU hm hk hj hε hh] with n h hn hg he hs
  exact (h.product_le (he.1.trans hg.le) hn).2.trans hs

/-- All limiting cases for left and right maxima separated by a moving cut.
The last point of either subinterval need not be a genuine local maximum. -/
theorem cut_flux (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hm : ∀ᶠ n in U, Mode q n (S n) (X n)) (hj : ∀ᶠ n in U, J n ≤ n)
    (hp : ∀ᶠ n in U, I n ≤ P n ∧ P n < J n)
    (hi' : ∀ᶠ n in U, I n = P n ∨ Peak n (X n) (I n))
    (hj' : ∀ᶠ n in U, J n = P n+1 ∨ Peak n (X n) (J n)) (hε : instantonAction q t θ φ < ε) :
    ∀ᶠ n in U, (X n (I n)*X n (J n))^2 ≤ exp (n*ε)*flux n (S n) (X n) (P n) := by
  have h₀ := hw.action_pos.trans hε
  rcases Ultrafilter.eventually_or.mp hj' with hr|hr
  · exact right_flux hU hm hj hp h₀ (Or.inl hr)
  have hb : ∀ᶠ n in U, S n ∈ Set.Icc (0:ℝ) 1 :=
    hm.mono fun _ h => ⟨h.time.1,h.time.2.le⟩
  obtain ⟨r,hs,ht⟩ := compact_limit hb
  rcases hs.2.eq_or_lt with he|he
  · subst r
    exact right_flux hU hm hj hp h₀ (Or.inr ⟨ht,hr⟩)
  rcases Ultrafilter.eventually_or.mp hi' with hl|hl
  · have hk : ∀ᶠ n in U, P n < n := (hp.and hj).mono fun _ h => h.1.2.trans_le h.2
    filter_upwards [hm,hj,hk,hl,left_square hU ht he hm hk h₀] with n h hn hg h₁ h₂
    rw [h₁]
    exact (h.product_le hg.le hn).1.trans h₂
  exact peak_flux hw hq hU ht ⟨hs.1,he⟩ hm hl hr hp hε

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
