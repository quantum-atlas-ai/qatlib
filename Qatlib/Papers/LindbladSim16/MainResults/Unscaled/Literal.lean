/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Ordinary
public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Model
public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Growth
public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Window
public import Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime.Coefficients

@[expose] public section

/-!
# Why counting physical time alone requires a coefficient convention
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Unscaled

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Wires evolution)

variable {n g : ℕ} {A : Type} [Fintype A] [DecidableEq A]

open Filter
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)

variable {C η : ℝ}

/-- With unrestricted coefficients, one and the same family violates
every proposed uniform budget C·N^a·t·log(t/ε)^b at all sufficiently
large widths N=n+2. The lower bound allows arbitrary two-body gates. -/
theorem obstruction (hc : 0 ≤ C) (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Table n, ∀ (t : ℝ) (ht : 1 ≤ t), t ≤ n+2 →
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Wires n) A g),
        (g:ℝ) ≤ budget C a b n t →
          ¬ finiteDiamondNorm ((realize u).map -
            (instanceAt f t).spec.flow t (zero_le_one.trans ht)) ≤
              ENNReal.ofReal (tolerance n t) := by
  filter_upwards [too_small hc a b] with n hn
  obtain ⟨f,hf⟩ := fixed_error n
  refine ⟨f,?_⟩
  intro t ht hu A _ _ g u hg he
  have h := hf t (zero_lt_one.trans_le ht) A g u
    (he.trans (ENNReal.ofReal_le_ofReal (tolerance_le hu)))
  exact (not_lt_of_ge h) (hn t ht hu g hg)

/-- Literal unnormalized reading of the abstract. For any polynomial
powers and any constant, the stated input lengths and phases alone
do not imply the proposed ordinary gate estimate. The error can be
arbitrarily small, the ratio arbitrarily large, and t may be set to
one or to the entire width. The normalized time in Eq. (7) grows
exponentially, so the result does not challenge Remark 3. -/
theorem literal (hc : 0 ≤ C) (a b : ℕ) (hη : 0 < η) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (t : ℝ) (ht : 1 ≤ t), t ≤ n+2 →
      ∃ (L : Model n) (ε : ℝ), Fintype.card (Wires n) = n+2 ∧
        Printed L.energy (data (Wires n)) ∧
        (∀ i, Printed (L.jumps i) (data (Wires n))) ∧
        (∀ i, L.spec.jump i = 0) ∧
        (2:ℝ)^n ≤ t*L.scale ∧ 0 < ε ∧ ε < η ∧ B < Real.log (t/ε) ∧
        ¬ Ordinary.Achieves L (data (Wires n)) t (zero_le_one.trans ht) ε
          (C*((n:ℝ)+2)^a*t*Real.log (t/ε)^b) := by
  filter_upwards [obstruction hc a b,window hη B] with n hn hw
  obtain ⟨f,hf⟩ := hn
  intro t ht hu
  obtain ⟨hH,hJ,h₀,hL⟩ := data_at f (zero_lt_one.trans_le ht)
  obtain ⟨hp,he,hx⟩ := hw t ht hu
  refine ⟨instanceAt f t,tolerance n t,SpinPauli.wires _,hH,hJ,h₀,hL,hp,he,hx,?_⟩
  rintro ⟨w,gs,hl,_,hg,hc'⟩
  obtain ⟨k,hk,u,hj⟩ := transfer w gs hl
  exact hf t ht hu _ k u ((Nat.cast_le.mpr hk).trans hg) (by rw [hj]; exact hc')

end Qatlib.Papers.LindbladSim16.MainResults.Unscaled
