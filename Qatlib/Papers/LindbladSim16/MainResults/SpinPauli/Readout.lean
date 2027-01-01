/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Longitudinal
public import Qatlib.Papers.LindbladSim16.MainResults.SpinResponse.Test

@[expose] public section

/-!
# Observing the encoded table in an exact Lindblad evolution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (dim basis probe Sites Table)
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {W : Type} [Fintype W] [DecidableEq W]
  {n k D q : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency (base stride index interval)
open Qatlib.Papers.LindbladSim16.MainResults.SpinResponse (tilt)
open Real

open Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency (selector observed)
open Qatlib.Papers.LindbladSim16.MainResults.SpinResponse (pick)

/-- Output of the spin test at physical time one. -/
theorem signal (k : ℕ) (x : Reg n) :
    ∃ z : ℂ, pick (state (Fin.cons true x) false) *
        (input n k).spec.flow 1 zero_le_one (active x false) = z • active x false ∧
      z.re = observed k x := by
  have hd := SpinFrequency.interval_lower x
  refine SpinResponse.readout (Y:=active x true) (k:=k) (d:=interval x)
    (by omega) (no_jump n k) (inactive_right k _) ?_ ?_
    (SpinResponse.pick_self _) (SpinResponse.pick_other (distinct _))
  · rw [active_action]
    simp [polarity]
  · rw [active_action,sub_eq_add_neg,add_comm (_ : Operator (dim (Wires n))) _]
    simp [polarity]

/-- Hamiltonian data for a chosen classical truth table. -/
def family (f : Table n) := input n (selector f)

/-- Exact channel at physical time one. -/
def evolution (f : Table n) := (family f).spec.flow 1 zero_le_one

open Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-- Distinct tables stay a constant distance apart in diamond norm,
independently of the number of prescribed signs. -/
theorem separated {f g : Table n} {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (h : finiteDiamondNorm (evolution f - evolution g) ≤ ENNReal.ofReal δ) : f = g := by
  by_contra hn
  obtain ⟨x,hx⟩ := SpinFrequency.separate hn
  obtain ⟨u,hu,he⟩ := signal (selector f) x
  obtain ⟨v,hv,hf⟩ := signal (selector g) x
  have hb := SpinResponse.test (GateBound.probe_pos _) (SpinResponse.pick_bound _) hu hv h₀ h
  rw [he,hf] at hb
  exact (not_lt_of_ge (hx.trans hb)) h₁

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
