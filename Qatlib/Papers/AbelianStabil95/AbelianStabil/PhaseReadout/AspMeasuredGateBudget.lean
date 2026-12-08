/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspActionBudget
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCoordinateLabels
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseSourceResource

@[expose] public section

/-!
# Ordinary gate budget of the measured ASP phase sampler

[Kitaev1995], Section 4. The resource ledger combines the ordinary
trial gates, the actual measured rational decoder, and the data
copy/cleanup gates of the two-call action implementation. The
integer lattice postprocessing receives the decoded coordinates.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Ordinary gates of one full-range measured coordinate readout,
including the actual rational postprocessor. -/
@[irreducible] def aspMeasuredCoordinateGates (E : Type) [Fintype E] [DecidableEq E]
    (n : ℕ) (hn : 0 < n) (s : ℕ) : ℕ :=
  let l := (2*n-2)+1
  let r := 2^(2*n)
  let h := permutation_phase_source_power_range n hn
  (∑ j : Fin l, ∑ i : Fin (s+s), GateCount (fullMultiscalePowerTrial E l r s h j i))+
    GateCount (phaseSourcePostprocessorCircuit n s)

/-- Ordinary gates from the action implementation at each scheduled trial. -/
@[irreducible] def aspMeasuredActionGates (k n s m : ℕ) : ℕ :=
  let l := (2*n-2)+1
  let r := 2^(2*n)
  ∑ _ : Fin m, ∑ _ : Fin k, ∑ _ : Fin l, ∑ _ : Fin (s+s),
    GateCount (LiftCircuit (aspActionPowerWord k n r))

/-- The total ordinary contribution from the actual restricted action
words, including their clean copies and sign changes. -/
theorem asp_measured_action_gates_eq (k n s m : ℕ) :
    aspMeasuredActionGates k n s m = 2*m*k*((2*n-2)+1)*s*(3*n+2) := by
  unfold aspMeasuredActionGates
  exact asp_action_trial_ordinary_total k n (2^(2*n)) ((2*n-2)+1) s m

/-- The measured word of one source coordinate obeys the ordinary
Theorem 1 ledger on the original encoding. -/
theorem asp_measured_coordinate_gates_le {E : Type} [Fintype E] [DecidableEq E]
    (n : ℕ) (hn : 0 < n) (e : E ↪ Reg n) (p : Equiv.Perm E) (ψ : QState E) (φ ε : ℝ)
    (hnorm : Normalized ψ) (heig : permMatrix p *ᵥ ψ = eigenPhase φ • ψ)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    aspMeasuredCoordinateGates E n hn s ≤ 5128*l*s+phaseSourceFixedGateBound n := by
  obtain ⟨_,_,_,_,_,_,_,_,hcost⟩ :=
    permutation_phase_physical_source_readout n hn e p ψ φ ε hnorm heig hε hε₁
  unfold aspMeasuredCoordinateGates
  exact hcost

/-- The ordinary gates of the measured phase sampler over all
coordinates and independent input registers, including the ordinary
gates inside the action implementation, satisfy the stated bound. -/
theorem asp_measured_phase_gate_budget {k : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (n : ℕ) (hn : 0 < n) (hk : 0 < k)
    (embed : I ↪ Reg n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (m : ℕ) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    m*k*aspMeasuredCoordinateGates (AspSourceQuotient k a) n hn s+aspMeasuredActionGates k n s m ≤
      m*k*(5128*l*s+phaseSourceFixedGateBound n)+2*m*k*l*s*(3*n+2) := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let j₀ : Fin k := ⟨0,hk⟩
  let E := AspSourceQuotient k a
  let χ : AddChar E ℂ := 0
  let p := aspSourceCoordinatePerm k a j₀
  let ψ := orbitFourierVec E χ
  let φ : ℝ := aspSourceCharacterLabel a χ j₀
  have he : permMatrix p *ᵥ ψ = eigenPhase φ • ψ := by
    have hχ := asp_source_coordinate_eigen a j₀ χ
    rw [asp_source_label_eigenphase a χ j₀] at hχ
    exact hχ
  have hc : aspMeasuredCoordinateGates E n hn s ≤ 5128*l*s+phaseSourceFixedGateBound n :=
    asp_measured_coordinate_gates_le n hn (aspSourceOrbitEncoding k n embed a) p ψ φ ε
      (asp_source_character_normalized a χ) he hε hε1
  change m*k*aspMeasuredCoordinateGates E n hn s+aspMeasuredActionGates k n s m ≤
    m*k*(5128*l*s+phaseSourceFixedGateBound n)+2*m*k*l*s*(3*n+2)
  rw [asp_measured_action_gates_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (m*k) hc) _

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
