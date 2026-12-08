/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspOrbitRecord

@[expose] public section

/-!
# Keeping the source phase trial amplitudes in a coherent record

[Kitaev1995], Sections 3.2 and 5. Each coordinate of the record
state is computed by applying the actual trial word and retaining
the corresponding output amplitude. The addressed trial preserves
the eigenstate and returns the exponent scratch to zero, so the
record amplitudes are the product of the original control amplitudes.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The amplitude-preserving readout record obtained from the
branch maps of the actual source trial words. -/
def cyclicCoherentTrialRecord {E : Type} [Fintype E] [DecidableEq E]
    (U : Matrix E E ℂ) (l s : ℕ) (v : QState E) :
    QState (E × MultiscalePhaseRecord l s) :=
  fun iw => aspRecordBranch
    (fun t : Fin l × Fin (s+s) => aspTrialBranch U l s t.1 t.2 (iw.2 t.1 t.2))
    Finset.univ.toList v iw.1

/-- Each input eigenvector acquires the coherent product of its
original control-qubit amplitudes as a separate record state. -/
theorem cyclic_coherent_trial_record_factor {E : Type} [Fintype E] [DecidableEq E]
    (U : Matrix E E ℂ) (l s : ℕ) (v : QState E) (φ : ℝ)
    (heig : U *ᵥ v = eigenPhase φ • v) (i : E) (ω : MultiscalePhaseRecord l s) :
    cyclicCoherentTrialRecord U l s v (i,ω) =
      (∏ j : Fin l, ∏ k : Fin (s+s),
        hadamardTestBitState (runPhase ((2 : ℝ)^j.val*φ) s k) (ω j k)) * v i := by
  let T := Fin l × Fin (s+s)
  let B (t : T) := aspTrialBranch U l s t.1 t.2 (ω t.1 t.2)
  let c (t : T) := hadamardTestBitState (runPhase ((2 : ℝ)^t.1.val*φ) s t.2) (ω t.1 t.2)
  have hB (t : T) : B t v = c t • v :=
    asp_trial_branch_eigen U v φ l s heig t.1 t.2 (ω t.1 t.2)
  have hbranch (ts : List T) : aspRecordBranch B ts v = (ts.map c).prod • v := by
    induction ts with
    | nil => simp [aspRecordBranch]
    | cons t ts ih =>
      simp only [aspRecordBranch, LinearMap.comp_apply, hB, map_smul, ih, List.map_cons,
        List.prod_cons, mul_smul]
  change aspRecordBranch B Finset.univ.toList v i = _
  rw [hbranch, ← List.prod_toFinset c (Finset.nodup_toList _),
    Finset.toList_toFinset, Fintype.prod_prod_type]
  rfl

/-- Keeping the amplitudes intact retains exactly the original
joint Born law for the full-range source trials. -/
theorem cyclic_coherent_trial_record_mass {E : Type} [Fintype E] [DecidableEq E]
    (U : Matrix E E ℂ) (l r s : ℕ) (h : bisectRange l ≤ r) (v : QState E) (φ : ℝ)
    (hnorm : Normalized v) (heig : U *ᵥ v = eigenPhase φ • v) (ω : MultiscalePhaseRecord l s) :
    ∑ i : E, ‖cyclicCoherentTrialRecord U l s v (i,ω)‖^2 =
      fullMultiscalePowerRecordMass U v l r s h ω := by
  let c : ℂ := ∏ j : Fin l, ∏ k : Fin (s+s),
    hadamardTestBitState (runPhase ((2 : ℝ)^j.val*φ) s k) (ω j k)
  have hfactor (i : E) : cyclicCoherentTrialRecord U l s v (i,ω) = c * v i :=
    cyclic_coherent_trial_record_factor U l s v φ heig i ω
  simp_rw [hfactor, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  change ‖c‖^2*(∑ i : E, ‖v i‖^2) = _
  rw [show (∑ i : E, ‖v i‖^2) = 1 from hnorm, mul_one,
    full_multiscale_power_record_mass_eq, multiscale_power_record_law U v φ l s hnorm heig]
  unfold c
  simp only [norm_prod, ← Finset.prod_pow]
  change _ = ∏ j : Fin l, ∏ k : Fin (s+s), (runDist ((2 : ℝ)^j.val*φ) s k).prob (ω j k)
  simp_rw [runDist_prob, BornProb]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
