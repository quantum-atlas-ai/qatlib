/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspActionQuery
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.Amplification.SubroutineCleaning

@[expose] public section

/-!
# Coherent coordinate-power query in the source action basis

[Kitaev1995], Equation (6) and Section 4. The two-query
coordinate-power word preserves the exponent and trial control
and acts correctly on superpositions of the real orbit labels.
The schedule counts these action calls separately from the
logical coordinate-power accesses they implement.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The clean signed action memory retains the Hadamard-trial control. -/
def aspPowerTrialBasis {k n r : ℕ} {I : Type} [AddAction (AspLattice k) I]
    (e : I ↪ Reg n) (a : I) (j : Fin k)
    (i : (Fin (r+1) × AspSourceQuotient k a) × Bool) : AspActionMemory k n r × Bool :=
  (((j,i.1.1),false,aspSourceOrbitEncoding k n e a i.1.2,ZeroStr n),i.2)

/-- With the trial control carried as a spectator, one actual
two-query word implements the prescribed power on each basis state. -/
private theorem asp_action_trial_power_on_ket {k n r : ℕ} {I : Type}
    [AddAction (AspLattice k) I] (e : I ↪ Reg n) (a : I) (j : Fin k)
    (i : (Fin (r+1) × AspSourceQuotient k a) × Bool) :
    Run (LiftGate (permMatrix (aspActionXor e))) (LiftCircuit (aspActionPowerWord k n r))
      (Ket (aspPowerTrialBasis e a j i)) =
      Ket (aspPowerTrialBasis e a j ((i.1.1,(aspSourceCoordinatePerm k a j ^ i.1.1.val) i.1.2),i.2)) := by
  rcases i with ⟨⟨m,q⟩,b⟩
  change Run (LiftGate (permMatrix (aspActionXor e))) (LiftCircuit (aspActionPowerWord k n r))
    (Ket (((j,m),false,aspSourceOrbitEncoding k n e a q,ZeroStr n),b)) =
      Ket (((j,m),false,aspSourceOrbitEncoding k n e a ((aspSourceCoordinatePerm k a j ^ m.val) q),
        ZeroStr n),b)
  let x : AspActionMemory k n r := ((j,m),false,aspSourceOrbitEncoding k n e a q,ZeroStr n)
  let y : AspActionMemory k n r :=
    ((j,m),false,aspSourceOrbitEncoding k n e a ((aspSourceCoordinatePerm k a j ^ m.val) q),ZeroStr n)
  let O := permMatrix (aspActionXor (k := k) (r := r) e)
  let C := aspActionPowerWord k n r
  have hket (z : AspActionMemory k n r) :
      Ket (z,b) = TensorState (Ket z) (Ket b) := by
    funext ⟨p,c⟩
    by_cases hp : p = z <;> by_cases hc : c = b <;>
      simp [Qatlib.Foundations.PureStateMath.Ket, TensorState, hp, hc]
  change Run (LiftGate O) (LiftCircuit C) (Ket (x,b)) = Ket (y,b)
  calc
    _ = Run (LiftGate O) (LiftCircuit C) (TensorState (Ket x) (Ket b)) :=
      congrArg (Run (LiftGate O) (LiftCircuit C)) (hket x)
    _ = TensorState (Run O C (Ket x)) (Ket b) := run_liftCircuit_tensorState _ _ _ _
    _ = TensorState (Ket y) (Ket b) :=
      congrArg (fun v => TensorState v (Ket b)) (asp_action_power_word_on_orbit e a j m q)
    _ = _ := (hket y).symm

/-- A coherent power query on arbitrary superpositions is simulated
by the same two actual restricted action calls, with sign and scratch cleared. -/
theorem asp_action_power_on_superposition {k n r : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (e : I ↪ Reg n) (a : I) (j : Fin k)
    (ψ : QState ((Fin (r+1) × AspSourceQuotient k a) × Bool)) :
    Run (LiftGate (permMatrix (aspActionXor e))) (LiftCircuit (aspActionPowerWord k n r))
      (∑ i, ψ i • Ket (aspPowerTrialBasis e a j i)) =
      ∑ i, ψ i • Ket (aspPowerTrialBasis e a j
        ((i.1.1,(aspSourceCoordinatePerm k a j ^ i.1.1.val) i.1.2),i.2)) := by
  rw [run_denote]
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ApplyGate, ← run_denote, asp_action_trial_power_on_ket]

/-- The action word behind each trial has precisely two physical
black-box calls. The schedule repeats it for every coordinate,
scale, and repetition, on each of the independent input registers. -/
theorem asp_action_trial_query_total (k n r l s m : ℕ) :
    (∑ _ : Fin m, ∑ _ : Fin k, ∑ _ : Fin l, ∑ _ : Fin (s+s),
      QueryCount (LiftCircuit (aspActionPowerWord k n r))) = 4*m*k*l*s := by
  simp only [queryCount_liftCircuit, (asp_action_power_word_cost k n r).2.1, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  ring

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
