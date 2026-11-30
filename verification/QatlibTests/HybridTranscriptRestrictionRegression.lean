/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.HybridComm.ProtocolModel.TranscriptRestriction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Hybrid transcript restriction regression

The classical bit selects a parity convention on a two-by-two rectangle. Alice encodes
her other bit into a shared Bell pair and sends her half. Bob reads the parity of the
two halves and adjusts for his input and the classical convention.
-/

namespace QatlibTests.HybridTranscriptRestrictionRegression

open Qatlib.Concepts.HybridComm

private abbrev AliceInput := Bool × Bool

private def classicalPrefix : ClassicalPrefix AliceInput Bool :=
  .alice Prod.fst (fun _ => .stop)

private noncomputable def bellAmplitude (p : Fin 2 × Fin 2) : ℂ :=
  if p.1 = p.2 then (Real.sqrt (1 / 2 : ℝ) : ℂ) else 0

/-- Each matching basis pair of the Bell state contributes half the total mass. -/
private theorem bell_mass (p : Fin 2 × Fin 2) :
    ‖bellAmplitude p‖ ^ 2 = if p.1 = p.2 then (1 / 2 : ℝ) else 0 := by
  by_cases h : p.1 = p.2
  · simp [bellAmplitude, h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp [bellAmplitude, h]

private noncomputable def bell : JointState (Fin 2) (Fin 2) where
  amplitude := bellAmplitude
  normalized := by
    norm_num [bell_mass, Fintype.sum_prod_type, Fin.sum_univ_two]

private def flip (z : Bool) : Fin 2 ≃ Fin 2 :=
  if z then Equiv.swap 0 1 else Equiv.refl _

private def sendBasis (z : Bool) : Fin 1 × Wire 1 ≃ Fin 2 :=
  finProdFinEquiv.trans (flip z)

private def parityBasis (z : Bool) : Fin 2 × Bool ≃ Fin (2 * 2 ^ 1) :=
  { toFun := fun (b, o) =>
      finProdFinEquiv (b, (flip (Bool.xor (finTwoEquiv b) z)) (finTwoEquiv.symm o))
    invFun := fun i =>
      let (b, m) := finProdFinEquiv.symm i
      (b, finTwoEquiv ((flip (Bool.xor (finTwoEquiv b) z)).symm m))
    left_inv := by rintro ⟨b, o⟩; simp
    right_inv := by
      intro i
      obtain ⟨⟨b, m⟩, rfl⟩ := finProdFinEquiv.surjective i
      simp }

private noncomputable def schedule (mask : Bool) : QuantumRounds AliceInput Bool Bool 2 2 :=
  .aliceSend (q := 1) (fun x => basisRelabel (sendBasis x.2))
    (.bobOutput (fun y => basisRelabel (parityBasis (Bool.xor mask y))))

private noncomputable def continuation (mask : Bool) : QuantumProtocol AliceInput Bool Bool :=
  ⟨2, 2, bell, schedule mask⟩

private noncomputable def protocol : HybridProtocol AliceInput Bool Bool :=
  ⟨classicalPrefix, fun m => continuation (m.headD false)⟩

private def target (x : AliceInput) (y : Bool) : Bool :=
  Bool.xor (Bool.xor x.1 x.2) y

/-- Both parties retain two possible inputs on this transcript, and another transcript
is realized on the same overall input domain. -/
example :
    (∀ b y : Bool, protocol.classicalPrefix.transcript (false, b) y = [false]) ∧
    protocol.classicalPrefix.transcript (true, false) false = [true] ∧
    (protocol.classicalPrefix.rectangle [false]).1 = {x | x.1 = false} ∧
    (protocol.classicalPrefix.rectangle [false]).2 = Set.univ := by
  simp [protocol, classicalPrefix, ClassicalPrefix.transcript, ClassicalPrefix.rectangle]

/-- The initial vector is genuinely entangled: its amplitude matrix has nonzero determinant. -/
example : bell.amplitude (0, 0) * bell.amplitude (1, 1) ≠
    bell.amplitude (0, 1) * bell.amplitude (1, 0) := by
  simp [bell, bellAmplitude]

/-- The hybrid has one bit, one transmitted qubit, and zero worst-case error. -/
private theorem protocol_exact : protocol.ComputesOn (fun _ _ => True) target 0 := by
  rintro ⟨x, z⟩ y -
  change 1 - ((schedule x).run (x, z) y bell).prob (target (x, z) y) ≤ 0
  cases x <;> cases z <;> cases y <;>
    norm_num [schedule, QuantumRounds.run, QuantumRounds.aliceTransfer,
      QuantumRounds.outputOrder, JointState.readoutLaw, JointState.probability, JointState.applyLeft,
      JointState.relabel, target, sendBasis, parityBasis, flip, bell, bell_mass,
      Fin.sum_univ_one, Fin.sum_univ_two, Fintype.sum_prod_type, finProdFinEquiv, finTwoEquiv,
      Equiv.swap_apply_def, Fin.modNat, Fin.divNat]
  all_goals
    change (1 : ℝ) ≤ 1 / 2 + 1 / 2
    norm_num

/-- Applying transcript restriction produces an exact one-qubit witness for a varying
Boolean function on the full local subtype product. -/
example : QuantumProtocol.SolvableWithin
    (fun (_ : (protocol.classicalPrefix.rectangle [false]).1)
      (_ : (protocol.classicalPrefix.rectangle [false]).2) => True)
    (fun x y => target x.val y.val) 0 1 :=
  protocol.solvable_within_transcript (fun _ _ => le_rfl) protocol_exact [false]
    ⟨(false, false), false, rfl⟩

/-- Zero communication budget fails for the concrete hybrid, whose continuation sends a qubit. -/
example : protocol.classicalPrefix.bitBudget = 1 ∧ ¬ protocol.WithinQubits 0 := by
  refine ⟨rfl, fun h => ?_⟩
  exact Nat.not_succ_le_zero 0 (h (false, false) false)

#print axioms Qatlib.Concepts.HybridComm.ClassicalPrefix.exists_unique_rectangle
#print axioms Qatlib.Concepts.HybridComm.JointState.norm_eq_one
#print axioms Qatlib.Concepts.HybridComm.QuantumRounds.run_comap
#print axioms Qatlib.Concepts.HybridComm.HybridProtocol.solvable_within_transcript
#print axioms protocol_exact

end QatlibTests.HybridTranscriptRestrictionRegression
