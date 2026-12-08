/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicShiftControl
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PowerAccessTrial

@[expose] public section

/-!
# A native addressed cyclic phase trial

[Kitaev1995], Sections 3.1 and 5, Equation (23). In the cyclic
instance the power known at each scale is implemented by a fixed
modular shift. A Hadamard, the controlled arithmetic and the optional
quarter phase, followed by the last Hadamard, are performed on the
designated trial wire without reading it.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The residue of the data register with the arithmetic workspace clear. -/
def cyclicCleanData {q : ℕ} (w : ℕ) (a : ZMod q) : Reg (w+Native.addWork w+w) :=
  booleanDAGInput w (Native.addWork w) w (cyclicResidueBits w a) (fun _ => false)

/-- Embed cyclic data and one coherent trial bit with all other wires
in the supplied basis context. -/
def cyclicTrialEmbed {q w N : ℕ} [NeZero q]
    (e : Fin (w+Native.addWork w+w) ↪ Fin N) (k : Fin N)
    (s : Reg N) (v : QState (ZMod q)) (φ : QState Bool) : QState (Reg N) :=
  ∑ b : Bool, ∑ a, (v a * φ b) •
    Ket (wireContextExtend e (Function.update s k b) (cyclicCleanData w a))

/-- Updating a wire outside the embedded data changes only the surrounding context. -/
theorem cyclic_context_update {d N : ℕ} (e : Fin d ↪ Fin N) (k : Fin N)
    (hk : ∀ j, e j ≠ k) (s : Reg N) (x : Reg d) (b : Bool) :
    wireContextExtend e (Function.update s k b) x =
      Function.update (wireContextExtend e s x) k b := by
  funext i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    rw [(wire_context_extend d N e (Function.update s k b)).1, Function.update_of_ne (hk j),
      (wire_context_extend d N e s).1]
  · rw [(wire_context_extend d N e (Function.update s k b)).2.1 _ i h]
    by_cases hi : i = k
    · subst i
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, (wire_context_extend d N e s).2.1 _ i h]

/-- The coherent trial embedding is the sum of the one-wire state fibers. -/
private theorem cyclic_trial_embed_fibers {q w N : ℕ} [NeZero q]
    (e : Fin (w+Native.addWork w+w) ↪ Fin N) (k : Fin N) (hk : ∀ j, e j ≠ k)
    (s : Reg N) (v : QState (ZMod q)) (φ : QState Bool) :
    cyclicTrialEmbed e k s v φ =
      ∑ a, v a • multiWireState k (wireContextExtend e s (cyclicCleanData w a)) φ := by
  unfold cyclicTrialEmbed
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fintype.sum_bool,multiWireState,smul_add,smul_smul,cyclic_context_update e k hk s]
  exact add_comm _ _

/-- An actual single-qubit gate acts on the selected trial wire of
this encoding and does not alter the other wires. -/
theorem cyclic_trial_embed_gate {q w N : ℕ} [NeZero q]
    (e : Fin (w+Native.addWork w+w) ↪ Fin N) (k : Fin N) (hk : ∀ j, e j ≠ k)
    (s : Reg N) (v : QState (ZMod q)) (φ : QState Bool) (G : Matrix Bool Bool ℂ) :
    Run 1 (reflectionCompile [.inl (k,G)]) (cyclicTrialEmbed e k s v φ) =
      cyclicTrialEmbed e k s v (ApplyGate G φ) := by
  rw [cyclic_trial_embed_fibers e k hk, cyclic_trial_embed_fibers e k hk]
  simp only [run_reflectionCompile_sum, run_reflectionCompile_smul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [reflectionCompile, List.map_cons, List.map_nil, run_gate, run_nil,
    reflectionGateMatrix, multiWireState_single]

/-- One clean-address power of the cyclic shift relabels amplitudes by
subtracting the power from the output address. -/
theorem cyclic_source_shift_power_at {q : ℕ} [NeZero q] (p : ℕ) (v : QState (ZMod q)) (a : ZMod q) :
    ((permMatrix (Equiv.addRight (1 : ZMod q)))^p *ᵥ v) a = v (a-(p : ZMod q)) := by
  let t : ZMod q := p
  have hM : (permMatrix (Equiv.addRight (1 : ZMod q)))^p =
      permMatrix (Equiv.addRight t) := by
    ext i j
    have h := congrFun (cyclic_source_shift_power_on_ket p j) i
    change ApplyGate ((permMatrix (Equiv.addRight (1 : ZMod q)))^p) (Ket j) i = _ at h
    rw [applyGate_eq_mulVec_ket] at h
    exact h
  rw [hM]
  simp only [Matrix.mulVec, dotProduct, permMatrix, Matrix.of_apply, Equiv.coe_addRight]
  rw [Finset.sum_eq_single (a-t)]
  · simp [t]
  · intro b _ hb
    have hn : a ≠ b+t := fun h => hb (by rw [h, add_sub_cancel_right])
    simp [hn]
  · simp

/-- The exact qubit amplitude left by the middle controlled shift,
before optional sine rotation and the last Hadamard. -/
def cyclicTrialPhase (lam : ℂ) (φ : QState Bool) : QState Bool :=
  fun b => (if b then lam else 1)*φ b

/-- A native controlled shift coherently imprints its eigenvalue
on the designated trial bit. -/
theorem cyclic_native_trial_control {q w N : ℕ} [NeZero q] (h : q < 2^w)
    (p : ℕ) (e : Fin (w+Native.addWork w+w) ↪ Fin N) (k : Fin N) (hk : ∀ j, e j ≠ k) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧ gs.length ≤ 2304*(1200*w^2+3845*w+1980) ∧
      ∀ (s : Reg N) (v : QState (ZMod q)) (lam : ℂ) (φ : QState Bool),
        ((permMatrix (Equiv.addRight (1 : ZMod q)))^p *ᵥ v) = lam • v →
        Run 1 (reflectionCompile gs) (cyclicTrialEmbed e k s v φ) =
          cyclicTrialEmbed e k s v (cyclicTrialPhase lam φ) := by
  obtain ⟨gs,hgs,_,hl,hg⟩ := cyclic_controlled_power_coherent h p e k hk
  refine ⟨gs,hgs,by simpa only [gateCount_reflectionCompile] using hl,?_⟩
  intro s v lam φ hv
  have hf (a : ZMod q) : v (a-(p : ZMod q)) = lam*v a := by
    have he := congrFun hv a
    rw [cyclic_source_shift_power_at] at he
    exact he
  let ctx := fun b : Bool => Function.update s k b
  have hw := hg ctx (fun b a => v a*φ b) (by intro b; simp [ctx])
  change Run 1 (reflectionCompile gs) (cyclicTrialEmbed e k s v φ) =
    ∑ b : Bool, ∑ a, (v a*φ b) • Ket (wireContextExtend e (ctx b)
      (cyclicCleanData w (if b then a+(p : ZMod q) else a))) at hw
  rw [hw]
  unfold cyclicTrialEmbed
  apply Finset.sum_congr rfl
  intro b _
  cases b
  · simp [ctx,cyclicTrialPhase]
  · let t : ZMod q := p
    let E := Equiv.addRight t
    let F : ZMod q → QState (Reg N) := fun a =>
      (v (a-t)*φ true) • Ket (wireContextExtend e (ctx true) (cyclicCleanData w a))
    have hchange := Equiv.sum_comp E F
    simp only [F,E,Equiv.coe_addRight,add_sub_cancel_right] at hchange
    simp only [ite_true]
    rw [hchange]
    simp only [cyclicTrialPhase,ite_true]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    rw [show v (a-t) = lam*v a from hf a]
    ring

/-- The phase test's qubit state expressed by its three physical one-wire gates. -/
def cyclicNativeTrialBit (lam : ℂ) (sine : Bool) : QState Bool :=
  ApplyGate Hadamard (ApplyGate (if sine then trialQuarterPhase else 1)
    (cyclicTrialPhase lam (ApplyGate Hadamard (Ket false))))

/-- A complete native trial on an arbitrary addressed fresh bit.
Its word uses only one-qubit gates and CNOTs, and no oracle calls. -/
theorem cyclic_native_trial {q w N : ℕ} [NeZero q] (h : q < 2^w)
    (p : ℕ) (e : Fin (w+Native.addWork w+w) ↪ Fin N) (k : Fin N) (hk : ∀ j, e j ≠ k)
    (sine : Bool) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧
      gs.length ≤ 2304*(1200*w^2+3845*w+1980)+3 ∧
      ∀ (s : Reg N) (v : QState (ZMod q)) (lam : ℂ),
        ((permMatrix (Equiv.addRight (1 : ZMod q)))^p *ᵥ v) = lam • v →
        Run 1 (reflectionCompile gs) (cyclicTrialEmbed e k s v (Ket false)) =
          cyclicTrialEmbed e k s v (cyclicNativeTrialBit lam sine) := by
  obtain ⟨gs,hg,hlen,hr⟩ := cyclic_native_trial_control h p e k hk
  let P : Matrix Bool Bool ℂ := if sine then trialQuarterPhase else 1
  have hP : P ∈ Matrix.unitaryGroup Bool ℂ := by
    cases sine
    · exact Submonoid.one_mem _
    · apply diagonal_mem_unitaryGroup
      intro b
      cases b <;> simp
  let H : List (ReflectionGate N) := [.inl (k,Hadamard)]
  let S : List (ReflectionGate N) := [.inl (k,P)]
  have hH : reflectionLegal H := by
    intro g hmem
    obtain rfl := List.mem_singleton.mp hmem
    exact hadamard_unitary
  have hS : reflectionLegal S := by
    intro g hmem
    obtain rfl := List.mem_singleton.mp hmem
    exact hP
  have hword : reflectionLegal (H++gs++S++H) := by
    simp only [reflectionLegal_append]
    exact ⟨⟨⟨hH,hg⟩,hS⟩,hH⟩
  refine ⟨H++gs++S++H,hword,?_,?_⟩
  · simp only [List.length_append,H,S,List.length_singleton]
    omega
  · intro s v lam hv
    simp only [reflectionCompile_append, run_append,H,S,cyclic_trial_embed_gate e k hk,hr s v lam _ hv]
    rfl

/-- The actual trial qubit is the source Hadamard-test bit state. -/
theorem cyclic_native_trial_bit (lam : ℂ) (sine : Bool) :
    cyclicNativeTrialBit lam sine = hadamardTestBitState (if sine then Complex.I*lam else lam) := by
  have h : ((Real.sqrt 2 : ℂ)⁻¹)^2 = (1/2 : ℂ) := by
    rw [inv_pow, sqrt2_sq]
    norm_num
  have h' : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹ = (1/2 : ℂ) := by
    simpa only [pow_two] using h
  funext b
  cases sine <;> cases b <;>
    simp only [cyclicNativeTrialBit, cyclicTrialPhase, hadamardTestBitState,
      ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_bool, Hadamard, Matrix.of_apply,
      Qatlib.Foundations.PureStateMath.Ket, trialQuarterPhase, Matrix.diagonal_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, Bool.false_and,
      Bool.true_and, ite_true, ite_false, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  · linear_combination (1+lam)*h'
  · linear_combination (1-lam)*h'
  · linear_combination (1+Complex.I*lam)*h'
  · linear_combination (1-Complex.I*lam)*h'

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
