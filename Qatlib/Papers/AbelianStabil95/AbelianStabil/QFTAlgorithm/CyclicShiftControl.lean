/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicShiftWord
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis
public import Qatlib.Concepts.Linear.Access.MatrixAccess.RitzPipeline.WireContext

@[expose] public section

/-!
# Native controls for cyclic shift powers

[Kitaev1995], Section 5, Equation (23). The phase-reading trials
control a modular shift on a separate qubit. Adding that control
to each elementary arithmetic gate gives a gate list that acts
on the active branch and preserves the inactive branch.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- An elementary arithmetic instruction admits an exact additional
control on a disjoint wire, using at most 2304 elementary gates. -/
private theorem cyclic_controlled_gate {n N : ℕ} (e : Fin n ↪ Fin N) (k : Fin N)
    (hk : ∀ j, e j ≠ k) (g : ReflectionGate n) (hg : reflectionGateLegal g) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧ gs.length ≤ 2304 ∧
      ∀ x : Reg N, Run 1 (reflectionCompile gs) (Ket x) =
        if x k then ApplyGate (reflectionGateMatrix (knownWireGateMap e g)) (Ket x) else Ket x := by
  rcases g with ⟨t,U⟩ | ⟨c,t⟩
  · have hc : Set.InjOn (fun _ : ℕ => k) (Set.Iio 1) := by
      intro i hi j hj _
      change i < 1 at hi
      change j < 1 at hj
      omega
    obtain ⟨gs,hl,hs,hr⟩ := noWork_multi_control_wire_table 1 (fun _ => k) (e t) hc
      (fun _ _ => (hk t).symm) U hg
    refine ⟨gs,hl,hs.trans (by decide),?_⟩
    intro x
    specialize hr x (Ket (x (e t)))
    rw [multiWireState_ket] at hr
    rw [hr]
    have hb : noWorkPrefixAnd (fun _ => x k) 1 = x k := by simp [noWorkPrefixAnd]
    rw [hb]
    cases x k
    · simp [ApplyGate, Matrix.one_mulVec]
    · simp only [ite_true]
      change _ = ApplyGate (wireGate N (e t) U) (Ket x)
      conv_rhs => arg 2; rw [← multiWireState_ket (e t) x]
      rw [multiWireState_single]
  · let c' : ℕ → Fin N := fun i => if i = 0 then k else e c
    have hct : c ≠ t := hg
    have hc : Set.InjOn c' (Set.Iio 2) := by
      intro i hi j hj he
      change i < 2 at hi
      change j < 2 at hj
      have hi' : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · rfl
      · exact ((hk c).symm (by simpa [c'] using he)).elim
      · exact (hk c (by simpa [c'] using he)).elim
      · rfl
    have hd (i : ℕ) (_ : i < 2) : c' i ≠ e t := by
      by_cases h : i = 0
      · simpa [c', h] using (hk t).symm
      · simpa [c', h] using (fun he => hct (e.injective he) : e c ≠ e t)
    obtain ⟨gs,hl,hs,hr⟩ := noWork_multi_control_wire_table 2 c' (e t) hc hd PauliX pauliX_unitary
    refine ⟨gs,hl,hs,?_⟩
    intro x
    specialize hr x (Ket (x (e t)))
    rw [multiWireState_ket] at hr
    rw [hr]
    have hb : noWorkPrefixAnd (fun i => x (c' i)) 2 = (x k && x (e c)) := by
      rw [show (2 : ℕ) = 1+1 by rfl, noWorkPrefixAnd_succ]
      have hfirst : noWorkPrefixAnd (fun i => x (c' i)) 1 = x k := by simp [noWorkPrefixAnd, c']
      rw [hfirst]
      simp [c']
    rw [hb]
    cases x k
    · simp [ApplyGate, Matrix.one_mulVec]
    · simp only [Bool.true_and, ite_true]
      change _ = ApplyGate (cnotGate N (e c) (e t)) (Ket x)
      conv_rhs => arg 2; rw [← multiWireState_ket (e t) x]
      rw [multiWireState_cnot (e c) (e t) (fun h => hct (e.injective h))]

/-- An arithmetic word can be lifted along any wire injection with an
additional distinct control. The action is proved on all states
supported in each fixed value of that control wire. -/
theorem cyclic_controlled_local_word {n N : ℕ} (e : Fin n ↪ Fin N) (k : Fin N)
    (hk : ∀ j, e j ≠ k) (word : List (ReflectionGate n)) (hword : reflectionLegal word) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧ gs.length ≤ 2304*word.length ∧
      ∀ (s : Reg N) (v : QState (Reg n)),
        Run 1 (reflectionCompile gs) (wireContextEmbed e s v) =
          wireContextEmbed e s (if s k then Run 1 (reflectionCompile word) v else v) := by
  induction word with
  | nil =>
    refine ⟨[],?_,by simp,?_⟩
    · intro g hg
      exact (List.not_mem_nil hg).elim
    · intro s v
      simp [reflectionCompile]
  | cons g word ih =>
    have hg := hword g List.mem_cons_self
    obtain ⟨p,hp,hlen,hpRun⟩ := cyclic_controlled_gate e k hk g hg
    obtain ⟨q,hq,hqlen,hqRun⟩ := ih (fun a ha => hword a (List.mem_cons_of_mem g ha))
    have hsRun (s : Reg N) (v : QState (Reg n)) :
        Run 1 (reflectionCompile p) (wireContextEmbed e s v) =
          wireContextEmbed e s (if s k then Run 1 (reflectionCompile [g]) v else v) := by
      have hlex : ∀ x : Reg n, wireContextExtend e s x k = s k :=
        fun x => (wire_context_extend n N e s).2.1 x k (by rintro ⟨j,hj⟩; exact hk j hj)
      by_cases hs : s k = true
      · rw [ite_eq_left hs, ← wire_context_program n N e s [g] (by
          intro a ha; exact (List.mem_singleton.mp ha).symm ▸ hg) v]
        change Run 1 (reflectionCompile p) (∑ x, v x • Ket (wireContextExtend e s x)) =
          Run 1 (reflectionCompile ([g].map (knownWireGateMap e))) (∑ x, v x • Ket (wireContextExtend e s x))
        rw [run_reflectionCompile_sum, run_reflectionCompile_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [run_reflectionCompile_smul, run_reflectionCompile_smul, hpRun, hlex, ite_eq_left hs]
        simp [reflectionCompile]
      · rw [ite_eq_right hs]
        change Run 1 (reflectionCompile p) (∑ x, v x • Ket (wireContextExtend e s x)) =
          ∑ x, v x • Ket (wireContextExtend e s x)
        rw [run_reflectionCompile_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [run_reflectionCompile_smul, hpRun, hlex, ite_eq_right hs]
    refine ⟨p++q,(reflectionLegal_append p q).mpr ⟨hp,hq⟩,?_,?_⟩
    · simp only [List.length_append, List.length_cons, Nat.mul_add, mul_one]
      omega
    · intro s v
      rw [reflectionCompile_append, run_append, hsRun, hqRun]
      cases s k
      · simp
      · simp only [ite_true]
        rw [show g :: word = [g] ++ word from rfl, reflectionCompile_append, run_append]

/-- The source controlled shift has a polynomial native realization.
Both branches preserve the control, the surrounding register and
the clean modular-arithmetic workspace. Every dyadic power is
obtained by taking its residue as the shift parameter. -/
theorem cyclic_controlled_shift_word {q w N : ℕ} [NeZero q] (h : q < 2^w)
    (t : ZMod q) (e : Fin (w+Native.addWork w+w) ↪ Fin N) (k : Fin N) (hk : ∀ j, e j ≠ k) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧ QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ 2304*(1200*w^2+3845*w+1980) ∧
      ∀ (s : Reg N) (a : ZMod q),
        let clean := fun x : ZMod q => booleanDAGInput w (Native.addWork w) w
          (cyclicResidueBits w x) (fun _ => false)
        Run 1 (reflectionCompile gs) (Ket (wireContextExtend e s (clean a))) =
          Ket (wireContextExtend e s (clean (if s k then a+t else a))) := by
  let p := cyclicNativeShiftWord w t
  obtain ⟨hp,hg,_⟩ := cyclic_native_shift_word_resources w t
  obtain ⟨gs,hgs,hl,hr⟩ := cyclic_controlled_local_word e k hk p hp
  have hlen : gs.length ≤ 2304*(1200*w^2+3845*w+1980) := by
    have hp' : p.length ≤ 1200*w^2+3845*w+1980 := by simpa only [gateCount_reflectionCompile] using hg
    exact hl.trans (Nat.mul_le_mul_left _ hp')
  refine ⟨gs,hgs,queryCount_reflectionCompile _,by simpa only [gateCount_reflectionCompile] using hlen,?_⟩
  intro s a
  let clean := fun x : ZMod q => booleanDAGInput w (Native.addWork w) w
    (cyclicResidueBits w x) (fun _ => false)
  change Run 1 (reflectionCompile gs) (Ket (wireContextExtend e s (clean a))) =
    Ket (wireContextExtend e s (clean (if s k then a+t else a)))
  rw [← wire_context_ket, hr]
  cases s k
  · simp only [Bool.false_eq_true, ite_false, wire_context_ket]
  · simp only [ite_true]
    rw [cyclic_native_shift_word_on_ket h t a, wire_context_ket]

/-- The logical shift matrix used by the source phase reader raises
to the same added residue as the native word. -/
theorem cyclic_source_shift_power_on_ket {q : ℕ} [NeZero q] (p : ℕ) (a : ZMod q) :
    (permMatrix (Equiv.addRight (1 : ZMod q)))^p *ᵥ Ket a =
      Ket (a+(p : ZMod q)) := by
  have hstep (b : ZMod q) :
      permMatrix (Equiv.addRight (1 : ZMod q)) *ᵥ Ket b = Ket (b+1) := by
    funext i
    change ApplyGate (permMatrix (Equiv.addRight (1 : ZMod q))) (Ket b) i = _
    rw [applyGate_eq_mulVec_ket]
    rfl
  induction p generalizing a with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hstep, ih, Nat.cast_succ]
    congr 1
    ac_rfl

/-- A single actual controlled word acts coherently on both source
control branches, with arbitrary data amplitudes in each branch. -/
theorem cyclic_controlled_power_coherent {q w N : ℕ} [NeZero q] (h : q < 2^w)
    (p : ℕ) (e : Fin (w+Native.addWork w+w) ↪ Fin N) (k : Fin N) (hk : ∀ j, e j ≠ k) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧ QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ 2304*(1200*w^2+3845*w+1980) ∧
      ∀ (s : Bool → Reg N) (v : Bool → QState (ZMod q)), (∀ b, s b k = b) →
        let clean := fun a : ZMod q => booleanDAGInput w (Native.addWork w) w
          (cyclicResidueBits w a) (fun _ => false)
        Run 1 (reflectionCompile gs)
          (∑ b : Bool, ∑ a, v b a • Ket (wireContextExtend e (s b) (clean a))) =
          ∑ b : Bool, ∑ a,
            v b a • Ket (wireContextExtend e (s b) (clean (if b then a+(p : ZMod q) else a))) := by
  obtain ⟨gs,hgs,hq,hc,hr⟩ := cyclic_controlled_shift_word h (p : ZMod q) e k hk
  refine ⟨gs,hgs,hq,hc,?_⟩
  intro s v hs
  dsimp only
  simp only [run_reflectionCompile_sum, run_reflectionCompile_smul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [hr, hs]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
