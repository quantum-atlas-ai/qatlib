/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicNativeTrial
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CoherentTrialBank

@[expose] public section

/-!
# The native cyclic trial bank

[Kitaev1995], Sections 3.2 and 5, Equation (23). The entire
ordered source schedule runs on distinct record qubits on the
same physical register. In a Fourier eigenstate its fresh
record amplitudes agree with the source's dyadic trials.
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
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The basis context after writing one complete trial record on
its designated addresses. -/
def cyclicBankContext {T : Type} {N : ℕ} (r : T ↪ Fin N) (s : Reg N) (b : T → Bool) : Reg N :=
  Function.extend r b s

/-- Changing one logical bit changes just its designated physical address. -/
theorem cyclic_bank_context_update {T : Type} [DecidableEq T] {N : ℕ}
    (r : T ↪ Fin N) (s : Reg N) (b : T → Bool) (t : T) (v : Bool) :
    cyclicBankContext r s (Function.update b t v) =
      Function.update (cyclicBankContext r s b) (r t) v := by
  funext i
  by_cases h : ∃ j, r j = i
  · obtain ⟨j,rfl⟩ := h
    have h₁ := r.injective.extend_apply (Function.update b t v) s j
    have h₂ := r.injective.extend_apply b s j
    change cyclicBankContext r s _ (r j) = _
    rw [show cyclicBankContext r s (Function.update b t v) (r j) = _ from h₁]
    by_cases hj : j = t
    · subst j
      simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (fun he => hj (r.injective he))]
      exact h₂.symm
  · have hn : i ≠ r t := fun he => h ⟨t,he.symm⟩
    rw [Function.update_of_ne hn]
    exact (Function.extend_apply' _ _ i h).trans (Function.extend_apply' _ _ i h).symm

/-- The encoded source product state has clean modular work and
one separate state for every addressed record bit. -/
def cyclicNativeBankProduct {T : Type} [Fintype T] [DecidableEq T] {q w N : ℕ} [NeZero q]
    (e : Fin (w+Native.addWork w+w) ↪ Fin N) (r : T ↪ Fin N) (s : Reg N)
    (v : QState (ZMod q)) (states : T → QState Bool) : QState (Reg N) :=
  ∑ b : T → Bool, ∑ a, (v a*∏ t, states t (b t)) •
    Ket (wireContextExtend e (cyclicBankContext r s b) (cyclicCleanData w a))

/-- Splitting off the selected wire writes the whole state as a
coherent sum of single-trial fibers. -/
private theorem cyclic_native_bank_split {T : Type} [Fintype T] [DecidableEq T]
    {q w N : ℕ} [NeZero q] (e : Fin (w+Native.addWork w+w) ↪ Fin N)
    (r : T ↪ Fin N) (s : Reg N) (v : QState (ZMod q)) (st : T → QState Bool) (t : T) :
    cyclicNativeBankProduct e r s v st =
      ∑ b : ({j : T // j ≠ t} → Bool), (∏ j : {j : T // j ≠ t}, st j (b j)) •
        cyclicTrialEmbed e (r t)
          (cyclicBankContext r s ((Equiv.funSplitAt t Bool).symm (false,b))) v (st t) := by
  let E := Equiv.funSplitAt t Bool
  let F : (T → Bool) → QState (Reg N) := fun x =>
    ∑ a, (v a*∏ j, st j (x j)) • Ket (wireContextExtend e (cyclicBankContext r s x) (cyclicCleanData w a))
  change ∑ b, F b = _
  rw [← E.symm.sum_comp F,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  unfold cyclicTrialEmbed
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hx : E.symm (x,b) t = x := (congrArg Prod.fst (E.apply_symm_apply (x,b)))
  have hb (j : {j : T // j ≠ t}) : E.symm (x,b) j = b j := congrFun
    (congrArg Prod.snd (E.apply_symm_apply (x,b))) j
  have he : E.symm (x,b) = Function.update (E.symm (false,b)) t x := by
    apply E.injective
    rw [E.apply_symm_apply]
    apply Prod.ext
    · change x = Function.update (E.symm (false,b)) t x t
      simp
    · funext j
      change b j = Function.update (E.symm (false,b)) t x j
      rw [Function.update_of_ne j.2]
      exact (congrFun (congrArg Prod.snd (E.apply_symm_apply (false,b))) j).symm
  change (v a*∏ j, st j (E.symm (x,b) j)) • _ = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ t,hx]
  simp_rw [hb]
  rw [show cyclicBankContext r s (E.symm (x,b)) =
      Function.update (cyclicBankContext r s (E.symm (false,b))) (r t) x by
    rw [he,cyclic_bank_context_update], smul_smul]
  congr 1
  ring

/-- A single compiled trial has the prescribed effect on every
superposition of the other record qubits. -/
private theorem cyclic_native_bank_update {T : Type} [Fintype T] [DecidableEq T]
    {q w N : ℕ} [NeZero q] (e : Fin (w+Native.addWork w+w) ↪ Fin N)
    (r : T ↪ Fin N) (t : T) (word : List (ReflectionGate N)) (v : QState (ZMod q))
    (f : QState Bool)
    (hr : ∀ s : Reg N, Run 1 (reflectionCompile word) (cyclicTrialEmbed e (r t) s v (Ket false)) =
      cyclicTrialEmbed e (r t) s v f)
    (s : Reg N) (states : T → QState Bool) (hz : states t = Ket false) :
    Run 1 (reflectionCompile word) (cyclicNativeBankProduct e r s v states) =
      cyclicNativeBankProduct e r s v (Function.update states t f) := by
  rw [cyclic_native_bank_split e r s v states t,
    cyclic_native_bank_split e r s v (Function.update states t f) t]
  simp only [run_reflectionCompile_sum,run_reflectionCompile_smul,hz,hr,Function.update_self]
  apply Finset.sum_congr rfl
  intro b _
  have he : (∏ j : {j : T // j ≠ t}, Function.update states t f j (b j)) =
      ∏ j : {j : T // j ≠ t}, states j (b j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [Function.update_of_ne j.2]
  rw [he]

/-- The ordered native source trials have exactly the same coherent
fresh-record amplitudes as the logical dyadic schedule. Each trial
uses only gates of the source basis and makes no oracle call. -/
theorem cyclic_native_bank_word {q w N l s : ℕ} [NeZero q] (hq : q < 2^w)
    (e : Fin (w+Native.addWork w+w) ↪ Fin N)
    (r : TrialPosition l s ↪ Fin N) (hsep : ∀ i t, e i ≠ r t)
    (ts : List (TrialPosition l s)) (hts : ts.Nodup) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧
      gs.length ≤ ts.length*(2304*(1200*w^2+3845*w+1980)+3) ∧
      ∀ (ctx : Reg N) (v : QState (ZMod q)) (φ : ℝ),
        permMatrix (Equiv.addRight (1 : ZMod q)) *ᵥ v = eigenPhase φ • v →
        ∀ states : TrialPosition l s → QState Bool, (∀ t ∈ ts, states t = Ket false) →
        Run 1 (reflectionCompile gs) (cyclicNativeBankProduct e r ctx v states) =
          cyclicNativeBankProduct e r ctx v
            (fun t => if t ∈ ts then coherentTrialBitState φ t else states t) := by
  induction ts with
  | nil =>
    refine ⟨[],by intro g hg; exact (List.not_mem_nil hg).elim,by simp,?_⟩
    intro ctx v φ _ states _
    simp [reflectionCompile]
  | cons t ts ih =>
    obtain ⟨hnt,hnd⟩ := List.nodup_cons.mp hts
    obtain ⟨p,hp,hpl,hpr⟩ := cyclic_native_trial hq (2^t.1.val) e (r t) (fun i => hsep i t)
      (decide (s ≤ t.2.val))
    obtain ⟨gs,hgs,hgsl,hgsr⟩ := ih hnd
    refine ⟨p++gs,(reflectionLegal_append p gs).mpr ⟨hp,hgs⟩,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.add_mul,one_mul]
      omega
    · intro ctx v φ hφ states hz
      let θ := (2 : ℝ)^t.1.val*φ
      have heig : (permMatrix (Equiv.addRight (1 : ZMod q)))^(2^t.1.val) *ᵥ v =
          eigenPhase θ • v := by
        rw [pow_mul_eigenvector _ _ _ _ hφ, eigenPhase_pow]
        simp [θ]
      have hbit : cyclicNativeTrialBit (eigenPhase θ) (decide (s ≤ t.2.val)) =
          coherentTrialBitState φ t := by
        by_cases ht : t.2.val < s
        · simp [cyclic_native_trial_bit,coherentTrialBitState,runPhase,ht,Nat.not_le_of_lt ht,θ]
        · simp [cyclic_native_trial_bit,coherentTrialBitState,runPhase,ht,Nat.le_of_not_gt ht,i_mul_eigenPhase,θ]
      have hstep (ctx' : Reg N) :
          Run 1 (reflectionCompile p) (cyclicTrialEmbed e (r t) ctx' v (Ket false)) =
            cyclicTrialEmbed e (r t) ctx' v (coherentTrialBitState φ t) := by
        rw [hpr ctx' v (eigenPhase θ) heig,hbit]
      have hz' (j : TrialPosition l s) (hj : j ∈ ts) :
          Function.update states t (coherentTrialBitState φ t) j = Ket false := by
        have hne : j ≠ t := fun he => hnt (by subst j; exact hj)
        rw [Function.update_of_ne hne]
        exact hz j (List.mem_cons_of_mem _ hj)
      rw [reflectionCompile_append,run_append,
        cyclic_native_bank_update e r t p v (coherentTrialBitState φ t) hstep ctx states
          (hz t List.mem_cons_self),hgsr ctx v φ hφ _ hz']
      congr 1
      funext j
      by_cases he : j = t
      · subst j
        simp [hnt]
      · simp [he]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
