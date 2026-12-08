/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

/-!
# Combining native stages with different finite memories

Each program stage reads and updates its own part of the combined
finite memory. This preserves the individual transition counts.
-/

set_option autoImplicit false

open Turing
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Execute a native statement using a view of the larger memory. -/
def liftMemory {K L V U : Type} {Γ : K → Type} (read : U → V) (write : U → V → U) :
    TM2.Stmt Γ L V → TM2.Stmt Γ L U
  | push k f q => push k (fun u => f (read u)) (liftMemory read write q)
  | peek k f q => peek k (fun u c => write u (f (read u) c)) (liftMemory read write q)
  | pop k f q => pop k (fun u c => write u (f (read u) c)) (liftMemory read write q)
  | load f q => load (fun u => write u (f (read u))) (liftMemory read write q)
  | branch p yes no => branch (fun u => p (read u)) (liftMemory read write yes) (liftMemory read write no)
  | goto f => goto (fun u => f (read u))
  | halt => halt

/-- Only the memory field changes when lifting a configuration. -/
def liftMemCfg {K L V U : Type} {Γ : K → Type} (embed : V → U)
    (cfg : TM2.Cfg Γ L V) : TM2.Cfg Γ L U :=
  ⟨cfg.l, embed cfg.var, cfg.stk⟩

/-- An individual operation preserves the memory embedding. -/
private theorem lift_mem_aux {K L V U : Type} {Γ : K → Type} [DecidableEq K]
    (read : U → V) (write : U → V → U) (embed : V → U)
    (hr : ∀ v, read (embed v) = v) (hw : ∀ v v', write (embed v) v' = embed v')
    (q : TM2.Stmt Γ L V) (v : V) (tapes : (k : K) → List (Γ k)) :
    TM2.stepAux (liftMemory read write q) (embed v) tapes =
      liftMemCfg embed (TM2.stepAux q v tapes) := by
  induction q generalizing v tapes with
  | push k f q ih => simp only [liftMemory, TM2.stepAux, hr, ih]
  | peek k f q ih => simp only [liftMemory, TM2.stepAux, hr, hw, ih]
  | pop k f q ih => simp only [liftMemory, TM2.stepAux, hr, hw, ih]
  | load f q ih => simp only [liftMemory, TM2.stepAux, hr, hw, ih]
  | branch p yes no ihYes ihNo =>
    cases hp : p v <;> simp only [liftMemory, TM2.stepAux, hr, hp, Bool.cond_false,
      Bool.cond_true, ihYes, ihNo]
  | goto f => simp only [liftMemory, TM2.stepAux, hr, liftMemCfg]
  | halt => rfl

/-- One embedded transition agrees with the original program. -/
theorem lift_mem_step {K L V U : Type} {Γ : K → Type} [DecidableEq K]
    (read : U → V) (write : U → V → U) (embed : V → U)
    (hr : ∀ v, read (embed v) = v) (hw : ∀ v v', write (embed v) v' = embed v')
    (program : L → TM2.Stmt Γ L V) (a : TM2.Cfg Γ L V) :
    TM2.step (fun l => liftMemory read write (program l)) (liftMemCfg embed a) =
      (TM2.step program a).map (liftMemCfg embed) := by
  obtain ⟨l, v, tapes⟩ := a
  cases l with
  | none => rfl
  | some l =>
    change some (TM2.stepAux (liftMemory read write (program l)) (embed v) tapes) =
      some (liftMemCfg embed (TM2.stepAux (program l) v tapes))
    rw [lift_mem_aux read write embed hr hw]

/-- Lifting memory preserves an entire exact execution count. -/
theorem lift_mem_run {K L V U : Type} {Γ : K → Type} [DecidableEq K]
    (read : U → V) (write : U → V → U) (embed : V → U)
    (hr : ∀ v, read (embed v) = v) (hw : ∀ v v', write (embed v) v' = embed v')
    (program : L → TM2.Stmt Γ L V) (steps : ℕ) (a b : TM2.Cfg Γ L V)
    (h : (flip bind (TM2.step program))^[steps] (some a) = some b) :
    (flip bind (TM2.step (fun l => liftMemory read write (program l))))^[steps]
      (some (liftMemCfg embed a)) = some (liftMemCfg embed b) := by
  have lift_step (a : Option (TM2.Cfg Γ L V)) :
      (flip bind (TM2.step (fun l => liftMemory read write (program l)))) (a.map (liftMemCfg embed)) =
        ((flip bind (TM2.step program)) a).map (liftMemCfg embed) := by
    cases a with
    | none => rfl
    | some a => exact lift_mem_step read write embed hr hw program a
  have lift_iter (k : ℕ) (a : Option (TM2.Cfg Γ L V)) :
      (flip bind (TM2.step (fun l => liftMemory read write (program l))))^[k] (a.map (liftMemCfg embed)) =
        ((flip bind (TM2.step program))^[k] a).map (liftMemCfg embed) := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, lift_step, ih]
  have run := lift_iter steps (some a)
  rw [h] at run
  exact run

end Qatlib.Papers.AdiabEquiv04.MainResults
