/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Preparation

@[expose] public section

/-!
# Nonidentical independent preparations in named slots
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles Realized pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals source bits)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)

variable {D N c d u v : ℕ} {K : Type}

namespace Law

variable [Fintype I] [DecidableEq I] {e : I ↪ Reg b} {z : I}

/-- Every slot has its own small dense unitary. -/
theorem slots (U : Fin n → Matrix I I ℂ) (hu : ∀ i, Compiles e (U i) g) :
    Compiles (Native.many e n) (Rejection.slots U) (n*g) := by
  induction n with
  | zero =>
    have h₀ : Rejection.slots U = 1 := by
      ext x y
      rw [Subsingleton.elim x y]
      simp [Rejection.slots]
    rw [h₀,zero_mul]
    exact Native.Compiles.identity _
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*g)]
    have h := ih (fun i => U i.succ) (fun i => hu i.succ)
    refine ((hu 0).tensor h).relabel (Fin.consEquiv (fun _ => I)) ?_ ?_
    · rintro ⟨i,x⟩
      exact Native.many_cons e i x
    · rintro ⟨i,x⟩ ⟨j,y⟩
      change Rejection.slots _ (Fin.cons i x) (Fin.cons j y) = _
      simp [Rejection.slots,Fin.prod_univ_succ]

theorem table {μ : Fin n → Law I} (h : ∀ i, Prepared (μ i) e z g) :
    Prepared (bundle μ) (Native.many e n) (fun _ => z) (n*g) := by
  choose U hu hc hm using h
  refine ⟨_,Rejection.slots_unitary U hu,slots U hc,fun i => ?_⟩
  simp only [Rejection.slots,norm_prod,←Finset.prod_pow,hm,bundle]

variable [Fintype J] [DecidableEq J]

theorem Prepared.rename {μ : Law I} (h : Prepared μ e z g)
    {ν : Law J} {f : J ↪ Reg b} (r : J ≃ I)
    (he : ∀ j, f j = e (r j)) (hm : ∀ j, ν.mass j = μ.mass (r j)) :
    Prepared ν f (r.symm z) g := by
  obtain ⟨U,hu,hc,ha⟩ := h
  let V : Matrix J J ℂ := fun i j => U (r i) (r j)
  refine ⟨V,?_,hc.relabel r.symm ?_ ?_,?_⟩
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change Vᴴ * V = 1
    ext i j
    have hi := congrArg (fun M : Matrix I I ℂ => M (r i) (r j))
      (show Uᴴ * U = 1 from hu.1)
    rw [Matrix.mul_apply,←r.sum_comp (fun k => Uᴴ (r i) k * U k (r j))] at hi
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    simpa only [Matrix.one_apply,Matrix.conjTranspose_apply,
      r.injective.eq_iff,V] using hi
  · intro i
    rw [he,r.apply_symm_apply]
  · intro i j
    simp [V]
  · intro j
    simp [V,hm,ha]

end Law

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
