/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.WalkEvolution
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Gates

@[expose] public section

/-!
# Alternation of the two legal-state product formulas

The first segment uses negative cost times. Pair each such pulse with
the following walk, insert one zero walk at the junction, then wrap
all cost phases into the allowed interval without changing the operator.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LegalWalk

open Independent
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution (U)

variable {V : Type} [Fintype V] (G : SimpleGraph V)

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit (evolve)

/-- Realization by a legal walk program with n phases and n+1 walks. -/
def Realizes (n : ℕ) (W : EuclideanSpace ℂ (Legal G) →L[ℂ] EuclideanSpace ℂ (Legal G)) :=
  ∃ b : Fin (n+1) → ℝ, ∃ γ : Fin n → ℝ, op (program G n b γ) = W

variable {G} {n : ℕ} {W : EuclideanSpace ℂ (Legal G) →L[ℂ] EuclideanSpace ℂ (Legal G)}

/-- Append a cost phase and a walk to an already realized operator. -/
theorem Realizes.append (hw : Realizes G n W) (t r : ℝ) :
    Realizes G (n+1) (op (evolve r (mixer G)) * (op (evolve t (driver G)) * W)) := by
  obtain ⟨b,γ,rfl⟩ := hw
  refine ⟨Fin.snoc b r,Fin.snoc γ t,?_⟩
  rw [program]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,op,map_mul,mul_assoc]

/-- Every such realization can use the article's nonnegative phase interval. -/
theorem Realizes.constrained (hw : Realizes G n W) :
    ∃ b : Fin (n+1) → ℝ, ∃ γ : Fin n → ℝ,
      (∀ i, γ i ∈ Icc (0 : ℝ) (2*Real.pi)) ∧ op (program G n b γ) = W := by
  obtain ⟨b,γ,rfl⟩ := hw
  exact ⟨b,fun i => wrap (γ i),fun i => wrap_mem _,congrArg op (program_wrap G b γ)⟩

variable (G) (τ h : ℝ)

private theorem first_word (k : ℕ) :
    ∃ t W, Realizes G k W ∧
      pulses (op (-driver G)) (op (mixer G)) τ h (k+1) =
        op (evolve t (driver G)) * W := by
  induction k with
  | zero =>
    refine ⟨-(τ * (1 - (0:ℕ)*h) * h),op (evolve (τ*((0:ℕ)*h)*h) (mixer G)),
      ⟨fun _ => τ*((0:ℕ)*h)*h,fun _ => 0,rfl⟩,?_⟩
    rw [pulses,pulses,mul_one,split_op,evolve_neg]
    exact map_mul (toEuclideanCLM (𝕜 := ℂ) (n := Legal G)) _ _
  | succ k ih =>
    obtain ⟨t,Y,hw,he⟩ := ih
    refine ⟨-(τ * (1 - ((k+1 : ℕ):ℝ)*h) * h),_,
      hw.append t (τ*(((k+1:ℕ):ℝ)*h)*h),?_⟩
    rw [pulses,split_op,evolve_neg,he]
    simp only [op,map_mul,mul_assoc]

/-- The entire first block fits (41) with a zero walk after the last phase. -/
theorem first_program (k : ℕ) :
    Realizes G k (pulses (op (-driver G)) (op (mixer G)) τ h k) := by
  cases k with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,?_⟩
    rw [program,idle_gate,pulses]
    exact map_one (toEuclideanCLM (𝕜 := ℂ) (n := Legal G))
  | succ k =>
    obtain ⟨t,Y,hw,he⟩ := first_word G τ h k
    rw [he]
    simpa only [idle_gate,op,map_one,one_mul] using hw.append t 0

/-- Every pulse pair of the second segment already has the required order. -/
theorem second_program (hw : Realizes G n W) (k : ℕ) :
    Realizes G (n+k) (pulses (op (mixer G)) (op (driver G)) τ h k * W) := by
  induction k with
  | zero => simpa only [pulses,one_mul,Nat.add_zero] using hw
  | succ k ih =>
    rw [pulses,split_op]
    simpa only [op,map_mul,mul_assoc,Nat.add_assoc] using ih.append (τ*(k*h)*h) (τ*(1-k*h)*h)

end LegalWalk

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
