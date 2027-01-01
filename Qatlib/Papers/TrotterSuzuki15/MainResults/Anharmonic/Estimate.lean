/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform estimates for the finite Taylor remainders
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}


/-- A norm bound uniform over all small durations and all
states in a scale-indexed class. The exponents j and d measure
order in time and growth in scale respectively. -/
def Estimate (E : ℝ → Set D) (q j d : ℕ) (F : ℝ → Operator D) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ u : ℝ, Short q s u →
    ∀ v ∈ E s, ‖F u v‖ ≤ C*u^j*s^d

variable {j d : ℕ} {F G : ℝ → Operator D}

/-- Pointwise replacement of equal operator curves. -/
theorem Estimate.congr (h : Estimate E q j d F) (he : ∀ u, F u = G u) :
    Estimate E q j d G := funext he ▸ h

/-- A zero remainder has any specified order and degree. -/
theorem Estimate.zero (h : ∀ u, F u = 0) : Estimate E q j d F :=
  ⟨0,le_rfl,fun s _ u _ v _ => by simp [h]⟩

/-- Errors of the same type can be added. -/
theorem Estimate.add (hf : Estimate E q j d F) (hg : Estimate E q j d G) :
    Estimate E q j d (fun u => F u + G u) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨K,hK,hg⟩ := hg
  refine ⟨C+K,by positivity,fun s hs u hu v hv => ?_⟩
  rw [LinearMap.add_apply,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf s hs u hu v hv) (hg s hs u hu v hv))

/-- Finite sums preserve the same time order and growth degree. -/
theorem Estimate.sum {ι : Type} (S : Finset ι) (f : ι → ℝ → Operator D)
    (h : ∀ i ∈ S, Estimate E q j d (f i)) :
    Estimate E q j d (fun u => ∑ i ∈ S, f i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact .zero (by simp)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun k hk => h _ (Finset.mem_insert_of_mem hk)))

/-- Multiplication by the indicated time power adds its order. -/
theorem Estimate.power (h : Estimate E q j d F) (k : ℕ) :
    Estimate E q (k+j) d (fun u => u^k • F u) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun s hs u hu v hv => ?_⟩
  have hu₀ := hu.1
  rw [LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),pow_add]
  exact (mul_le_mul_of_nonneg_left (h s hs u hu v hv)
    (pow_nonneg hu₀ k)).trans_eq (by ring)

/-- An outer conjugation displaces the input by the inverse
pulse and does not affect the measured norm. -/
theorem Estimate.outer (h : Estimate (displaced q E (g.scale (-1))) q j d F) :
    Estimate E q j d (fun u => conjugate g u (F u)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun s hs u hu v hv => ?_⟩
  rw [← displaced_norm]
  exact h s hs u hu _ ⟨v,hv,u,hu,by simp [Flow.scale]⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
