/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Support

@[expose] public section

/-!
# Removing commuting terms from a Heisenberg step

Terms of the mixer commute with one another, as do terms of the
cost. In either exponential, remove those terms which commute with
the observable. This gives an exact operator equality on the whole
register, independently of the initial state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}
    {S T' : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}

/-- Pull a readout back through a gate or circuit. -/
def pull (U O : Matrix (V → Bool) (V → Bool) ℂ) := Uᴴ * O * U

theorem pull_mul (U W O : Matrix (V → Bool) (V → Bool) ℂ) :
    pull (U * W) O = pull W (pull U O) := by
  simp only [pull,conjTranspose_mul,Matrix.mul_assoc]

theorem pull_fixed (hu : A ∈ unitaryGroup (V → Bool) ℂ) (h : Commute B A) :
    pull A B = B := by
  rw [pull,Matrix.mul_assoc,h.eq,← Matrix.mul_assoc,show Aᴴ * A = 1 from hu.1,Matrix.one_mul]

theorem ActsOn.pull (ha : ActsOn S A) (hb : ActsOn S B) : ActsOn S (pull A B) :=
  (ha.adjoint.mul hb).mul ha

/-- Factor an evolution of a commuting pair. -/
theorem evolve_add (t : ℝ) (h : Commute A B) :
    evolve t (A+B) = evolve t A * evolve t B := by
  rw [evolve,smul_add,smul_add]
  exact Matrix.exp_add_of_commute _ _
    (((h.smul_left Complex.I).smul_right Complex.I).smul_left (-t) |>.smul_right (-t))

variable {I : Type} (F : I → Matrix (V → Bool) (V → Bool) ℂ)

theorem ActsOn.sum (s : Finset I) (h : ∀ i ∈ s, ActsOn S (F i)) :
    ActsOn S (∑ i ∈ s, F i) := by
  intro v hv
  exact ⟨Commute.sum_right _ _ _ (fun i hi => (h i hi v hv).1),
    Commute.sum_right _ _ _ (fun i hi => (h i hi v hv).2)⟩

/-- Terms away from the current support can be omitted from a
commuting sum. The discarded terms need not commute with later
observables at other stages of the computation. -/
theorem trim_evolution [DecidableEq I] (t : ℝ) {s r : Finset I} (h : r ⊆ s)
    (hh : ∀ i, (F i)ᴴ = F i) (hc : ∀ i j, Commute (F i) (F j))
    (ho : ∀ i ∈ s, i ∉ r → Commute A (F i)) :
    pull (evolve t (∑ i ∈ s, F i)) A = pull (evolve t (∑ i ∈ r, F i)) A := by
  have hm : Commute (∑ i ∈ s \ r, F i) (∑ i ∈ r, F i) := by
    apply Commute.sum_right
    intro j _
    exact (Commute.sum_right _ _ _ (fun i _ => hc j i)).symm
  have ha : Commute A (∑ i ∈ s \ r, F i) :=
    Commute.sum_right _ _ _ fun i hi => ho i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  have hu : (∑ i ∈ s \ r, F i)ᴴ = ∑ i ∈ s \ r, F i := by
    simp only [Matrix.conjTranspose_sum,hh]
  rw [← Finset.sum_sdiff h,evolve_add t hm,pull_mul,
    pull_fixed (evolve_unitary t hu) ((ha.smul_right Complex.I).smul_right (-t)).exp_right]

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
