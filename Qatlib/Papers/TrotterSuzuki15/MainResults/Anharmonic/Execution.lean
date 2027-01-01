/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Hamiltonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact list, pulse count and low-state error on ordinary L²
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


/-- The actual recursive product on the ordinary L² space.
The order index is p=k+1. The state and its energy cutoff
play no role in constructing or applying this word. -/
def word (q k r : ℕ) (t : ℝ) := steps (pulses q) k r t

/-- The uncompressed charge counts every factor, even at
a boundary between two successive blocks. -/
theorem word_length (q k r : ℕ) (t : ℝ) :
    (word q k r t).length = r*(4*5^k) := by
  rw [word,steps,List.length_map,execution_length]
  rfl

/-- Each pulse is a signed real-time exponential of an original
summand. The generator determines the group uniquely on L². -/
theorem word_allowed (q k r : ℕ) (t : ℝ) : ∀ G ∈ word q k r t, Allowed (generators q) G := by
  intro G hG
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hG
  obtain ⟨g,hm,a,_,V,⟨hu,_,rfl⟩,_⟩ := execution_times (pulses q) k r t F hF
  have ha : g.gen ∈ generators q := by
    rw [← pulse_generators]
    exact List.mem_map.mpr ⟨g,hm,rfl⟩
  have hV := realize_group hu
  refine ⟨g.gen,ha,a*(t/r),fun s => realize (V s),⟨hV,hV.continuous,rfl⟩,?_⟩
  intro W hw
  have hb : (fun s => retract (W s)) = V := hw.1.back.unique.trans hu.unique.symm
  funext s
  rw [← hb,realize_retract]

/-- Translating the single-block error into ordinary L²
preserves its exact norm, including the phase of the target. -/
theorem word_norm (q k : ℕ) (t : ℝ) (v : Wave 1) (G : Gate (Hilbert 1)) :
    ‖G (inclusion 1 v) - product (word q k 1 t) (inclusion 1 v)‖ =
      ‖retract G (v : Completion (Wave 1)) -
        product (execution (pulses q) k 1 t) (v : Completion (Wave 1))‖ := by
  conv_lhs => rw [word,steps,realize_product,← realize_retract G,on_domain,on_domain,
    ← map_sub,LinearIsometryEquiv.norm_map]

/-- Local estimate for every realization of the sum and every
low superposition within the chosen scale. The constant may
depend on q and k but is independent of the physical input,
the scale, the duration and the choice of target realization. -/
theorem word_local (hq : 2 ≤ q) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, Short q s t →
      ∀ m : ℕ, (m:ℝ) ≤ s^4 → ∀ v : Wave 1, Low position momentum m v → ‖v‖ ≤ 1 →
      ∀ U, Solves (generators q).sum U →
        ‖U t (inclusion 1 v) - product (word q k 1 t) (inclusion 1 v)‖ ≤
          C*t^(2*(k+1)+1)*s^(2*q+2*(k+1)*(q-2)) := by
  have hc := canonical 1
  have hr : Relation (position (0:Fin 1)) (momentum 0) := by
    unfold Relation
    rw [hc.xp,ite_eq_left rfl]
  obtain ⟨C,hC,hb⟩ := (level_control hc 0 hq).segment hr hq (pulses q) (pulse_directions q) k
  refine ⟨C,hC,fun s hs t ht m hm v hl hv U hu => ?_⟩
  rw [word_norm]
  rw [← pulse_generators] at hu
  exact hb s hs t ht v ⟨m,hm,hl,hv⟩ _ hu.back

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
