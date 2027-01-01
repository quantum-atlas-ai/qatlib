/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.WrappedPlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit corrected segment count for the actual recursive list
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Trajectory

/-- Repetition of the same short step remains exact along the
trajectory. This uses no projection or per-step input reset. -/
theorem exact_repeats (ht : |t| ≤ width n/8) (k r : ℕ) :
    product ((List.replicate r (Fock.plan k t)).flatten.map instruction) (state n) =
      evolution (r*t) (state n) := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_mul,target_data.1.2.1]
    rfl
  | succ r ih =>
    rw [List.replicate_succ,List.flatten_cons,List.map_append,append_product,ih,
      exact_plan ht,Nat.cast_succ,add_mul,one_mul,add_comm t]

/-- The segmented library schedule, executed directly with
the chosen physical generators at an arbitrary signed time. -/
def circuit (k r : ℕ) (t : ℝ) := (Fock.schedule k t r).map instruction

/-- Every pulse in this exact ordered list is legal. -/
theorem circuit_legal (k r : ℕ) (t : ℝ) :
    ∀ G ∈ circuit k r t, Legal G := by
  intro G h
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  exact instruction_legal g

/-- The uncompressed length includes both central half steps
and every negative pulse in the recursion. -/
theorem circuit_length (k : ℕ) (hr : 0 < r) (t : ℝ) :
    (circuit k r t).length = r*(4*5^k) := by
  rw [circuit,List.length_map,Fock.schedule_length _ _ hr]
  rfl

/-- The same full circuit is exact on every selected input
whose phase width resolves the common time step. -/
theorem circuit_exact (k : ℕ) (hr : 0 < r) (ht : |t/r| ≤ width n/8) :
    product (circuit k r t) (state n) = evolution t (state n) := by
  rw [circuit,Fock.schedule,exact_repeats ht,show (r:ℝ)*(t/r)=t by field_simp]

/-- One explicit word resolves the first N channels at the
observation time. Its pulse count is independent of the size
of the support of any other channel. -/
def resolved (k N : ℕ) := circuit k (8*N^4) clock

/-- Every instruction in the proposed word uses one
of the two original physical summands. -/
theorem resolved_legal (k N : ℕ) : ∀ G ∈ resolved k N, Legal G := circuit_legal _ _ _

/-- Exact cost at every order, charged as the full ordered list. -/
theorem resolved_length (k : ℕ) (hm : 0 < m) :
    (resolved k m).length = 32*5^k*m^4 := by
  rw [resolved,circuit_length _ (by positivity)]
  ring

/-- Simultaneous exactness on all of the first m input states. -/
theorem resolved_exact (k : ℕ) (hn : n < m) :
    product (resolved k m) (state n) = evolution clock (state n) := by
  have hm : 0 < m := by omega
  refine circuit_exact k (by positivity) ?_
  have ht : 0 < clock := by linarith [clock_range.1]
  have hp := zero_lt_one.trans_le (resolution_ge n)
  have hh : resolution n ≤ (m:ℝ) := by
    unfold resolution
    exact_mod_cast (show n + 1 ≤ m by omega)
  push_cast
  rw [abs_of_pos (by positivity),width,spacing,div_le_div_iff₀ (by positivity) (by norm_num)]
  have hu := pow_le_pow_left₀ hp.le hh 4
  rw [one_div,le_inv_mul_iff₀ (by positivity)]
  linarith only [hu,mul_le_of_le_one_right (pow_nonneg hp.le 4) clock_range.2]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
