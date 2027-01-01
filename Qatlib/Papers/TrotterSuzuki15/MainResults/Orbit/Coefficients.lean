/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single constant for both graph components

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

omit [Fintype J] in
/-- Left multiplication preserves membership in the corresponding
real span. -/
theorem hull_left (A : Operator D) (hb : B ∈ hull H) :
    A * B ∈ hull (fun i => A * H i) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact hull_mem _ i
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add Y Z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul c Y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy

/-- Closure under commutation with the target generator controls
both components by a common multiple of the input height. -/
theorem coefficient (he : ∀ i, ad X (H i) ∈ hull H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, gauge X (fun i => ad X (H i)) v ≤ K * gauge X H v := by
  classical
  choose c hc hc' using fun i => span_bound (he i)
  choose d hd hd' using fun i => span_bound (hull_left X (he i))
  let K := ∑ i, (c i + d i)
  have hk : 0 ≤ K := Finset.sum_nonneg fun i _ => add_nonneg (hc i) (hd i)
  have hu (i) : c i + d i ≤ K :=
    Finset.single_le_sum (fun j _ => add_nonneg (hc j) (hd j)) (Finset.mem_univ i)
  refine ⟨K,hk,fun v => (gauge_le (mul_nonneg hk (nonneg X H v))).mpr ⟨?_,?_⟩⟩
  · intro i
    exact (hc' i v).trans (mul_le_mul ((le_add_of_nonneg_right (hd i)).trans (hu i))
      (le_max_left _ _) (norm_nonneg _) hk)
  · intro i
    exact (hd' i v).trans (mul_le_mul ((le_add_of_nonneg_left (hc i)).trans (hu i))
      (le_max_right _ _) (norm_nonneg _) hk)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
