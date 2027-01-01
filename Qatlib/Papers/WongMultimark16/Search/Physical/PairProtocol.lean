/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.EveryPlacement
public import Qatlib.Papers.WongMultimark16.Search.Physical.SwapFailure
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Which timing row succeeds for arbitrary varying two-mark instances

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n : ℕ} {u v w z : Vertex m} {F G : Finset (Vertex m)} {i j : Fin 5}

namespace Placement

open scoped Classical in
/-- The two schedules of Table 1. The proposition is prior information
about the marked configuration. Evaluating it from the unknown oracle is
not part of the continuous-time schedule. -/
def program (F : Finset (Vertex m)) (oneRow : Prop) :=
  if oneRow then twoPulses F 1 2 (3/m) (1/m)
  else twoPulses F 2 1 (2/m) (1/m)

/-- Uniform error for the two prescribed pulses. -/
def programError (m p k : ℕ) :=
  2*(firstError m p k (m*(firstCenter k/m)) + lastError m k (1/m))

/-- Both terms vanish for fixed counts. -/
theorem program_limit (p k : ℕ) :
    Tendsto (fun m => programError m p k) atTop (𝓝 0) := by
  have he := (((tuned_center (firstCenter k)).first_limit p).add
    ((tuned_center 1).final_limit k)).const_mul 2
  rw [zero_add,mul_zero] at he
  exact he

variable {f : (m : ℕ) → Finset (Vertex m)}

/-- The correct prior bit gives unit limiting success even if the orbit
and the timing row change with M. -/
theorem correct (hf : ∀ᶠ m in atTop, (f m).card = 2) :
    Tendsto (fun m => chance (f m) (program (f m) (single (f m)))) atTop (𝓝 1) := by
  have he := (program_limit 1 2).max (program_limit 2 1)
  rw [max_self] at he
  apply converges he
  filter_upwards [hf,eventually_ge_atTop 5,(tuned_center (firstCenter 2)).near (by decide),
    (tuned_center (firstCenter 1)).near (by decide)] with m h hm h₁ h₂
  have hp : 0 < m := by omega
  unfold program
  rcases layout h hm with ⟨hs,R,hr,hl⟩|⟨hs,R,hr,hl⟩
  · rw [ite_eq_left hs]
    apply le_max_of_le_left
    have ht := hl.two_pulses hp (by omega) (by decide) h₁ (1/m)
    rw [hr] at ht
    unfold programError
    rw [show firstCenter 2 = 3 by norm_num [firstCenter]] at ht ⊢
    exact ht
  · rw [ite_eq_right hs]
    apply le_max_of_le_right
    have ht := hl.two_pulses hp (by omega) (by decide) h₂ (1/m)
    rw [hr] at ht
    unfold programError
    rw [show firstCenter 1 = 2 by norm_num [firstCenter]] at ht ⊢
    exact ht

/-- Using the opposite bit sends the marked-event probability to zero. -/
theorem incorrect (hf : ∀ᶠ m in atTop, (f m).card = 2) :
    Tendsto (fun m => chance (f m) (program (f m) (¬single (f m)))) atTop (𝓝 0) := by
  have he := (swap_limit 1 2 2 1 2).max (swap_limit 2 1 1 2 3)
  rw [max_self] at he
  refine squeeze_zero' (.of_forall fun _ => by rw [chance_eq]; positivity) ?_ he
  filter_upwards [hf,eventually_ge_atTop 5] with m h hm
  have hp : 0 < m := by omega
  unfold program
  rcases layout h hm with ⟨hs,R,hr,hl⟩|⟨hs,R,hr,hl⟩
  · rw [ite_eq_right (not_not.mpr hs)]
    apply le_max_of_le_left
    have ht := hl.swapped hp (β := 2) (by norm_num [Near]) (by norm_num [firstCenter]) 2 1 (1/m)
    rw [hr] at ht
    exact ht
  · rw [ite_eq_left hs]
    apply le_max_of_le_right
    have ht := hl.swapped hp (β := 3) (by norm_num [Near]) (by norm_num [firstCenter]) 1 2 (1/m)
    rw [hr] at ht
    exact ht

end Placement

end Qatlib.Papers.WongMultimark16.Search.Physical
