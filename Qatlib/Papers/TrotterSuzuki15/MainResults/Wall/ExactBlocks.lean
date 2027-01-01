/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Execution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact second-order action propagates through the whole recursive list
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow UniformSpace
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {A B X : Flow D} {r : ℕ}

/-- Scaling each pulse in a list has the same action as scaling
the common block time. -/
theorem rescale (xs : List (Flow D)) (a t : ℝ) (v : D) :
    run (xs.map (Flow.scale a)) t v = run xs (a*t) v := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,run,LinearIsometryEquiv.trans_apply,ih]
    rfl

/-- If the symmetric second-order word is exact for a pair of
groups, every higher recursive Suzuki block is exact as well. -/
theorem exact_block (h : ∀ t v, A.act (t/2) (B.act t (A.act (t/2) v)) = X.act t v)
    (k : ℕ) (t : ℝ) (v : D) : run (block [A,B] k) t v = X.act t v := by
  induction k generalizing t v with
  | zero =>
    change A.act (1/2*t) (B.act (1/2*t) (B.act (1/2*t) (A.act (1/2*t) v))) = _
    rw [← B.add,show (1:ℝ)/2*t+1/2*t=t by ring,show (1:ℝ)/2*t=t/2 by ring,h]
  | succ k ih =>
    simp only [block,run_append,rescale,ih,← X.add]
    congr 2
    ring

/-- Repeating an exact block at a common duration adds its
evolution times. -/
theorem exact_repeat (h : ∀ t v, A.act (t/2) (B.act t (A.act (t/2) v)) = X.act t v)
    (k r : ℕ) (t : ℝ) (v : D) :
    run (repeatBlock (block [A,B] k) r) t v = X.act (r*t) v := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_mul,X.zero]
    rfl
  | succ r ih =>
    rw [repeat_succ,run_append,ih,exact_block h,← X.add,Nat.cast_succ,add_mul,one_mul,
      add_comm t]

/-- The actual segmented list has the source charge and equals
the exact ambient target at every signed time. No approximation
or projection appears between the segments. -/
theorem exact_execution (h : ∀ t v, A.act (t/2) (B.act t (A.act (t/2) v)) = X.act t v)
    (k : ℕ) (hr : 0 < r) (t : ℝ) :
    (execution [A,B] k r t).length = r*(4*5^k) ∧
    product (execution [A,B] k r t) = extend (X.act t) := by
  refine ⟨execution_length _ _ _ _,?_⟩
  apply LinearIsometryEquiv.ext
  intro z
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (product _).continuous (extend _).continuous
  | ih v =>
    rw [execution,product_coe,exact_repeat h,show (r:ℝ)*(t/r)=t by field_simp,extend_coe]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
