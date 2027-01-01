/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.TableLines
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Small exact counts for two squares of order eight

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

/-- Explicit sum of eight terms for kernel reduction. -/
def sum8 (f : Fin 8 → ℕ) : ℕ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7))))))

/-- A subtype of eight labels has this ordinary integer count. -/
theorem count8 (p : Fin 8 → Prop) [DecidablePred p] :
    Nat.card {r // p r} = sum8 (fun r => if p r then 1 else 0) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

/-- Number of valid intercalate completions in a fixed cell. -/
def test8 (T : Table (Fin 8)) (a b : Fin 8) : ℕ :=
  sum8 fun r => if r ≠ a ∧ T.entry r (T.row a (T.entry r b)) = T.entry a b then 1 else 0

/-- A check on the explicit integer counts suffices for the cell scores. -/
theorem checked8 (T : Table (Fin 8)) (a b : Fin 8) :
    score (board T) (atCell T a b) = test8 T a b := by
  rw [table_score]
  unfold test
  exact count8 _

/-- Histogram of the reusable cell counts in any one line. -/
def freq8 (T : Table (Fin 8)) (s : Fin 8 → Fin 8 → ℕ)
    (i : Fin 3) (a : Fin 8) (d : ℕ) : ℕ :=
  sum8 fun z => if s (position T i a z).1 (position T i a z).2 = d then 1 else 0

/-- A lookup in the line histogram equals the finite sum used for
its certificate. -/
theorem checked_freq {T : Table (Fin 8)} {s : Fin 8 → Fin 8 → ℕ}
    (h : ∀ a b, test8 T a b = s a b)
    (i : Fin 3) (a : Fin 8) (d : ℕ) :
    hist (board T) i a d = freq8 T s i a d := by
  rw [table_hist (fun r c => (checked8 T r c).trans (h r c))]
  exact count8 _

/-- A constant score gives the same histogram along every line. -/
theorem constant_freq {T : Table (Fin 8)} (h : ∀ a b, test8 T a b = 7)
    (i : Fin 3) (a : Fin 8) (d : ℕ) :
    hist (board T) i a d = if d = 7 then 8 else 0 := by
  rw [checked_freq (s := fun _ _ => 7) h]
  by_cases hd : d = 7
  · subst d
    rfl
  · simp [freq8,sum8,hd,Ne.symm hd]

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
