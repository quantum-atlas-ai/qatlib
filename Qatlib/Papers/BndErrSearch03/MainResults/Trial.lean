/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.StoppingScale
public import Qatlib.Papers.BndErrSearch03.MainResults.FirstHit

@[expose] public section

/-!
# Verifying a measured candidate

In [HoyerMoscaDeWolf2003, p. 7] the index is measured, then checked
with fresh calls. Deferring this measurement yields the same mixture
over the candidate records. Precision depends only on the largest
round of the stage and will also control errors across stages.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

/-- At stage s, a fresh verification has error at most two to the minus (2s+20). -/
def precision (s : ℕ) : ℕ := 2 * s + 20

/-- Read the address regardless of the amplification flag and run a fresh
majority verification. A rejected candidate returns no address. -/
def trial (V : Verifier X I W) (i₀ : I) (s k : ℕ) : Experiment V (Option I) :=
  ((round V i₀ k).recheck Prod.fst (precision s)).map fun z =>
    if z.2 then some z.1.1 else none

/-- Each trial pays for both the search round and its final verification. -/
theorem trial_calls (V : Verifier X I W) (i₀ : I) (s k : ℕ) :
    (trial V i₀ s k).calls = (round V i₀ k).calls + samples (precision s) := rfl

/-- An accepted address satisfies b exactly when both the measured address
satisfies b and the fresh verification passes. -/
theorem trial_event (V : Verifier X I W) (i₀ : I) (s k : ℕ) (x : X) (b : I → Bool) :
    (trial V i₀ s k).prob x (returned b) =
    ((round V i₀ k).recheck Prod.fst (precision s)).prob x (fun z => b z.1.1 && z.2) := by
  rw [trial, Experiment.map_prob]
  congr 1
  funext z
  cases hz : z.2 <;> simp [returned]

/-- The Born law for a deferred verification is the mixture obtained by
first measuring the candidate record and then checking its address. -/
theorem trial_mixture (V : Verifier X I W) (i₀ : I) (s k : ℕ) (x : X) (b : I → Bool) :
    let P := round V i₀ k
    (trial V i₀ s k).prob x (returned b) =
      ∑ r : P.Record, (if b (P.read r).1 then ‖P.state x r‖ ^ 2 else 0) *
        V.accept x (P.read r).1 (precision s) := by
  rw [trial_event]
  exact (round V i₀ k).recheck_joint Prod.fst (precision s) x fun z => b z.1

variable (h : V.Reliable x f) (i₀ : I)
include h

/-- A trial can falsely accept with probability at most its verification error.
This needs no lower bound on the number of solutions. -/
theorem trial_wrong (s k : ℕ) :
    (trial V i₀ s k).wrong x f ≤ tolerance (precision s) := by
  let P := round V i₀ k
  unfold Experiment.wrong
  rw [trial_event]
  have hu := (P.recheck_bounds Prod.fst (precision s) x (fun z => !(f z.1)) (l := 0)
    (u := tolerance (precision s))
    (fun z hz => ⟨mass_nonneg _ _, h.accept_false (by simpa using hz : f z.1 = false) _⟩)).2
  exact hu.trans (mul_le_of_le_one_left (tolerance_bounds _).1 (P.le_one _ _))

/-- At the useful scale the verified candidate is marked with probability
at least one in 200. -/
theorem trial_success (s : ℕ) (ht : 0 < count f) :
    1 / 200 ≤ (trial V i₀ s (target (Fintype.card I) (count f))).prob x (returned f) := by
  let P := round V i₀ (target (Fintype.card I) (count f))
  rw [trial_event]
  have hl := (P.recheck_bounds Prod.fst (precision s) x (fun z => f z.1)
    (l := 1 - tolerance (precision s)) (u := 1)
    (fun z hz => ⟨h.accept_true hz _, mass_le_one (V.record_norm x z.1 _) _⟩)).1
  have he : tolerance (precision s) ≤ 1 / 5 := by
    rw [precision, tolerance, pow_add]
    linarith [show (1 / 2 : ℝ) ^ (2*s) ≤ 1 from (tolerance_bounds _).2]
  refine le_trans ?_ hl
  have hp : 1 / 160 ≤ P.prob x (fun z => f z.1) := target_success h i₀ ht
  nlinarith

/-- A verified trial at the useful scale misses with probability at most 199/200. -/
theorem trial_miss (s : ℕ) (ht : 0 < count f) :
    (trial V i₀ s (target (Fintype.card I) (count f))).miss x ≤ 199 / 200 := by
  let P := trial V i₀ s (target (Fintype.card I) (count f))
  have hw : 0 ≤ P.wrong x f := P.nonneg x (returned fun i => !(f i))
  linarith [P.partition x f, trial_success h i₀ s ht]

end Qatlib.Papers.BndErrSearch03.MainResults.Search
