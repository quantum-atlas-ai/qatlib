/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Recheck
public import Qatlib.Papers.BndErrSearch03.MainResults.AmplificationGate
public import Qatlib.Papers.BndErrSearch03.MainResults.Flag

@[expose] public section

/-!
# Amplification followed by majority filtering

This implements the order Eₖ Gₖ Aₖ on page 5 of
[HoyerMoscaDeWolf2003]. The fresh verifier work is kept on both
branches. Only an old positive flag can set the new qubit.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

namespace Experiment

variable (P : Experiment V (I × Bool))

/-- The next search circuit. The index k counts completed improvements, so
the input is the paper's A at round k+1 and the precision is k+6. -/
def advance (k : ℕ) : Experiment V (I × Bool) :=
  let B := (P.amplify Prod.snd).recheck Prod.fst (k + 6)
  (B.write (fun z => z.1.2 && z.2)).map (fun z => (z.1.1.1, z.2))

/-- Two forward uses and one reverse use of the previous circuit plus
the actual number of fresh checker invocations. -/
theorem advance_calls (k : ℕ) : (P.advance k).calls = 3 * P.calls + samples (k + 6) := rfl

/-- The probability of seeing both an index satisfying f and a positive flag. -/
def flagged (x : X) (f : I → Bool) : ℝ := P.prob x (fun z => f z.1 && z.2)

/-- True and false positive masses sum to the total positive-flag mass. -/
theorem split_flag (x : X) (f : I → Bool) :
    P.flagged x f + P.flagged x (fun i => !(f i)) = P.prob x Prod.snd :=
  mass_split (P.state x) (fun r => f (P.read r).1) (fun r => (P.read r).2)

/-- The measurement of the index can see every solution found with positive flag. -/
theorem flagged_le (x : X) (f : I → Bool) :
    P.flagged x f ≤ P.prob x (fun z => f z.1) :=
  P.mono x fun _ hz => (Bool.and_eq_true _ _).mp hz |>.1

/-- The explicit flag write and readout give exactly the probability of the
conjunction of the old event and a positive majority. -/
theorem advance_joint (x : X) (f : I → Bool) (k : ℕ) :
    (P.advance k).flagged x f =
      ((P.amplify Prod.snd).recheck Prod.fst (k + 6)).prob x
        (fun z => (f z.1.1 && z.1.2) && z.2) := by
  unfold flagged advance
  rw [map_prob, write_prob]
  simp only [Bool.and_assoc]

/-- For any set of addresses with acceptance rates in [l,u], its flagged
mass receives the exact squared amplification factor and a retention
factor between l and u. No common accuracy across addresses is needed. -/
theorem advance_bounds (x : X) (f : I → Bool) (k : ℕ) {l u : ℝ}
    (h : ∀ i, f i → l ≤ V.accept x i (k + 6) ∧ V.accept x i (k + 6) ≤ u) :
    let p := P.prob x Prod.snd
    (3 - 4 * p) ^ 2 * P.flagged x f * l ≤ (P.advance k).flagged x f ∧
    (P.advance k).flagged x f ≤ (3 - 4 * p) ^ 2 * P.flagged x f * u := by
  have ht := (P.amplify Prod.snd).recheck_bounds Prod.fst (k + 6) x
    (fun z => f z.1 && z.2) (l := l) (u := u)
    (fun z hz => h z.1 ((Bool.and_eq_true _ _).mp hz).1)
  rw [P.amplify_mass x Prod.snd _ (fun _ hz => ((Bool.and_eq_true _ _).mp hz).2)] at ht
  rw [P.advance_joint]
  exact ht

/-- The square of the amplification factor is bounded by nine, even when
the amplitude changes sign. -/
theorem gain_le (x : X) : (3 - 4 * P.prob x Prod.snd) ^ 2 ≤ 9 := by
  have hn := P.nonneg x Prod.snd
  have hl := P.le_one x Prod.snd
  nlinarith

end Experiment

end Qatlib.Papers.BndErrSearch03.MainResults.Search
