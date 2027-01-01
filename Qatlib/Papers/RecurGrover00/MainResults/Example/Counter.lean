/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.Error

@[expose] public section

/-!
# A measured integer-time obstruction to both linear remainder assertions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}
open Qatlib.Foundations.QueryWordCore.Circuit

/-- For any proposed constant, the two errors simultaneously exceed that
constant times w on an arbitrarily small legal weight. -/
theorem obstruction (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) :
    ∃ n : ℕ, 2 ≤ n ∧ 0 < chosen n ∧ chosen n < δ ∧
      C * chosen n < maximum (chosen n) - first (chosen n) ∧
      C * chosen n < maximum (chosen n) - second (chosen n) := by
  let ε := 1/(8*(C+1))
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨n,hn,hp,hu⟩ := arbitrarily_small
    (show 0 < min δ (min (1/64) (ε^2)) by positivity)
  obtain ⟨h₁,h₂⟩ := errors hp ((lt_min_iff.mp (lt_min_iff.mp hu).2).1.le)
  have hx : sqrt (chosen n) < ε :=
    (Real.sqrt_lt hp.le he.le).mpr (lt_min_iff.mp (lt_min_iff.mp hu).2).2
  have hz := (lt_div_iff₀ (by positivity : 0 < 8*(C+1))).mp hx
  have hs := mul_lt_mul_of_pos_left hz (Real.sqrt_pos.mpr hp)
  have hm := Real.sq_sqrt hp.le
  refine ⟨n,hn,hp,(lt_min_iff.mp hu).1,?_,?_⟩
  all_goals nlinarith only [h₁,h₂,hs,hm,congrArg (fun x : ℝ => C*x) hm,Real.sqrt_nonneg (chosen n)]

/-- The gap above is realized at the reported integer time of a circuit
with one marked and one unmarked address and exactly n marked phase calls.
It cannot be attributed to rounding or inaccessible real maxima. -/
theorem counterexample (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) :
    ∃ n : ℕ, 2 ≤ n ∧
      let w := chosen n
      0 < w ∧ w < δ ∧ mass (good (reference w)) = w ∧
      ∃ A B : Matrix Register Register ℂ, A ∈ Matrix.unitaryGroup _ ℂ ∧
        B ∈ Matrix.unitaryGroup _ ℂ ∧
        ApplyGate A (Ket (.inl ())) = reference w ∧ ApplyGate B (Ket (.inl ())) = input ∧
        let v := program B A (.inl ()) (pi/2) n
        let p := MeasureProb (Run (generalizedPhaseQuery (pi/2)) v (Ket (.inl ())))
          (generalizedMarkedEvent Unit Unit)
        QueryCount v = n ∧ p = maximum w ∧ C*w < p-first w ∧ C*w < p-second w := by
  obtain ⟨n,hn,hp,hu,h₁,h₂⟩ := obstruction C δ hc hd
  obtain ⟨A,B,hA,hB,h₃,h₄,hq,hp'⟩ :=
    word hp (chosen_bounds hn).2.1 n (quarter_time hn)
  exact ⟨n,hn,hp,hu,weight hp.le,A,B,hA,hB,h₃,h₄,hq,hp',by rwa [hp'],by rwa [hp']⟩

end Qatlib.Papers.RecurGrover00.MainResults.Example
