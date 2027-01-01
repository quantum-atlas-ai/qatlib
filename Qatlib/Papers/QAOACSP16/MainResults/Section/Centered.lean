/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.FullScope
public import Qatlib.Papers.QAOACSP16.MainResults.Section.CountTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sign centered at the mean in equation (6.9)

The tie bits are explicit. They may be fixed or sampled before the
constraint tables. A separate comparison theorem identifies the case
where the centered sign coincides with a direct maximizing rule.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Centered

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy Dependence

/-- A sign with a specified fallback at zero. -/
def choose (b : Bool) (d : ℝ) : Bool :=
  if 0 < d then true else if d < 0 then false else b

/-- Either sign is admissible on a tie. -/
theorem at_zero (b : Bool) : choose b 0 = b := by simp [choose]

/-- Choosing a sign maximizes its product with the deviation. -/
theorem maximize (b : Bool) (d : ℝ) : sgn (choose b d) * d = |d| := by
  rcases lt_trichotomy d 0 with h|h|h
  · simp [choose,h,not_lt.mpr h.le,abs_of_neg h]
  · simp [h]
  · simp [choose,h,abs_of_pos h]

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (r x b : V → Bool)

/-- Mean derivative sum over the uniformly assigned fixed bits,
for the already realized predicate tables. -/
def threshold (j : V) (ω : Fin F.m → P) :=
  uniformExpect fun y => response F r y j ω

/-- Deviation of the derivative sum from its own mean. -/
def delta (j : V) (ω : Fin F.m → P) :=
  response F r x j ω - threshold F r j ω

/-- Simultaneous assignment with the printed threshold. -/
def output (ω : Fin F.m → P) (j : V) :=
  if r j then choose (b j) (delta F r x j ω) else x j

/-- Gain in count units, using the realized table means. -/
def gain (ω : Fin F.m → P) :=
  satValue (F.instance ω) (output F r x b ω) - mu (F.instance ω) * F.m

/-- The sign-dependent part of the active gain for a single group. -/
def term (j : V) (ω : Fin F.m → P) :=
  sgn (output F r x b ω j) * response F r x j ω

/-- Exact decomposition in (6.11), before dropping the bias term. -/
theorem equation611 (j : V) (ω : Fin F.m → P) :
    term F r x b j ω =
      |delta F r x j ω| + sgn (output F r x b ω j) * threshold F r j ω := by
  have he : sgn (output F r x b ω j) * delta F r x j ω = |delta F r x j ω| := by
    cases hr : r j
    · simp [delta,threshold,response,subtotal,Partition.empty F.scope j hr,uniformExpect_const]
    · rw [output,ite_eq_left hr,maximize]
  unfold term
  rw [← he,delta]
  ring

/-- A zero threshold and the true tie bit reproduce the direct
comparison bit for every realization. -/
theorem direct (ω : Fin F.m → P) (j : V) (hz : threshold F r j ω = 0) :
    output F r x (fun _ => true) ω j = Greedy.output F r x ω j := by
  rw [output,Greedy.output,delta,hz,sub_zero]
  rcases lt_trichotomy (response F r x j ω) 0 with h|h|h
  · simp [choose,h,not_lt.mpr h.le,not_le.mpr h]
  · simp [choose,h]
  · simp [choose,h,h.le]

/-- Every label ignored by the active groups is also absent from
their mean thresholds. -/
theorem unaffected (i : Fin F.m) (hi : ∀ j, i ∉ active F.scope r j) :
    uses (Finset.univ.erase i) (output F r x b) := by
  intro ω ψ h
  funext j
  have hr (y : V → Bool) : response F r y j ω = response F r y j ψ := by
    unfold response subtotal
    refine Finset.sum_congr rfl fun t ht => congrArg (gradient F j y t) (h t ?_)
    exact Finset.mem_erase.mpr ⟨fun e => hi j (e ▸ ht),Finset.mem_univ _⟩
  simp only [output,delta,threshold,hr]

end Qatlib.Papers.QAOACSP16.MainResults.Centered
