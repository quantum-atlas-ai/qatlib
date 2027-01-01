/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Cutoff

@[expose] public section

/-!
# Streaming the retained paths into a dense moment matrix

The same packed-history enumerator as in Appendix A.4 feeds a
matrix accumulator. At each pass the powered input matrix is
shared among all visits. Two cost conventions distinguish an
integer power supplied as a single scalar primitive from binary
exponentiation by individual multiplications.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Growing

open Definitions Message.Loops
variable {p t : ℕ} (binary : Bool) (k : ℕ)

/-- Integer powering of a scalar, with a choice of operation units. -/
def raiseEntry (z : ℂ) : ℂ × ℕ :=
  if binary then power z (digits k) k else (z^k,1)

/-- Work of one integer power. -/
def powerCharge := if binary then 2 * digits k else 1

/-- The operation model only changes the cost. -/
theorem raiseEntry_spec (z : ℂ) : raiseEntry binary k z = (z^k,powerCharge binary k) := by
  cases binary <;> simp [raiseEntry,powerCharge,
    power_spec _ (show k < 2^digits k from Nat.lt_pow_succ_log_self (by decide) _)]

/-- Compute every entrywise power once, before the path scan. -/
def raiseTable (M : Square p) : Square p × ℕ :=
  ((fun i j => (raiseEntry binary k (M i j)).1),
    ∑ i, ∑ j, ((raiseEntry binary k (M i j)).2 + 1))

/-- Numerical work including the writes of the powered table. -/
theorem raiseTable_spec (M : Square p) :
    raiseTable binary k M = ((fun i j => M i j ^ k),(2*p+1)^2 * (powerCharge binary k+1)) := by
  simp only [raiseTable,raiseEntry_spec,Finset.sum_const,Finset.card_univ,
    Message.Pos,Fintype.card_fin,smul_eq_mul,pow_two,mul_assoc]

variable (β γ : Fin p → ℝ)

/-- Visit one set of paths, retaining only the accumulator. -/
def gather (t : ℕ) (u : Bits p → ℂ × ℕ) : Square p × ℕ :=
  Message.stream p t (fun a x => x + denseEntry β u a) 0

/-- The result is the truncated moment, for any uniformly charged
calculation correct on the retained levels. -/
theorem gather_spec (ht : t ≤ p) (u : Bits p → ℂ × ℕ) (v : Bits p → ℂ)
    (c : ℕ) (h : ∀ a, T a ≤ t → u a = (v a,c)) :
    gather β t u = (moment β (trim t v),(Message.histories p t).card * denseCells p c) := by
  have he (a : Bits p) (ha : a ∈ Message.histories p t) :
      denseEntry β u a = (outer (f β a * v a) a,denseCells p c) := by
    rw [denseEntry,h a (Finset.mem_filter.mp ha).2,factor_spec]
    rfl
  rw [gather,Message.stream_sum ht _ (denseEntry β u) (fun _ _ => rfl),zero_add,
    Finset.sum_congr rfl he]
  refine Prod.ext ?_ ?_
  · funext j l
    simp only [Prod.fst_sum,Finset.sum_apply,outer,Message.zz]
    simp only [moment,trim,Message.histories,
      Finset.sum_filter,mul_ite,ite_mul,mul_zero,zero_mul]
  · simp only [Prod.snd_sum,Finset.sum_const,smul_eq_mul]

/-- Initialize the first accumulator with the symmetric paths. -/
theorem initial : gather β 0 (fun _ => (1,0)) =
    (prefixMatrix k β γ 0,(Message.histories p 0).card * denseCells p 0) :=
  gather_spec β (Nat.zero_le _) _ _ _ (fun _ _ => rfl)

/-- One larger cutoff, using the powered previous accumulator. -/
def advance (t : ℕ) (M : Square p) :=
  let P := raiseTable binary k M
  let z := gather β (t+1) (denseExp γ P.1)
  (z.1,P.2+z.2)

/-- Exact scalar-cell count for a single pass. -/
def stepWork (p t : ℕ) :=
  (2*p+1)^2 * (powerCharge binary k+1) +
    (Message.histories p (t+1)).card * denseCells p (expCost p)

/-- Only levels through t+1 are visited. The previous accumulator
need not be a full untruncated matrix. -/
theorem advance_spec [NeZero k] (ht : t < p) :
    advance binary k β γ t (prefixMatrix k β γ t) =
      (prefixMatrix k β γ (t+1),stepWork binary k p t) := by
  let M := prefixMatrix k β γ t
  let P : Square p := fun i j => M i j ^ k
  have h (a : Bits p) (ha : T a ≤ t+1) :
      denseExp γ P a = (limiting k β γ (t+1) a,expCost p) := by
    rw [denseExp_spec,← prefix_update k β γ ha]
    rfl
  have he := gather_spec β ht _ _ _ h
  unfold P M at he
  simp only [advance,raiseTable_spec]
  rw [he]
  rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Growing
