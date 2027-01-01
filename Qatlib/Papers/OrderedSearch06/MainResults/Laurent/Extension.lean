/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Printed

@[expose] public section

/-!
# From the printed pointwise conditions to the real integer coefficient program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}

open Qatlib.Papers.OrderedSearch06.SdpForm

variable {k : ℕ} {q : ℕ → ℤ → ℂ}

/-- The real parts of the polynomial data with the finite support enforced
explicitly. Times past the last query do not enter the algorithm. -/
def truncate (n k : ℕ) (q : ℕ → ℤ → ℂ) (t : ℕ) (j : ℤ) : ℝ :=
  if t ≤ k ∧ j.natAbs < n then (q t j).re else 0

/-- Truncation preserves the full Laurent function at every stage. -/
theorem Printed.truncate_eval (h : Printed n k q) {t : ℕ} (ht : t ≤ k) (z : ℂ) :
    paperLaurent n (fun j => (truncate n k q t j : ℂ)) z = paperLaurent n (q t) z := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hw : j.natAbs < n := by simp only [Finset.mem_Icc] at hj; omega
  change (truncate n k q t j : ℂ) * z^j = _
  rw [truncate,ite_eq_left ⟨ht,hw⟩,(h.entry ht j hw).2]

/-- The first and last Laurent identities determine every coefficient
in the printed window, including the zero-query case. -/
theorem Printed.endpoints (h : Printed n k q) (hn : 0 < n)
    (j : ℤ) (hj : j.natAbs < n) :
    q 0 j = paperHermite n j ∧ q k j = unitCoeffs j :=
  ⟨identify (n := n) _ _ (fun z _ => h.first z) j hj,
    identify (n := n) _ _ (fun z _ => (h.last z).trans (unit_eval hn z).symm) j hj⟩

/-- No extra reality, coefficient symmetry, or support condition is
required as input for the conversion to the finite SDP. -/
theorem Printed.integer (h : Printed n k q) (hn : 0 < n) : IntegerLaurentProgram n k := by
  refine ⟨truncate n k q,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t j
    simp only [truncate,Int.natAbs_neg]
    split
    next ht => rw [(h.entry ht.1 j ht.2).1]
    next => rfl
  · intro t j hj
    simp [truncate,not_lt.mpr hj]
  · intro j
    by_cases hj : j.natAbs < n
    · rw [truncate,ite_eq_left ⟨Nat.zero_le _,hj⟩,(h.endpoints hn j hj).1]
    · have he : ¬ |j| < (n : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hj
      simp [truncate,hj,paperHermite,he]
  · intro j
    by_cases hj : j.natAbs < n
    · rw [truncate,ite_eq_left ⟨le_rfl,hj⟩,(h.endpoints hn j hj).2,unitCoeffs]
      split <;> simp
    · have he : j ≠ 0 := by omega
      simp [truncate,hj,he]
  · intro t ht
    have hu := (Finset.mem_Icc.mp ht).2
    simp [truncate,hu,hn,h.zero hn hu]
  · intro t ht z hz
    have hu := (Finset.mem_Icc.mp ht).2
    rw [h.truncate_eval hu,h.truncate_eval (t := t-1) (by omega),h.matching t ht z hz]
  · intro t ht
    have hu := (Finset.mem_Icc.mp ht).2
    constructor
    · intro z hz
      rw [h.truncate_eval hu]
      exact (h.positive t hu).1 z hz
    · intro z hz
      rw [h.truncate_eval hu]
      exact (h.positive t hu).2 z hz

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
