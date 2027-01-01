/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Reality
public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Mean
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The negative value at minus one in the discussion of (17)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Finset
open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open scoped ComplexOrder

variable {n : ℕ}

/-- The coefficients of the normalized Laurent polynomial 1 + z + z⁻¹. -/
def threeModes (i : ℤ) : ℂ := if i.natAbs < 2 then 1 else 0

/-- The example satisfies the global coefficient conditions, even when
one imposes support in the Laurent window and angular mean one. -/
theorem threeModes_coefficients :
    PaperSymmetric threeModes ∧ (∀ i, (threeModes i).im = 0) ∧
    (∀ i : ℤ, 2 ≤ i.natAbs → threeModes i = 0) ∧ angularMean 2 threeModes = 1 := by
  refine ⟨fun i => ?_,fun i => ?_,fun i hi => ?_,?_⟩
  · simp [threeModes]
  · unfold threeModes
    split <;> simp
  · simp [threeModes,not_lt.mpr hi]
  · rw [angular_mean (by decide)]
    simp [threeModes]

/-- The value at the real point -1 on the unit circle is strictly negative. -/
theorem threeModes_at_neg_one : paperLaurent 2 threeModes (-1) = -1 := by
  unfold paperLaurent
  rw [show Icc (-(↑(2 : ℕ) : ℤ) + 1) ((↑(2 : ℕ) : ℤ) - 1) = {-1,0,1} by decide]
  norm_num [threeModes]

/-- Even together with normalization and real symmetry on the circle,
the coefficient conditions in Section II C do not imply nonnegativity. -/
theorem threeModes_negative : ¬ PaperNonnegative 2 threeModes := by
  intro h
  have he := h.2 (-1) (by simp)
  rw [threeModes_at_neg_one] at he
  norm_num at he

/-- The failure is also detected by the exact semidefinite test of Section III. -/
theorem threeModes_no_gram :
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.PosSemidef ∧
        ∀ i : ℤ, i.natAbs < 2 → genTrace M i = threeModes i :=
  fun h => threeModes_negative ((gram_iff 2 threeModes).mpr h)

/-- Negation of the sufficient direction of the assertion after (17),
even after imposing the prescribed mean. -/
theorem normalized_refutation :
    ¬ ∀ q : ℤ → ℂ, PaperSymmetric q → (∀ i, (q i).im = 0) →
      (∀ i : ℤ, 2 ≤ i.natAbs → q i = 0) → angularMean 2 q = 1 → PaperNonnegative 2 q := by
  obtain ⟨hs,hr,hz,hm⟩ := threeModes_coefficients
  exact fun h => threeModes_negative (h threeModes hs hr hz hm)

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
