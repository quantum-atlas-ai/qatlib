/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Equivalence

@[expose] public section

/-!
# Separating real symmetry from nonnegativity in Section II C
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Finset
open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open scoped ComplexOrder

variable {n : ℕ}

/-- Reality of the coefficients and agreement at opposite modes on
the finite Laurent window used by the paper. -/
def realEven (n : ℕ) (q : ℤ → ℂ) : Prop :=
  ∀ i : ℤ, i.natAbs < n → q (-i) = q i ∧ (q i).im = 0

/-- The correct equivalence behind the sentence following (17).
Real and even coefficients give real, symmetric values. The sign
of the function is a further condition. -/
theorem reality_iff (q : ℤ → ℂ) :
    realEven n q ↔
    (∀ z : ℂ, ‖z‖ = 1 → (paperLaurent n q z).im = 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → paperLaurent n q z = paperLaurent n q z⁻¹) := by
  constructor
  · intro h
    have he (z : ℂ) : paperLaurent n (fun i => star (q (-i))) z = paperLaurent n q z := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hs,hr⟩ := h i (by have := mem_Icc.mp hi;omega)
      change star (q (-i)) * z ^ i = _
      rw [hs,Complex.star_def,Complex.conj_eq_iff_im.mpr hr]
    constructor
    · intro z hz
      exact Complex.conj_eq_iff_im.mp ((reflect q z hz).symm.trans (he z))
    · intro z _
      let r : ℤ → ℂ := fun i => if i.natAbs < n then q i else 0
      have hr : PaperSymmetric r := by
        intro i
        by_cases hi : i.natAbs < n
        · simp [r,hi,(h i hi).1]
        · simp [r,hi]
      have ht (w : ℂ) : paperLaurent n r w = paperLaurent n q w := by
        refine sum_congr rfl fun i hi => ?_
        simp only [r,ite_eq_left (show i.natAbs < n by have := mem_Icc.mp hi;omega)]
      rw [← ht z,← ht z⁻¹,invert hr]
  · rintro ⟨hr,hs⟩ i hi
    have he := even_coeff hs i hi
    exact ⟨he,Complex.conj_eq_iff_im.mp ((conjugacy hr i hi).symm.trans he)⟩

/-- The positive direction remains valid with the author's full hypotheses. -/
theorem necessary_real {q : ℤ → ℂ} (hn : PaperNonnegative n q)
    (hs : ∀ z : ℂ, ‖z‖ = 1 → paperLaurent n q z = paperLaurent n q z⁻¹) :
    realEven n q := (reality_iff q).mpr ⟨hn.1,hs⟩

/-- For a real symmetric sequence the missing condition is precisely
feasibility of the real symmetric positive Gram problem. -/
theorem positive_iff_real_gram {q : ℤ → ℂ} (hr : realEven n q) :
    PaperNonnegative n q ↔
      ∃ M : Matrix (Fin n) (Fin n) ℂ, M.PosSemidef ∧ IsRealSymmetric M ∧
        ∀ i : ℤ, i.natAbs < n → genTrace M i = q i := by
  constructor
  · intro hp
    obtain ⟨A,hA,hc⟩ := (gram_iff n q).mp hp
    exact ⟨_,average hA hc ((reality_iff q).mp hr).2⟩
  · rintro ⟨M,hM,_,he⟩
    exact (gram_iff n q).mpr ⟨M,hM,he⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
