module

import Qatlib.Papers.OscDmrError14.MainResults.ModeGap

/-!
# Independent consumers of the finite normal-mode model
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.OscillatorGap

open Qatlib.Papers.OscDmrError14.MainResults.ModeGap

/-- The printed gap lies below every nonvacuum excitation in the stated dispersion model. -/
theorem printed_gap_is_too_small {sites : ℕ} {hbar : ℝ} (hs : 0 < sites) (hh : 0 < hbar)
    (occupation : Fin sites → ℕ) (hn : ∃ index, 0 < occupation index) :
    printedGap hbar sites < excitation hbar sites occupation :=
  lt_of_lt_of_le (printed_gap_strict hs hh) (excitation_lower_bound hh.le hn)

/-- A single first-mode quantum attains exactly twice the printed gap. -/
theorem corrected_gap_attained {sites : ℕ} (hs : 0 < sites) (hbar : ℝ) :
    ∃ occupation : Fin sites → ℕ,
      (∃ index, 0 < occupation index) ∧ excitation hbar sites occupation = 2 * printedGap hbar sites := by
  obtain ⟨occupation, hn, he⟩ := excitation_attains hs hbar
  exact ⟨occupation, hn, he.trans (gap_twice_printed hs hbar)⟩

/-- A single central site labels 512 basis triples at rank eight. -/
theorem one_centre_rank_eight : Fintype.card (Fin 8 × Fin 8 × Fin 8) = 512 :=
  printed_basis_sizes.1

end QatlibTests.OscillatorGap
