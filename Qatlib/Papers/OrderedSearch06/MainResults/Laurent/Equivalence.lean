/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Extension
public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Matching

@[expose] public section

/-!
# The complex polynomial program, angular normalization and prescribed SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}


open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.MainResults.Trajectory (grid)

variable {k : ℕ} [NeZero n] {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

omit [NeZero n] in
/-- The first diagonal data are the triangular Fejér coefficients. -/
theorem initial_coeff (h : SolvesPaperSDP n k A) (i : ℤ) :
    genTrace (A 0) i = paperHermite n i := by
  have he : A 0 = (n : ℂ)⁻¹ • Matrix.of (fun _ _ : Fin n => (1 : ℂ)) := by
    ext a b
    simpa using h.2.2.1 a b
  rw [he,genTrace_onesDiv,paperHermite]
  split_ifs <;> simp

/-- The final identity matrix divided by the dimension gives the constant one. -/
theorem final_coeff (h : SolvesPaperSDP n k A) (i : ℤ) :
    genTrace (A k) i = unitCoeffs i := by
  have he : A k = prescribedFinalGram n := h.2.2.2.2.1
  rw [he,terminal_gram_traces,firstIndexGram,genTrace_diagonal]
  simp [unitCoeffs]

/-- Taking every diagonal sum of the supplied solution gives the source
polynomials. The integral version of the normalization holds at both endpoints. -/
theorem of_solution (h : SolvesPaperSDP n k A) :
    Printed n k (fun t => genTrace (A t)) := by
  refine ⟨?_,?_,?_,grid h,?_,?_⟩
  · intro t _
    exact (gram_iff _ _).mpr ⟨A t,h.1 t,fun _ _ => rfl⟩
  · intro t _ z _
    exact invert (genTrace_neg_eq_of_transpose_eq _ (h.2.1 t).1) z
  · intro z
    rw [funext (initial_coeff h)]
  · intro z
    rw [funext (final_coeff h),unit_eval (NeZero.pos n)]
  · intro t ht
    rw [angular_mean (NeZero.pos n),genTrace_zero]
    exact h.2.2.2.1 t (Finset.mem_Icc.mpr ⟨Nat.zero_le _,ht⟩)

/-- The printed problem with the full integral in (23) is feasible
exactly when the SDP with both prescribed endpoint matrices is feasible. -/
theorem printed_iff_sdp (n k : ℕ) [NeZero n] :
    (∃ q, Printed n k q) ↔ PaperSDP n k := by
  constructor
  · rintro ⟨q,h⟩
    exact (paper_sdp_iff_integer_laurent n k).mpr (h.integer (NeZero.pos n))
  · rintro ⟨A,hA⟩
    exact ⟨_,of_solution hA⟩

/-- The library's complex Laurent program with its constant-coefficient
normalization is equivalent to the same prescribed SDP. -/
theorem program_iff_sdp (n k : ℕ) [NeZero n] :
    PaperPolynomialProgram n k ↔ PaperSDP n k := by
  constructor
  · rintro ⟨q,hp,hs,h₀,hm,hk,hu⟩
    refine (printed_iff_sdp n k).mp ⟨q,?_,?_,h₀,hm,hk,?_⟩
    · exact fun t ht => hp t (Finset.mem_Icc.mpr ⟨Nat.zero_le _,ht⟩)
    · exact fun t ht z _ => invert (hs t (Finset.mem_Icc.mpr ⟨Nat.zero_le _,ht⟩)) z
    · intro t ht
      rw [angular_mean (NeZero.pos n)]
      exact hu t (Finset.mem_Icc.mpr ⟨Nat.zero_le _,ht⟩)
  · rintro ⟨M,h⟩
    have hp := of_solution h
    exact ⟨_, fun t ht => hp.positive t (Finset.mem_Icc.mp ht).2,
      fun t _ => genTrace_neg_eq_of_transpose_eq _ (h.2.1 t).1,
      hp.first,hp.matching,hp.last,fun t ht => hp.zero (NeZero.pos n) (Finset.mem_Icc.mp ht).2⟩

/-- Characterization by the integral conditions for arbitrary positive
problem size, including the coincident-endpoint case of zero queries. -/
theorem invariant_iff_printed (n k : ℕ) [NeZero n] :
    PaperInvariantAlgorithm n k ↔ ∃ q, Printed n k q :=
  (invariant_algorithm_iff_paper_sdp n k).trans (printed_iff_sdp n k).symm

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
