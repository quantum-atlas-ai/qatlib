/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Equivalence

@[expose] public section

/-!
# Representation of the specified polynomials by matrices with both prescribed endpoints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}

open Qatlib.Papers.OrderedSearch06.SdpForm
open scoped ComplexOrder

variable {k : ℕ} [NeZero n] {q : ℕ → ℤ → ℂ}

/-- A solution of (20)–(23) admits a real symmetric matrix at every
time, keeping its actual polynomial fixed and retaining both endpoints. -/
theorem Printed.matrices (h : Printed n k q) :
    ∃ A : ℕ → Matrix (Fin n) (Fin n) ℂ, SolvesPaperSDP n k A ∧
      ∀ t ≤ k, ∀ i : ℤ, i.natAbs < n → genTrace (A t) i = q t i := by
  obtain ⟨B,hB⟩ := (printed_iff_sdp n k).mp ⟨q,h⟩
  have hw (t : ℕ) :
      ∃ C : Matrix (Fin n) (Fin n) ℂ, C.PosSemidef ∧ IsRealSymmetric C ∧
        (t = 0 ∨ t = k → C = B t) ∧
        (t ≤ k → ∀ i : ℤ, i.natAbs < n → genTrace C i = q t i) := by
    by_cases he : t = 0 ∨ t = k
    · refine ⟨B t,hB.1 t,hB.2.1 t,fun _ => rfl,?_⟩
      intro _ i hi
      obtain ⟨hl,hr⟩ := h.endpoints (NeZero.pos n) i hi
      rcases he with rfl | rfl
      · exact (initial_coeff hB i).trans hl.symm
      · exact (final_coeff hB i).trans hr.symm
    by_cases ht : t ≤ k
    · obtain ⟨M,hm,hc⟩ := (gram_iff n (q t)).mp (h.positive t ht)
      obtain ⟨hp,hs,hg⟩ := average hm hc
        (fun z hz => h.symmetric t ht z (by intro e; simp [e] at hz))
      exact ⟨_,hp,hs,fun e => (he e).elim,fun _ => hg⟩
    exact ⟨B t,hB.1 t,hB.2.1 t,fun _ => rfl,fun e => (ht e).elim⟩
  choose A hp hs he hg using hw
  have tr (t : ℕ) (ht : t ∈ Finset.Icc 0 k) : (A t).trace = 1 := by
    have hu := (Finset.mem_Icc.mp ht).2
    rw [← genTrace_zero,hg t hu 0 (by simpa using NeZero.pos n),h.zero (NeZero.pos n) hu]
  refine ⟨A,⟨hp,hs,?_,tr,?_,?_⟩,hg⟩
  · rw [he 0 (Or.inl rfl)]
    exact hB.2.2.1
  · exact (he k (Or.inr rfl)).trans hB.2.2.2.2.1
  · intro t ht i hi
    have hu := (Finset.mem_Icc.mp ht).2
    have hh : ∀ z : ℂ, z ^ n = (-1 : ℂ)^t →
        matrixLaurent (A t) z = matrixLaurent (A (t-1)) z := by
      intro z hz
      rw [← eval_gram (hg t hu),← eval_gram (hg (t-1) (by omega)),h.matching t ht z hz]
    have hm := ((matrixLaurent_root_matching_iff (NeZero.pos n) t _ _).mp hh).2
    simp only [Finset.mem_Ioo] at hi
    have hi' : (i.toNat : ℤ) = i := by omega
    simpa only [hi'] using hm i.toNat (by omega) (by omega)

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
