/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Endpoints
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# From a prescribed SDP trajectory to matching query transitions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Trajectory

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n k : ℕ}

open Qatlib.Papers.OrderedSearch06.SdpForm

variable [NeZero n] {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

/-- Alternating diagonal constraints impose equality on the actual
transition grids, including at the first and last steps. -/
theorem grid (h : SolvesPaperSDP n k A) (t : ℕ) (ht : t ∈ Finset.Icc 1 k)
    (z : ℂ) (hz : z ^ n = (-1 : ℂ)^t) :
    matrixLaurent (A t) z = matrixLaurent (A (t-1)) z := by
  have hu := (Finset.mem_Icc.mp ht).2
  refine (matrixLaurent_root_matching_iff (NeZero.pos n) t _ _).mpr ⟨?_,?_⟩ z hz
  · exact (h.2.2.2.1 t (by simp [hu])).trans
      (h.2.2.2.1 (t-1) (by simp; omega)).symm
  · intro j hj hjn
    exact h.2.2.2.2.2 t ht j (by simp only [Finset.mem_Ioo]; omega)

omit [NeZero n] in
/-- Unit trace normalizes every factor representing the same diagonals. -/
theorem normalized_factor {v : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hc : ∀ i : ℤ, genTrace (gramOuter v) i = genTrace M i)
    (ht : M.trace = 1) : ∑ j, Complex.normSq (v j) = 1 := by
  have h := hc 0
  rw [genTrace_zero,genTrace_zero,gramOuter_trace,ht] at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using h)

omit [NeZero n] in
/-- The polynomial factor and the given matrix yield identical circle values. -/
theorem modulus {v : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hc : ∀ i : ℤ, genTrace (gramOuter v) i = genTrace M i)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ((‖tiPolyEval v z‖ ^ 2 : ℝ) : ℂ) = matrixLaurent M z := by
  unfold tiPolyEval
  rw [← matrixLaurent_outer_eq_abs_sq v hz]
  exact Finset.sum_congr rfl (fun i _ => by rw [hc i])

/-- The same representatives that give the intermediate states satisfy
the norm matching needed for the unitary transition gates. -/
theorem match_norm (h : SolvesPaperSDP n k A) {p : ℕ → Fin n → ℂ}
    (hc : ∀ t ≤ k, ∀ i : ℤ, genTrace (gramOuter (p t)) i = genTrace (A t) i)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 k) (z : ℂ) (hz : z ^ n = (-1 : ℂ)^t) :
    ‖tiPolyEval (p t) z‖ = ‖tiPolyEval (p (t-1)) z‖ := by
  have hu := (Finset.mem_Icc.mp ht).2
  have hn := norm_eq_one_of_twisted_root (NeZero.pos n) t hz
  have he := grid h t ht z hz
  rw [← modulus (hc t hu) hn, ← modulus (hc (t-1) (by omega)) hn] at he
  have he' := Complex.ofReal_injective he
  nlinarith only [he',norm_nonneg (tiPolyEval (p t) z),norm_nonneg (tiPolyEval (p (t-1)) z)]

end Qatlib.Papers.OrderedSearch06.MainResults.Trajectory
