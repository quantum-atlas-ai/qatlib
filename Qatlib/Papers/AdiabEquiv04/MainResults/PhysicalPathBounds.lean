/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.BlockEncoding.Basic
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPropagation
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.FullClockNorm

@[expose] public section

/-!
# Full-space norm and time accounting for the physical history path

The physical path of [AharonovEtAl2007Adiabatic], Eq. (4), has operator norm
at most `n + 3L` uniformly over the interpolation. For Claim 3.9, wires
absent from every gate can be omitted, leaving at most `2L` wires. The
operator-norm time cost from Definition 2.2 is then at most `5LT` for
any given nonnegative duration `T`.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Concepts.BlockEncoding.Encoding (unitary_norm_le_one)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The before-step pattern has the changed clock bit at zero. -/
private theorem physical_before_bit {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L)
    (h : prevPattern n L hL l c) : c l = 0 := by
  unfold prevPattern at h
  split at h
  next h0 =>
    have he : (⟨0, by omega⟩ : Fin L) = l := Fin.ext h0.symm
    exact he ▸ h.1
  next =>
    split at h
    next hl =>
      have he : (⟨L - 1, by omega⟩ : Fin L) = l := Fin.ext hl.symm
      exact he ▸ h.2
    next => exact h.2.1

/-- The after-step pattern has the changed clock bit at one. -/
private theorem physical_after_bit {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L)
    (h : nextPattern n L hL l c) : c l = 1 := by
  unfold nextPattern at h
  split at h
  next h0 =>
    have he : (⟨0, by omega⟩ : Fin L) = l := Fin.ext h0.symm
    exact he ▸ h.1
  next =>
    split at h
    next hl =>
      have he : (⟨L - 1, by omega⟩ : Fin L) = l := Fin.ext hl.symm
      exact he ▸ h.2
    next => exact h.2.1

/-- The physical forward term factors through clock projections and a clock-bit flip. -/
private theorem physical_forward_factorization {n L : ℕ} (hL : 2 ≤ L) (l : Fin L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) :
    localClockPairOp l (nextPattern n L hL l) (prevPattern n L hL l) U =
      maskedClockFlip l (nextPattern n L hL l) (prevPattern n L hL l) U := by
  classical
  ext x y
  rw [masked_clock_flip_entry l _ _ U (physical_after_bit hL l) (physical_before_bit hL l)]
  simp only [localClockPairOp, ClockSpectatorsAgree, clockPairOp, ite_and]

/-- The original propagation block for any actual two-qubit gate has norm at most four. -/
theorem physical_propagation_norm_le {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (g : TwoQubitGate n) :
    ‖(sourceProp hL (gateMatrix g) l).mat‖ ≤ 4 := by
  have hU : ‖gateMatrix g‖ ≤ 1 := unitary_norm_le_one (gate_matrix_unitary g)
  change ‖basisProj (liftClock n L (prevPattern n L hL l)) +
    basisProj (liftClock n L (nextPattern n L hL l)) -
    localClockPairOp l (nextPattern n L hL l) (prevPattern n L hL l) (gateMatrix g) -
    (localClockPairOp l (nextPattern n L hL l) (prevPattern n L hL l) (gateMatrix g))ᴴ‖ ≤ 4
  rw [physical_forward_factorization hL l]
  exact clock_propagation_term_norm_le hL l (gateMatrix g) hU

/-- Claim 3.9's full-space spectral norm accounting, with a uniform explicit constant. -/
theorem physical_path_norm_le (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : ‖(sourcePath n L hL gates s).mat‖ ≤ (n : ℝ) + 3 * L := by
  exact full_clock_path_norm_from_terms n L hL (fun l => (sourceProp hL (gateMatrix (gates l)) l).mat)
    (fun l => physical_propagation_norm_le hL l (gates l)) s hs hs'

/-- The operator norm stays bounded by `n + 3L` after taking the supremum over the full path. -/
theorem physical_path_sup_norm_le (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n) :
    sSup ((fun s : ℝ => ‖(sourcePath n L hL gates s).mat‖) '' Set.Icc 0 1) ≤ (n : ℝ) + 3 * L := by
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  · rintro a ⟨s, ⟨hs, hs'⟩, rfl⟩
    exact physical_path_norm_le n L hL gates s hs hs'

/-- Definition 2.2's physical time cost is at most `5LT` when only active wires are counted. -/
theorem physical_path_cost_active (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n)
    (hused : ∀ q : Fin n, ∃ l : Fin L, (gates l).i = q ∨ (gates l).j = q)
    (T : ℝ) (hT : 0 ≤ T) :
    T * sSup ((fun s : ℝ => ‖(sourcePath n L hL gates s).mat‖) '' Set.Icc 0 1) ≤ 5 * L * T := by
  have hn : (n : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast active_wire_count_le gates hused
  have hd : (n : ℝ) + 3 * L ≤ 5 * (L : ℝ) := by linarith
  calc
    _ ≤ T * ((n : ℝ) + 3 * L) := mul_le_mul_of_nonneg_left (physical_path_sup_norm_le n L hL gates) hT
    _ ≤ T * (5 * (L : ℝ)) := mul_le_mul_of_nonneg_left hd hT
    _ = _ := by ring

end Qatlib.Papers.AdiabEquiv04.MainResults
