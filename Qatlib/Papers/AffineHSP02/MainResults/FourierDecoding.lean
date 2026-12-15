/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AffineHSP02.MainResults.FourierReadout
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.VariationDecode

@[expose] public section

/-!
# Decoding the repaired affine Fourier readout

The repaired two-quadrature record for [MooreEtAl2002], Theorem 3,
admits maximum likelihood decoding with logarithmically many trials.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AffineHSP02.MainResults

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence

/-- The repaired family of affine Fourier-readout laws, indexed by the
canonical representatives of all conjugating parameters. -/
noncomputable def affineCandidateLaw (q : ℕ) (hq : 0 < q) (b : Fin (q+1)) :
    FinDist (Option (Fin q × (Bool × Bool))) :=
  fullFourierReadout q hq b.val

/-- Maximum likelihood on the repaired Fourier records has error at most
`1/3` with `32 log(3p)` independent trials. Uninformative outcomes count as
trials in this bound. -/
theorem affine_readout_log_trials {q n : ℕ} (hq : 0 < q) (hp : Nat.Prime (q+1))
    (t : Fin (q+1)) (hn : 32 * Real.log (3 * ((q+1 : ℕ) : ℝ)) ≤ (n : ℝ)) :
    (affineCandidateLaw q hq t).probEvent
      (fun w : Fin n → Option (Fin q × (Bool × Bool)) =>
        FiniteMaximumLikelihood.decode (affineCandidateLaw q hq) w ≠ t) ≤ 1/3 := by
  have hpair (c : Fin (q+1)) (hc : c ≠ t) :
      (1/4 : ℝ) ≤ tv (affineCandidateLaw q hq t) (affineCandidateLaw q hq c) :=
    full_fourier_readout_separation q hq hp t.val c.val
      (canonical_parameters_distinct t c (Ne.symm hc))
  have hraw := likelihood_error_le_of_tv (n := n) (affineCandidateLaw q hq)
    t (1/4) (by norm_num) (by norm_num) hpair
  have hstep : (31/32 : ℝ) ≤ Real.exp (-(1/32 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1/32 : ℝ))]
  have hExp : - (n : ℝ) / 32 ≤ -Real.log (3 * ((q+1 : ℕ) : ℝ)) := by linarith
  have hpos : 0 < (3 : ℝ) * ((q+1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ ((q+1 : ℕ) : ℝ) * (31/32)^n := by norm_num at hraw ⊢; exact hraw
    _ ≤ ((q+1 : ℕ) : ℝ) * (Real.exp (-(1/32 : ℝ)))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hstep n) (by positivity)
    _ = ((q+1 : ℕ) : ℝ) * Real.exp (-(n : ℝ)/32) := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    _ ≤ ((q+1 : ℕ) : ℝ) * Real.exp (- Real.log (3 * ((q+1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log hpos]
      field_simp

end Qatlib.Papers.AffineHSP02.MainResults
