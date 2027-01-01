/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.VerifiedFraction
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.AverageLimit
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.PriceOrder
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ClassicalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical two-item test for every initial probability

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

/-- A preparable input on one data bit with prescribed error ε for the
test marking the value true. -/
def sample (ε : ℝ) := coin (1-ε)

/-- The preparation uses an ordinary real unitary on the data bit. -/
theorem prepare_sample (h : ε ∈ Set.Icc (0:ℝ) 1) :
    tilt (1-ε) ∈ unitaryGroup Bool ℂ ∧
    ApplyGate (tilt (1-ε)) (Ket false) = sample ε ∧ Normalized (sample ε) := by
  have hp : 1-ε ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  exact ⟨tilt_unitary hp,tilt_input _,coin_unit hp⟩

/-- Reading the data on this example realizes the requested error. -/
theorem sample_error (h : ε ∈ Set.Icc (0:ℝ) 1) : mass id false (sample ε) = ε := by
  rw [missed _ (prepare_sample h).2.2]
  have hm : mass id true (sample ε) = 1-ε := by
    rw [mass_sum,Fintype.sum_bool]
    simpa [sample] using active (sub_nonneg.mpr h.2)
  rw [hm,sub_sub_cancel]

/-- The biased formula is attained by actual two-item circuits. -/
theorem realized (h : ε ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) (q : ℕ) :
    experiment id r (tilt (1-ε)) false q false = ε * (1-2*r*(1-ε))^(2*q) := by
  obtain ⟨hu,he,hv⟩ := prepare_sample h
  rw [operational _ hu hr,he,biased _ hv hr,sample_error h]

/-- At ε=1/2, q=1 the terminal unverified answers account for five of the
seven successful eighths. -/
theorem one_query_split :
    let φ := joint (coin (1/2)) (sample (1/2))
    exits (select id) φ 1 = 1/4 ∧
    mass (readData id) true (live (select id) φ 1) = 5/8 := by
  have h : 1/2 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨hv,hg⟩ := successful_split id (prepare_sample h).2.2 0
  norm_num [certain,guessed,sample_error h] at hv hg
  exact ⟨hv,hg⟩

/-- A fully marked input and always-active coin stop with one call, for
every positive budget. The interior formula would predict a limiting 5/4. -/
theorem immediate (n : ℕ) :
    calls (select id) (joint (coin 1) (sample 0)) (n+1) = 1 := by
  have h : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hp := (prepare_sample h).2.2
  rw [tilted_calls _ hp ⟨by norm_num,le_rfl⟩,complement id hp,sample_error h]
  simp only [sub_zero,mul_one,all_marked]

/-- When ε=0 a single allowed query gives equal averages in Equation (9)
and the matched-budget classical sampling procedure. -/
theorem tie :
    calls (select id) (joint (coin (1/2)) (sample 0)) 1 =
      average (sample 0) 3 (paid id 2) := by
  have h : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hp := (prepare_sample h).2.2
  rw [classical_calls _ hp,balanced_calls _ hp 0,sample_error h]
  simp [balanced,series]

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
