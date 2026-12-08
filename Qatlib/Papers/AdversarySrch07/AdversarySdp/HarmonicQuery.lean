/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.HarmonicBound
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.ExactQueryLower

@[expose] public section

/-!
# Exact cyclic ordered search with the harmonic adversary

The Section 5.1 construction of [ChildsLee2008] gives a lower bound on the
number of bit queries in an exact circuit, uniformly in its finite workspace.
-/

set_option autoImplicit false

open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AdversarySrch07.MainResults (circleBit)

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (C : Circuit ((Fin (2 * n) × W) × Bool)) (ψ : QState ((Fin (2 * n) × W) × Bool))
  (readout : ((Fin (2 * n) × W) × Bool) → Option (Fin (2 * n)))

/-- Every exact native circuit identifying the cyclic input uses at least
the half-size harmonic number divided by π many bit queries. -/
theorem harmonic_le_native_queries (hn : 0 < n) (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hsuccess : ∀ x, MeasureProb
      (Run (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)) C ψ)
      (Finset.univ.filter (fun z => readout z = some x)) = 1) :
    (harmonic (n / 2) : ℝ) / Real.pi ≤ (QueryCount C : ℝ) := by
  have h := (harmonic_le_source_adversary hn).trans ((osp_adv_nonneg_le_osp_adv_neg n).trans
    (osp_adv_neg_le_twice_native_query_count hn C ψ readout hC hψ hsuccess))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- The same exact native circuit requires at least `(log n - log 2) / π` queries. -/
theorem log_le_native_queries (hn : 0 < n) (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hsuccess : ∀ x, MeasureProb
      (Run (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)) C ψ)
      (Finset.univ.filter (fun z => readout z = some x)) = 1) :
    (Real.log n - Real.log 2) / Real.pi ≤ (QueryCount C : ℝ) :=
  (div_le_div_of_nonneg_right (log_sub_le_half_harmonic hn) Real.pi_pos.le).trans
    (harmonic_le_native_queries C ψ readout hn hC hψ hsuccess)

end Qatlib.Papers.AdversarySrch07.AdversarySdp
