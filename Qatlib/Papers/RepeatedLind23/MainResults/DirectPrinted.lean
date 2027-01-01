/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectCosts

@[expose] public section

/-!
# Recovering the global logarithm in the printed bound

The precision term can be paid using the global error once four times
the number of passes covers the log accuracy and the bath count times
the error. These are sufficient conditions, independent of the masses.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization

variable {n : ℕ} {t ε : ℝ}

/-- Two explicit numerical tests allowing the local precision overhead to
be paid with the global logarithm. -/
def Fits (m n : ℕ) (ε : ℝ) : Prop :=
  Real.log (1/ε) ≤ 4*n ∧ m*ε ≤ 4*n

/-- Comparison of the exact local precision term with the global logarithm. -/
theorem precision_le (hm : 0 < m) (hn : 0 < n) (he : 0 < ε)
    (hL : 1 < Real.log (1/ε)) (hs : Fits m n ε) :
    precisionTerm m n ε ≤ 1 + 2 * qsvtLogFactor ε := by
  have hl : 0 < Real.log (4*n) := zero_lt_one.trans_le (log_scale hn)
  have h : Real.log m ≤ Real.log (4*n) + Real.log (1/ε) := by
    rw [← Real.log_mul (by positivity) (by positivity),← mul_div_assoc,mul_one]
    exact Real.log_le_log (by positivity) ((le_div_iff₀ he).2 hs.2)
  have hq : Real.log (1/ε) / Real.log (4*n) ≤ qsvtLogFactor ε :=
    div_le_div_of_nonneg_left (zero_le_one.trans hL.le)
      (Real.log_pos hL) (Real.log_le_log (zero_lt_one.trans hL) hs.1)
  unfold precisionTerm
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)) 1)
  field_simp
  linarith only [h]

/-- The scale-dependent component of the actual per-pulse charge, placed
under the maximum appearing in (45). -/
theorem physical_term (hm : 0 < m) (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ)
    (hn : 0 < n) (ht : 0 < t) (ε : ℝ) (i : Fin m) :
    m*(n : ℝ)*(t*physicalStepAlphaNorm (coefficientMass a.coeff)
      (interactionMass (v i)) |ω i| m n t + qsvtLogFactor ε) ≤ printed hm a v ω n t ε := by
  unfold printed printedQueryBound
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
  have hr : Real.sqrt (n / t) * t = Real.sqrt ((n : ℝ) * t) := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
    field_simp
    rw [Real.sq_sqrt ht.le]
  rw [physicalStepAlphaNorm,show (3 / 2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add (by positivity),Real.rpow_one,← Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul (by positivity)] at hr
  have heq : Real.sqrt (n / t) = Real.sqrt n * Real.sqrt t / t :=
    (eq_div_iff ht.ne').2 hr
  rw [heq]
  exact le_of_eq (by field_simp; ring)

/-- Uniform work bound (45) for the direct implementation at any sufficient
number of passes meeting the explicit precision tests. -/
theorem printed_cost {G : GKSL D} {a : Terms D L} {v : ∀ i, Terms D (K i)} {p ω : Fin m → ℝ}
    {w : ∀ i, Word D L (K i)} {u : Fin m → List ℕ}
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ 1)
    (hL : 1 < Real.log (1/ε)) (hs : Fits m n ε)
    (h : Runs G a v p ω n t ε (degrees a v ω n t ε) w u) :
    (work n w : ℝ) ≤ 533 * printed hm a v ω n t ε := by
  let α := fun i => physicalStepAlphaNorm (coefficientMass a.coeff)
    (interactionMass (v i)) |ω i| m n t
  have hb (i : Fin m) : tariff m n t ε (α i) ≤ 533 * printed hm a v ω n t ε / (m*n) := by
    have ha : 0 ≤ α i := by
      unfold α
      rw [← physical_mass m a (v i) (ω i) ht hn]
      exact coefficientMass_nonneg _
    have hv : tariff m n t ε (α i) ≤ 533 * (t*α i + qsvtLogFactor ε) := by
      unfold tariff
      linarith only [mul_nonneg ht.le ha,precision_le hm hn he hL hs,log_factor_ge_one hL]
    refine hv.trans ((le_div_iff₀ (by positivity)).2 ?_)
    have hw : m*(n : ℝ)*(t*α i + qsvtLogFactor ε) ≤ printed hm a v ω n t ε :=
      physical_term hm a v ω hn ht ε i
    linarith only [hw]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  refine (total_cost hm hn ht he he' h).trans
    ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_)
  exact le_of_eq (by field_simp)

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
