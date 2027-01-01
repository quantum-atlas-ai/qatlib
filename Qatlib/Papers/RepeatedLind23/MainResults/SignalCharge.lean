/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalMass
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalThreshold

@[expose] public section

/-!
# Summing actual instruction counts over the varying bath labels

The bound uses the unshared bath masses and the duration of a single
collision. The last comparison inserts the extra factor of the pass
count found in Eq. (45).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D m L n : ℕ} {K : Fin m → ℕ} {t ε : ℝ}

/-- Uniform bound on the normalized signal duration for these physical data. -/
def maximum (hm : 0 < m) (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ) :=
  Thermal.peak hm fun i => scale a (v i) (ω i)

/-- The right side of Eq. (45) with masses computed from the actual lists. -/
def printed (hm : 0 < m) (a : Terms D L) (v : ∀ i, Terms D (K i))
    (ω : Fin m → ℝ) (n : ℕ) (t ε : ℝ) :=
  printedQueryBound hm (fun _ => coefficientMass a.coeff) (fun i => interactionMass (v i))
    (fun i => |ω i|) n t ε

theorem sum_charge (hm : 0 < m) (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ)
    (ht : 0 < t) (he : 0 < ε) (hn : 0 < n) (hs : t/n ≤ 1)
    (hL : 1 < Real.log (1/ε)) (hk : 13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1)
    (hB : maximum hm a v ω ^ 2 ≤ Real.log (1/ε)) :
    let τ := t/n
    let α := fun i => coefficientMass (weight m a (v i) (ω i) τ)
    let η := tolerance m n ε / 2
    (charge n (fun i => queries (α i) τ η + gates (α i) τ η) : ℝ) ≤
      53000 * printed hm a v ω n t ε := by
  intro τ α η
  let f := fun i => physicalStepAlphaNorm (coefficientMass a.coeff)
    (interactionMass (v i)) |ω i| m n t * τ + qsvtLogFactor ε
  have h (i : Fin m) : ((queries (α i) τ η + gates (α i) τ η : ℕ) : ℝ) ≤
      53000 * Thermal.peak hm f := by
    have ht' : 0 < τ := by unfold τ; positivity
    have hb : max (2 * |α i * τ|) 1 ≤ maximum hm a v ω :=
      (scaled_time hm a (v i) (ω i) ht' hs).trans
        (Thermal.le_peak hm (fun j => scale a (v j) (ω j)) i)
    refine (word_bound hm hn he hL hk (coefficientMass_nonneg _) ht'.le
      ((pow_le_pow_left₀ (by positivity) hb 2).trans hB)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    unfold τ
    rw [physical_mass _ _ _ _ ht hn]
    exact Thermal.le_peak hm f i
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum] at hu
  rw [charge_eq,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
  have hp : m * (n : ℝ) * Thermal.peak hm f ≤ printed hm a v ω n t ε :=
    physical_le_printed hm (α₀ := fun _ => coefficientMass a.coeff)
      (αI := fun i => interactionMass (v i)) (ω := fun i => |ω i|)
      (fun _ => coefficientMass_nonneg _) (fun _ => interaction_nonneg _)
      (fun _ => abs_nonneg _) hn ht ε
  linarith only [hp]

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
