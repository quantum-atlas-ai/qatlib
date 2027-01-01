/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Incidence
public import Qatlib.Papers.QAOACSP16.TypicalQaoa.Concentration.SourceCSPConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Chebyshev bound for signed improvements

The realized baseline can vary between samples. Shifting each
centered summand into the unit interval allows the same local
variance argument without treating the baseline as deterministic.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Dependence

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open TypicalQaoa.Concentration

/-- Explicit probability loss of the centered analysis. -/
def failure (k D m : ℕ) (c : ℝ) :=
  16 * ((k:ℝ)*((k:ℝ)-1)*D+k) * ((D:ℝ)+1) * D / (c^2*m)

variable {V P : Type} [DecidableEq V] [Fintype P] [DecidableEq P]
variable {m k D : ℕ} {c : ℝ} (R : Fin m → Finset V) (p : Fin m → FinDist P)
variable (f : Fin m → (Fin m → P) → ℝ) (X : (Fin m → P) → ℝ)

/-- Lower-tail bound for a sum of signed local observations.
Each observation may take both signs and depend on all the
sampled clauses meeting its own scope. -/
theorem centered_tail (hw : ∀ i, (R i).card ≤ k) (hd : ∀ v, (atVertex R v).card ≤ D+1)
    (hr : ∀ i ω, |f i ω| ≤ 1) (hl : ∀ i, uses (labels R i) (f i))
    (hX : ∀ ω, X ω = ∑ i, f i ω) (hm : 0 < m) (hk : 0 < k) (hD : 0 < D) (hc : 0 < c)
    (he : c * m / Real.sqrt D ≤ (independentSampleLaw p).expect X) :
    1 - failure k D m c ≤ eventMass (independentSampleLaw p)
      (fun ω => c * m / (2 * Real.sqrt D) ≤ X ω) := by
  let L := independentSampleLaw p
  let g i ω := (1 + f i ω)/2
  let Y ω := ∑ i, g i ω
  have hg (i) (ω) : g i ω ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hr i ω)
    unfold g
    exact ⟨by linarith,by linarith⟩
  have hx (i) : uses (labels R i) (g i) := by
    intro ω ω' h
    unfold g
    rw [hl i ω ω' h]
  have hy (ω) : Y ω = (m + X ω)/2 := by
    simp only [Y,g,hX,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hav : L.expect Y = (m + L.expect X)/2 := by
    unfold FinDist.expect
    simp only [hy,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,L.sum_one,one_mul]
  have hmean : (1:ℝ)/2 * m + c/2*m/Real.sqrt D ≤ L.expect Y := by
    rw [hav]
    change c * m / Real.sqrt D ≤ L.expect X at he
    rw [show c/2*m/Real.sqrt D = (c*m/Real.sqrt D)/2 by ring]
    linarith only [he]
  have hvar : L.variance Y ≤ m * ((k:ℝ)*((k:ℝ)-1)*D+k) * ((D:ℝ)+1) := by
    have h := variance R hw hd p g hg hx
    rwa [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,
      Nat.cast_add,Nat.cast_one] at h
  have ht := instance_tail_bound L Y (1/2) (c/2) m D k hm hD (half_pos hc) hmean hvar
  have heq : failure k D m c =
      4 * ((k:ℝ)*((k:ℝ)-1)*D+k) * ((D:ℝ)+1) * D / ((c/2)^2*m) := by
    unfold failure
    field_simp
    ring
  rw [heq]
  refine ht.trans (eventMass_mono L _ _ ?_)
  intro ω h
  rw [hy] at h
  rw [show c/2*m/(2*Real.sqrt D) = (c*m/(2*Real.sqrt D))/2 by ring] at h
  linarith only [h]

/-- The exact probability loss has order at most D³/m at fixed
arity and fixed positive gain coefficient. -/
theorem failure_le (hk : 0 < k) (hD : 0 < D) (m : ℕ) (c : ℝ) :
    failure k D m c ≤ (32 * (k:ℝ)^2 / c^2) * ((D:ℝ)^3/m) := by
  have h : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have h' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ha : (k:ℝ)*((k:ℝ)-1)*D+k ≤ (k:ℝ)^2*(D:ℝ) := by nlinarith
  have hb : (D:ℝ)+1 ≤ 2*D := by linarith
  unfold failure
  rw [div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs := mul_le_mul ha hb (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg D : (0:ℝ) ≤ D)]

end Qatlib.Papers.QAOACSP16.MainResults.Dependence
