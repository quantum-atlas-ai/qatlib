/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.FiniteRIProgram

@[expose] public section

/-!
# Ordinary work at fixed counts for an exact RI target

No bound on the correspondence error is needed. On every common bound
for the normalized pulse times the precision threshold is uniform, and
both the number of baths and number of passes are explicit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.FiniteRI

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
open Qatlib.Papers.RepeatedLind23.MainResults.Direct
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

variable {n : ℕ} {t ε B : ℝ}

private theorem one_pulse (hm : 0 < m) (hn : 0 < n) (he : 0 < ε)
    (hL : 1 < Real.log (1/ε)) (hk : 13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1)
    {s : ℝ} (hs : max (2*|s|) 1 ≤ B) (hB : B^2 ≤ Real.log (1/ε)) :
    (cutoff m n ε s : ℝ) ≤ 11 * ((B+11) * qsvtLogFactor ε) := by
  have h := scaled_degree hm hn he hL hk
    (s := s) ((pow_le_pow_left₀ (by positivity) hs 2).trans hB)
  have hd : (cutoff m n ε s : ℝ) ≤ Signal.degree s (tolerance m n ε / 2) :=
    Nat.cast_le.mpr (min_le_right _ _)
  have hv : 0 ≤ B := (by positivity : 0 ≤ max (2*|s|) 1).trans hs
  have hq := log_factor_ge_one hL
  linarith only [h,hd,(le_max_left _ _).trans hs,hq,le_mul_of_one_le_right hv hq]

/-- Query and matrix gate counts for the ordinary programs of a bounded
finite family. The preparation of the mixed bath has its own charge. -/
theorem work_bound {a : Terms D L} {v : ∀ i, Terms D (K i)} {p ω : Fin m → ℝ}
    {b : ∀ i, SequenceAt D L (K i)} {u : Fin m → List ℕ}
    (hm : 0 < m) (hn : 0 < n) (he : 0 < ε)
    (hL : 1 < Real.log (1/ε)) (hk : 13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1)
    (hs : Bounded a v ω n t B) (hB : B^2 ≤ Real.log (1/ε))
    (h : ImplementsMap a v p ω n t ε b u) :
    requests n b ≤ operations n b ∧
      (operations n b : ℝ) ≤ 507*(B+11)*m*n*qsvtLogFactor ε := by
  let R := (B+11) * qsvtLogFactor ε
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (by linarith [(le_max_right _ _).trans (hs ⟨0,hm⟩)]) (log_factor_ge_one hL)
  have hb (i : Fin m) :
      (((costs (b i)).1 + (costs (b i)).2.1 + (costs (b i)).2.2 : ℕ) : ℝ) ≤ 507*R := by
    have hd : (degrees a v ω n t ε i : ℝ) ≤ 11 * R := one_pulse hm hn he hL hk (hs i) hB
    rw [h.2.2.1 i]
    split <;> dsimp only <;> push_cast <;> linarith only [hd,hR]
  rw [requests,operations,charge_eq,charge_eq,Nat.cast_mul,Nat.cast_sum]
  constructor
  · exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => Nat.le_add_right _ _)
  · have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
    unfold R
    exact le_of_eq (by ring)

/-- Fix a positive number of baths and passes. Every finite RI map in the
specified duration range has a directly compiled ordinary implementation
with logarithmic work per location, independently of any continuous model. -/
theorem fixed_target (hm : 0 < m) (hn : 0 < n) (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {D L : ℕ} {K : Fin m → ℕ} (a : Terms D L), a.op.IsHermitian →
        ∀ (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
        ∀ t ε : ℝ, 0 < ε → ε ≤ r → Bounded a v ω n t B →
          ∃ (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ),
            ImplementsMap a v p ω n t ε b u ∧ requests n b ≤ operations n b ∧
            (operations n b : ℝ) ≤ 507*(B+11)*m*n*qsvtLogFactor ε := by
  have hn' : (0:ℝ) < n := by positivity
  refine ⟨_,threshold_pos hm hn' (le_refl 0) B,?_⟩
  intro D L K a ha v p ω hp t ε he hr hs
  obtain ⟨_,_,hL,hk,hB⟩ := threshold_spec hn' (le_refl 0) hm he hr
  have hq : Thermal.rounds n 0 (ε/2) = n := by simp [Thermal.rounds]
  rw [hq] at hk
  obtain ⟨b,u,h⟩ := prescribed hm hn a ha v p ω hp t he (accuracy_range he hL)
  exact ⟨b,u,h,work_bound hm hn he hL hk hs hB h⟩

end Qatlib.Papers.RepeatedLind23.MainResults.FiniteRI
