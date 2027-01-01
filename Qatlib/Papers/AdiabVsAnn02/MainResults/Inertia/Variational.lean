/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeSecond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variational tests for the lowest two ordered levels

A direction strictly below a threshold gives a ground energy bound.
Finding such a direction in every hyperplane also bounds the second
energy, including at a repeated eigenvalue.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Matrix Finset Tunneling Coherent QuantumSpike

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}

/-- Ordinary squared norm of a real vector. -/
def mass (x : ι → ℝ) := ∑ i, (x i)^2

/-- Quadratic form of the spectrally shifted Hamiltonian. -/
def excess (A : Matrix ι ι ℝ) (E : ℝ) (x : ι → ℝ) := mean x A - E * mass x

/-- Scalar multiplication in the state argument affects the energy quadratically. -/
theorem scale_mean (A : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    mean (c • x) A = c^2 * mean x A := by
  rw [mean,mean,mulVec_smul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- Scalar multiplication of a nonzero vector suffices for normalization. -/
theorem normalize {x : ι → ℝ} (h : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ mass (c • x) = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have hn : 0 < mass x := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  refine ⟨(Real.sqrt (mass x))⁻¹,by positivity,?_⟩
  simp only [mass,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  unfold mass at hn
  rw [inv_pow,Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']

/-- Below-threshold witnesses can be normalized within the same hyperplane. -/
theorem witness {E : ℝ} {v x : ι → ℝ} (ho : v ⬝ᵥ x = 0) (hx : excess A E x < 0) :
    ∃ z : ι → ℝ, mass z = 1 ∧ v ⬝ᵥ z = 0 ∧ mean z A < E := by
  have hn : x ≠ 0 := by
    intro h
    rw [h] at hx
    simp [excess,mean,mass] at hx
  obtain ⟨c,hc,hz⟩ := normalize hn
  refine ⟨c • x,hz,by rw [dotProduct_smul,ho,smul_zero],?_⟩
  have he : excess A E (c • x) = c^2 * excess A E x := by
    simp only [excess,scale_mean,mass,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    ring
  have hh := he.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hx)
  rwa [excess,hz,mul_one,sub_neg] at hh

/-- A negative direction in the shifted form bounds the lowest level. -/
theorem first_lt {u : ι → ℝ} (hu : Ground A u) {E : ℝ}
    (h : ∃ x, excess A E x < 0) : mean u A < E := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz,_,he⟩ := witness (v := 0) (zero_dotProduct x) hx
  exact (hu.2 z hz).trans_lt he

/-- Testing on the orthogonal complement of an ordered ground vector
gives an upper bound on the second ordered eigenvalue. -/
theorem second_lt [DecidableEq ι] (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι)
    {u : ι → ℝ} (hu : Ground A u) {E : ℝ}
    (h : ∀ v : ι → ℝ, ∃ x, v ⬝ᵥ x = 0 ∧ excess A E x < 0) :
    mean u A + lowTwoGapD A ha < E := by
  obtain ⟨v,hv,_,hp⟩ := separated ha hc
  obtain ⟨x,ho,hx⟩ := h v
  obtain ⟨z,hz,he,hl⟩ := witness ho hx
  have he' := hp z hz
  rw [he] at he'
  linarith only [he',hl,hu.2 v hv.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
