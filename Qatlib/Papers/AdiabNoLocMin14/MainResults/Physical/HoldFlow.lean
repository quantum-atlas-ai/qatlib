/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GroundMixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalization and the diagonal branch of the stationary flow

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Chain

/-- The entrywise formula really is the conjugation in (26). -/
theorem conjugation (G : SimpleGraph V) [DecidableRel G.Adj] (W ψ : V → ℝ) (E : ℝ) :
    walkMatrix G W ψ E =
      E⁻¹ • (diagonal (fun i => (ψ i)⁻¹) * hamiltonian G W * diagonal ψ) := by
  ext i j
  rw [walkMatrix,Matrix.smul_apply,smul_eq_mul,mul_diagonal,diagonal_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- Stationary flow in (29) is strictly positive even off the edge set, at the diagonal. -/
theorem self_flow (hd : ∀ x, W x < -(G.maxDegree:ℝ))
    (hp : ∀ i, 0 < ψ i) (hE : E < 0) (x : V) :
    ¬G.Adj x x ∧ 0 < ψ x^2*walkMatrix G W ψ E x x ∧
      ψ x^2*walkMatrix G W ψ E x x = ψ x^2*((G.degree x:ℝ)+W x)/E := by
  refine ⟨G.loopless.irrefl x,mul_pos (pow_pos (hp x) _) (hold (strict_diagonal hd) hp hE x),?_⟩
  rw [sq_mul_walkMatrix G hp hE.ne,at_vertex]

/-- Scaling the entire positive vector has no effect on a transition probability. -/
theorem ignore_scale (G : SimpleGraph V) [DecidableRel G.Adj] (W ψ : V → ℝ)
    (E : ℝ) (ha : a ≠ 0) :
    walkMatrix G W (a • ψ) E = walkMatrix G W ψ E := by
  ext i j
  rw [walkMatrix,walkMatrix,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm _ a,mul_left_comm E a,mul_div_mul_left _ _ ha]

/-- For unnormalized positive inputs, the limit divides each squared amplitude
by the full mass. -/
theorem unnormalized [Nonempty V] (hc : G.Connected) (he : IsEigenstate G W ψ E)
    (hp : ∀ i, 0 < ψ i) (hE : E < 0) (hd : ∀ x, (G.degree x:ℝ)+W x < 0) :
    Common (walkMatrix G W ψ E) (fun i => ψ i^2 / (∑ j, ψ j^2)) := by
  let a := Real.sqrt (∑ j, ψ j^2)
  have hb : 0 < ∑ j, ψ j^2 := Finset.sum_pos (fun i _ => pow_pos (hp i) _) Finset.univ_nonempty
  have ha : 0 < a := Real.sqrt_pos_of_pos hb
  have hs : a^2 = ∑ j, ψ j^2 := Real.sq_sqrt hb.le
  have he' : IsEigenstate G W (a⁻¹ • ψ) E := by
    unfold IsEigenstate at he ⊢
    rw [mulVec_smul,he,smul_comm]
  have hp' (i : V) : 0 < (a⁻¹ • ψ) i := mul_pos (inv_pos.mpr ha) (hp i)
  have ht (i : V) : (a⁻¹ • ψ) i^2 = ψ i^2/(∑ j, ψ j^2) := by
    rw [Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,hs,div_eq_mul_inv,mul_comm]
  have hn : ∑ i, (a⁻¹ • ψ) i^2 = 1 := by
    simp_rw [ht]
    rw [← Finset.sum_div,div_self hb.ne']
  have hl := common_limit hc he' hp' hE hd hn
  rw [ignore_scale _ _ _ _ (inv_ne_zero ha.ne')] at hl
  simp_rw [ht] at hl
  exact hl

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
