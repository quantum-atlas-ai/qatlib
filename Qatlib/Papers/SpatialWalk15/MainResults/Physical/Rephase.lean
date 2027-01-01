/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Endpoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Phase independence of the marked state

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


omit [DecidableEq V] in
/-- Fix a positive real overlap by a unit complex scalar. -/
theorem align (hs : ‖⟪s,w⟫_ℂ‖ = ε) (hp : 0 < ε) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ⟪s,q • w⟫_ℂ = (ε:ℂ) := by
  have hn : ⟪s,w⟫_ℂ ≠ 0 := norm_pos_iff.mp (hs.symm ▸ hp)
  refine ⟨(ε:ℂ)/⟪s,w⟫_ℂ,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,hs,div_self hp.ne']
  rw [inner_smul_right,div_mul_cancel₀ _ hn]

omit [Fintype V] [DecidableEq V] in
/-- A phase of the target does not change its oracle. -/
theorem target_phase {q : ℂ} (hq : ‖q‖ = 1) (w : EuclideanSpace ℂ V) :
    target (q • w) = target w := by
  have he : q * star q = 1 := by
    change q * (starRingEnd ℂ) q = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hq,one_pow,Complex.ofReal_one]
  ext i j
  simp only [target,Matrix.of_apply,PiLp.smul_apply,smul_eq_mul,star_mul]
  calc
    _ = q * star q * (w i * star (w j)) := by ring
    _ = _ := by rw [he,one_mul]

/-- Probability observed with either sign of the whole Hamiltonian. -/
def searchProb (H : Matrix V V ℂ) (s w : EuclideanSpace ℂ V) (a t σ : ℝ) :=
  ‖⟪w,walk ((σ:ℂ) • plusOracle H a w) t s⟫_ℂ‖^2

/-- Both the measured event and its dynamics are invariant under rephasing. -/
theorem search_phase {q : ℂ} (hq : ‖q‖ = 1) (H : Matrix V V ℂ)
    (s w : EuclideanSpace ℂ V) (a t σ : ℝ) :
    searchProb H s (q • w) a t σ = searchProb H s w a t σ := by
  unfold searchProb plusOracle
  rw [target_phase hq,inner_smul_left,norm_mul,RCLike.norm_conj,hq,one_mul]

/-- Finite-dimensional form of Lemma 1 with explicit uniform constants and
no lower bound on any other spectral weight. -/
theorem Gap.search (h : Gap H s c) (hw : ‖w‖ = 1) (he : ‖⟪s,w⟫_ℂ‖ = ε)
    (hp : 0 < ε) (ht : ε ≤ 1/2) :
    ∃ a t : ℝ, 1/(1+c) ≤ a ∧ a ≤ 1/(1-c) ∧ Real.pi/2 ≤ ε*t ∧
      ε*t ≤ Real.pi/(1-c) ∧ ∀ σ : ℝ, |σ| = 1 →
        floorProb c - readCost c*ε ≤ searchProb H s w a t σ := by
  obtain ⟨q,hq,hr⟩ := align he hp
  obtain ⟨z,hz⟩ := h.prepare (w := q • w) (by rw [norm_smul,hq,hw,one_mul]) hr hp ht
  refine ⟨_,_,hz.interval.1,hz.interval.2,hz.duration.1,hz.duration.2,?_⟩
  intro σ hσ
  rw [← search_phase hq]
  exact hz.search hσ

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
