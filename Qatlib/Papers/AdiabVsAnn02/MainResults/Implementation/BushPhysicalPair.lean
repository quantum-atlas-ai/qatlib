/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushCentered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthonormal physical columns with simultaneous weighted and variational control

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}
open Matrix

/-- Two chosen physical eigenstates and their exact orthogonality in the matrix basis. -/
structure PhysicalPair (n : ℕ) (s : ℝ) where
  /-- The two ordered layers. -/
  vec : Bool → ℕ → ℝ × ℝ
  /-- Ordered eigenvalue equations. -/
  state : ∀ q, PhysicalState n s q (vec q)
  /-- Orthogonality in the original spin basis. -/
  orth : vector n (vec false) ⬝ᵥ vector n (vec true) = 0

/-- Simultaneous ordered vectors for the original finite matrix. -/
theorem physical_pair (n : ℕ) (s : ℝ) : Nonempty (PhysicalPair n s) := by
  obtain ⟨v,hu,hv,ho,he,hf⟩ := pair_exists n s
  obtain ⟨F,hF⟩ := represent (ground n s)
  obtain ⟨G,hG⟩ := represent v
  refine ⟨⟨fun q => if q then G else F,?_,?_⟩⟩
  · intro q
    cases q
    · change PhysicalState n s false F
      rw [PhysicalState,← vector_total,hF]
      exact ⟨hu.1,he⟩
    change PhysicalState n s true G
    rw [PhysicalState,← vector_total,hG]
    exact ⟨hv,hf⟩
  change vector n F ⬝ᵥ vector n G = 0
  rwa [hF,hG]

/-- A choice at each size, without continuity requirements. -/
def physical (n : ℕ) (s : ℝ) := Classical.choice (physical_pair n s)

variable (P : PhysicalPair n s)

/-- Norm in the matrix basis of a member of the pair. -/
theorem PhysicalPair.norm (q : Bool) : vector n (P.vec q) ⬝ᵥ vector n (P.vec q) = 1 := by
  rw [dotProduct]
  simpa only [sq] using (vector_total n (P.vec q)).trans (P.state q).1

/-- The energy of a selected combination does not exceed the designated level. -/
theorem physical_order (n : ℕ) (s : ℝ) (hm : Mode q a b) :
    a^2*eigen false n s+b^2*eigen true n s ≤ eigen q n s := by
  cases q with
  | false =>
    have hh := hm.2 rfl
    have ht : a^2 = 1 := by simpa [hh] using hm.1
    simp [ht,hh]
  | true =>
    linarith only [mul_le_mul_of_nonneg_left (eigen_le n s) (sq_nonneg a),
      congrArg (· * eigen true n s) hm.1]

/-- Uniformly normalized upper tests in the actual ordered two-dimensional subspace. -/
theorem PhysicalPair.combo (hs : s < 1) (β : ℝ) (hm : Mode q a b) :
    total n (a • P.vec false+b • P.vec true) = 1 ∧
      form n s β (a • P.vec false+b • P.vec true) ≤ value q n s β := by
  have ho := (dotProduct_comm (vector n (P.vec true)) (vector n (P.vec false))).trans P.orth
  have ht : total n (a • P.vec false+b • P.vec true) = 1 := by
    rw [← vector_total,vector_linear]
    simp only [sq]
    rw [← dotProduct]
    simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
      P.norm,P.orth,ho,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
    simpa only [sq] using hm.1
  refine ⟨ht,?_⟩
  rw [form_eq hs,ht,vector_linear,value,mul_one,mul_one]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (core_pos _).le
  apply sub_le_sub_right
  rw [Coherent.mean,← dotProduct,mulVec_add,mulVec_smul,mulVec_smul,
    (P.state false).2,(P.state true).2]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    P.norm,P.orth,ho,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
  linarith only [physical_order n s hm]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
