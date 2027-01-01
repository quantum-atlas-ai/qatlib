/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicOperator
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Realization of the two ordered levels with the chosen positive mode

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}

/-- A real, normalized eigenstate of the scaled, finite tridiagonal operator. -/
structure State (q n : ℕ) (s E : ℝ) (f : ℕ → ℝ) : Prop where
  unit : ∑ i ∈ range (n+1), f i^2 = 1
  row : ∀ i ≤ n, applyRow q n s f i = E*f i

/-- The left part of the scalar product, including its last site. -/
def overlap (k : ℕ) (f g : ℕ → ℝ) := ∑ i ∈ range (k+1), f i*g i

/-- Gap in units of the scaled stencil. -/
def smallGap (q n : ℕ) (s : ℝ) := scale n*symGapAt q n s

private theorem left_spin (hi : i ≤ n) (f : ℕ → ℝ) :
    ((upper n)ᵀ *ᵥ clip n f) ⟨i,by omega⟩ =
      if i = 0 then 0 else 1/2*edge n (i-1)*f (i-1) := by
  unfold mulVec dotProduct
  by_cases h : i = 0
  · simp [h,upper]
  rw [sum_eq_single_of_mem (⟨i-1,by omega⟩ : Fin (n+1)) (mem_univ _)]
  · simp [upper,h,Nat.sub_add_cancel (by omega : 1 ≤ i),clip]
  · intro j _ hj
    have he : j.val+1 ≠ i := fun e => hj (Fin.ext (by dsimp; omega))
    simp [upper,he]

private theorem right_spin (hi : i ≤ n) (f : ℕ → ℝ) :
    (upper n *ᵥ clip n f) ⟨i,by omega⟩ = 1/2*edge n i*f (i+1) := by
  rcases hi.eq_or_lt with hh|hh
  · subst i
    simp [upper_apply,edge]
  rw [upper_apply,dite_eq_left hh]
  rfl

/-- Exact physical normalization of the tridiagonal operator at every layer. -/
theorem row_spin (q : ℕ) (s : ℝ) (hi : i ≤ n) (f : ℕ → ℝ) :
    applyRow q n s f i = scale n*(symH q n s *ᵥ clip n f) ⟨i,by omega⟩ := by
  simp only [symH,spinH0,unitDriver,symHP,add_mulVec,smul_mulVec,sub_mulVec,
    one_mulVec,mulVec_diagonal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [spin_split,add_mulVec,Pi.add_apply,left_spin hi,right_spin hi]
  unfold applyRow height Tunneling.onsite prevBond nextBond hopping
  simp only [clip]
  split <;> ring

/-- Conversion from any normalized matrix eigenstate. -/
theorem state_of_spin (he : symH q n s *ᵥ clip n f = E • clip n f)
    (hu : (∑ i, (clip n f i)^2) = 1) : State q n s (scale n*E) f := by
  constructor
  · rw [← Fin.sum_univ_eq_sum_range (fun i => f i^2) (n+1)]
    exact hu
  intro i hi
  rw [row_spin q s hi,he,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rfl

/-- The normalized physical ground mode. -/
theorem base_state (h : Mode q n s f) : State q n s (Prefactor.level q n s f) f :=
  state_of_spin h.eigen h.ground.1

/-- Use exactly the selected first state, in particular a balanced one.
The second eigenvector is orthogonal by distinctness of its eigenvalue. -/
theorem next_state (h : Mode q n s f) :
    ∃ g, State q n s (Prefactor.level q n s f+smallGap q n s) g ∧ overlap n f g = 0 := by
  have ha := symH_isHermitian q n s
  obtain ⟨x,y,hx,hy,_,_,he⟩ := ground_pair ha (by rw [Fintype.card_fin]; have := h.1; omega)
  have hm := le_antisymm (h.ground.2 x hx.1) (hx.2 _ h.ground.1)
  obtain ⟨g,rfl⟩ := extend_clip y
  rw [← hm] at he
  refine ⟨g,?_,?_⟩
  · rw [Prefactor.level,Triple.E,smallGap,← mul_add]
    exact state_of_spin he hy
  have ht : (symH q n s)ᵀ = symH q n s := by ext i j; simpa using ha.apply i j
  have hd : clip n f ⬝ᵥ (symH q n s *ᵥ clip n g) = (symH q n s *ᵥ clip n f) ⬝ᵥ clip n g := by
    rw [dotProduct_mulVec,← mulVec_transpose,ht]
  rw [he,h.eigen,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hd
  rw [overlap,← clip_dot]
  have hp := symmetric_positive_at h.2.1 (by have := h.1; omega : 3 ≤ n) h.time.2.le
  exact (mul_eq_zero.mp (show lowTwoGapD (symH q n s) ha*(clip n f ⬝ᵥ clip n g) = 0 by
    linarith only [hd])).resolve_left hp.ne'

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
