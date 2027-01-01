/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CoareaStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From cuts to the energy of a nonnegative function

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {f g y₀ : V → ℝ}


/-- Finite coarea inequality. Decompose the function into indicators
of successively smaller positive supports. -/
theorem coarea (he : Expands G h) (hf : ∀ i, 0 ≤ f i)
    (hs : 2*(active f).card ≤ Fintype.card V) : h*∑ i, f i ≤ variation G f := by
  suffices hu : ∀ n : ℕ, ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (active y).card ≤ n →
      2*(active y).card ≤ Fintype.card V → h*∑ i, y i ≤ variation G y from
    hu _ f hf le_rfl hs
  have empty_case (y : V → ℝ) (hy : ∀ i, 0 ≤ y i) (hn : ¬(active y).Nonempty) :
      h*∑ i, y i ≤ variation G y := by
    have hz (i) : y i = 0 := le_antisymm
      (le_of_not_gt fun hi => hn ⟨i,in_active.mpr hi⟩) (hy i)
    simp [variation,hz]
  intro n
  induction n with
  | zero =>
    intro y hy hn _
    exact empty_case y hy (fun he' => (Finset.card_pos.mpr he').not_ge hn)
  | succ n ih =>
    intro y hy hn hu
    by_cases ha : (active y).Nonempty
    · obtain ⟨a,hp,hl,ht,hc⟩ := peel_minimum ha
      have hx := ih _ ht (by omega) (by omega)
      rw [peel_mass hy a,peel_variation G hy hl]
      linarith [mul_le_mul_of_nonneg_right (he _ hu) hp.le]
    exact empty_case y hy ha

/-- Oriented Dirichlet sum without the conventional factor of a half. -/
def energy (G : SimpleGraph V) (f : V → ℝ) :=
  ∑ p ∈ arrows G Finset.univ Finset.univ, (f p.1-f p.2)^2

/-- Companion sum with addition in place of subtraction. -/
def together (G : SimpleGraph V) (f : V → ℝ) :=
  ∑ p ∈ arrows G Finset.univ Finset.univ, (f p.1+f p.2)^2

/-- Cauchy–Schwarz turns expansion of every level into an energy bound. -/
theorem squared_coarea (he : Expands G h) (hh : 0 ≤ h) (hf : ∀ i, 0 ≤ f i)
    (hs : 2*(active f).card ≤ Fintype.card V) :
    (h*∑ i, f i^2)^2 ≤ energy G f*together G f := by
  have ha : active (fun i => f i^2) = active f := by
    ext i
    simp only [in_active]
    exact ⟨fun h => lt_of_le_of_ne (hf i) (by intro hn; rw [← hn] at h; norm_num at h),
      fun h => sq_pos_of_pos h⟩
  have hs' := coarea (f := fun i => f i^2) he (fun _ => sq_nonneg _) (by rwa [ha])
  let E := arrows G Finset.univ Finset.univ
  have ht (p : V × V) (_ : p ∈ E) :
      max (f p.1^2-f p.2^2) 0 ≤ |f p.1-f p.2| * (f p.1+f p.2) := by
    have hp := add_nonneg (hf p.1) (hf p.2)
    refine max_le ?_ (mul_nonneg (abs_nonneg _) hp)
    rw [sq_sub_sq,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hp
  have hb := pow_le_pow_left₀ (by positivity) (hs'.trans (Finset.sum_le_sum ht)) 2
  have hu := Finset.sum_mul_sq_le_sq_mul_sq E (fun p => |f p.1-f p.2|)
    (fun p => f p.1+f p.2)
  simp only [sq_abs] at hu
  exact hb.trans hu

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
