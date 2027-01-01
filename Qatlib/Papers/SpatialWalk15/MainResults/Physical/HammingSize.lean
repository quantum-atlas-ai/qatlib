/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ThreeLetters
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OrbitMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One large orbit of the Hamming vertex stabilizer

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
namespace Hamming

variable {q r k : ℕ} {a b c d ε γ t : ℝ}


/-- The complement of the exceptional set has a product description. -/
theorem far_words (i : Word q) :
    (near i)ᶜ = Finset.univ.erase i.1 ×ˢ
      (Finset.univ.erase i.2.1 ×ˢ Finset.univ.erase i.2.2) := by
  ext j
  simp [is_near,not_or]

/-- Exact cardinality of the largest-distance orbit. -/
theorem far_card (i : Word q) : ((near i)ᶜ).card = (q-1)^3 := by
  rw [far_words]
  simp only [Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]
  ring

/-- At most three quadratic slices of the set of words are exceptional. -/
theorem near_card (i : Word q) : (near i).card ≤ 3*q^2 := by
  have hu := Finset.card_add_card_compl (near i)
  rw [far_card,order] at hu
  have hp : 0 < q := lt_of_le_of_lt (Nat.zero_le _) i.1.isLt
  have he : ((near i).card:ℝ)+((q:ℝ)-1)^3 = (q:ℝ)^3 := by
    have ht := congrArg (fun x : ℕ => (x:ℝ)) hu
    push_cast [Nat.cast_sub hp] at ht
    exact ht
  have hh : (1:ℝ) ≤ q := by exact_mod_cast hp
  exact_mod_cast (by linarith : ((near i).card:ℝ) ≤ 3*(q:ℝ)^2)

/-- The general comparison theorem for common inputs is applicable
for every alphabet of at least six letters. -/
theorem large_orbit (hq : 6 ≤ q) : Orbit.Large (graph q) near (3*q^2) := by
  refine ⟨?_,near_card,?_,?_⟩
  · intro i j
    simp [is_near,eq_comm]
  · rw [order,show 2*(3*q^2) = q^2*6 by ring,pow_succ _ 2]
    exact Nat.mul_le_mul_left _ hq
  intro i j hj u hu
  exact orbit i j (Finset.mem_compl.mp hj) u (Finset.mem_compl.mp hu)

end Hamming

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
