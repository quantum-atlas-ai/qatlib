/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Law
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Agreement with uniform probability on the discrete sample space

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {Ω I : Type} [Fintype Ω] {p q : Ω → Prop}

open ProbabilityTheory MeasureTheory

/-- The arithmetic probability equals the real mass of the event under
the uniform measure on the entire discrete space. -/
theorem uniform_mass (p : Ω → Prop) :
    let _ : MeasurableSpace Ω := ⊤
    (uniformOn (Set.univ : Set Ω)).real {x | p x} = chance p := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have h : {x | p x} = ((Finset.univ.filter p : Finset Ω) : Set Ω) := by ext; simp
  change ((uniformOn (Set.univ : Set Ω)) {x | p x}).toReal = _
  rw [uniformOn_univ,h,Measure.count_apply_finset,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,chance,tally_eq]

/-- In particular the law used for the scrambled cube has total mass one. -/
theorem permutation_mass (n : ℕ) :
    chance (fun _π : Equiv.Perm (Bits n) => True) = 1 := by
  unfold chance tally
  simp [yes,div_self,Fintype.card_ne_zero]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
