/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Signs.Tests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The nondegeneracy conditions in the uniform sign models

Unlike the unrestricted Definition 3, both specific sign
distributions in Corollary 5 have a uniform lower bound on
their selected second moments at each fixed positive arity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Signs

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open PredicateFour.FamilySupport
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V : Type} [Fintype V] [DecidableEq V] {m k : ℕ} (H : Fin m → Finset V)
variable (hm : 0 < m) (hn : ∀ i, (H i).Nonempty)

/-- For XOR the selected terms are the full-scope signed parities. -/
def xorSelection : Selection (xorFamily m hm H) :=
  Selection.full _ hn

/-- For SAT use just the full-scope monomial in the cost unitary. -/
def satSelection : Selection (ksatFamily m hm H) :=
  Selection.full _ hn

include hn

/-- XOR instance baseline, independently of the realized signs. -/
theorem xor_baseline (ω : Fin m → Bool) :
    mu ((xorFamily m hm H).instance ω) = 1/2 := by
  change (∑ i, constraintMean (xorPredicate (H i) (sgn (ω i)))) / m = _
  simp only [constraintMean_xor (hn _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit hn in
/-- Every fixed-k SAT instance has the corresponding baseline. -/
theorem sat_baseline (hw : ∀ i, (H i).card = k) (ω : Fin m → V → Bool) :
    mu ((ksatFamily m hm H).instance ω) = 1 - 1/(2:ℝ)^k := by
  change (∑ i, constraintMean (ksatPredicate (H i) (ω i))) / m = _
  simp only [Walsh.sat_mean,hw,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

/-- Selected signed XOR coefficient. -/
theorem xor_amplitude (i : Fin m) (p : Bool) :
    (xorSelection H hm hn).drive.amplitude i p = sgn p / 2 := Walsh.xor_top (hn i) _

/-- Selected signed SAT coefficient. -/
theorem sat_amplitude (i : Fin m) (σ : V → Bool) :
    (satSelection H hm hn).drive.amplitude i σ =
      -(1/(2:ℝ)^(H i).card) * charFun (H i) σ := by
  change Walsh.coeff (ksatPredicate (H i) σ).val (H i) = _
  rw [Walsh.sat_coeff,ite_eq_right (hn i).ne_empty,ite_eq_left (Finset.Subset.refl _),
    zero_sub,neg_mul]

/-- The second moment of every selected XOR term equals 1/4. -/
theorem xor_second (i : Fin m) : (xorSelection H hm hn).drive.second i = 1/4 := by
  change uniformBool.expect (fun p => Walsh.coeff (xorPredicate (H i) (sgn p)).val (H i)^2) = _
  simp only [Walsh.xor_square (hn i),expect_const]

/-- The second moment of every selected SAT term equals 4⁻ᵏ. -/
theorem sat_second (i : Fin m) :
    (satSelection H hm hn).drive.second i = 1/(4:ℝ)^(H i).card := by
  change uniformCube.expect (fun p => Walsh.coeff (ksatPredicate (H i) p).val (H i)^2) = _
  simp only [Walsh.sat_square (hn i),expect_const]

end Qatlib.Papers.QAOACSP16.MainResults.Signs
