/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Signs.Models
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact response under independent fair signs

The unmarked factors are pure cosines. Marking a clause by its
own coefficient keeps just the imaginary sine multiplied by the
character of that clause. The identities need no large-degree
or acyclic-neighborhood assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Signs

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open PredicateFour.FamilySupport Readout

private theorem fair (f : Bool → ℂ) : mean uniformBool f = (f true + f false)/2 := by
  rw [mean,Fintype.sum_bool]
  simp only [uniformBool,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (H : Fin m → Finset V)
variable (hm : 0 < m) (hn : ∀ i, (H i).Nonempty)
variable (i : Fin m) (γ : ℝ) (x : V → Bool)

/-- The same signed preparation, with the original edge count as its index. -/
def signed : Drive V Bool m := (xorSelection H hm hn).drive

/-- Its independent coefficient is one half of a fair sign. -/
theorem signed_amplitude (p : Bool) : (signed H hm hn).amplitude i p = sgn p / 2 :=
  xor_amplitude H hm hn i p

private theorem turn (p : Bool) :
    (signed H hm hn).turn i γ x p =
      (Real.cos γ : ℂ) + (Real.sin γ : ℂ) * sgn p * charFun (H i) x * Complex.I := by
  rw [Drive.turn,signed_amplitude,mul_comm Complex.I _,Complex.exp_ofReal_mul_I]
  change (Real.cos (2*γ*(sgn p/2)*charFun (H i) x) : ℂ) +
    (Real.sin (2*γ*(sgn p/2)*charFun (H i) x) : ℂ) * Complex.I = _
  rcases charFun_eq_one_or_neg_one (H i) x with h|h <;> cases p <;>
    rw [h] <;> norm_num [show (2:ℝ)*γ*(1/2) = γ by ring,
      show (2:ℝ)*γ*(-1/2) = -γ by ring,Real.cos_neg,Real.sin_neg]

/-- A fair unmarked clause leaves the single cosine of (3.7)–(3.8). -/
theorem fair_turn :
    mean ((signed H hm hn).law i) ((signed H hm hn).turn i γ x) =
      (Real.cos γ : ℂ) := by
  rw [show (signed H hm hn).law i = uniformBool from rfl,fair,
    turn,turn,sgn_true,sgn_false]
  push_cast
  ring

/-- A fair marked clause supplies the sine, with the factor one
half from its Fourier coefficient. -/
theorem fair_marked :
    (signed H hm hn).marked i ((signed H hm hn).amplitude i) γ x =
      Complex.I * (Real.sin γ : ℂ) / 2 * charFun (H i) x := by
  rw [Drive.marked,show (signed H hm hn).law i = uniformBool from rfl,
    fair,turn,turn,signed_amplitude,signed_amplitude,sgn_true,sgn_false]
  push_cast
  ring

/-- Every odd flip subset has an exact averaged contribution.
The even terms vanish under the signed instance average. -/
theorem xor_branch {F : Finset V} (hf : F ⊆ H i) :
    (signed H hm hn).branch i ((signed H hm hn).amplitude i) γ (H i) F =
      if Odd F.card then Complex.I * (Real.sin γ : ℂ) / 2 *
        (Real.cos γ : ℂ)^((signed H hm hn).rest i F).card else 0 := by
  let A := (signed H hm hn)
  have hz : (A.law i).expect (A.amplitude i) = 0 :=
    (xorSelection H hm hn).centered (xorFamily_typical m hm H hn) i
  have hh : i ∈ A.crossed F ↔ Odd F.card :=
    ⟨fun h => (Readout.inside hf).mp (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Readout.inside hf).mpr h⟩⟩
  rw [Drive.branch_eq _ _ _ _ hz]
  unfold A
  by_cases ho : Odd F.card
  · have hi : i ∈ (signed H hm hn).crossed F := hh.mpr ho
    rw [ite_eq_left ho,← mean_const (uniformCube (V := V)) (Complex.I * (Real.sin γ : ℂ) / 2 *
      (Real.cos γ : ℂ)^((signed H hm hn).rest i F).card)]
    congr 1
    funext z
    simp only [hi,ite_true,fair_marked,Drive.cloud,fair_turn,Finset.prod_const]
    have he : (charFun (H i) z : ℂ) * charFun (H i) z = 1 := by
      rw [← Complex.ofReal_mul,Walsh.mul_self,Complex.ofReal_one]
    rw [← mul_assoc,mul_left_comm (charFun (H i) z : ℂ),he,mul_one]
  · have hi : i ∉ (signed H hm hn).crossed F := fun h => ho (hh.mp h)
    simp only [hi,ho,ite_false,zero_mul,mul_zero,mean_const]

end Qatlib.Papers.QAOACSP16.MainResults.Signs
