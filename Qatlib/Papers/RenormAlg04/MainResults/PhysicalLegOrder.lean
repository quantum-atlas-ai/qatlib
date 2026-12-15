/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.RenormAlg04.MainResults.DoubleLayer
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator

@[expose] public noncomputable section

/-!
# Pauli Y and the physical indices of a one-site double layer

The one-site case of [Verstraete and Cirac, Eq. (3)](https://arxiv.org/abs/cond-mat/0407066v1)
distinguishes the ket-first factor order from the standard bra-first expectation. It also
isolates the repeated physical-index assignment in the review by
[VerstraeteMurgCirac2008], §7.2 of the journal version.
-/

namespace Qatlib.Papers.RenormAlg04.MainResults

open Qatlib.Papers.RenormAlg04.MainResults
open Qatlib.Concepts.ChannelTheory.Stinespring (pauliY)

/-- The one-site tensor with one virtual assignment and physical vector `v`. -/
def oneSiteTensor (v : Fin 2 → ℂ) (_ : Fin 1) (s : Fin 2) (_ : Fin 1) : ℂ := v s

/-- The incidence map for the unique trivial virtual assignment. -/
def oneSiteLeg (_ _ : Fin 1) : Fin 1 := 0

/-- The one-site Eq. (3) contraction with the observable's first index on the ket. -/
def ketFirstY (v : Fin 2 → ℂ) : ℂ :=
  netContract (fun p l r => ∑ s : Fin 2, ∑ t : Fin 2,
    pauliY s t * oneSiteTensor v p s l * star (oneSiteTensor v p t r)) oneSiteLeg

/-- The corrected double layer, with the observable's first index on the bra. -/
def braFirstY (v : Fin 2 → ℂ) : ℂ :=
  netContract (doubleSite (oneSiteTensor v) (fun _ => pauliY)) oneSiteLeg

/-- The normalized Pauli Y eigenket `(1,i)/√2`. -/
def positiveYKet : Fin 2 → ℂ := ![↑(Real.sqrt (1 / 2)), ↑(Real.sqrt (1 / 2)) * Complex.I]

/-- Swapping the two row and column indices of Pauli Y negates the entry. -/
private theorem pauli_y_transpose (s t : Fin 2) : pauliY t s = -pauliY s t := by
  fin_cases s <;> fin_cases t <;> norm_num [pauliY]

/-- By the general transpose identity, putting the physical legs in the printed order
negates the one-site Pauli Y expectation. -/
theorem ket_first_y_eq_neg_bra_first (v : Fin 2 → ℂ) : ketFirstY v = -braFirstY v := by
  unfold ketFirstY braFirstY
  have ht : (fun (_ : Fin 1) s t => pauliY t s) = (fun _ s t => -pauliY s t) := by
    funext _ s t
    exact pauli_y_transpose s t
  rw [sourceContract (oneSiteTensor v) (fun _ => pauliY) oneSiteLeg, ht,
    ← expContract (oneSiteTensor v) (fun _ s t => -pauliY s t) oneSiteLeg]
  simp [netContract, doubleSite]
  ac_rfl

/-- The normalized positive Y eigenket gives `+1` with the corrected physical leg order
and `-1` with the printed order. -/
theorem normalized_pauli_y_physical_leg_order :
    (∑ s, star (positiveYKet s) * positiveYKet s) = 1 ∧
      braFirstY positiveYKet = 1 ∧ ketFirstY positiveYKet = -1 := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb : braFirstY positiveYKet = 1 := by
    apply Complex.ext <;>
      norm_num [braFirstY, netContract, doubleSite, oneSiteTensor, positiveYKet, pauliY,
        Fin.sum_univ_succ, Fin.prod_univ_succ, Complex.mul_re, Complex.mul_im]
    nlinarith only [hs]
  refine ⟨?_, hb, by rw [ket_first_y_eq_neg_bra_first, hb]⟩
  apply Complex.ext <;>
    norm_num [positiveYKet, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
  nlinarith only [hs]

/-- Real physical amplitudes make both Pauli Y contractions vanish, so this class of
inputs conceals the transpose. -/
theorem real_amplitudes_conceal_pauli_y_transpose (v : Fin 2 → ℝ) :
    braFirstY (fun s => (v s : ℂ)) = 0 ∧ ketFirstY (fun s => (v s : ℂ)) = 0 := by
  have hb : braFirstY (fun s => (v s : ℂ)) = 0 := by
    apply Complex.ext <;>
      norm_num [braFirstY, netContract, doubleSite, oneSiteTensor, pauliY, Fin.sum_univ_succ,
        Fin.prod_univ_succ, Complex.mul_re, Complex.mul_im]
    ring
  exact ⟨hb, by rw [ket_first_y_eq_neg_bra_first, hb, neg_zero]⟩

end Qatlib.Papers.RenormAlg04.MainResults
