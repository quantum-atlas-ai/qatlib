/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Telescoping the pair corrections across the entire physical register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace BlockTest
variable {C : BlockTest n}

/-- The diagonal form in the transformed root and ordinary coordinates. -/
def diagSum (C : BlockTest n) (x : Site n → ℝ) := ∑ z, C.pivot z*x z^2

/-- The ordinary bond contribution before its factor of two. -/
def linkTerm (C : BlockTest n) (v : Site n → ℝ) (j : Fin (n+1)) :=
  v (0,j)*C.future v j 0+v (1,j)*C.future v j 1

/-- Correction from a layer to the next one. -/
def shift (C : BlockTest n) (v : Site n → ℝ) (j : Fin (n+1)) :=
  (C.run j).correction (C.future v j 0) (C.future v j 1)

/-- Real forward coupling on every existing bond. -/
theorem future_cast (C : BlockTest n) (v : Site n → ℝ) (i : Fin n) (a : Fin 2) :
    C.future v i.castSucc a = C.bond i*v (a,i.succ) := by
  simp [future,i.isLt]
  exact Or.inl rfl

/-- Corrections telescope when the first and last layers are included. -/
theorem sum_raw (h : C.Accepted) (v : Site n → ℝ) :
    (∑ j, C.raw j (v (0,j)) (v (1,j))) =
      (∑ j : Fin (n+1), (C.run j).value (v (0,j)) (v (1,j)))+∑ j, C.shift v j := by
  have he : C.shift v (Fin.last n) = 0 := by simp [shift,Front.correction,future]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ
    (fun j : Fin (n+1) => (C.run j).value (v (0,j)) (v (1,j))),
    Fin.sum_univ_castSucc (C.shift v),he,add_zero,add_assoc,raw_zero]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [raw_next h,shift,future_cast,future_cast,Fin.val_castSucc]

/-- The two transformed coordinates in each layer account for its
quadratic form, both bonds and the correction to the next layer. -/
theorem local_sum (h : C.Accepted) (v : Site n → ℝ) (i : Fin (n+1)) :
    C.pivot (0,i)*C.move v (0,i)^2+C.pivot (1,i)*C.move v (1,i)^2 =
      (C.run i).value (v (0,i)) (v (1,i))-2*C.linkTerm v i+C.shift v i := by
  obtain ⟨hq,hx,hd⟩ := regular h i
  exact ((C.run i).square hq hx hd (C.determinant _) (v (0,i)) (v (1,i))
    (C.future v i 0) (C.future v i 1)).symm

/-- The diagonal form equals the sum of raw pair energies less the
ordinary-spin bond contributions. -/
theorem total (h : C.Accepted) (v : Site n → ℝ) :
    C.diagSum (C.move v) =
      (∑ j, C.raw j (v (0,j)) (v (1,j)))-2*∑ j, C.linkTerm v j := by
  rw [diagSum,Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib]
  simp_rw [local_sum h]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_raw h]
  ring

/-- The forward terms exactly match the two physical transverse energies. -/
theorem link_sum (C : BlockTest n) (v : Site n → ℝ) :
    (∑ j, C.linkTerm v j) = ((C.b:ℝ)-C.a)*
      (mean (branch v 0) (spinSx n)+mean (branch v 1) (spinSx n)) := by
  have he : C.linkTerm v (Fin.last n) = 0 := by simp [linkTerm,future]
  rw [Fin.sum_univ_castSucc,he,add_zero,Inertia.transverse,Inertia.transverse,
    ← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [linkTerm,future_cast,future_cast,bond]
    unfold branch
    ring

end BlockTest

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
