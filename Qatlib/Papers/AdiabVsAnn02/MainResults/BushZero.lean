/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Degeneracy at a vanishing root field

With the multiplier set to zero at the start of Eq. (49), the
two root sectors have identical drivers. A quarter turn of the
two root amplitudes produces an orthogonal vector of equal energy.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Coherent
variable {n : ℕ}

private def quarter (v : Fin 2 × Fin (n+1) → ℝ) (p : Fin 2 × Fin (n+1)) :=
  if p.1=0 then v (1,p.2) else -v (0,p.2)

private theorem quarter_norm (v : Fin 2 × Fin (n+1) → ℝ) :
    ∑ i, (quarter v i)^2 = ∑ i, (v i)^2 := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,quarter,add_comm]

private theorem quarter_orthogonal (v : Fin 2 × Fin (n+1) → ℝ) :
    v ⬝ᵥ (quarter v) = 0 := by
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,quarter,mul_comm]

private theorem quarter_energy (v : Fin 2 × Fin (n+1) → ℝ) :
    mean (quarter v) (bushHLam n 0 0) = mean v (bushHLam n 0 0) := by
  simp [mean,mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    bushHLam,bushH0Lam,quarter,add_comm]

/-- At zero root field the initial Hamiltonian has a multiple
lowest eigenvalue for every number of leaves. -/
theorem zero_initial_gap (n : ℕ) : bushLamGapAt n 0 0 = 0 := by
  have ha := bushHLam_isHermitian n 0 0
  have hc : 2 ≤ Fintype.card (Fin 2 × Fin (n+1)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨v,hv,_⟩ := separated ha hc
  have hb := pair_bound ha hc hv hv.1 ((quarter_norm v).trans hv.1) (quarter_orthogonal v)
  rw [quarter_energy] at hb
  exact le_antisymm (by unfold bushLamGapAt; linarith only [hb]) (lowTwoGapD_nonneg _ _)

/-- At zero multiplier the minimum is already zero at the initial
point, even though the diagonal endpoint has a unique solution. -/
theorem zero_minimum_gap (n : ℕ) : bushLamGap n 0 = 0 := by
  have h : IsLeast (bushLamGapAt n 0 '' Set.Icc (0:ℝ) 1) 0 := by
    refine ⟨⟨0,⟨le_rfl,zero_le_one⟩,zero_initial_gap n⟩,?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact lowTwoGapD_nonneg _ _
  exact h.csInf_eq

/-- Among all real field multipliers, precisely the zero multiplier
gives an exactly vanishing finite bush minimum. -/
theorem bush_zero_iff (n : ℕ) (d : ℝ) : bushLamGap n d = 0 ↔ d = 0 := by
  constructor
  · intro h
    by_contra hd
    exact (bush_nonzero n hd).ne' h
  · rintro rfl
    exact zero_minimum_gap n

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
