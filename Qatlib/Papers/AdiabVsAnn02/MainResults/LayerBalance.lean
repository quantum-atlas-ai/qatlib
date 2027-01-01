/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LayerExcursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Detailed balance for the actual uniform update

At finite inverse temperature the reference energy can be set
at the maximum of a band. At the frozen endpoint only states of
that energy can still reach it from below. The comparison there
uses the symmetry of ties and includes rejected proposals.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Real Finset
variable {n : ℕ} {β E : ℝ} {H : ℕ → ℝ} {f : Bits n → ℝ}

/-- A Gibbs factor relative to the top energy E. -/
def factor (β E : ℝ) (H : ℕ → ℝ) (z : Bits n) := exp (β*(E-lift H z))

private theorem accepted (hβ : 0 ≤ β) (u v E : ℝ) :
    exp (β*(E-u))*(Bath.finite β hβ).accept (v-u) =
      min (exp (β*(E-u))) (exp (β*(E-v))) := by
  rw [Bath.accept,twoLevelAcceptance_eq,mul_min_of_nonneg _ _ (exp_pos _).le,
    mul_one,← exp_add]
  congr 2
  ring

/-- Weighted accepted flux is the same in both directions. -/
theorem balance (hβ : 0 ≤ β) (u v E : ℝ) :
    exp (β*(E-u))*(Bath.finite β hβ).accept (v-u) =
      exp (β*(E-v))*(Bath.finite β hβ).accept (u-v) := by
  rw [accepted,accepted,min_comm]

private theorem average_le (hn : 0 < n) (b : Bath) (W U : Bits n → ℝ)
    (h : ∀ z y : Bits n, W z*propose (lift H) b z y f + W y*propose (lift H) b y z f ≤
      U z+U y) :
    ∑ z, W z*uniformStep H b f z ≤ ∑ z, U z := by
  let P := fun i z => W z*propose (lift H) b z (flip i z) f
  have he (i : Fin n) : ∑ z, P i z ≤ ∑ z, U z := by
    have h₁ (z : Bits n) : P i z+P i (flip i z) ≤ U z+U (flip i z) := by
      unfold P
      rw [flip_twice]
      exact h _ _
    have hh := sum_le_sum (s := univ) fun z _ => h₁ z
    have hs (F : Bits n → ℝ) : ∑ z, F (flip i z) = ∑ z, F z :=
      Equiv.sum_comp (flipPerm i) F
    rw [sum_add_distrib,sum_add_distrib,hs,hs] at hh
    linarith only [hh]
  change ∑ z, W z*((∑ i, propose (lift H) b z (flip i z) f)/n) ≤ _
  simp only [← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm,div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))]
  exact (sum_le_sum (s := univ) (fun i _ => he i)).trans_eq (by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

/-- Any nonnegative continuation satisfies this bound, which in
fact follows by equality on each unoriented bit edge. -/
theorem finite_mass (hn : 0 < n) (hβ : 0 ≤ β) (E : ℝ) (H : ℕ → ℝ) (f : Bits n → ℝ) :
    ∑ z, factor β E H z*uniformStep H (.finite β hβ) f z ≤ ∑ z, factor β E H z*f z := by
  apply average_le hn _ _ _
  intro z y
  have hh := balance hβ (lift H z) (lift H y) E
  unfold factor propose
  dsimp only
  linarith only [congrArg (fun a => a*f y) hh,congrArg (fun a => a*f z) hh]

/-- Weight one at the reference energy and zero elsewhere. -/
def atLevel (E : ℝ) (H : ℕ → ℝ) (z : Bits n) := if lift H z = E then (1:ℝ) else 0

/-- Under a frozen bath no continuation supported on the top
can be reached by a proposal from lower energy. -/
theorem frozen_below (hf : ∀ z, lift H z < E → f z = 0)
    (z : Bits n) (hz : lift H z < E) : uniformStep H .frozen f z = 0 := by
  have h (i : Fin n) : propose (lift H) .frozen z (flip i z) f = 0 := by
    rw [propose,Bath.accept]
    split
    · rename_i he
      rw [hf _ ((sub_nonpos.mp he).trans_lt hz),hf _ hz]
      ring
    · rw [hf _ hz]
      ring
  change (∑ i, propose (lift H) .frozen z (flip i z) f)/n = 0
  simp [h]

private theorem frozen_unequal (hf : ∀ z, lift H z < E → f z = 0) (hp : ∀ z, 0 ≤ f z)
    (z y : Bits n) (hne : lift H z ≠ lift H y) :
    atLevel E H z*propose (lift H) .frozen z y f ≤ f z := by
  unfold atLevel
  split
  · rename_i h
    rw [one_mul,propose,Bath.accept]
    split
    · rename_i hu
      have hh := (sub_nonpos.mp hu).lt_of_ne hne.symm
      simpa [hf y (hh.trans_eq h)] using hp z
    · simp
  · simpa using hp z

/-- The frozen update is subinvariant when only top-level states
can contribute. In particular, rejected uphill proposals are counted. -/
theorem frozen_mass (hn : 0 < n) (hf : ∀ z, lift H z < E → f z = 0)
    (hp : ∀ z, 0 ≤ f z) :
    ∑ z, atLevel E H z*uniformStep H .frozen f z ≤ ∑ z, f z := by
  apply average_le hn _ _ _
  intro z y
  by_cases hh : lift H z = lift H y
  · simp only [propose,Bath.accept,hh,sub_self,ite_eq_left le_rfl,one_mul,
      zero_mul,add_zero,atLevel]
    split
    · simp [add_comm]
    · simp [add_nonneg (hp z) (hp y)]
  exact add_le_add (frozen_unequal hf hp z y hh) (frozen_unequal hf hp y z (Ne.symm hh))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
