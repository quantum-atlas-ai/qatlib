/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.EvenTable
public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Minimum

/-!
# The QLanczos minimum from the two time series

Connect Eqs. (59)–(63) to the generalized eigenproblem of
arXiv:1901.07653v3, p. 12. The original last-column bound applies
to the physical minimum of the reconstructed matrices. All samples
in this result are exact.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.SampledMinimum

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate
open FilterScale (filterOp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι}
open Trajectory EvenTable Pencil Minimum

variable {m : ℕ}

/-- The actual table equation with its overlap-null directions removed. -/
def TableRoot (a b : Fin (2*m+1) → ℝ) (e : ℂ) : Prop :=
  ∃ x : Fin (m+1) → ℂ, overlapTable a *ᵥ x ≠ 0 ∧
    hamiltonianTable a b *ᵥ x = e • (overlapTable a *ᵥ x)

/-- Exact sample tables have the complete compressed spectrum, including
when some retained columns are dependent. -/
theorem table_spectrum (hH : H.IsHermitian) (τ : ℝ) (hψ : ψ ≠ 0) (m : ℕ) :
    {e | TableRoot (factors H τ ψ m) (energies H τ ψ m) e} =
      spectrum ℂ (Compression.compress H (trialSpace (rawColumns H τ ψ m))) := by
  rw [← same_space H τ hψ,← Compression.roots_eq_spectrum]
  obtain ⟨hs,hh⟩ := recover hH τ hψ m
  ext e
  simp only [Set.mem_ofPred_eq,TableRoot,hs,hh,IsRoot]

/-- The known last even column is a unit vector in the actual trial space. -/
theorem last_column (H : Matrix ι ι ℂ) (τ : ℝ) (hψ : ψ ≠ 0) (m : ℕ) :
    column H τ ψ (2*m) ∈ trialSpace (columns H τ ψ m) ∧ ‖column H τ ψ (2*m)‖ = 1 :=
  ⟨mem_trial (columns H τ ψ m) (Fin.last m),unit_column H τ hψ _⟩

/-- The exact tables give a least physical root, a nonzero trial vector
with that energy, and the energy bound at the last retained time 2m.
The raw and normalized trial spaces give the same minimum. -/
theorem sampled_ground_bound (hH : H.IsHermitian) (τ : ℝ) (hψ : ψ ≠ 0) (m : ℕ) :
    let a := factors H τ ψ m
    let b := energies H τ ψ m
    let v := columns H τ ψ m
    let E := subspaceGroundEnergy (hamCLM H) (trialSpace (rawColumns H τ ψ m))
    IsLeast {e : ℝ | TableRoot a b (e : ℂ)} E ∧
    (∃ x : Fin (m+1) → ℂ, synthesize v x ≠ 0 ∧
      hamiltonianTable a b *ᵥ x = (E : ℂ) • (overlapTable a *ᵥ x) ∧
      (hamCLM H).rayleighQuotient (synthesize v x) = E) ∧
    E ≤ (hamCLM H).rayleighQuotient (raw H τ ψ (2*m)) ∧ E ≤ b (Fin.last (2*m)) := by
  dsimp only
  obtain ⟨hs,hh⟩ := recover hH τ hψ m
  have hlast := (last_column H τ hψ m).1
  have hn := column_ne H τ hψ (2*m)
  have hm := least_root hH hlast hn
  have hb := qlanczos_ground_energy_le_last_vector H _ hlast hn
  have he : (hamCLM H).rayleighQuotient (column H τ ψ (2*m)) =
      (hamCLM H).rayleighQuotient (raw H τ ψ (2*m)) := by
    rw [column_eq]
    exact (hamCLM H).rayleigh_smul _ (Complex.ofReal_ne_zero.mpr (factor_pos H τ hψ _).ne')
  obtain ⟨x,hx,hxE⟩ := hm.1
  unfold TableRoot
  rw [hs,hh,← same_space H τ hψ]
  exact ⟨hm,⟨x,(gram_kernel _ _).not.mp hx,hxE,root_energy hx hxE⟩,hb.trans_eq he,hb⟩

/-- Extending the retained even sequence cannot increase the least
generalized root. A stabilization that deletes columns need not be nested. -/
theorem nested_bound (hH : H.IsHermitian) (τ : ℝ) (hψ : ψ ≠ 0) {p : ℕ} (hmp : m ≤ p) :
    subspaceGroundEnergy (hamCLM H) (trialSpace (columns H τ ψ p)) ≤
    subspaceGroundEnergy (hamCLM H) (trialSpace (columns H τ ψ m)) := by
  have hs : trialSpace (columns H τ ψ m) ≤ trialSpace (columns H τ ψ p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_trial (columns H τ ψ p) (Fin.castLE (Nat.succ_le_succ hmp) i)
  have hm := least_root hH (last_column H τ hψ m).1 (column_ne H τ hψ _)
  obtain ⟨x,hx,hxE⟩ := hm.1
  exact (qlanczos_ground_energy_le_last_vector H _ (hs (synthesize_mem _ x))
    ((gram_kernel _ _).not.mp hx)).trans_eq (root_energy hx hxE)

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.SampledMinimum
