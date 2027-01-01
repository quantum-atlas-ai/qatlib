/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.LevelComparison
public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Minimum

/-!
# Ordered QLanczos roots and physical approximation certificates

The higher-root statement on p. 5 of arXiv:1901.07653v3 is qualitative.
For each index below the physical trial rank we obtain a unit Ritz
vector, the variational upper bound for that index, and an a posteriori
distance to some full-system energy. Identification with a particular
isolated eigenvector requires extra gap and location information.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.RitzLevels

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
open Module.End
open Pencil

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {v : κ → State ι}
open Module SpectralBounds Compression Minimum

variable {S T : Submodule ℂ (State ι)}

/-- Ordered energies of the complete Hamiltonian, with multiplicities. -/
def exactLevel (hH : H.IsHermitian) := level (ham_symmetric hH)

/-- Ordered energies of the compression. The indexing bound uses rank,
not the number of input states. -/
def ritz (hH : H.IsHermitian) (S : Submodule ℂ (State ι)) :=
  level (E := S) (A := compress H S) (symmetric hH S)

/-- Physical Ritz state of index k, in increasing energy order. -/
def vector (hH : H.IsHermitian) (S : Submodule ℂ (State ι)) (k : Fin (finrank ℂ S)) :
    State ι := ((symmetric hH S).eigenvectorBasis rfl k.rev).val

/-- Ritz vectors remain orthonormal in the original Hilbert space. -/
theorem orthonormal (hH : H.IsHermitian) (S : Submodule ℂ (State ι)) :
    Orthonormal ℂ (vector hH S) := by
  have hinj : Function.Injective (Fin.rev : Fin (finrank ℂ S) → _) :=
    Function.LeftInverse.injective (fun i => Fin.rev_rev i)
  refine ⟨fun i => ((symmetric hH S).eigenvectorBasis rfl).norm_eq_one i.rev,?_⟩
  intro i j hij
  exact ((symmetric hH S).eigenvectorBasis rfl).orthonormal.2 (hinj.ne hij)

/-- Every ordered Ritz energy is an upper bound on the physical level
at the same index, counting all degeneracies. -/
theorem true_le_ritz (hH : H.IsHermitian) (S : Submodule ℂ (State ι))
    (k : Fin (finrank ℂ S)) :
    exactLevel hH (Fin.castLE S.finrank_le k) ≤ ritz hH S k := by
  refine LevelComparison.subspace_le (F := State ι) (B := (hamCLM H).toLinearMap)
    (ham_symmetric hH) S (compress H S) (symmetric hH S) ?_ k
  intro x
  exact (rayleigh H x).symm

/-- Enlarging the trial space improves every existing variational upper
bound weakly. The same root ordering is used before and after enlargement. -/
theorem nested (hH : H.IsHermitian) (h : S ≤ T) (k : Fin (finrank ℂ S)) :
    ritz hH T (Fin.castLE (Submodule.finrank_mono h) k) ≤ ritz hH S k := by
  have hh (x : S) : quotient (E := T) (compress H T) (Submodule.inclusion h x) =
      quotient (E := S) (compress H S) x :=
    (rayleigh H (Submodule.inclusion h x)).trans (rayleigh H x).symm
  have hu := LevelComparison.level_le (E := S) (F := T) (A := compress H S) (B := compress H T)
    (symmetric hH S) (symmetric hH T) (Submodule.inclusion h)
    (Submodule.inclusion_injective h) hh k
  exact hu

/-- The residual controls the distance to some full energy level, which
need not have index k. -/
theorem residual (hH : H.IsHermitian) (S : Submodule ℂ (State ι)) (k : Fin (finrank ℂ S)) :
    ∃ j, |exactLevel hH j - ritz hH S k| ≤
      ‖hamCLM H (vector hH S k) - (ritz hH S k : ℂ) • vector hH S k‖ := by
  have h := near_level (ham_symmetric hH) ((orthonormal hH S).ne_zero k) (ritz hH S k)
  rw [(orthonormal hH S).1 k,div_one] at h
  exact h

/-- In the presence of an independently located, isolated level,
the unit Ritz vector approximates its actual eigenstate up to phase. -/
theorem isolated (hH : H.IsHermitian) (S : Submodule ℂ (State ι)) (k : Fin (finrank ℂ S))
    (i : Fin (finrank ℂ (State ι))) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ j, j ≠ i → g ≤ |exactLevel hH j - exactLevel hH i|)
    (hloc : |ritz hH S k - exactLevel hH i| ≤ g/2) :
    ∃ φ : State ι, ‖φ‖ = 1 ∧ hamCLM H φ = (exactLevel hH i : ℂ) • φ ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖vector hH S k - z • φ‖ ≤
        (4/g)*‖hamCLM H (vector hH S k) - (ritz hH S k : ℂ) • vector hH S k‖ := by
  let hA := ham_symmetric hH
  let B := hA.eigenvectorBasis rfl
  refine ⟨B i.rev,B.norm_eq_one _,hA.apply_eigenvectorBasis rfl i.rev,?_⟩
  refine Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual.residual_phase_bound
    B (hamCLM H).toLinearMap (hA.eigenvalues rfl) (hA.apply_eigenvectorBasis rfl)
    _ ((orthonormal hH S).1 k) i.rev g _ hg ?_ hloc
  intro j hj
  have hn : j.rev ≠ i := fun he => hj ((Fin.rev_rev j).symm.trans (congrArg Fin.rev he))
  have h := hgap j.rev hn
  unfold exactLevel SpectralBounds.level at h
  rw [Fin.rev_rev] at h
  exact h

variable [Fintype κ]

/-- The ordered list exhausts all physical roots of the actual pencil. -/
theorem root_iff_ritz (hH : H.IsHermitian) (v : κ → State ι) (e : ℂ) :
    IsRoot H v e ↔ ∃ k, (ritz hH (trialSpace v) k : ℂ) = e := by
  rw [root_iff_eigenvalue]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (symmetric hH _).exists_eigenvalues_eq rfl h
    exact ⟨i.rev, by rw [ritz,level,Fin.rev_rev]; exact hi⟩
  · rintro ⟨k,rfl⟩
    exact (symmetric hH _).hasEigenvalue_eigenvalues rfl k.rev

/-- Each root admits explicit coefficients forming its unit physical
state, solving the true generalized equation and realizing that energy. -/
theorem coefficients (hH : H.IsHermitian) (v : κ → State ι) (k : Fin (finrank ℂ (trialSpace v))) :
    let S := trialSpace v
    ∃ x : κ → ℂ, synthesize v x = vector hH S k ∧ ‖synthesize v x‖ = 1 ∧
      energyMatrix H v *ᵥ x = (ritz hH S k : ℂ) • (gram ℂ v *ᵥ x) ∧
      (hamCLM H).rayleighQuotient (synthesize v x) = ritz hH S k := by
  intro S
  let b := (symmetric hH S).eigenvectorBasis rfl k.rev
  obtain ⟨x,hx⟩ := lifted_surjective v b
  have hs : synthesize v x = vector hH S k := congrArg Subtype.val hx
  have hn := (hs.trans_ne ((orthonormal hH S).ne_zero k))
  have he : energyMatrix H v *ᵥ x = (ritz hH S k : ℂ) • (gram ℂ v *ᵥ x) := by
    rw [equation_iff,hx]
    exact (symmetric hH S).apply_eigenvectorBasis rfl k.rev
  exact ⟨x,hs,by rw [hs,(orthonormal hH S).1],he,root_energy ((gram_kernel _ _).not.mpr hn) he⟩

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.RitzLevels
