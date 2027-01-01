/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.SpectralBounds

/-!
# Comparing ordered roots under a trial-space inclusion

Use one vector annihilated by a list of fewer linear functionals
than the dimension of the smaller trial space. Its spectral support
compares the k-th variational energy to the k-th ambient level. The
argument does not assume distinct levels or exact eigenstates in the
trial space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.LevelComparison

open Module
open scoped InnerProductSpace ComplexConjugate
open Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {A : E →ₗ[ℂ] E}
open SpectralBounds

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {B : F →ₗ[ℂ] F}

private def extract (hA : A.IsSymmetric) {r : ℕ} (indices : Fin r → Fin (finrank ℂ E)) :
    E →ₗ[ℂ] (Fin r → ℂ) where
  toFun x i := (hA.eigenvectorBasis rfl).repr x (indices i)
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

/-- In increasing order, every level of the smaller space bounds the
corresponding level of the larger one from above. It is enough that
the embedding be injective and preserve the Rayleigh quotient. -/
theorem level_le (hA : A.IsSymmetric) (hB : B.IsSymmetric) (f : E →ₗ[ℂ] F)
    (hf : Function.Injective f) (hq : ∀ x, quotient B (f x) = quotient A x)
    (k : Fin (finrank ℂ E)) :
    level hB (Fin.castLE (LinearMap.finrank_le_finrank_of_injective hf) k) ≤ level hA k := by
  let k' := Fin.castLE (LinearMap.finrank_le_finrank_of_injective hf) k
  let top : Fin k.rev.val → Fin (finrank ℂ E) := Fin.castLE k.rev.isLt.le
  let bot : Fin k.val → Fin (finrank ℂ F) := fun i => (Fin.castLE k'.isLt.le i).rev
  let L := (extract hA top).prod ((extract hB bot).comp f)
  have hd : finrank ℂ ((Fin k.rev.val → ℂ) × (Fin k.val → ℂ)) < finrank ℂ E := by
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin,Fin.val_rev]
    omega
  obtain ⟨x,hL,hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  have ht : extract hA top x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hL)
  have hb : extract hB bot (f x) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hL)
  have hn : f x ≠ 0 := fun h => hx (hf (h.trans (map_zero f).symm))
  calc
    level hB k' ≤ quotient B (f x) := by
      apply le_quotient hB hn
      intro i hi
      apply hB.eigenvalues_antitone rfl
      by_contra! h
      have hil : i.rev.val < k.val := by
        have he := Fin.rev_lt_rev.mpr h
        rw [Fin.rev_rev] at he
        exact he
      have hz : (hB.eigenvectorBasis rfl).repr (f x) i.rev.rev = 0 := congrFun hb ⟨_,hil⟩
      exact hi ((congrArg (fun j => (hB.eigenvectorBasis rfl).repr (f x) j)
        (Fin.rev_rev i).symm).trans hz)
    _ = quotient A x := hq _
    _ ≤ level hA k := by
      apply quotient_le hA hx
      intro i hi
      apply hA.eigenvalues_antitone rfl
      by_contra! h
      exact hi (congrFun ht ⟨i.val,h⟩)

/-- Comparison for an orthogonal compression given by its quadratic
form on the trial subspace. -/
theorem subspace_le (hB : B.IsSymmetric) (S : Submodule ℂ F) (C : S →ₗ[ℂ] S)
    (hC : LinearMap.IsSymmetric (𝕜 := ℂ) (E := S) C)
    (hq : ∀ x : S, quotient B x = quotient (E := S) C x) (k : Fin (finrank ℂ S)) :
    level hB (Fin.castLE S.finrank_le k) ≤ level (E := S) (A := C) hC k := by
  exact level_le (E := S) (F := F) (A := C) (B := B) hC hB S.subtype
    S.injective_subtype hq k

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.LevelComparison
