/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Transfer
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Cyclic
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two lowest energies of the entire marked graph

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open CubicSpectrum
variable {n : ℕ} {v w : JohnsonVertex n 3} {γ x y a b : ℝ} {ψ φ : Vec n 3}

/-- Real energy with a nonzero complex eigenstate of the original
Hamiltonian, without any restriction to radial vectors. -/
def energy (w : JohnsonVertex n 3) (γ x : ℝ) : Prop :=
  ∃ ψ : Vec n 3, ψ ≠ 0 ∧ op (search w γ) ψ = (x:ℂ) • ψ

/-- The full graph has no nonreal eigenvalues. -/
theorem real_energy {z : ℂ} (h : op (search w γ) ψ = z • ψ) (hne : ψ ≠ 0) :
    z = (z.re:ℂ) ∧ energy w γ z.re := by
  have he := test_hermitian (hermitian w γ) ψ ψ
  rw [h,inner_smul_left,inner_smul_right] at he
  have hz := mul_right_cancel₀ (inner_self_ne_zero.mpr hne) he
  have hi := congrArg Complex.im hz
  change -z.im = z.im at hi
  have hr : z = (z.re:ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im];linarith
  exact ⟨hr,ψ,hne,by rw [h,← hr]⟩

/-- Every real root of the shell determinant gives an eigenstate
on the full graph. -/
theorem of_root (hn : 6 ≤ n) (w : JohnsonVertex n 3) (h : char n γ x = 0) :
    energy w γ x := by
  obtain ⟨u,hu⟩ := native (by exact_mod_cast hn) h
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff] at hu
  have he : (FourDefs.hamiltonian γ n).mulVec u = x • u := hu.1
  refine ⟨embed w u,injective hn w hu.2,?_⟩
  rw [action_real hn,he,embed,embed,← map_smul]
  apply congrArg (Layers.lift w)
  ext i
  simp [complexify]

/-- Invertibility on the layers puts the oracle ket in the image
of the full spectral pencil. -/
theorem solve (hn : 6 ≤ n) (w : JohnsonVertex n 3) (h : char n γ x ≠ 0) :
    ∃ ψ, (x:ℂ) • ψ - op (search w γ) ψ = ket w := by
  let M := Matrix.scalar (Fin 4) x - FourDefs.hamiltonian γ n
  have hm : IsUnit M := by
    rw [M.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact (char_eq (by exact_mod_cast hn : (6:ℝ) ≤ n) γ x).symm ▸ h
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hm
    (fun i => if i = 0 then 1 else 0)
  exact ⟨embed w u,(pencil_action hn w γ x u).trans ((congrArg (embed w) hu).trans (origin w))⟩

/-- The lower spectral window of the actual graph is detected exactly
by the four-by-four determinant. -/
theorem energy_iff (hn : 6 ≤ n) (w : JohnsonVertex n 3) (hr : admissible n γ)
    (hx : x < -5/6) : energy w γ x ↔ char n γ x = 0 := by
  refine ⟨?_,of_root hn w⟩
  rintro ⟨ψ,hne,hψ⟩
  by_contra h
  obtain ⟨φ,hφ⟩ := solve hn w h
  apply hne (detect hn hr hx hψ ?_)
  rw [← ket_inner,← hφ,inner_sub_left,inner_smul_left,
    test_hermitian (hermitian w γ),hψ,inner_smul_right,Complex.conj_ofReal,sub_self]

/-- A simple pair below the cutoff with no missing lower energies. -/
def lowest (w : JohnsonVertex n 3) (γ a b : ℝ) : Prop :=
  a < b ∧ b < -5/6 ∧ energy w γ a ∧ energy w γ b ∧
    (∀ x < (-5/6 : ℝ), energy w γ x → x = a ∨ x = b) ∧
    ∀ x < (-5/6 : ℝ), ∀ ψ φ : Vec n 3, op (search w γ) ψ = (x:ℂ) • ψ →
      op (search w γ) φ = (x:ℂ) • φ → φ ≠ 0 → ∃ c : ℂ, ψ = c • φ

/-- Transfer of both low roots to the full graph, with simplicity. -/
theorem promote (hn : 6 ≤ n) (w : JohnsonVertex n 3) (hr : admissible n γ)
    (h : pair n γ a b) : lowest w γ a b :=
  ⟨h.1,h.2.1,of_root hn w h.2.2.1,of_root hn w h.2.2.2.1,
    fun x hx e => h.2.2.2.2 x hx ((energy_iff hn w hr hx).mp e),
    fun _ hx _ _ => simple hn hr hx⟩

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
