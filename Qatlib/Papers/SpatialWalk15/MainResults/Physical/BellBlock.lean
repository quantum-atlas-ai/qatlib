/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BellCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# On-site block in the symmetric and antisymmetric channels

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- All nine entries on the three sites, before changing basis. -/
theorem Triple.sites (ht : Triple G l i j) (hd : 0 < d)
    {k q : V} (hk : k ∈ ({l,i,j} : Finset V)) (hq : q ∈ ({l,i,j} : Finset V)) :
    ⟪ket k,op (bellMatrix G l i j d) (ket q)⟫_ℂ = if k = q then -1 else 0 := by
  have ⟨hl,hr,hi,h₁,h₂,h₃⟩ := ht
  have h₄ : ¬ G.Adj i l := fun he => h₁ he.symm
  have h₅ : ¬ G.Adj j l := fun he => h₂ he.symm
  have h₆ : ¬ G.Adj j i := fun he => h₃ he.symm
  rw [read_site,bellMatrix,Matrix.neg_apply,Matrix.add_apply,star_entry G _ _ _ hd]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk hq
  rcases hk with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    simp [threeSites,mark,hl,hr,hi,hl.symm,hr.symm,hi.symm,h₁,h₂,h₃,h₄,h₅,h₆]

/-- A pair in the receiver plane has no direct matrix element to Charlie. -/
theorem Triple.site_pair (ht : Triple G l i j) (hd : 0 < d) (σ : ℝ) :
    ⟪ket l,op (bellMatrix G l i j d) (signedPair (ket i) (ket j) σ)⟫_ℂ = 0 := by
  have hi := ht.sites hd (k := l) (q := i) (by simp) (by simp)
  have hj := ht.sites hd (k := l) (q := j) (by simp) (by simp)
  rw [signedPair,map_smul,map_add,map_smul,inner_smul_right,inner_add_right,inner_smul_right,
    hi,hj,ite_eq_right ht.1,ite_eq_right ht.2.1,mul_zero,add_zero,mul_zero]

/-- A signed combination sees exactly the compression of negative
identity, with no assumption about invariance of the plane. -/
theorem Triple.pair_pair (ht : Triple G l i j) (hd : 0 < d) (σ τ : ℝ) :
    ⟪signedPair (ket i) (ket j) σ,
      op (bellMatrix G l i j d) (signedPair (ket i) (ket j) τ)⟫_ℂ =
      ((-(1+σ*τ)/2:ℝ):ℂ) := by
  have h₁ := ht.sites hd (k := i) (q := i) (by simp) (by simp)
  have h₂ := ht.sites hd (k := j) (q := j) (by simp) (by simp)
  have h₃ := ht.sites hd (k := i) (q := j) (by simp) (by simp)
  have h₄ := ht.sites hd (k := j) (q := i) (by simp) (by simp)
  simp only [signedPair,map_smul,map_add,inner_smul_left,inner_smul_right,
    inner_add_left,inner_add_right,Complex.conj_ofReal,h₁,h₂,h₃,h₄,ite_true,
    ite_eq_right ht.2.2.1,ite_eq_right ht.2.2.1.symm]
  calc
    _ = ((ρ 2):ℂ)^2 * (-(1+(σ:ℂ)*τ)) := by ring
    _ = _ := by rw [← Complex.ofReal_pow,rho_sq]; push_cast; ring

/-- Exact on-site block in Charlie, symmetric and antisymmetric directions. -/
theorem Triple.channels (ht : Triple G l i j) (hd : 0 < d) :
    let H := bellMatrix G l i j d
    let y := bell i j
    let z := antisymmetric i j
    ⟪ket l,op H (ket l)⟫_ℂ = -1 ∧ ⟪ket l,op H y⟫_ℂ = 0 ∧ ⟪ket l,op H z⟫_ℂ = 0 ∧
    ⟪y,op H y⟫_ℂ = -1 ∧ ⟪z,op H z⟫_ℂ = -1 ∧ ⟪y,op H z⟫_ℂ = 0 := by
  refine ⟨?_,ht.site_pair hd 1,ht.site_pair hd (-1),?_,?_,?_⟩
  · simpa using ht.sites hd (k := l) (q := l) (by simp) (by simp)
  · norm_num [bell,ht.pair_pair hd]
  · norm_num [antisymmetric,ht.pair_pair hd]
  norm_num [bell,antisymmetric,ht.pair_pair hd]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
