/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Nearby
public import Qatlib.Papers.ProdFormSpec21.MainResults.SourceLemma3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Isolation and conjugate eigenlines for real layers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}


/-- A spectral gap at a single basis label forces every
eigenvector at that same energy to be collinear. -/
theorem Energies.simple_line (he : Energies F e u) (hg : 0 < gap)
    (hs : EnergyGap u {i} gap) (hv : act F v = (u i:ℂ) • v) :
    v = ⟪e i,v⟫_ℂ • e i := by
  have hd : Diagonalizes F e (fun j => (u j:ℂ)) := he
  calc
    _ = ∑ j, ⟪e j,v⟫_ℂ • e j := (e.sum_repr' v).symm
    _ = _ := by
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => ?_)
      have hh := (hd.coeff v j).symm
      rw [hv,inner_smul_right] at hh
      have ha : u j ≠ u i := sub_ne_zero.mp (abs_pos.mp
        (hg.trans_le (hs i (Finset.mem_singleton_self _) j (by simpa using hj))))
      have hb : ((u j:ℂ) - (u i:ℂ))*⟪e j,v⟫_ℂ = 0 := by rw [sub_mul,hh,sub_self]
      rw [(mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr ((fun hi => ha (Complex.ofReal_injective hi)))),
        zero_smul]

/-- A Hermitian symmetric matrix has real entries. -/
theorem real_entry (hf : F.IsHermitian) (hr : F.IsSymm) (i j : Fin D) :
    star (F i j) = F i j := (hf.apply j i).trans (hr.apply i j)

/-- Entrywise conjugation preserves an eigenspace of a real
Hermitian Hamiltonian. -/
theorem star_eigen (hf : F.IsHermitian) (hr : F.IsSymm)
    (hv : act F v = (E:ℂ) • v) :
    act F (WithLp.toLp 2 (star v.ofLp)) =
      (E:ℂ) • (WithLp.toLp 2 (star v.ofLp) : EuclideanSpace ℂ (Fin D)) := by
  have he : F *ᵥ v.ofLp = (E:ℂ) • v.ofLp := congrArg WithLp.ofLp hv
  apply WithLp.ofLp_injective 2
  change F *ᵥ (star v.ofLp) = (E:ℂ) • star v.ofLp
  funext j
  have hh := congrArg star (congrFun he j)
  simp only [Matrix.mulVec,dotProduct,star_sum,star_mul,real_entry hf hr,Pi.smul_apply,
    smul_eq_mul,RCLike.star_def,Complex.conj_ofReal,Pi.star_apply] at hh ⊢
  simpa only [mul_comm] using hh

/-- Any phase convention for an isolated eigenvector of a
real Hamiltonian yields a vector proportional to its conjugate. -/
theorem conjugate_line (hf : F.IsHermitian) (hr : F.IsSymm) (he : Energies F e u)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) :
    ∃ c : ℂ, star (e i).ofLp = c • (e i).ofLp := by
  have hh := he.simple_line hg hs (star_eigen hf hr (he i))
  exact ⟨_,congrArg WithLp.ofLp hh⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
