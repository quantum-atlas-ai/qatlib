/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RegularEffective
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The smooth-path hypotheses of the continuous comparison on every fine mesh
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- The smooth principal-generator construction applies to all
sufficiently fine meshes at a fixed physical duration. -/
theorem smooth_tail (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (ht : 0 < t) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ M ≥ L,
      ∃ K : ℝ → Matrix (Fin D) (Fin D) ℂ, (∀ u, (K u).IsHermitian) ∧
        EffectivePath F G (t/M) K ∧ ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 K s := by
  obtain ⟨r,hr,h⟩ := effective_c2 D
  obtain ⟨L,hL⟩ := exists_nat_gt (t/r)
  refine ⟨L+2,by omega,?_⟩
  intro M hm
  have hM : (L:ℝ) ≤ M := by exact_mod_cast (show L ≤ M by omega)
  have hM' : 0 < M := by omega
  have hd : t/M < r := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hr).mp (hL.trans_le hM)
  exact h F G hf hg ha hb _ (by positivity) hd

/-- The twice differentiable principal path supplies real first and
second derivatives for the continuous adiabatic estimate in (34). -/
theorem smooth_derivatives (hk : ∀ u, (K u).IsHermitian)
    (hc : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 K s)
    (hg : 0 < gap) (hx : ∀ s ∈ Icc (0:ℝ) 1, EnergyGap (hk s).eigenvalues {i} gap) :
    SmoothGap hk i (deriv K) (deriv (deriv K)) (fun _ => gap) := by
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 (deriv K) s :=
    (hc s hs).derivWithin (by decide)
  refine ⟨continuousOn_const,?_,fun s hs => ⟨?_,?_,hg,hx s hs⟩⟩
  · intro s hs
    have hh : ContDiffAt ℝ 0 (deriv (deriv K)) s := (hd s hs).derivWithin (by decide)
    exact hh.continuousAt.continuousWithinAt
  · exact ((hc s hs).differentiableAt (by decide)).hasDerivAt
  exact ((hd s hs).differentiableAt (by decide)).hasDerivAt

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
