/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ProbabilityLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restoring the missing diagonal of the expected adjacency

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

/-- The centered matrix in the units of the search Hamiltonian. -/
def perturb (p : unitInterval) (G : SimpleGraph V) :=
  ((scale (Fintype.card V) p:ℂ)⁻¹) • liftC (centered p G)

/-- The scaled free walk before introducing the oracle. -/
def free (p : unitInterval) (G : SimpleGraph V) [DecidableRel G.Adj] :=
  scaledGraph G (scale (Fintype.card V) p)

omit [DecidableEq V] in
/-- The uniform projector has constant entries 1/n. -/
theorem uniform_entry (i j : V) :
    target (initial V) i j = ((Fintype.card V:ℂ))⁻¹ := by
  rw [target,Matrix.of_apply,initial_at,initial_at,Complex.star_def,Complex.conj_ofReal,
    ← sq,← Complex.ofReal_pow,rho_sq,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]

/-- Entrywise relation with the raw adjacency. -/
theorem scaled_entry (p : unitInterval) (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) :
    perturb p G i j =
      free p G i j - ((scale (Fintype.card V) p:ℂ)⁻¹) *
        (if i = j then 0 else (p:ℝ):ℝ) := by
  simp only [perturb,liftC,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,centered,
    Matrix.of_apply,noise_entry,Complex.ofReal_sub,mul_sub,free,scaledGraph,Complex.ofReal_inv]
  simp [SimpleGraph.adjMatrix_apply,apply_ite Complex.ofReal]

/-- Exact finite-order decomposition. For a loopless graph the mean
is the uniform projector minus I/n after normalization. -/
theorem corrected_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 0 < scale (Fintype.card V) p) :
    free p G = shifted (target (initial V) + perturb p G) (1/(Fintype.card V:ℝ)) := by
  have hp : (p:ℝ) ≠ 0 := by
    intro he
    rw [scale,he,mul_zero] at hd
    exact lt_irrefl 0 hd
  have hp' : ((p:ℝ):ℂ) ≠ 0 := by exact_mod_cast hp
  ext i j
  rw [shifted,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,scaled_entry,uniform_entry,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
  by_cases he : i = j
  · simp [he]
  rw [ite_eq_right he,ite_eq_right he,scale,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_inv, mul_assoc, inv_mul_cancel₀ hp']
  ring

/-- The perturbation is Hermitian for every parameter. -/
theorem perturb_hermitian (p : unitInterval) (G : SimpleGraph V) :
    (perturb p G).IsHermitian := by
  apply (liftC_hermitian (centered_symm p G)).smul
  simp [IsSelfAdjoint]

omit [DecidableRel G.Adj] in
/-- Normalizing the even-trace estimate gives the vanishing error scale. -/
theorem Typical.normalized (h : Typical p (depth (Fintype.card V)) G)
    (hk : 0 < depth (Fintype.card V)) (hd : 0 < scale (Fintype.card V) p)
    (x : EuclideanSpace ℂ V) : ‖op (perturb p G) x‖ ≤ spread (Fintype.card V) p * ‖x‖ := by
  rw [perturb,map_smul,_root_.smul_apply,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hd,spread,div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.action hk x) (by positivity)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
