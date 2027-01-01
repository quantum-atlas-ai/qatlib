/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Tolerances
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DistantMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parameterizing an arbitrary common jumping rate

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
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- A dimensionless rate x corresponds to the physical rate x/d. -/
def probe (G : Sample m) (i : Site m) (x : ℝ) := (x:ℂ) • bulk G + mark i

/-- The shifted local energy with the true degree at i. -/
def siteLevel (G : Sample m) (i : Site m) (x : ℝ) :=
  1+x^2*(valence G i/degree m^2)

/-- Real multiples of the free generator with a unit potential are Hermitian. -/
theorem probe_hermitian (G : Sample m) (i : Site m) (x : ℝ) :
    (probe G i x).IsHermitian :=
  ((scaled_hermitian G _).smul (show IsSelfAdjoint (x:ℂ) from Complex.conj_ofReal _)).add
    (mark_hermitian i)

/-- Conversion between the paper's Hamiltonian sign and the positive
operator used for the energy estimates. -/
theorem actual (hm : 0 < m) (G : Sample m) (i : Site m) (γ t : ℝ) :
    hit G i γ t =
      ‖⟪ket i,walk (probe G i (degree m*γ)) (-t) (initial (Site m))⟫_ℂ‖^2 := by
  have hd := degree_pos hm
  have he : graphWalk G i γ = ((-1:ℝ):ℂ) • probe G i (degree m*γ) := by
    rw [probe,bulk_eq G hm,scaledGraph,← mul_smul,← Complex.ofReal_mul,
      mul_comm (degree m) γ,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one,graphWalk,
      Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_add,neg_smul]
    rfl
  rw [hit,he,reparametrize,neg_one_mul,read_ket]

/-- Identity of the spatial eigenstate in the positive convention. -/
theorem Controls.principal (h : Controls G v a t) :
    Principal (bulk G) v a := h.aligned.2.1

/-- The input remains close to an eigenstate of the perturbed
Hamiltonian uniformly in the jumping rate. -/
theorem Controls.global_mode (h : Controls G v a t) (i : Site m) (x : ℝ) :
    Quasimode (probe G i x) (initial (Site m)) (x*a) (stateError m) (energyError m) := by
  have hu := h.principal
  refine ⟨h.aligned.1.2.1,v,?_,?_⟩
  · unfold stateError
    linarith [h.input,pow_nonneg (small_pos h.1).le 7]
  rw [shifted_eval,probe,map_add,_root_.add_apply,map_smul,_root_.smul_apply,hu.2.2.1,
    ← mul_smul,Complex.ofReal_mul,add_sub_cancel_left,mark_value,norm_smul,ket_norm,mul_one]
  have he := h.component i
  rw [← inner_conj_symm,read_ket,Complex.norm_conj] at he
  unfold energyError
  linarith [h.lower_power (by decide : 28 ≤ 64),pow_nonneg (small_pos h.1).le 28]

/-- Exact expression for the local energy used by the detuning test. -/
theorem Controls.site (h : Controls G v a t) (i : Site m) (x : ℝ) :
    localEnergy ((x:ℂ) • bulk G) (ket i) = siteLevel G i x := by
  rw [localEnergy,map_smul,_root_.smul_apply,scale_norm,mul_pow,sq_abs,h.local_square,siteLevel]

/-- Simultaneous validity of the local trial on the relevant rate interval. -/
theorem Controls.target_mode (h : Controls G v a t) (hi : TriangleFreeAt G i) (hx : |x| ≤ 3) :
    Quasimode (probe G i x) (ket i) (siteLevel G i x) (stateError m) (energyError m) := by
  have hd : Dominated ((x:ℂ) • bulk G) (bulk G) := by
    rw [bulk_eq G h.1]
    exact scaled_dominated G (degree_pos h.1) hx
  have hs : Supported G ((x:ℂ) • bulk G) := by
    rw [bulk_eq G h.1] at hd ⊢
    exact hd.support
  rw [← h.site]
  exact h.local_mode hd i (single_local (h.principal.1.smul
    (show IsSelfAdjoint (x:ℂ) from Complex.conj_ofReal _)) hs hi)

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
