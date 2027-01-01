/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PulseWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalizing by the true greatest eigenvalue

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

/-- The freely evolving term measured in units of its principal level. -/
def byTop (H : Matrix V V ℂ) (a : ℝ) := ((a⁻¹:ℝ):ℂ) • H

/-- Dividing by the principal value makes the correction lemma
applicable with a vanishing absolute spectral ratio. -/
theorem Aligned.gap (h : Aligned H s v a t b) (hb : b ≤ 1/40) :
    Gap (byTop H a) v (10*b) := by
  obtain ⟨h₀,ha,_,_,_⟩ := h.levels
  have hp : 0 < a := by linarith
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨h.1.1.smul (show IsSelfAdjoint ((a⁻¹:ℝ):ℂ) from Complex.conj_ofReal _),
    h.2.1.2.1,?_,by positivity,by linarith,?_⟩
  · rw [byTop,map_smul,_root_.smul_apply,h.2.1.2.2.1,← mul_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ hn,one_smul]
  intro x hx
  rw [byTop,map_smul,_root_.smul_apply,scale_norm,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp]
  refine (h.off hx).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-- The physical jumping rate includes the top scale and the separate
correction from the marked state. -/
theorem byTop_hit (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : unitInterval) (i : V) (a r t : ℝ) :
    searchProb (byTop (free p G) a) (initial V) (ket i) r t (-1) =
      hit G i ((r/a)/scale (Fintype.card V) p) t := by
  rw [hit_eq,searchProb,searchProb,plusOracle,plusOracle,byTop,← mul_smul,
    ← Complex.ofReal_mul,← div_eq_mul_inv]
  rfl

/-- Absolute distance of the physical rate times np from one. -/
theorem rate_distance (ha : 3/4 ≤ a) (hb : |a-1| ≤ b) (hd : 0 < d)
    (hr : |t-1| ≤ 20*b) :
    |d*((t/a)/d)-1| ≤ 42*b := by
  have hp : 0 < a := by linarith
  have h₀ := (abs_nonneg _).trans hb
  rw [mul_div_cancel₀ _ hd.ne',div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hu := abs_sub_le t 1 a
  rw [abs_sub_comm 1 a] at hu
  nlinarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
