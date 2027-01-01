/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.AllMarks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact cancellation between distinct unordered edges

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

/-- Two different off-diagonal edges have zero covariance. -/
theorem two_bits (p : unitInterval) {e f : EdgeIndex V} (he : e ≠ f) :
    mean p (fun G => fluctuation p (bits G e) * fluctuation p (bits G f)) = 0 := by
  let w : Fin 2 → EdgeIndex V := ![e,f]
  have hm : timesUsed w e = 1 := by
    have hf : (Finset.univ.filter fun i => w i = e) = {0} := by
      ext i
      fin_cases i <;> simp [w,Ne.symm he]
    rw [timesUsed,hf,Finset.card_singleton]
  have hu := mean_word p w
  rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [hm,moment_one])] at hu
  simpa [Fin.prod_univ_two,w] using hu

/-- A diagonal step contributes nothing, and edge directions are
identified before testing independence. -/
theorem noise_orthogonal (p : unitInterval) {e f : Sym2 V} (he : e ≠ f) :
    mean p (fun G => noise p G e * noise p G f) = 0 := by
  by_cases ha : e ∈ Sym2.diagSetᶜ
  · by_cases hb : f ∈ Sym2.diagSetᶜ
    · simp only [noise,dite_eq_left ha,dite_eq_left hb]
      exact two_bits _ (fun h => he (congrArg Subtype.val h))
    simp only [noise,dite_eq_right hb,mul_zero,mean_const]
  simp only [noise,dite_eq_right ha,zero_mul,mean_const]

/-- Variance bound including dummy diagonal edges. -/
theorem noise_square (p : unitInterval) (e : Sym2 V) :
    mean p (fun G => noise p G e * noise p G e) ≤ (p:ℝ) := by
  have hu := noise_bound (fun _ : Fin 2 => e) p.2.1 (le_refl (1:ℝ))
    (by simp : (p:ℝ) ≤ (p:ℝ)*1^2)
  apply le_trans (le_abs_self _)
  have he : (Finset.univ.image (fun _ : Fin 2 => e)) = {e} := by
    ext i
    simp [eq_comm]
  simpa [Fin.prod_univ_two,he,sq] using hu

/-- Only the two possible orientations can contribute. The estimate is
valid without assuming that either pair is off the diagonal. -/
theorem noise_covariance (p : unitInterval) (i j u v : V) :
    mean p (fun G => noise p G s(i,j)*noise p G s(u,v)) ≤
      (if i = u then if j = v then (p:ℝ) else 0 else 0) +
      (if j = u then if i = v then (p:ℝ) else 0 else 0) := by
  have hp := p.2.1
  by_cases he : s(i,j) = s(u,v)
  · rw [he]
    apply (noise_square p _).trans
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [ite_true] <;> split_ifs <;> linarith
  rw [noise_orthogonal _ he]
  split_ifs <;> linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
