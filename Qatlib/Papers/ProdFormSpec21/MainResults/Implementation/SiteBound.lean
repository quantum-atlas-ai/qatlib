/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.SiteGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single weighted step condition for the spectral estimates in Lemma 3

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


open PhaseCircuit

namespace OneSite

variable {τ : Type*} {op : τ → Matrix (Fin D) (Fin D) ℂ}
variable {sites : τ → Finset (Fin (n+1))}
variable {us : List τ} {gs : List (List τ)} {J : ℝ}


/-- The root mean square bound already controls every isolated gap.
Term counts and the lengths of the ordered layers do not appear. -/
theorem gap_bound (σ : Fin D ≃ (Fin (n+1) → Bool)) (hj : 0 ≤ J)
    (hl : ∀ a ∈ us, LocalOn σ (sites a) (op a))
    (hm : ∑ j, (strength op sites j us)^2 ≤ J^2*(n+1:ℝ))
    (he : Energies (us.map op).sum e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap) :
    gap ≤ 2*J := by
  have h : ∑ _ : Fin (n+1), (gap/2)^2 ≤ ∑ j, (strength op sites j us)^2 := by
    refine Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (by positivity) ?_ 2)
    linarith only [site_gap σ hl he hg hs j]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at h
  have h₁ : (gap/2)^2 ≤ J^2 := by
    exact le_of_mul_le_mul_left ((h.trans hm).trans_eq (mul_comm _ _)) (by positivity)
  linarith only [le_of_sq_le_sq h₁ hj]

/-- Under site locality, the indicated order gap divided by the
number of sites gives both estimates needed for the principal logarithm. -/
theorem single_condition (hj : 0 < J) (hg : 0 < gap) (hu : gap ≤ 2*J)
    (ht : t ≤ gap / (20*J^2*(n+1:ℝ))) :
    t*(J*(n+1:ℝ)) ≤ 1/10 ∧ t*(J^2*(n+1:ℝ)) ≤ gap/4 := by
  have h := (le_div_iff₀ (by positivity : 0 < 20*J^2*(n+1:ℝ))).mp ht
  constructor
  · apply le_of_mul_le_mul_left _ hj
    linarith only [h,hu]
  linarith only [h,hg]

/-- With a spectral gap and cancellation, the sole time restriction
here is proportional to gap/N, uniformly over all layer decompositions
with the given weighted normalization. -/
theorem shift (σ : Fin D ≃ (Fin (n+1) → Bool)) (hj : 0 < J)
    (hl : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (h : Supported op sites gs.flatten)
    (hm : ∑ j, (strength op sites j gs.flatten)^2 ≤ J^2*(n+1:ℝ))
    (ha : ∀ a ∈ gs.flatten, (op a).IsHermitian) (ht : 0 < t)
    (hb : t ≤ gap / (20*J^2*(n+1:ℝ)))
    (he : Energies (gs.flatten.map op).sum e u) (hg : 0 < gap)
    (hs : EnergyGap u {i} gap) (hc : Cancels (labelledLayers op gs) (e i)) :
    let xs := labelledLayers op gs
    ∃ F, Effective (productStep t xs) F t ∧
      (∀ G, Effective (productStep t xs) G t → G = F) ∧
      ‖⟪e i,act (F-(gs.flatten.map op).sum) (e i)⟫_ℂ‖ ≤ 8*J^3*(n+1:ℝ)^2*t^2 ∧
      ∀ (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (r : Fin D → ℝ),
        Energies F f r →
        ∃ j, |r j-u i| ≤ gap/2 ∧
          (∀ j', |r j'-u i| ≤ gap/2 → j' = j) ∧
          |r j-u i| ≤ (8*J^3+4*J^4/gap)*(n+1:ℝ)^2*t^2 := by
  obtain ⟨h₁,h₂⟩ := single_condition hj hg (gap_bound σ hj.le hl hm he hg hs) hb
  have hh := strength_shift hj.le h (by simpa using hm) ha ht (by simpa using h₁)
    (by simpa using h₂) he hg hs hc
  simpa only [Nat.cast_add,Nat.cast_one] using hh

end OneSite

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
