/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Positive
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Simplicity from a connected set of positive transitions

A zero in a maximizing eigenvector propagates along every nonzero
edge of the transition graph. This proves the finite Perron argument
required by the two adiabatic paths, including empty graphs on one
legal state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}


variable {G : SimpleGraph ι} {x : EuclideanSpace ℂ ι}

private theorem propagate_zero (hn : NonnegativeLinks A)
    (hl : ∀ i j, G.Adj i j → A i j ≠ 0) {r : ℝ}
    (he : op A (positiveKet x) = (r:ℂ) • positiveKet x)
    {i j : ι} (h : G.Adj i j) (hi : x i = 0) : x j = 0 := by
  let f := fun k => (A i k * (‖x k‖:ℂ)).re
  have hz : ∑ k, f k = 0 := by
    have hh := congrArg (fun y : EuclideanSpace ℂ ι => y i) he
    change (∑ k, A i k * (‖x k‖:ℂ)) = (r:ℂ) * (‖x i‖:ℂ) at hh
    rw [hi,norm_zero,Complex.ofReal_zero,mul_zero] at hh
    rw [← Complex.re_sum,hh,Complex.zero_re]
  have hpos (k) : 0 ≤ f k := by
    by_cases hk : i = k
    · subst k
      simp [f,hi]
    obtain ⟨d,hd,hk'⟩ := hn _ _ hk
    rw [show f k = d * ‖x k‖ by simp [f,hk']]
    exact mul_nonneg hd (norm_nonneg _)
  have hj : f j = 0 :=
    le_antisymm ((Finset.single_le_sum (fun k _ => hpos k)
      (Finset.mem_univ j)).trans_eq hz) (hpos j)
  obtain ⟨d,_,hd⟩ := hn _ _ h.ne
  have hnz : d ≠ 0 := fun e => hl i j h (by simp [hd,e])
  simp only [f,hd,Complex.re_ofReal_mul,Complex.ofReal_re] at hj
  exact norm_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hnz)

/-- Every component of every nonzero top eigenket is nonzero. The
chosen graph need only be a connected spanning subgraph of the links. -/
theorem top_full [Nonempty ι] (ha : Aᴴ = A) (hn : NonnegativeLinks A)
    (hc : G.Connected) (hl : ∀ i j, G.Adj i j → A i j ≠ 0)
    (hx : x ≠ 0) (he : op A x = (peak (op A):ℂ) • x) (i : ι) : x i ≠ 0 := by
  intro h
  let z := ((‖x‖:ℂ)⁻¹) • x
  obtain ⟨hz,hz'⟩ : ‖z‖ = 1 ∧ op A z = (peak (op A):ℂ) • z := scale_eigen he hx
  have hp := modulus_eigen ha hn hz (energy_eq hz hz')
  have step {a b} (h : G.Adj a b) := propagate_zero hn hl hp h
  have push {a b} (w : G.Walk a b) : z a = 0 → z b = 0 := by
    induction w with
    | nil => exact id
    | cons e w ih => exact fun ha => ih (step e ha)
  have hi : z i = 0 := by simp [z,h]
  have hz0 : z = 0 := by
    ext j
    exact push (hc.preconnected i j).some hi
  simp [hz0] at hz

/-- A self-adjoint matrix with nonnegative off-diagonal entries and
a connected positive support has a simple upper spectral edge. -/
theorem simple_of_connected [Nonempty ι] (ha : Aᴴ = A) (hn : NonnegativeLinks A)
    (hc : G.Connected) (hl : ∀ i j, G.Adj i j → A i j ≠ 0) : SimpleTop (op A) := by
  have hs : IsSelfAdjoint (op A) := by
    unfold op
    rw [IsSelfAdjoint,← map_star,Matrix.star_eq_conjTranspose,ha]
  intro x y hx hy ex ey hxy
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hu := peak_eigen hs hx ex
  have hv := peak_eigen hs hy ey
  have hi := top_full ha hn hc hl (x := y) (by intro h;simp [h] at hy) hv i
  let a := x i / y i
  have he : op A (x - a • y) = (peak (op A) : ℂ) • (x - a • y) := by
    rw [map_sub,map_smul,hu,hv,smul_sub,smul_comm a]
  have hne : x - a • y ≠ 0 := by
    intro h
    have eq := congrArg (fun z => ⟪x,z⟫_ℂ) h
    simp only [inner_sub_right,inner_smul_right,hxy,inner_zero_right,
      inner_self_eq_norm_sq_to_K,hx] at eq
    simp at eq
  apply top_full ha hn hc hl hne he i
  change x i - a * y i = 0
  rw [show a = x i / y i from rfl,div_mul_cancel₀ _ hi,sub_self]

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
