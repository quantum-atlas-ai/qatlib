/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FreeBands
public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstSpectrum
public import Qatlib.Papers.WongMultimark16.Search.Physical.LastSpectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the scalar marked channel to genuine search eigenstates

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The free spectral intervals are disjoint from the two desired modes.
A single marked direction then suffices for recovering the physical
eigenstates from the exchange estimates. -/
theorem OneMarkedDirection.recover (h : OneMarkedDirection F) (hm : 0 < m)
    (hf : 0 < F.card) (hg : 0 < γ) (hd : 0 < δ)
    (hb : 2*δ ≤ γ ∨ (2*γ ≤ δ ∧ 2*δ ≤ m*γ))
    (hx : ∀ S : Submodule ℂ (Vec m), whole m ∈ S → indicator F ∈ S → x ∈ S)
    (hs : 1/2 ≤ ‖x+y‖ ∧ 1/2 ≤ ‖x-y‖)
    (hi : ‖shifted F γ x + (δ:ℂ) • y‖ ≤ ε)
    (ho : ‖shifted F γ y + (δ:ℂ) • x‖ ≤ ε)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hc : b < 1/2) (he : 4*ε ≤ a*δ*b) :
    Directions (generator F γ) (-(m*γ)) δ (a*δ) b x y := by
  obtain ⟨S,h₁,h₂,hs',hS⟩ := h
  have ht : a*δ ≤ δ/4 := by nlinarith
  have hp := mul_pos ha hd
  have hl := hs'.detected (γ := γ) (μ := -(m*γ)-δ) hf hp
    (fun e he => (free_distance hm hg hd ht hb he).1)
  have hu := hs'.detected (γ := γ) (μ := -(m*γ)+δ) hf hp
    (fun e he => (free_distance hm hg hd ht hb he).2)
  exact detect_pair hl hu (hS γ) (hx S h₁ h₂) hs hp (by linarith) hi ho he hc

/-- A small first coupling stays below half the free spectral gap. -/
theorem first_below (hm : 0 < m) (hb : Near k (m*γ))
    (hd : 2*(firstCenter k*Real.sqrt p)*ρ m ≤ 1) :
    2*firstCoupling m p k ≤ γ := by
  have hs : (ρ m)^2 * ((m:ℝ)*γ) = γ := by
    rw [← mul_assoc,mul_comm (_^2),rho_square hm,one_mul]
  have hz : 1 ≤ (m:ℝ)*γ := by linarith [hb.1]
  refine le_trans ?_ hs.le
  exact (show 2*firstCoupling m p k =
    (ρ m)^2 * (2*(firstCenter k*Real.sqrt p)*ρ m) by unfold firstCoupling;ring).le.trans
      (mul_le_mul_of_nonneg_left (hd.trans hz) (sq_nonneg _))

/-- Conversion to physical initial and active-row combinations, with
the same relative precision a on both energies and vectors. -/
theorem Layout.first_directions (h : Layout R F k) (hm : 0 < m)
    (hp : 0 < R.card) (hk : 0 < k) (hs : OneMarkedDirection F)
    (hb : Near k (m*γ)) (ha : 0 < a) (hc : a ≤ 1/4)
    (ht : 2*(firstCenter k*Real.sqrt R.card)*ρ m ≤ 1)
    (hx : pairLoss m R.card k ≤ a/2)
    (he : 4*exchangeCost m R.card k (m*γ) ≤ a*(firstCenter k*Real.sqrt R.card)*(a/2)) :
    Directions (generator F γ) (-(m*γ)) (firstCoupling m R.card k)
      (a * firstCoupling m R.card k) a (start m) (uniform (rows R)) := by
  have hz : ‖op (oracle (rows R)) (uniform (rows R))‖ = 1 := by
    have hu := (row_norms hm hp).1
    rw [uniform] at hu ⊢
    rw [map_smul,included (show rows R ⊆ rows R from le_rfl),hu]
  have hi := h.input_bound hm hb
  have ho := h.output_bound hm hp hb
  have hq := pair_size (contract _) hz hi ho (start_rows hm R)
    (hx.trans (by linarith : a/2 ≤ 1/2))
  have hd : 0 < firstCoupling m R.card k :=
    mul_pos (mul_pos (firstCenter_pos k) (by positivity)) (pow_pos (rho_pos hm) _)
  have hl := first_below hm hb ht
  obtain ⟨h₁,h₂⟩ := h.first_bounds hm hp hb rfl
  have hl' : 4*((ρ m)^3*exchangeCost m R.card k (m*γ)) ≤
      a*firstCoupling m R.card k*(a/2) := by
    unfold firstCoupling
    have hr := rho_pos hm
    linear_combination (ρ m)^3 * he
  have hh := hs.recover hm (by rw [h.count]; positivity) (by linarith : 0 < γ) hd
    (Or.inl hl) (fun S hw hf => S.smul_mem _ (S.add_mem hw (S.smul_mem _ hf)))
    hq h₁ h₂ ha hc (by linarith : a/2 < 1/2) hl'
  rw [norm_sub_rev] at hi
  apply (hh.change hi ho).mono
  unfold pairLoss at hx
  linarith [mul_nonneg (rho_pos hm).le (Real.sqrt_nonneg (R.card:ℝ))]

end Qatlib.Papers.WongMultimark16.Search.Physical
