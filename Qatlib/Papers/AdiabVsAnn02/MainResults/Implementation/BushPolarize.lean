/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushWeightedGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polarization with a scalar layer multiplier on the physical two-component spin

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}
open Matrix

/-- An ordered physical state in the original two-component basis. -/
def PhysicalState (n : ℕ) (s : ℝ) (q : Bool) (u : ℕ → ℝ × ℝ) :=
  total n u = 1 ∧ bushHLam n 1 s *ᵥ vector n u = eigen q n s • vector n u

/-- Multiplication by a real weight shared by both components. -/
def amplify (W : ℕ → ℝ) (u : ℕ → ℝ × ℝ) (i : ℕ) := W i • u i

/-- Second multiplication by the same weight. -/
def repeated (W : ℕ → ℝ) (u : ℕ → ℝ × ℝ) := amplify (fun i => W i^2) u

/-- Exact scaled kinetic weight in the original form. -/
def conduct (n : ℕ) (s : ℝ) (i : ℕ) := tension n s i/Oscillator.mesh n^2

/-- The mass of a multiple of a real pair. -/
theorem scaled_mass (v : ℝ × ℝ) (x : ℝ) : mass₂ (x • v) = x^2*mass₂ v := by
  simp only [mass₂,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- Exact multiplier identity on the weight diagonal. -/
theorem layer_identity (n i : ℕ) (s β x : ℝ) (v : ℝ × ℝ) :
    layer n s β i (x^2 • v+v)-layer n s β i (x^2 • v)-layer n s β i v =
      2*layer n s β i (x • v) := by
  have he (r : ℝ) : layer n s β i (r • v) = r^2*layer n s β i v := by
    rw [layer,layer,scaled_mass]
    simp only [deviation,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [show x^2 • v+v = (x^2+1) • v by rw [add_smul,one_smul],he,he,he]
  ring

/-- Polarization of one bond exposes exactly the squared multiplier difference. -/
theorem bond_identity (n i : ℕ) (s x y : ℝ) (v w : ℝ × ℝ) :
    link n s i (x^2 • v+v) (y^2 • w+w)-link n s i (x^2 • v) (y^2 • w)-link n s i v w =
      2*(link n s i (x • v) (y • w)-conduct n s i*(y-x)^2*pair₂ v w) := by
  have hx (a b : ℝ × ℝ) : mass₂ (a+b) = mass₂ a+mass₂ b+2*pair₂ b a := by
    simp only [mass₂,pair₂,Prod.fst_add,Prod.snd_add]
    ring
  rw [link,link,link,link,conduct,add_sub_add_comm,hx,edge_identity x y v w]
  ring

/-- Exact total mass of a weighted two-component state. -/
theorem amplify_total (n : ℕ) (W : ℕ → ℝ) (u₁ : ℕ → ℝ × ℝ) :
    total n (amplify W u₁) = ∑ i ∈ range (n+1), W i^2*mass₂ (u₁ i) := by
  simp only [total,amplify,scaled_mass]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
