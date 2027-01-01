/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushLiftPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coercivity of the signed Rayleigh excess on both variational tests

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

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- Signed Rayleigh excess of an unnormalized auxiliary vector at level q. -/
def surplus (P : Doublet n a) (q : Bool) (f : ℕ → ℝ) :=
  bench n a f-P.val q*mass₁ n f

/-- Removing a component of an eigenvector subtracts exactly the
eigenvalue times its squared coefficient from the form. -/
theorem State.away_energy (h : State n a E g) (f : ℕ → ℝ) :
    bench n a (away n g f) = bench n a f-E*dot n g f^2 := by
  rw [away,← mix_self,sub_mix,mix_sub,mix_sub,scale_mix,scale_mix,
    mix_scale,mix_scale,mix_self,mix_self,h.energy,mix_comm n a g f,h.2,exchange n f g]
  ring

/-- The excess depends only on the component orthogonal to the selected state. -/
theorem Doublet.residual (P : Doublet n a) (q : Bool) (f : ℕ → ℝ) :
    surplus P q f = bench n a (away n (P.vec q) f)-P.val q*mass₁ n (away n (P.vec q) f) := by
  rw [surplus,(P.state q).away_energy,away_mass (P.unit q)]
  ring

/-- A vector orthogonal to the first eigenstate pays at least the second
energy, with no normalization needed. -/
theorem Regular.second (h : Regular P) (hf : dot n (P.vec false) f = 0) :
    P.val true*mass₁ n f ≤ bench n a f := by
  have hh := P.above h.band (by linarith only [h.upper]) (P.remove hf)
  rw [Bool.not_false,(P.state true).away_energy] at hh
  have ht := mul_le_mul_of_nonneg_right
    (show P.val true ≤ 0.71 by linarith only [h.upper]) (mass_nn n (away n (P.vec true) f))
  rw [away_mass (P.unit true)] at ht hh
  linarith only [hh,ht]

/-- The sign and quantitative lower excess follow from the correct
orthogonality condition at each index. -/
theorem Regular.lower_excess (h : Regular P) (hf : q = true → dot n (P.vec false) f = 0) :
    0.2*mass₁ n (away n (P.vec q) f) ≤ surplus P q f := by
  rw [P.residual]
  cases q with
  | false =>
    have hh := h.second (away_orth (P.unit false) f)
    have hm := mass_nn n (away n (P.vec false) f)
    linarith only [hh,mul_le_mul_of_nonneg_right h.gap hm,hm]
  | true =>
    have hu (p : Bool) : dot n (P.vec p) (away n (P.vec true) f) = 0 := by
      cases p with
      | false => rw [away,dot_sub,dot_scale,hf rfl,P.orth,mul_zero,sub_zero]
      | true => exact away_orth (P.unit _) _
    have hh := P.above h.band (by linarith only [h.upper]) hu
    have hm := mass_nn n (away n (P.vec true) f)
    linarith only [hh,mul_le_mul_of_nonneg_right h.upper hm,hm]

/-- On an upper trial the excess has the opposite sign. The unused component
of the low plane still has its squared norm controlled. -/
theorem Regular.upper_excess (h : Regular P) (hf : Trial P q f) :
    0.2*mass₁ n (away n (P.vec q) f) ≤ -surplus P q f := by
  obtain ⟨x,y,hm,rfl⟩ := hf
  obtain ⟨hu,he⟩ := P.span x y
  rw [surplus,away_mass (P.unit q),hu,he,dot_add,dot_scale,dot_scale]
  cases q with
  | false =>
    rw [dot_self,P.unit,P.orth,hm.2 rfl]
    linarith
  | true =>
    have hh : dot n (P.vec true) (P.vec false) = 0 := P.flip true
    rw [hh,dot_self,P.unit]
    linarith only [mul_le_mul_of_nonneg_right h.gap (sq_nonneg x),sq_nonneg x]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
