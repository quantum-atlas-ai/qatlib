/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Current
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Green's identity and the exact flux at infinity
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Escape
open scoped ComplexConjugate
variable {a s : ℝ}


variable {f g : ℝ → ℂ}

/-- Pairing of representatives in the real coordinate. -/
def pairing (f g : ℝ → ℂ) := ∫ x, inner ℂ (f x) (g x)

/-- Square integrability of representatives gives absolute
integrability of the pairing. -/
theorem integrable_pair (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- Green's identity on the half-line. The first factor and
its image vanish on the other half. The only surviving term
is the current at positive infinity. -/
theorem green (ha : 1/2 < a) (h : 4*a = (q:ℝ))
    (hg : ContDiff ℝ ∞ g) (hv : MemLp g 2 volume) (hw : MemLp (image q g) 2 volume)
    {b : ℂ} (hb : Tendsto (current (outgoing a) g) atTop (𝓝 b)) :
    pairing (outgoing a) (image q g) - pairing (image q (outgoing a)) g = b := by
  let F := fun x => inner ℂ (outgoing a x) (image q g x) - inner ℂ (image q (outgoing a) x) (g x)
  have hi := integrable_pair (outgoing_mem ha) hw
  have hj := integrable_pair (image_mem ha h) hv
  have h₀ : ∀ x, x ∉ Ioi (0:ℝ) → F x = 0 := by
    intro x hx
    have hh := vanishing a q ((le_of_not_gt hx).trans_lt zero_lt_one)
    dsimp only [F]
    rw [hh.1,hh.2.2,inner_zero_left,inner_zero_left,sub_zero]
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (f' := F)
    (fun x _ => current_deriv (outgoing_smooth a) hg q x)
    (hi.sub hj).integrableOn hb
  have hc : current (outgoing a) g 0 = 0 := by
    have hh := vanishing a q (show (0:ℝ)<1 by norm_num)
    simp [current,hh.1,hh.2.1]
  rw [hc,sub_zero,setIntegral_eq_integral_of_forall_compl_eq_zero h₀] at ht
  rw [pairing,pairing,← integral_sub hi hj]
  exact ht

/-- The image of the outgoing vector has a nonreal pairing
with that vector. Its mismatch is the exact boundary term. -/
theorem imbalance (ha : 1/2 < a) (h : 4*a = (q:ℝ)) :
    pairing (outgoing a) (image q (outgoing a)) - pairing (image q (outgoing a)) (outgoing a) =
      -2*Complex.I :=
  green ha h (outgoing_smooth a) (outgoing_mem ha) (image_mem ha h)
    (outgoing_current (by linarith))

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
