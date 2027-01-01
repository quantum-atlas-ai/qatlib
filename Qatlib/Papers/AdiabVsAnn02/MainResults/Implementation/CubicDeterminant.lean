/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation of all subcell phases in the scaled lattice current

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}
variable {e τ ρ ξ η : ℝ}

/-- Exact determinant at two neighboring offsets. The fractional
displacement drops out, including when the two amplitudes have opposite signs. -/
theorem cancel_offset (p l₀ r₀ α β μ ν τ : ℝ) :
    combine p l₀ r₀ μ ν τ*combine p l₀ r₀ α β (τ+1)-
      combine p l₀ r₀ α β τ*combine p l₀ r₀ μ ν (τ+1) =
      -(α*ν-β*μ)*exp (l₀+r₀)*(exp p-exp (-p)) := by
  have hl : exp (l₀-(τ+1)*p) = exp (l₀-τ*p)*exp (-p) := by
    rw [← exp_add]; congr 1; ring
  have hr : exp (r₀+(τ+1)*p) = exp (r₀+τ*p)*exp p := by
    rw [← exp_add]; congr 1; ring
  have hc : exp (l₀+r₀) = exp (l₀-τ*p)*exp (r₀+τ*p) := by
    rw [← exp_add]; congr 1; ring
  unfold combine
  rw [hl,hr,hc]
  ring

/-- Limiting constant for the absolute current, four times the physical
prefactor. Both log-amplitudes use the uniquely determined shift. -/
def kernel (q : ℕ) (t a b c : ℝ) :=
  bond t c*(1/√(wellArea q t a b*wellArea q t b a))*
    exp (gain q t a b (crossing q t a b) c+gain q t b a (crossing q t a b) c)*
    (exp (momentum q t c)-exp (-momentum q t c))

/-- The physical coefficient will be strictly positive for every allowed penalty. -/
theorem kernel_pos (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hc : c ∈ Set.Ioo (weight θ) (weight φ)) :
    0 < kernel q t (weight θ) (weight φ) c := by
  have hp := core_positive hw hc
  have he := sub_pos.mpr (exp_lt_exp.mpr (neg_lt_self hp))
  have hb := bond_pos hw.1.2 (lanes hw hc).1.1
  have hl := (wings hw hq).1.area
  have hr := (wings hw hq).2.area
  unfold kernel
  positivity

/-- Current expressed directly in observed samples. -/
def measured (n : ℕ) (s G₀ : ℝ) (f g : ℕ → ℝ) (i : ℕ) :=
  nextBond n i s*(observed n G₀ g i*observed n G₀ f (i+1)-
    observed n G₀ f i*observed n G₀ g (i+1))

/-- The normalized current converges on any interior median edge,
whatever signs were chosen for the two finite eigenvectors. -/
theorem Doublet.measured_limit (h : Doublet U q t κ S A B X Y) (hw : Wells q t θ φ)
    (hq : 3 ≤ q) (hm : Median q t (weight θ) (weight φ) c G₀) (hi : LatticeAt U c τ I) :
    Tendsto (fun n => |measured n (whenAt n t (S n)) G₀ (X n) (Y n) (I n)|) U
      (𝓝 (kernel q t (weight θ) (weight φ) c)) := by
  obtain ⟨α,β,μ,ν,hp⟩ := h.profiles hw hq
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h.matching hw hq
  have hj := hi.next h.first.large
  have hx := h.first.observed_limit hw hq hm hi h₁ h₃ hp.xl hp.xr
  have hx' := h.first.observed_limit hw hq hm hj h₁ h₃ hp.xl hp.xr
  have hy := h.second.observed_limit hw hq hm hi h₂ h₄ hp.yl hp.yr
  have hy' := h.second.observed_limit hw hq hm hj h₂ h₄ hp.yl hp.yr
  have hb := next_limit h.first.large (when_limit h.first.large h.first.shift t) hi.point
  have ht := (hb.mul ((hy.mul hx').sub (hx.mul hy'))).abs
  have he := (h.orthogonal hw hq hp).determinant (wings hw hq).1.area (wings hw hq).2.area
  have hg := sub_pos.mpr (exp_lt_exp.mpr (neg_lt_self (core_positive hw hm.inner)))
  have hv := bond_pos hw.1.2 (lanes hw hm.inner).1.1
  rw [cancel_offset,abs_mul,abs_of_pos hv,abs_mul,abs_of_pos hg,abs_mul,abs_neg,he,
    abs_of_pos (exp_pos _),h.resonant hw hq,← mul_assoc,← mul_assoc] at ht
  exact ht

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
