/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ExactRefinement
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RoundingDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact-order depth under the square-root bound on the supplied layers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
variable {σ : Fin D ≃ (Fin N → Bool)}
variable {d₁ d₂ g₁ g₂ : ℕ}
variable {R₁ R₂ : List (Circuit (ParallelData W₀ m D))}
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
variable {K₀ C₀ R₀' : ℝ} {ws : List (List τ)}


/-- Wires and grouping overhead for a given bound on the number
of original commuting layers. -/
def refinementFactor (k d : ℕ) (R : ℝ) := 2*d+R*((k:ℝ)*d+1)

/-- The combined round budget is still of square-root order when
the original list has at most R√N commuting layers, even if some
of those layers contain linearly many local terms. -/
theorem refinement_width (hn : 0 < N) (ht : gs.flatten.length ≤ c₀*N)
    (hr : (gs.length:ℝ) ≤ R₀'*Real.sqrt N)
    (hs : ws.length*slotCount N ≤ gs.flatten.length + gs.length*((k*c₀+1)*slotCount N)) :
    (ws.length:ℝ) ≤ refinementFactor k c₀ R₀' * Real.sqrt N := by
  have hw : 0 < slotCount N := by unfold slotCount;omega
  have h₀ := ht.trans (Nat.mul_le_mul_left c₀ (slot_range hn).1)
  have h₁ : ws.length ≤ c₀*slotCount N + gs.length*(k*c₀+1) := by
    apply le_of_mul_le_mul_right _ hw
    rw [add_mul,mul_assoc c₀,mul_assoc gs.length]
    exact hs.trans (Nat.add_le_add_right h₀ _)
  have h₂ : (ws.length:ℝ) ≤ c₀*(slotCount N:ℝ) + gs.length*((k:ℝ)*c₀+1) := by
    exact_mod_cast h₁
  unfold refinementFactor
  linarith only [h₂,mul_le_mul_of_nonneg_left (slot_range hn).2
    (Nat.cast_nonneg c₀ : (0:ℝ) ≤ c₀),
    mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ (k:ℝ)*c₀+1)]

/-- An implementation with order preservation and a quantitative
width bound follows directly from bounded incidence and arity. -/
theorem physical_refinement (hn : 0 < N) (h : Supported op sites gs.flatten)
    (hs : ∀ a ∈ gs.flatten, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ c₀) (hc : ∀ us ∈ gs, CommutingTerms op us)
    (hr : (gs.length:ℝ) ≤ R₀'*Real.sqrt N) :
    ∃ ws, DisjointGroups sites (slotCount N) ws ∧ ws.flatten.Perm gs.flatten ∧
      (ws.length:ℝ) ≤ refinementFactor k c₀ R₀' * Real.sqrt N ∧
      ∀ δ, productStep δ (labelledLayers op ws) = productStep δ (labelledLayers op gs) := by
  have hw : 0 < slotCount N := by unfold slotCount;omega
  have ho := fun a ha => overlap_bound (hs a ha).2 hd
  obtain ⟨ws,hg,hp,hl,he⟩ := refine_layers hw h ho hc
  exact ⟨ws,hg,hp,refinement_width hn (incidence_length (fun a ha => (hs a ha).1) hd) hr hl,he⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
