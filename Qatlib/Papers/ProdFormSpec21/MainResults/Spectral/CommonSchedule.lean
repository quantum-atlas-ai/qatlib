/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.CommonMeasurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gap-independent first-order cost and true-energy success on a common state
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


/-- One pass requires at most order m√N rounds, including the
threshold controls and all work-bit gates. No gap or small-step
condition occurs in this count. -/
theorem single_pass_depth (hn : 0 < N) (hm : 0 < m)
    (hr : (r₀:ℝ) ≤ (k+2:ℝ)*c₀*Real.sqrt N) :
    (parallelCost m (slotCount N) 1 r₀:ℝ) ≤ m*((2+widthFactor k c₀)*Real.sqrt N) := by
  have he : 2*(m-1)+2 = 2*m := by omega
  have hf : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  have hs : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt];exact_mod_cast hn
  rw [parallelCost,he,one_mul,add_comm (2*slotCount N),Nat.cast_add]
  have hh := mul_le_mul hf (width_bound hn hr) (by positivity) (by positivity)
  push_cast at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- For a common eigenstate, one first-order pass suffices even
at zero gap. The same scheduled output realizes the nearest true
phase bin, and the individual pulse count is explicit. -/
theorem common_schedule (hn : 0 < N) (hm : 2 < m) (t : ℝ)
    (h : Supported op sites us) (hl : ∀ a ∈ us, (op a).IsHermitian)
    (hv : ∀ a ∈ us, LocalOn σ (sites a) (op a))
    (ha : ∀ a ∈ us, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j us ≤ c₀)
    (hc : Common (us.map op) v) (he : act (us.map op).sum v = (E:ℂ) • v) (hnv : ‖v‖ = 1) :
    ∃ gs, gs.flatten.Perm us ∧ DisjointGroups sites (slotCount N) gs ∧
      let rows := phaseRows (slotCount N) m op t gs 1
      Schedule σ op sites t rows (parallelCost m (slotCount N) 1 gs.length)
        (parallelCost m (slotCount N) 1 us.length) ∧
      (rows.length:ℝ) ≤ m*((2+widthFactor k c₀)*Real.sqrt N) ∧
      ∃ a : Fin m, bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*E)) ≤ 1/(2*(m:ℝ)) ∧
        4/Real.pi^2 ≤ phaseProbability
          (Run 1 rows.flatten (phaseInput (slotCount N) (by omega : 0 < m) v.ofLp)) a := by
  have hm' : 0 < m := by omega
  obtain ⟨gs,hg,hp,_,hr⟩ := assignment_counts hn ha hd
  have hs := phase_schedule hm' t 1 (h.perm hp)
    (fun a ha => hl a (hp.mem_iff.mp ha)) (fun a ha => hv a (hp.mem_iff.mp ha)) hg
  rw [hp.length_eq] at hs
  refine ⟨gs,hp,hg,hs,?_,?_⟩
  · rw [hs.2.1]
    exact single_pass_depth hn hm' hr
  refine common_readout t hm hnv (h.perm hp) hg (fun F hF => hc F ((hp.map op).mem_iff.mp hF)) ?_
  rwa [(hp.map op).sum_eq]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
