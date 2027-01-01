/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.FixedLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing commuting alternating layers for a nearest-neighbor chain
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


/-- The odd and even positions of a nearest-neighbor chain
form two commuting families. The second family excludes the
first position, so the induction tracks the adjacency boundary. -/
theorem alternate_partition (h : Chain (us.map op)) :
    ∃ p q : List τ, (p++q).Perm us ∧ CommutingTerms op p ∧ CommutingTerms op q ∧
      ∀ b ∈ q, b ∈ us.tail := by
  induction us with
  | nil => exact ⟨[],[],List.Perm.refl _,by simp [CommutingTerms],
      by simp [CommutingTerms],by simp⟩
  | cons a us ih =>
    rw [List.map_cons,Chain,← List.map_tail] at h
    obtain ⟨p,q,hp,h₁,h₂,h₃⟩ := ih h.2
    have ha : ∀ b ∈ q, Commute (op a) (op b) :=
      fun b hb => h.1 _ (List.mem_map_of_mem (h₃ b hb))
    refine ⟨a::q,p,?_,?_,h₁,?_⟩
    · rw [List.cons_append]
      exact (List.perm_append_comm.trans hp).cons a
    · intro b hb c hc
      rcases List.mem_cons.mp hb with hb' | hb'
      · subst b
        rcases List.mem_cons.mp hc with hc' | hc'
        · subst c
          exact Commute.refl _
        exact ha c hc'
      rcases List.mem_cons.mp hc with hc' | hc'
      · subst c
        exact (ha b hb').symm
      exact h₂ b hb' c hc'
    intro b hb
    exact hp.mem_iff.mp (List.mem_append.mpr (.inl hb))

/-- Alternating the terms yields a two-layer decomposition of
the same Hamiltonian. The product uses this chosen order. No equality
with a different original ordering of noncommuting terms is assumed. -/
theorem alternate_layers (h : Chain (us.map op)) :
    ∃ p q : List τ, [p,q].flatten.Perm us ∧ CommutingTerms op p ∧ CommutingTerms op q ∧
      (labelledLayers op [p,q]).sum = (us.map op).sum := by
  obtain ⟨p,q,hp,h₁,h₂,_⟩ := alternate_partition h
  have hh : [p,q].flatten.Perm us := by simpa using hp
  exact ⟨p,q,hh,h₁,h₂,(labelled_sum _ _).trans (hh.map op).sum_eq⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
