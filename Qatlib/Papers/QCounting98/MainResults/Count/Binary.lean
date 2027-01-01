/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Accuracy

@[expose] public section

/-!
# Walsh Count on n data wires, one response bit and p phase wires
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.InstrumentCore.Measurement
open Finset

variable {N P : ℕ}

open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical

open Qatlib.Concepts.GateVocabulary.GateVocab

/-- The register layout has no unused data or clock labels. -/
def layout (n p : ℕ) : ((Fin (2^n) × Bool) × Fin (2^p)) ≃ Reg (n+1+p) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr (bitVecEquiv n).symm (Equiv.refl Bool)).trans (regSuccEquiv n).symm)
    (bitVecEquiv p).symm).trans (Fin.appendEquiv (α := Bool) (n+1) p)

/-- This word executes both source Walsh transforms and the positive Fourier transform. -/
def binaryWord (n p : ℕ) : Circuit (Reg (n+1+p)) :=
  relabelCircuit (layout n p) (program (walsh p) (walsh n))

/-- The oracle is the bit oracle on the data and response wires with the clock untouched. -/
def binaryOracle (n p : ℕ) (F : Fin (2 ^ n) → Bool) :
    Matrix (Reg (n+1+p)) (Reg (n+1+p)) ℂ :=
  relabelGate (layout n p) (workspaceBitOracle F)

/-- The readout event corresponds to a given value on the phase wires. -/
def binaryEvent (n p : ℕ) (z : Fin (2 ^ p)) : Finset (Reg (n+1+p)) :=
  (univ.filter (fun u : (Fin (2^n) × Bool) × Fin (2^p) => u.2 = z)).map
    (layout n p).toEmbedding

/-- The actual preparation input is the all-zero register. -/
theorem binary_input (n p : ℕ) :
    relabelState (layout n p) (Ket ((0, false), 0)) = Ket (ZeroStr (n+1+p)) := by
  have h : (layout n p).symm (ZeroStr (n+1+p)) = ((0, false), 0) := by
    change ((bitVecEquiv n (ZeroStr n), false), bitVecEquiv p (ZeroStr p)) = _
    rw [bitVecEquiv_zeroStr, bitVecEquiv_zeroStr]
  funext x
  simp only [relabelState, Function.comp_apply, Qatlib.Foundations.PureStateMath.Ket,
    ← h, Equiv.apply_eq_iff_eq]

/-- The actual positive-sign label masses are those of the physical binary execution. -/
theorem binary_probability (n p : ℕ) (F : Fin (2^n) → Bool) (z : Fin (2^p)) :
    MeasureProb (Run (binaryOracle n p F) (binaryWord n p) (Ket (ZeroStr (n+1+p))))
      (binaryEvent n p z) = (sample (walsh p) (walsh n) F).prob z := by
  rw [← binary_input]
  exact (run_relabelCircuit_readout (layout n p) (workspaceBitOracle F)
    (program (walsh p) (walsh n)) (Ket ((0, false), 0))
    (univ.filter (fun u => u.2 = z))).2

/-- The unitaries counted as fixed gates are register matrices. This accounting does
not decompose them into an elementary gate set. -/
theorem binary_resources (n p : ℕ) :
    QueryCount (binaryWord n p) = 2 ^ p ∧ GateCount (binaryWord n p) = 7 * 2 ^ p + 2 ∧
      IsUnitaryCircuit (binaryWord n p) := by
  obtain ⟨hu, hq, hg, _⟩ := relabelCircuit_legality_resources (layout n p)
    (program (walsh p) (walsh n))
  obtain ⟨hq', hg', hu', _⟩ := program_spec (walsh p) (walsh n) (fun _ => false)
  exact ⟨hq.trans hq', hg.trans hg', hu.mpr hu'⟩

/-- Theorem 5 with the exact physical wire layout, the printed Walsh preparations and
the positive Fourier sign, for all admissible powers of two. -/
theorem binary_theorem5 (n p : ℕ) (F : Fin (2^n) → Bool)
    (ht : (sourceMarked F).card ≤ 2 ^ n / 2) (hp : 4 ≤ 2 ^ p) :
    QueryCount (binaryWord n p) = 2 ^ p ∧
      8 / Real.pi ^ 2 ≤ ∑ z ∈ univ.filter (fun z : Fin (2 ^ p) =>
        |result (2 ^ n) z - (sourceMarked F).card| <
          2 * Real.pi / (2 ^ p : ℕ) * Real.sqrt ((sourceMarked F).card * ((2 ^ n : ℕ) : ℝ)) +
            Real.pi ^ 2 / ((2 ^ p : ℕ) : ℝ) ^ 2 * (2 ^ n : ℕ)),
        MeasureProb (Run (binaryOracle n p F) (binaryWord n p) (Ket (ZeroStr (n+1+p))))
          (binaryEvent n p z) := by
  refine ⟨(binary_resources n p).1, ?_⟩
  simp_rw [binary_probability]
  exact (theorem5 (walsh p) (walsh n) F ht hp).2

end Qatlib.Papers.QCounting98.MainResults.Count
