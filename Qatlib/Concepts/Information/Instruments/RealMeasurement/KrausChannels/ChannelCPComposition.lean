/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.RealMeasurement.KrausChannels.ChannelChoi
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.KrausChannels.ChannelComposition
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.KrausChannels.ChannelCompletelyPositive
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Complete positivity and Choi trace under real qubit composition

Products of real one-qubit Kraus matrices give the composed channel. Its
finite action with a qubit reference preserves quadratic-form
nonnegativity, and the normalized Choi matrix of a complete composite
family has trace one.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Qatlib.Concepts.RealMeasurement
namespace ChannelCPComposition

open ChannelCompletelyPositive
open ChannelChoi
open QuantumChannelKraus
open PovmAxioms
open ProjectiveMeasurementAxioms

/-- The finite real `id ⊗ Φ` CP test is preserved by Kraus composition. -/
theorem comp_CP_2qubit {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : Matrix (Fin 4) (Fin 4) ℝ) (hρ : IsPSD ρ) :
    IsPSD (∑ i, idApply (comp A B i) ρ) :=
  channelMap_CP_2qubit (comp A B) ρ hρ

/-- The exact trace of the Choi matrix of the composite Kraus family. -/
theorem choi_trace_comp {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (choi (comp A B)).trace =
      ∑ i : Fin (k * l), ∑ a : Fin 2, ∑ b : Fin 2,
        ((comp A B) i) a b * ((comp A B) i) a b := by
  simpa using choi_trace (comp A B)

/-- For two Kraus sets, the normalized composite Choi matrix has trace one. -/
theorem choiNormalized_trace_one_comp {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B) :
    (choiNormalized (comp A B)).trace = 1 :=
  choiNormalized_trace_one (comp A B) (isKrausSet_comp A B hA hB)

end ChannelCPComposition
end Qatlib.Concepts.RealMeasurement
