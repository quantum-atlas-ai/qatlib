/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Decoding.CssGreedyDecode.SyndromeGreedy.QuantumLDPCDecoding

@[expose] public section

/-!
# Noisy syndrome invariant for small-set-flip decoding

[FawziGrospellierLeverrier2018], Algorithm 2, maintains the measured syndrome of
the residual error while accumulating data corrections. Binary vectors represent
the sets in the algorithm and the CSS X-check matrix represents its parity
syndrome. The update preserves the same syndrome measurement error in each step.
The invariant applies to any selected flip, independently of the selection rule.
-/

set_option autoImplicit false

namespace Qatlib.Papers.ExpanderFT18.NoisySSF

open Matrix

/-- Updating the stored noisy syndrome by the check vector of the selected flip
keeps it equal to the syndrome of the newly corrected data plus the fixed noise. -/
theorem noisy_residual_syndrome_step {ι κ : Type*} [Fintype ι]
    (checks : Matrix κ ι (ZMod 2)) (error estimate flip : ι → ZMod 2)
    (noise stored : κ → ZMod 2) (hstored : stored = checks *ᵥ (error + estimate) + noise) :
    stored + checks *ᵥ flip = checks *ᵥ (error + (estimate + flip)) + noise := by
  rw [hstored, ← add_assoc error estimate flip]
  exact (Qatlib.Concepts.CssGreedyDecode.SyndromeGreedy.noisy_syndrome_update
    checks (error + estimate) flip noise).symm

end Qatlib.Papers.ExpanderFT18.NoisySSF
