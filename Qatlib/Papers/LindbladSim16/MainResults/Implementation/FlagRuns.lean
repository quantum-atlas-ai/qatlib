/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagPrice
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagDiamond
public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Implementation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact common-weight sparse lists and the channel they simulate

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable {γ B₀ : ℝ}
set_option synthInstance.maxSize 4096

namespace Padding

/-- The certificate for a single padded list includes its actual compressed network
and the diamond accuracy on the initial system, after explicit initialization and readout of the flag. -/
def Simulates (S : Spec D m) (d : ℕ) (hB : 0 < B₀) (ht : 0 ≤ t) (ε γ : ℝ)
    (L : Lists (2*D) m q) : Prop :=
  let u := multiplier m B₀
  let Y := raised S u
  let ht' := div_nonneg ht (multiplier_pos m hB).le
  L.spec = Y ∧ Listed d γ Y.ham L.energy ∧ (∀ j, Listed d γ (Y.jump j) (L.jumps j)) ∧
    t/u * L.scale ≤ 18*d^4*(t*B₀) ∧ Runs Y L ht' ε ∧
      finiteDiamondNorm ((decode (Truncation.simulate L ht' ε)).map - S.flow t ht)
        ≤ ENNReal.ofReal ε

/-- Section 5 with common active coefficient γ, without a lower bound on any operator.
This uses full table preprocessing and arbitrary exact phases. -/
theorem common_coefficient (hD : 0 < D) (hd : 0 < d) (hb : 0 < B₀)
    {S : Spec D m} (hs : S.size ≤ B₀) (hp : Promised d S) (ht : 0 ≤ t) (he : 0 < ε)
    (hg : 0 < γ) (hu : γ ≤ 1) :
    ∃ L : Lists (2*D) m (count d γ (m+1)), Simulates S d hb ht ε γ L := by
  obtain ⟨L,hl,hsz,hh,hj⟩ := lists hD hd hb hs hp hg hu
  have hx := multiplier_pos m hb
  have ht' := div_nonneg ht hx.le
  have hr : Runs (raised S (multiplier m B₀)) L ht' ε := by
    rw [← hl]
    exact Truncation.physical L ht' he
  exact ⟨L,hl,hh,hj,scaled_cost hD hb hs ht hsz,hr,guarantee S hx ht _ hr.2.2.2⟩

/-- Exact phase tables allow unit coefficients and a width independent of the tolerance.
The segment count and the approximation inside each segment have separate budgets. -/
theorem fixed_labels (hD : 0 < D) (hd : 0 < d) (hb : 0 < B₀)
    {S : Spec D m} (hs : S.size ≤ B₀) (hp : Promised d S) (ht : 0 ≤ t) (he : 0 < ε) :
    ∃ q ≤ d^2*(m+2), ∃ L : Lists (2*D) m q, Simulates S d hb ht ε 1 L :=
  ⟨_,unit_width m d,common_coefficient hD hd hb hs hp ht he one_pos le_rfl⟩

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
