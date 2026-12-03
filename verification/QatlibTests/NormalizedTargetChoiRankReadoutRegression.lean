module

import Qatlib.Concepts.KrausCompile.BinaryTree.SuccessReadoutRank

set_option autoImplicit false

namespace QatlibTests.NormalizedTargetChoiRankReadoutRegression

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.KrausCompile.BinaryTree

example {D M : ℕ} (U : Matrix (Fin M × Fin D) (Fin M × Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin D) ℂ)
    (seed : Fin M) (accept : Fin M → Bool) (reject : Fin M)
    (hreject : accept reject = false) :
    (ChoiMatrix (((readoutInstrument U hU seed).coarsen accept).branch true)).rank + 1 ≤ M :=
  choi_rank_add_one_le_physical_readout U hU seed accept reject hreject

/-- The public column reshaping reduces in an ordinary module on a rectangular input. -/
example (K : Fin 2 → Matrix (Fin 3) (Fin 2) ℂ) :
    successKrausColumns K (1, 2) 0 = K 0 2 1 := rfl

end QatlibTests.NormalizedTargetChoiRankReadoutRegression
