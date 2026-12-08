module

import Qatlib.Papers.TensorNetwork08.MainResults.Cor41.Cor41BQPHard
import Qatlib.Papers.TensorNetwork08.MainResults.Cor42.Cor42Completeness

/-! Ordinary consumers of the conditional tensor-network corollaries. -/

namespace QatlibTests.TensorNetworkEncoding

/-- A family from the given circuit construction witnesses the existential conclusion. -/
public theorem hard_family {Family : Type} (circuit hard : Family → Prop)
    (construction : ∀ f, circuit f → hard f) (family : ∃ f, circuit f) :
    ∃ f, hard f := by
  exact Qatlib.Papers.TensorNetwork08.MainResults.Cor41.corollary4_1_bqp_hard
    Family circuit hard construction family

/-- The supplied forward and backward translations give the characterization on an instance. -/
public theorem encoding_iff {Instance : Type} (member encoding : Instance → Prop)
    (forward : ∀ x, member x → encoding x) (backward : ∀ x, encoding x → member x)
    (x : Instance) : member x ↔ encoding x := by
  exact Qatlib.Papers.TensorNetwork08.MainResults.Cor42.corollary4_2_completeness
    Instance member encoding forward backward x

end QatlibTests.TensorNetworkEncoding
