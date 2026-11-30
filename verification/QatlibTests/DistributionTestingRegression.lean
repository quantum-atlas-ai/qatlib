/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DistribTest19.Closeness

set_option warningAsError true

namespace QatlibTests.DistributionTestingRegression

open Qatlib.Concepts.DistribAccess.Access
open Qatlib.Papers.DistribTest19.Closeness
open Qatlib.Foundations.PureStateMath

/-- An ordinary consumer obtains a separate reflection oracle from
coherent preparation access. -/
noncomputable def getReflection {n e : Nat} {target : DensityOperator n}
    (preparation : PurifiedAccess target e) : ReflectionAccess preparation.prepared :=
  preparation.reflection

/-- The ordinary module can use the exact normalized product-marginal law. -/
theorem product_marginals (p q : Distribution (Fin 2)) :
    product p q =
      product (firstMarginal (product p q)) (secondMarginal (product p q)) :=
  (product_iff_own_marginals _).mp ⟨p, q, rfl⟩

end QatlibTests.DistributionTestingRegression
