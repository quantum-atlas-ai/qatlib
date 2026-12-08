/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BayesianShad20.SourceStatements

@[expose] public section

namespace QatlibTests.BayesianSourceStatements

open Qatlib.Papers.BayesianShad20

/-- Consume the empirical shadow law, including the full multiplicity bound. -/
theorem consumes_empirical_shadow : EmpiricalShadowLaw := empirical_shadow_law

/-- Consume the complete finite Born posterior and joint-risk law. -/
theorem consumes_joint_bayes : FiniteBornBayesLaw := finite_born_bayes_law

end QatlibTests.BayesianSourceStatements
