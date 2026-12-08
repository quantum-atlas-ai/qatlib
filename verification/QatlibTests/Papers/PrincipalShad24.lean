/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.PrincipalShad24.SymAccept

/-! # The symmetric outcome bound for the fixed joint measurement -/

@[expose] public section
namespace QatlibTests.PrincipalShad24

open Qatlib.Papers.PrincipalShad24.SymAccept

set_option autoImplicit false
set_option warningAsError true

/-- Consume the success-probability bound for every width and normalized finite spectrum. -/
theorem use_acceptance : PrincipalAcceptLaw := principal_acceptance_law

end QatlibTests.PrincipalShad24
end
