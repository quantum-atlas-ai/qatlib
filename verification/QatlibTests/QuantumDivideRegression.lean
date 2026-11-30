/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumDC22.RegularLanguage

set_option warningAsError true

namespace QatlibTests.QuantumDivideRegression

open Qatlib.Papers.QuantumDC22.RegularLanguage

/-- The public splitter is available on a length-one word as well. -/
theorem singleton_rejects (symbol : Fin 3) : ¬ RecognizesPattern (fun _ : Fin 1 => symbol) :=
  no_pattern_length_one _

end QatlibTests.QuantumDivideRegression
