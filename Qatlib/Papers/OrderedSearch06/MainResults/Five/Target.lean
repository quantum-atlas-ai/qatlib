/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Left
public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Middle
public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Right
public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Combine

@[expose] public section

/-!
# The four exact intermediate coefficient vectors for five queries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Five

/-- Shared denominator of all four vectors. -/
def denominator : ℕ := 1000400040000000000000000

/-- Restore a symmetric component, including the identity constant. -/
def evenPart (z : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 0 then denominator else 50020002000 * z (min i (5001-i) - 1)

/-- The shared skew component vanishes at the central coefficient. -/
def oddPart (i : ℕ) : ℤ :=
  if i = 0 then 0 else
    (if i < 5001-i then 50020002000 else -50020002000) * middleWeight (min i (5001-i) - 1)

/-- The forced skew term on the initial odd grid. -/
def first (i : ℕ) : ℤ :=
  evenPart leftWeight i + if i = 0 then 0 else 100020000000000000000 * (5001-2*(i:ℤ))

/-- Keep the initial symmetric component and replace the skew one. -/
def second (i : ℕ) : ℤ := evenPart leftWeight i + oddPart i

/-- Keep the skew component and replace the symmetric one. -/
def third (i : ℕ) : ℤ := evenPart rightWeight i + oddPart i

/-- Eliminate the skew component before the final odd grid. -/
def fourth : ℕ → ℤ := evenPart rightWeight

end Qatlib.Papers.OrderedSearch06.MainResults.Five
