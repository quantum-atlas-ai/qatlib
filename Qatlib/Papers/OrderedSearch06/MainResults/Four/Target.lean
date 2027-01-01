/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Even
public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Skew

@[expose] public section

/-!
# The three intermediate coefficient vectors for four searches on 605 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Four

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

/-- Common positive denominator for the three certified intermediate vectors. -/
def denominator : ℕ := 1464100000000000000

/-- Symmetric mean component, including the constant coefficient. -/
def evenPart (i : ℕ) : ℤ :=
  if i = 0 then denominator else 7320500*evenData (min i (605-i) - 1)

/-- Antisymmetric part of the movable stages. -/
def oddPart (i : ℕ) : ℤ :=
  if i = 0 then 0 else
    (if i < 605-i then 7320500 else -7320500)*skewData (min i (605-i) - 1)

/-- The first vector combines the symmetric part and the forced skew term. -/
def first (i : ℕ) : ℤ :=
  evenPart i + if i = 0 then 0 else 1210000000000000*(605-2*(i:ℤ))

/-- The middle vector carries both free components. -/
def second (i : ℕ) : ℤ := evenPart i + oddPart i

/-- The final intermediate vector retains just the new skew term and a unit center. -/
def third (i : ℕ) : ℤ := Certificate.center denominator i + oddPart i

end Qatlib.Papers.OrderedSearch06.MainResults.Four
