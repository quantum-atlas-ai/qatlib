/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Cost
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Weighted

@[expose] public section

/-!
# Exact rational polynomial table for the marked graphs of Eq. (24)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization MvPolynomial
open Qatlib.Papers.QAOADepthCut22.MainResults Definitions Message Circuit
variable {p m : ℕ} {V : Type}

private theorem readout (e : Sym2 V) (x : V → Bool) :
    ComplexExpr (fun _ : Angles p => (score e x : ℂ)) := by
  obtain ⟨k,h⟩ := score_integral e x
  simpa only [h,Complex.ofReal_natCast,Rat.cast_natCast] using
    (ComplexExpr.rat (p := p) k)

/-- The symbolic reduction uses exactly the paired physical paths.
Each summand consists of the mixer weight, the cost phase and
the final measured indicator. -/
theorem single_path [Fintype V] (E : Finset (Sym2 V)) (e : Sym2 V)
    (z : V → Bits p) :
    ComplexExpr (fun a : Angles p => (∏ v, f a.1 (z v)) *
      (pathPhase a.2 (cut E) z * (score e (slice z (middle p)) : ℂ))) :=
  (all_wires z).mul ((phase_path E z).mul (readout e _))

/-- The full complex marked-edge expectation on any finite register
has rational real and imaginary polynomials. -/
theorem marked_value [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (e : Sym2 V) :
    ComplexExpr (fun a : Angles p => value a.1 a.2 E e) := by
  simp only [value,path_sum]
  exact ComplexExpr.sum Finset.univ _ fun z _ => single_path E e z

/-- A single fixed rational polynomial works for the common value
of every representative of the same marked isomorphism type. -/
theorem type_polynomial (k : Kind m) :
    ∃ P : MvPolynomial (Coord p) ℚ, ∀ a : Angles p,
      aeval (encode a) P = evalKind a.1 a.2 k := by
  induction k using Quotient.inductionOn with
  | _ s => exact (marked_value (p := p) s.2.1 s.2.2).1

/-- Fix the finite table of marked types before any graph or weight
is supplied. Each entry represents the exact local circuit readout. -/
def catalogue (p m : ℕ) (k : Kind m) : MvPolynomial (Coord p) ℚ :=
  Classical.choose (type_polynomial (p := p) k)

/-- Reading a table polynomial at physical coordinates gives Eq. (24)
in chronological order. -/
theorem catalogue_correct (a : Angles p) (k : Kind m) :
    aeval (encode a) (catalogue p m k) = evalKind a.1 a.2 k :=
  Classical.choose_spec (type_polynomial k) a

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
