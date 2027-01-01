/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.RealRecord
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.VerifiedAnswer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The database fraction and the two real implementations

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace RealCircuit

open Deferred

/-- The marked subset has this fraction of all database entries. -/
def density [Fintype I] (M : I → Bool) : ℝ :=
  ((Finset.univ.filter (fun i => M i = true)).card : ℝ) / Fintype.card I

/-- The fraction equals the Born weight on a uniform input. -/
theorem uniform_targets [Fintype I] (M : I → Bool) :
    mass M true (Uniform I) = density M := by
  rw [mass_sum,← Finset.sum_filter]
  simp only [Uniform,BornProb,norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (Nat.cast_nonneg _),Finset.sum_const,nsmul_eq_mul,density,div_eq_mul_inv]

/-- No nonreal entries occur in the n-wire Hadamard transform. -/
theorem real_preparation (n : ℕ) : realGate (HadamardN n) := by
  have hh : realGate Hadamard := half_tilt ▸ tilted (1/2)
  intro x y
  simp only [HadamardN,Matrix.of_apply,star_prod,hh _ _]

/-- The failure probability in the database version, from the actual
Hadamard input, depends only on the marked fraction. -/
theorem measured_error (M : Reg n → Bool) (q : ℕ) :
    experiment M (1/2) (HadamardN n) (ZeroStr n) q false = (1 - density M) ^ (2*q+1) := by
  rw [(figure_two M (hadamardN_unitary n) (ZeroStr n) q).1,applyGate_hadamardN_ket_zero,
    missed M (normalized_uniform (by rw [card_reg]; positivity)),uniform_targets]

/-- The same explicit error is achieved with real matrices throughout and
only a final data measurement. -/
theorem database (M : Reg n → Bool) (q : ℕ) :
    let U := complete q M (1/2) (HadamardN n) (ZeroStr n)
    realGate U ∧ U ∈ unitaryGroup (Flags q × (Bool × Reg n)) ℂ ∧
    mass (fun x => M x.2.2) false (U *ᵥ Ket ((flags q).start,false,ZeroStr n)) =
      (1 - density M) ^ (2*q+1) := by
  obtain ⟨hu,_,_,hc⟩ := Deferred.full q M (r := 1/2) (by constructor <;> norm_num)
    (hadamardN_unitary n) (ZeroStr n)
  exact ⟨real_complete (real_preparation n) _ _ _ _,hu,(hc false).trans (measured_error M q)⟩

end RealCircuit

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
