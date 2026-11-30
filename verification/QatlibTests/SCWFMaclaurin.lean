/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.ProbabilityCore.Concentration.SubsetProducts.FiniteMaclaurinBound
public import Qatlib.Foundations.ProbabilityCore.Concentration.SubsetProducts.FiniteMaclaurin

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.SCWFMaclaurin

section
open Qatlib.Foundations.ProbabilityCore.Concentration
open Qatlib.Foundations.ProbabilityCore.Concentration.Maclaurin
open scoped BigOperators Classical
variable {S : Type*} [DecidableEq S]

/-- Complete fixed-source statement `SCWFPreliminary.Maclaurin.elementary_le_mean_pow`; every original binder, hypothesis, and output is retained. -/
theorem complete_FiniteMaclaurinBound_elementary_le_mean_pow (R : Finset S) (a : S → ℝ)
    (ha : ∀ x∈R,0≤a x) (k : ℕ) :
    elementary R a k≤(R.card.choose k : ℝ)*((∑ x ∈ R,a x)/(R.card : ℝ))^k := by
  exact Qatlib.Foundations.ProbabilityCore.Concentration.Maclaurin.elementary_le_mean_pow R a ha k
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration
open Qatlib.Foundations.ProbabilityCore.Concentration.Maclaurin
open scoped BigOperators Classical
variable {S : Type*} [DecidableEq S]

omit [DecidableEq S] in
/-- Complete fixed-source statement `SCWFPreliminary.Maclaurin.subset_product_mean_bound`; every original binder, hypothesis, and output is retained. -/
theorem complete_FiniteMaclaurinBound_subset_product_mean_bound [Fintype S]
    (a : S → ℝ) (ha : ∀ x,0≤a x) (k : ℕ) :
    (1/(Fintype.card S).choose k : ℝ)*
      (∑ A ∈ (Finset.univ : Finset S).powersetCard k,∏ x ∈ A,a x)≤
        ((∑ x : S,a x)/(Fintype.card S : ℝ))^k := by
  exact Qatlib.Foundations.ProbabilityCore.Concentration.Maclaurin.subset_product_mean_bound a ha k
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration
open Qatlib.Foundations.ProbabilityCore.Concentration.Maclaurin
open scoped BigOperators Classical
variable {S : Type*} [DecidableEq S]

omit [DecidableEq S] in
/-- Complete fixed-source statement `SCWFPreliminary.Maclaurin.elementary_nonneg`; every original binder, hypothesis, and output is retained. -/
theorem complete_FiniteMaclaurin_elementary_nonneg (R : Finset S) (a : S → ℝ) (ha : ∀ x∈R,0≤a x) (k : ℕ) :
    0≤elementary R a k := by
  exact Qatlib.Foundations.ProbabilityCore.Concentration.Maclaurin.elementary_nonneg R a ha k
end

section
open Qatlib.Foundations.ProbabilityCore.Concentration
open Qatlib.Foundations.ProbabilityCore.Concentration.Maclaurin
open scoped BigOperators Classical
variable {S : Type*} [DecidableEq S]

/-- Complete fixed-source statement `SCWFPreliminary.Maclaurin.elementary_one`; every original binder, hypothesis, and output is retained. -/
theorem complete_FiniteMaclaurin_elementary_one (R : Finset S) (a : S → ℝ) : elementary R a 1=∑ x ∈ R,a x := by
  exact Qatlib.Foundations.ProbabilityCore.Concentration.Maclaurin.elementary_one R a
end

end QatlibTests.SCWFMaclaurin
