module

import Qatlib.Concepts.DissipativeODE.DarkStability.DarkObservationRank
import Qatlib.Concepts.DissipativeODE.DarkStability.CayleyDissipation
import Qatlib.Concepts.DissipativeODE.DarkStability.DarkLyapunovMetric
import Qatlib.Concepts.DissipativeODE.DarkStability.DarkSquareZeroMetric

/-! # Public consumers of finite-dimensional dissipative stability -/

set_option warningAsError true

open Matrix Qatlib.Concepts.DissipativeODE.DarkStability Qatlib.Concepts.DissipativeODE.DarkStability.SquareZero
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

example (H L : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hL : L.PosSemidef) :
    DissipativeExponentialDecay H L ↔
      truncatedDarkSpace H L (1 + Module.finrank ℂ (LinearMap.ker L.mulVecLin)) = ⊥ :=
  exponentiallyStable_iff_loss_kernel_rank H L hH hL

example (H L R : Matrix ι ι ℂ) (h ell cPlus cMinus : ℝ) (p : ℕ)
    (hH : H.IsHermitian) (hL : L.IsHermitian)
    (hl : (1 - (h : ℂ) • (Complex.I • H - L)) * R = 1)
    (hr : R * (1 - (h : ℂ) • (Complex.I • H - L)) = 1)
    (hplus : let T := cayleyStep (Complex.I • H - L) R h
      (cayleyLoss T L (p + 1) - (cPlus : ℂ) • cayleyEnergy T (p + 1)).PosSemidef)
    (hminus : let T := cayleyStep (Complex.I • H - L) R h
      (((ell : ℂ) • cayleyEnergy T (p + 1) - cayleyLoss T L (p + 1)) -
        (cMinus : ℂ) • cayleyEnergy T (p + 1)).PosSemidef) :
    ∀ z ∈ spectrum ℂ (Complex.I • H - L), -ell + cMinus ≤ z.re ∧ z.re ≤ -cPlus :=
  cayley_spectrum_re_interval H L R h ell cPlus cMinus p hH hL hl hr hplus hminus

example (H L : Matrix ι ι ℂ) :
    darkSpace (-H) L = darkSpace H L :=
  darkSpace_neg_hamiltonian H L

example (b ε : ℝ) (hε : 0 ≤ ε) :
    (slack b ε (ε ^ 2) 0 (b ^ 2)).PosSemidef ∧
      (slack (-b) ε (ε ^ 2) 0 (b ^ 2)).PosSemidef :=
  metric_attains b ε hε
