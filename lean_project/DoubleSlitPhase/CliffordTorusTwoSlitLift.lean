import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import DoubleSlitPhase.WaveParticleComplementarityEnglert

/-!
# Module 4: Clifford Torus `T² ⊂ S³` Quantum State Lift & Equatorial Maximum Visibility

Lifts any normalized two-slit quantum state `(√p₁ e^{iφ₁}, √p₂ e^{iφ₂}) ∈ ℂ²` onto
the unit 3-sphere `S³`, proving:
1. Exact unit `S³` norm `1` for all `p₁ + p₂ = 1` and all phases `(φ₁, φ₂)`.
2. **Clifford Torus Equator = Maximum Interference Visibility:**
   At the flat Clifford Torus equator `p₁ = p₂ = 1/2` (`γ = 1`),
   `distinguishability (1/2) (1/2) = 0` and `visibility 1 (1/2) (1/2) = 1`.
-/

namespace DoubleSlitPhase

noncomputable def twoSlitS3NormSq (p₁ p₂ φ₁ φ₂ : ℝ) : ℝ :=
  p₁ * (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) +
  p₂ * (Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2)

theorem twoSlit_on_unit_S3 {p₁ p₂ : ℝ} (hsum : p₁ + p₂ = 1) (φ₁ φ₂ : ℝ) :
    twoSlitS3NormSq p₁ p₂ φ₁ φ₂ = 1 := by
  unfold twoSlitS3NormSq
  rw [Real.cos_sq_add_sin_sq φ₁, Real.cos_sq_add_sin_sq φ₂]
  linarith

theorem clifford_equator_max_visibility :
    distinguishability (1 / 2) (1 / 2) = 0 ∧ visibility 1 (1 / 2) (1 / 2) = 1 := by
  unfold distinguishability visibility
  constructor
  · norm_num
  · have h : (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 := by ring
    rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring

end DoubleSlitPhase
