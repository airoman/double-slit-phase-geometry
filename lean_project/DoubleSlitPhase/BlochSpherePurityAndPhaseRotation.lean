import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Module 6: 3-Axis Scalar Bloch-Vector Sphere Identity

Real trigonometric parameterization of the 3-component pure-state Bloch vector
`(D, V_x, V_y)` with `D = p₁ - p₂`, `V_x = 2√(p₁p₂) cos φ`, `V_y = 2√(p₁p₂) sin φ`,
proving `D² + V_x² + V_y² = (p₁ + p₂)² = 1`.
-/

namespace DoubleSlitPhase

theorem bloch_sphere_purity_conservation {p1 p2 : ℝ} (hsum : p1 + p2 = 1) (φ : ℝ) :
    (p1 - p2) ^ 2 + 4 * p1 * p2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) = 1 := by
  rw [Real.cos_sq_add_sin_sq φ, mul_one]
  have h : (p1 - p2) ^ 2 + 4 * p1 * p2 = (p1 + p2) ^ 2 := by ring
  rw [h, hsum]
  norm_num

end DoubleSlitPhase
