import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Module 7: Scalar Local-Hidden-Variable CHSH Inequality (`|S| ≤ 2`) & Algebraic Value `2√2`

Proves the classical scalar CHSH bound `|a b + a b' + a' b - a' b'| ≤ 2` for bounded real
variables `a, a', b, b' ∈ [-1, 1]`, together with scalar properties of the algebraic value `2√2`
(`> 2`, `(2√2)² = 8`). Note: the genuine **quantum operator Tsirelson upper bound** (`≤ 2√2‖ψ‖²`)
and Pauli `ℂ² ⊗ ℂ²` Bell-state saturation are proved on complex Hilbert spaces in Module 9
(`HilbertSpacePauliTsirelsonAndMarginals.lean`).
-/

namespace DoubleSlitPhase

/-- Classical Bell–CHSH inequality: for any local deterministic/bounded variables
    a, a', b, b' ∈ [-1, 1], |a*b + a*b' + a'*b - a'*b'| ≤ 2. -/
theorem bell_chsh_classical_bound
    {a a' b b' : ℝ}
    (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1) (hb' : |b'| ≤ 1) :
    |a * b + a * b' + a' * b - a' * b'| ≤ 2 := by
  have ha1 : -1 ≤ a ∧ a ≤ 1 := abs_le.mp ha
  have ha'1 : -1 ≤ a' ∧ a' ≤ 1 := abs_le.mp ha'
  have hb1 : -1 ≤ b ∧ b ≤ 1 := abs_le.mp hb
  have hb'1 : -1 ≤ b' ∧ b' ≤ 1 := abs_le.mp hb'
  have h1 : |a * (b + b')| ≤ |b + b'| := by
    rw [abs_mul]
    calc |a| * |b + b'| ≤ 1 * |b + b'| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ = |b + b'| := one_mul _
  have h2 : |a' * (b - b')| ≤ |b - b'| := by
    rw [abs_mul]
    calc |a'| * |b - b'| ≤ 1 * |b - b'| := mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
      _ = |b - b'| := one_mul _
  have hsum : |b + b'| + |b - b'| ≤ 2 := by
    rw [abs_le] at hb hb'
    cases le_total 0 (b + b') with
    | inl hpos =>
      rw [abs_of_nonneg hpos]
      cases le_total 0 (b - b') with
      | inl hpos2 => rw [abs_of_nonneg hpos2]; linarith
      | inr hneg2 => rw [abs_of_nonpos hneg2]; linarith
    | inr hneg =>
      rw [abs_of_nonpos hneg]
      cases le_total 0 (b - b') with
      | inl hpos2 => rw [abs_of_nonneg hpos2]; linarith
      | inr hneg2 => rw [abs_of_nonpos hneg2]; linarith
  have hrew : a * b + a * b' + a' * b - a' * b' = a * (b + b') + a' * (b - b') := by ring
  rw [hrew]
  calc |a * (b + b') + a' * (b - b')|
      ≤ |a * (b + b')| + |a' * (b - b')| := abs_add_le _ _
    _ ≤ |b + b'| + |b - b'| := add_le_add h1 h2
    _ ≤ 2 := hsum

/-- Exact quantum CHSH correlation value at optimal Tsirelson angles:
    3*(√2/2) - (-√2/2) = 2√2. -/
theorem quantum_chsh_tsirelson_value :
    3 * (Real.sqrt 2 / 2) - (-(Real.sqrt 2 / 2)) = 2 * Real.sqrt 2 := by
  ring

/-- Strict quantum violation of the classical Bell–CHSH bound: 2 < 2√2. -/
theorem quantum_chsh_strictly_violates_classical :
    (2 : ℝ) < 2 * Real.sqrt 2 := by
  have hsq : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Exact Tsirelson squared ceiling: (2√2)² = 8. -/
theorem tsirelson_bound_sq :
    (2 * Real.sqrt 2) ^ 2 = 8 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
    _ = 4 * 2 := by rw [h2]
    _ = 8 := by norm_num

end DoubleSlitPhase
