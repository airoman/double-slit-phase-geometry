import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Module 8: Post-Selected Eraser Channel Envelope Cancellation & 2×2 Purity Bounds

Formalizes the algebraic sum of complementary bright/dark interference envelopes
`I₊(Δφ) + I₋(Δφ) = A₁² + A₂²` and `2×2` real coherence-parameterized purity bounds
`1/2 ≤ Tr(ρ²) ≤ 1`. Note: actual bipartite quantum `U(2)` marginal invariance
(`P_A(a | U) = P_A(a | I)`) is formalized over `ℂ² ⊗ ℂ²` in Module 9
(`HilbertSpacePauliTsirelsonAndMarginals.lean`).
-/

namespace DoubleSlitPhase

/-- Quantum Eraser post-selected bright/dark interference channels:
    I₊(Δφ) = (A₁² + A₂² + 2A₁A₂ cos Δφ) / 2
    I₋(Δφ) = (A₁² + A₂² - 2A₁A₂ cos Δφ) / 2. -/
noncomputable def eraserChannelPlus (A₁ A₂ Δφ : ℝ) : ℝ :=
  (A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * Real.cos Δφ) / 2

noncomputable def eraserChannelMinus (A₁ A₂ Δφ : ℝ) : ℝ :=
  (A₁ ^ 2 + A₂ ^ 2 - 2 * A₁ * A₂ * Real.cos Δφ) / 2

/-- No-Signaling Theorem for Quantum Eraser: summing both post-selected channels
    cancels all interference identically, yielding the classical phase-independent sum A₁² + A₂². -/
theorem quantum_eraser_no_signaling_sum (A₁ A₂ Δφ : ℝ) :
    eraserChannelPlus A₁ A₂ Δφ + eraserChannelMinus A₁ A₂ Δφ = A₁ ^ 2 + A₂ ^ 2 := by
  unfold eraserChannelPlus eraserChannelMinus
  ring

/-- Balanced-slit (A₁ = A₂ = A) destructive cancellation in each eraser channel:
    I₊(π) = 0 and I₋(0) = 0, restoring 100% fringe visibility upon post-selection. -/
theorem quantum_eraser_full_visibility_restoration (A : ℝ) :
    eraserChannelPlus A A Real.pi = 0 ∧ eraserChannelMinus A A 0 = 0 := by
  unfold eraserChannelPlus eraserChannelMinus
  rw [Real.cos_pi, Real.cos_zero]
  constructor <;> ring

/-- Qubit density-matrix purity Tr(ρ²) = p₁² + p₂² + 2 p₁ p₂ γ² for p₁ + p₂ = 1, γ ∈ [0, 1]. -/
def qubitPurity (p₁ p₂ γ : ℝ) : ℝ :=
  p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * γ ^ 2

/-- Qubit purity bounds: 1/2 ≤ Tr(ρ²) ≤ 1 for all valid qubit states. -/
theorem qubit_purity_bounds
    {p₁ p₂ γ : ℝ} (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂) (hsum : p₁ + p₂ = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 / 2 : ℝ) ≤ qubitPurity p₁ p₂ γ ∧ qubitPurity p₁ p₂ γ ≤ 1 := by
  unfold qubitPurity
  have hγ2_nonneg : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_le : γ ^ 2 ≤ 1 := by nlinarith
  have hp12 : 0 ≤ p₁ * p₂ := mul_nonneg hp1 hp2
  constructor
  · have hsq : 0 ≤ (p₁ - p₂) ^ 2 := sq_nonneg (p₁ - p₂)
    nlinarith
  · have h1 : p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ = (p₁ + p₂) ^ 2 := by ring
    rw [hsum] at h1
    nlinarith

/-- Maximally mixed state (p₁ = p₂ = 1/2, γ = 0) attains the exact purity floor Tr(ρ²) = 1/2. -/
theorem qubit_purity_maximally_mixed_floor :
    qubitPurity (1 / 2) (1 / 2) 0 = 1 / 2 := by
  unfold qubitPurity
  norm_num

end DoubleSlitPhase
