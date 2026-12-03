import DoubleSlitPhase.PhasorSuperpositionAndBornRule
import DoubleSlitPhase.WaveParticleComplementarityEnglert
import DoubleSlitPhase.DecoherenceAndClassicalLimit
import DoubleSlitPhase.CliffordTorusTwoSlitLift

/-!
# Module 5: Scalar Phase-Envelope Synthesis (Modules 1–4)

Bundles the scalar trigonometric interference envelope, Englert complementarity identity,
decoherence limit, and `T² ⊂ S³` real coordinate norm conservation (paired with
the complex `ℂⁿ` Hilbert operator proofs in Module 9).
-/

namespace DoubleSlitPhase

/-- Double-Slit Phase Geometry Synthesis Theorem bundling Born superposition,
    Englert–Greenberger–Yasin duality `V² + D² ≤ 1`, classical decoherence limit,
    and Clifford Torus `T² ⊂ S³` equatorial maximum visibility. -/
theorem double_slit_phase_synthesis
    {γ p₁ p₂ A₁ A₂ φ₁ φ₂ Δφ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (hsum : p₁ + p₂ = 1) :
    (bornIntensity A₁ A₂ 0 = (A₁ + A₂) ^ 2) ∧
    (bornIntensity A₁ A₁ Real.pi = 0) ∧
    ((visibility γ p₁ p₂) ^ 2 + (distinguishability p₁ p₂) ^ 2 ≤ 1) ∧
    (decoheredIntensity 0 A₁ A₂ Δφ = A₁ ^ 2 + A₂ ^ 2) ∧
    (twoSlitS3NormSq p₁ p₂ φ₁ φ₂ = 1) ∧
    (visibility 1 (1 / 2) (1 / 2) = 1) := by
  refine ⟨bornIntensity_constructive A₁ A₂, bornIntensity_destructive_equal A₁,
    englert_duality_bound hγ0 hγ1 h1 h2 hsum, decoheredIntensity_classical A₁ A₂ Δφ,
    twoSlit_on_unit_S3 hsum φ₁ φ₂, clifford_equator_max_visibility.2⟩

end DoubleSlitPhase
