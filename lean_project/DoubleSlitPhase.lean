import DoubleSlitPhase.PhasorSuperpositionAndBornRule
import DoubleSlitPhase.WaveParticleComplementarityEnglert
import DoubleSlitPhase.DecoherenceAndClassicalLimit
import DoubleSlitPhase.CliffordTorusTwoSlitLift
import DoubleSlitPhase.MasterDoubleSlitSynthesis
import DoubleSlitPhase.BlochSpherePurityAndPhaseRotation
import DoubleSlitPhase.BellCHSHAndTsirelsonBound
import DoubleSlitPhase.QuantumEraserAndEntropy
import DoubleSlitPhase.HilbertSpacePauliTsirelsonAndMarginals

/-!
Axiom-footprint lock certifying standard axioms only across the Hilbert-space
Tsirelson bound, Pauli `ℂ² ⊗ ℂ²` saturation, and `U(2)` marginal no-signaling theorems.
-/

/-- info: 'DoubleSlitPhase.hilbert_commuting_diagonal_chsh_bound_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.hilbert_commuting_diagonal_chsh_bound_two

/-- info: 'DoubleSlitPhase.hilbert_tsirelson_operator_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.hilbert_tsirelson_operator_bound

/-- info: 'DoubleSlitPhase.bell_phiPlus_saturates_tsirelson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.bell_phiPlus_saturates_tsirelson

/-- info: 'DoubleSlitPhase.bipartite_unitary_marginal_no_signaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.bipartite_unitary_marginal_no_signaling
