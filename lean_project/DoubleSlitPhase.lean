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

/-- info: 'DoubleSlitPhase.bornIntensity_constructive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.bornIntensity_constructive

/-- info: 'DoubleSlitPhase.englert_duality_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.englert_duality_bound

/-- info: 'DoubleSlitPhase.decoheredIntensity_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.decoheredIntensity_classical

/-- info: 'DoubleSlitPhase.twoSlit_on_unit_S3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.twoSlit_on_unit_S3

/-- info: 'DoubleSlitPhase.double_slit_phase_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.double_slit_phase_synthesis

/-- info: 'DoubleSlitPhase.bloch_sphere_purity_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.bloch_sphere_purity_conservation

/-- info: 'DoubleSlitPhase.bell_chsh_classical_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.bell_chsh_classical_bound

/-- info: 'DoubleSlitPhase.quantum_eraser_no_signaling_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.quantum_eraser_no_signaling_sum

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

/--
info: 'DoubleSlitPhase.general_bipartite_unitary_marginal_no_signaling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DoubleSlitPhase.general_bipartite_unitary_marginal_no_signaling

/-- info: 'DoubleSlitPhase.twoSlit_reduced_purity_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.twoSlit_reduced_purity_decomposition

/-- info: 'DoubleSlitPhase.nSlit_schmidt_deficit_and_durr_duality_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubleSlitPhase.nSlit_schmidt_deficit_and_durr_duality_iff

/--
info: 'DoubleSlitPhase.clifford_wehner_anticommuting_hypersphere_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DoubleSlitPhase.clifford_wehner_anticommuting_hypersphere_bound

/--
info: 'DoubleSlitPhase.schmidtMinorDeficit_sharp_rank_bound_and_unerasable_coherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DoubleSlitPhase.schmidtMinorDeficit_sharp_rank_bound_and_unerasable_coherence
