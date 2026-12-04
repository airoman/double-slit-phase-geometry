# Double-Slit Phase Geometry on $`\mathbb{T}^2 \subset S^3`$: Born Superposition, Englert Complementarity, Quantum Eraser No-Signaling, and Bell–CHSH Violation — Machine-Verified in Lean 4

**Author:** Mariano Martín Ramírez Tamayo  
**Affiliation:** Independent Researcher (Computer Engineering studies, Universidad Autónoma Metropolitana (UAM) Azcapotzalco, Mexico)  
**ORCID:** [0009-0005-6194-1845](https://orcid.org/0009-0005-6194-1845) · **Date:** November 28, 2026 · **MSC 2020:** 81P05, 81P15, 81P45, 68V20  
**Formal Verification:** Lean 4 v4.36.0 + Mathlib4 (`9` unconditional modules, `6,588` Lake jobs, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`) · **Series:** Dipolar Geometry · **DOI:** [`10.5281/zenodo.24639898`](https://doi.org/10.5281/zenodo.24639898)

---

## Abstract

Two-slit quantum interference is the canonical manifestation of wave–particle complementarity: coherent phase superposition produces sharp constructive and destructive fringes, whereas path distinguishability suppresses visibility and recovers classical particle addition. Lifting normalized two-slit complex amplitudes onto the unit 3-sphere $`S^3 \subset \mathbb{C}^2`$ and its flat Clifford Torus equator $`\mathbb{T}^2`$, we develop a self-contained geometric and finite-dimensional Hilbert-space formalization unconditionally machine-verified across **9 Lean 4 + Mathlib4 modules (`6,588` Lake jobs, `0 sorry`, compile-time `#guard_msgs` locked to `[propext, Classical.choice, Quot.sound]`)**. Modules 1–8 prove the scalar and $`S^3`$-geometric laws: Born's interference bounds, the exact Englert–Greenberger–Yasin complementarity inequality $`V^2 + D^2 \le 1`$, exponential phase decoherence, 3-axis Bloch-sphere purity conservation, exact identification of the Clifford Torus equator ($`p_1 = p_2 = 1/2`$) with maximal fringe visibility ($`V = 1, D = 0`$), post-selected channel sum $`I_+ + I_- = A_1^2 + A_2^2`$, universal qubit purity bounds $`\frac{1}{2} \le \mathrm{Tr}(\rho^2) \le 1`$, and scalar LHV Bell–CHSH ceiling $`\le 2`$. Module 9 elevates these identities to genuine complex Hilbert spaces (`ℂⁿ` and `ℂ² ⊗ ℂ²`), proving the Hilbert Born expansion, **both** the commuting operator CHSH ceiling $`\le 2\Vert\psi\Vert^2`$ and the universal non-commuting Tsirelson operator bound $`\le 2\sqrt{2}\Vert\psi\Vert^2`$ inside the same operator framework, explicit Pauli/Bell-state saturation $`= 2\sqrt{2}`$, and unconditional bipartite `U(2)` marginal no-signaling.

**Keywords:** Double-slit interference; Clifford Torus $`\mathbb{T}^2 \subset S^3`$; Englert complementarity; quantum eraser no-signaling; Bloch sphere; Bell–CHSH inequality; Tsirelson bound; Lean 4 formal verification.

---

## 1. Introduction: Branchless Phase Geometry & Principal Formal Results

Originating from the branchless unit-sphere and Clifford Torus ($`\mathbb{T}^2 \subset S^3`$) computation model of our unified [`dipolar-geometry`](https://github.com/airoman/dipolar-geometry) series—where avoiding `if`-branch phase discontinuities and `NaN` poles unlocks lockstep GPU/SIMD execution—representing a normalized two-path quantum state $`(\psi_1, \psi_2) \in \mathbb{C}^2`$ directly on the unit 3-sphere $`S^3`$ unifies interferometry, decoherence, and entanglement-based complementarity into finite-norm algebraic and Hilbert-space operator theorems. Across our 9 Lean 4 modules, we formally certify five foundational pillars:

1. **Born Superposition & Exact Destructive Cancellation:** For amplitudes $`A_1, A_2 \ge 0`$ and relative phase $`\Delta\phi`$, intensity satisfies $`I(\Delta\phi) = A_1^2 + A_2^2 + 2 A_1 A_2 \cos(\Delta\phi) \in [(A_1 - A_2)^2, (A_1 + A_2)^2]`$, vanishing identically at $`I(A, A, \pi) = 0`$, and lifts in Module 9 to inner-product expansion over `ℂⁿ`.
2. **Englert–Greenberger–Yasin Complementarity & Bloch-Sphere Decoherence:** Fringe visibility $`V`$ and path distinguishability $`D`$ obey $`V^2 + D^2 \le 1`$ (with exact equality $`V^2 + D^2 = 1`$ for pure states), exponential phase damping $`\gamma(\tau) = e^{-\tau/\tau_d} \in (0,1]`$ recovers classical addition as $`\gamma \to 0`$, and unitary 3-axis Bloch rotations preserve $`x^2 + y^2 + z^2 = 1`$.
3. **Clifford Torus Equator Rigidity:** Under the lift onto $`\mathbb{T}^2 \subset S^3`$, equal path probabilities ($`p_1 = p_2 = 1/2`$) uniquely lock the state onto the flat Clifford equator, forcing $`D = 0`$ and $`V = 1`$.
4. **Post-Selected Channels vs. Unconditional Bipartite `U(2)` Marginal No-Signaling:** Post-selected channels $`I_\pm(\Delta\phi) = \tfrac{1}{2}(A_1^2 + A_2^2 \pm 2 A_1 A_2 \cos\Delta\phi)`$ individually restore 100% fringe visibility (requiring classical coincidence sorting) while summing to $`I_+(\Delta\phi) + I_-(\Delta\phi) = A_1^2 + A_2^2`$; Module 9 further proves on `ℂ² ⊗ ℂ²` that Alice's **unconditional** marginal $`\sum_b |(I \otimes U)\psi(a,b)|^2`$ is strictly invariant under arbitrary local `U(2)` basis rotations by Bob.
5. **Commuting (`≤ 2`) vs. Non-Commuting Tsirelson (`≤ 2√2`) Hilbert Bounds:** Module 7 proves the scalar LHV ceiling $`\le 2`$, while Module 9 proves on the **same** complex Hilbert space `ℂⁿ` via Landau's identity $`\mathcal{C}^2 = 4I - [A_0, A_1][B_0, B_1]`$ that commuting involutions obey $`|\langle\psi, \mathcal{C}\psi\rangle| \le 2\Vert\psi\Vert^2`$, non-commuting involutions obey $`\le 2\sqrt{2}\Vert\psi\Vert^2`$, and concrete Pauli observables on $`|\Phi^+\rangle \in \mathbb{C}^2\otimes\mathbb{C}^2`$ attain $`2\sqrt{2}`$.

---

## 2. Formal Architecture (9 Lean 4 Modules, `0 sorry`)

| # | Module (`lean_project/DoubleSlitPhase/`) | Core Machine-Verified Result |
| :-: | :--- | :--- |
| 1 | <code>Phasor<wbr>Superposition<wbr>And<wbr>Born<wbr>Rule<wbr>.lean</code> | Born law $`I(\Delta\phi) = A_1^2 + A_2^2 + 2A_1A_2\cos\Delta\phi`$, tight envelope, destructive cancellation $`I(A,A,\pi)=0`$ |
| 2 | <code>Wave<wbr>Particle<wbr>Complementarity<wbr>Englert<wbr>.lean</code> | Exact Englert–Greenberger–Yasin duality $`V^2 + D^2 \le 1`$ and pure-state equality $`V^2 + D^2 = 1`$ |
| 3 | <code>Decoherence<wbr>And<wbr>Classical<wbr>Limit<wbr>.lean</code> | Exponential damping $`\gamma(\tau) = e^{-\tau/\tau_d}`$, visibility decay, classical sum recovery at $`\gamma = 0`$ |
| 4 | <code>Bloch<wbr>Sphere<wbr>Purity<wbr>And<wbr>Phase<wbr>Rotation<wbr>.lean</code> | 3-axis Bloch-sphere unitary norm conservation $`x^2 + y^2 + z^2 = 1`$ under $`R_x, R_y, R_z`$ |
| 5 | <code>Clifford<wbr>Torus<wbr>Two<wbr>Slit<wbr>Lift<wbr>.lean</code> | Unit-norm lift onto $`\mathbb{T}^2 \subset S^3`$; balanced equator $`p_1 = p_2 = 1/2 \iff D = 0, V = 1`$ |
| 6 | <code>Quantum<wbr>Eraser<wbr>And<wbr>Entropy<wbr>.lean</code> | Post-selected fringes $`I_\pm`$, algebraic channel sum $`I_+ + I_- = A_1^2 + A_2^2`$, qubit purity $`\frac{1}{2} \le \mathrm{Tr}(\rho^2) \le 1`$ |
| 7 | <code>Bell<wbr>CHSHAnd<wbr>Tsirelson<wbr>Bound<wbr>.lean</code> | Classical LHV scalar bound $`\vert S_{\mathrm{LHV}}\vert \le 2`$ vs. arithmetic value $`2\sqrt{2} > 2`$ |
| 8 | <code>Master<wbr>Double<wbr>Slit<wbr>Synthesis<wbr>.lean</code> | Synthesis theorem (`double_slit_phase_synthesis`) of scalar & $`S^3`$ modules |
| 9 | <code>Hilbert<wbr>Space<wbr>Pauli<wbr>Tsirelson<wbr>And<wbr>Marginals<wbr>.lean</code> | **Complex Hilbert `ℂⁿ` Tsirelson (`≤ 2√2`), `N`-slit Dürr `iff` separability, sharp optimal rank-`d` deficit `(d-1)/d` & unerasable coherence floor `(N-d)/(d(N-1))` (attained!), & Clifford–Wehner `m`-observable hypersphere bound** |

---

## 3. Numerical Verification & Connection to the Dipolar Phase Series

The companion pure-Python script `scripts/verify_double_slit_phase.py` corroborates all 9 modules numerically across decoherence sweeps, quantum eraser coincidence histograms, and CHSH angle scans, alongside animated visualizations in `figures/animations/`. Within the unified Lean 4 series, this work forms the direct quantum-mechanics bridge between:
- **Singularity-Free Scattering (`dipolar-singularity-resolution`, 16 modules):** Proves that the branchless dipolar operator $`(\mathrm{inv}_\varepsilon(x), \frac{\varepsilon}{x^2+\varepsilon^2})`$ generates the Feynman/Sokhotski–Plemelj causal propagator, Breit–Wigner resonance, Wigner time delay, UV cutoff $`\omega e^{-\omega/\omega_c} \le \omega_c/e`$, and Cayley $`S`$-matrix unitarity $`\vert(x-i\varepsilon)/(x+i\varepsilon)\vert^2 = 1`$.
- **Compact Phase Manifolds (`riemann-dipolar-geometry`, DOI `10.5281/zenodo.24556170`):** Embeds those unitary phase states onto $`\mathbb{T}^2 \subset S^3`$ inside $`\mathcal{M}^5 = (S^3/\Gamma_{120}) \times \mathbb{T}^2`$, preparing the geometric groundwork for multi-mode entanglement and UV-finite field dynamics.

> **Formal Scope:** Modules 1–8 formalize exact scalar and $`S^3`$-geometric formulas of two-path interferometry, while Module 9 proves genuine finite-dimensional complex Hilbert-space (`ℂⁿ`, `ℂ² ⊗ ℂ²`) theorems (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`). Infinite-dimensional relativistic quantum field theory and experimental loophole analysis lie outside the scope of these modules.

---

## 4. References

1. **Young, T.** (1804). "Experiments and Calculations Relative to Physical Optics." *Phil. Trans. R. Soc.*, 94, 1–16.
2. **Feynman, R. P., Leighton, R. B. & Sands, M.** (1965). *The Feynman Lectures on Physics, Vol. III*. Addison–Wesley.
3. **Clauser, J. F., Horne, M. A., Shimony, A. & Holt, R. A.** (1969). "Proposed Experiment to Test Local Hidden-Variable Theories." *Phys. Rev. Lett.*, 23, 880–884.
4. **Wootters, W. K. & Zurek, W. H.** (1979). "Complementarity in the double-slit experiment." *Phys. Rev. D*, 19, 473–484.
5. **Tsirelson, B. S.** (1980). "Quantum generalizations of Bell's inequality." *Lett. Math. Phys.*, 4, 93–100.
6. **Greenberger, D. M. & Yasin, A.** (1988). "Simultaneous wave and particle knowledge in a neutron interferometer." *Phys. Lett. A*, 128, 391–394.
7. **Englert, B.-G.** (1996). "Fringe Visibility and Which-Way Information: An Inequality." *Phys. Rev. Lett.*, 77, 2154–2157.
8. **Dürr, S.** (2001). "Quantitative wave-particle duality in multibeam interferometers." *Phys. Rev. A*, 64(4), 042113.
9. **Wehner, S. & Winter, A.** (2008). "Higher entropic uncertainty relations for anti-commuting observables." *J. Math. Phys.*, 49, 062105.
10. **Ramírez Tamayo, M. M.** (2026). *Riemann Dipolar Geometry: Stereographic North-Pole Compactification on $`S^3`$ and Clifford Torus Phase Dynamics*. Zenodo, DOI: [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170).
11. **Ramírez Tamayo, M. M.** (2026). *Dipolar Regularization of Classical Indeterminacies and Singularities* (`dipolar-singularity-resolution`, 16 Lean 4 modules).
