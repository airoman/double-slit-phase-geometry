# Double-Slit Phase Geometry on $`\mathbb{T}^2 \subset S^3`$
### *Born Superposition, Englert Complementarity, Quantum Eraser No-Signaling, and Bell–CHSH Violation — Machine-Verified in Lean 4*

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24639897.svg)](https://doi.org/10.5281/zenodo.24639897)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0%20%2B%20Mathlib4-blue.svg)](lean_project/)
[![Modules Verified](https://img.shields.io/badge/Modules-9%20Verified%20(0%20sorry)-brightgreen.svg)](lean_project/DoubleSlitPhase.lean)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-informational.svg)](lean_project/DoubleSlitPhase.lean)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--6194--1845-a6ce39.svg)](https://orcid.org/0009-0005-6194-1845)

**Date:** November 27, 2026  
**Formal Verification:** Lean 4 v4.36.0 + Mathlib4 (`9` unconditional modules, `6,588` Lake jobs passed, `0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`)  
**Series:** Dipolar Geometry *(Standalone Finite-Dimensional Hilbert-Space & Phase Formalization Appendix — independent of the 3D/6DoF kinematics & GPU compute track)*

> [!NOTE]
> **Formal Scope (Scalar Envelopes vs. Complex Hilbert-Space Operator Theorems):**
> - **Modules 1–8 (`Scalar & S³ Geometric Identities`):** Verify finite-dimensional scalar/trigonometric interferometry envelopes ($`A_1^2 + A_2^2 + 2A_1A_2\cos\Delta\phi`$), Englert–Greenberger–Yasin duality ($`V^2 + D^2 \le 1`$), Clifford Torus $`\mathbb{T}^2 \subset S^3`$ & Bloch-sphere norm lifts, post-selected channel sum cancellation, and the classical local hidden-variable CHSH scalar inequality ($`\vert ab+ab'+a'b-a'b'\vert \le 2`$).
> - **Module 9 (`HilbertSpacePauliTsirelsonAndMarginals.lean` — Complex Hilbert Space, `N`-Slit Dürr Separability & Clifford Hypersphere Bounds):** Establishes genuine complex Hilbert-space (`Fin n → ℂ` and `ℂ^N ⊗ ℂ^d`) operator and entanglement theorems (`0 sorry`): (1) sesquilinear Born superposition $`\Vert\psi_1+\psi_2\Vert^2 = \Vert\psi_1\Vert^2 + \Vert\psi_2\Vert^2 + 2\Re\langle\psi_1,\psi_2\rangle`$; (2) **commuting ceiling** $`\le 2\Vert\psi\Vert^2`$ vs. **Tsirelson's non-commuting bound** $`\le 2\sqrt{2}\Vert\psi\Vert^2`$ on `ℂⁿ`, with Pauli $`\mathbb{C}^2\otimes\mathbb{C}^2`$ saturation; (3) **arbitrary-dimension $`\mathbb{C}^m \otimes \mathbb{C}^d`$ unitary marginal no-signaling** (`general_bipartite_unitary_marginal_no_signaling`, $`\forall m,d\in\mathbb{N}`$) and reduced purity $`\mathrm{Tr}(\rho_A^2) = \frac{1}{2}(1 + D^2 + V^2)`$; (4) **universal $`N`$-slit Dürr complementarity, exact $`2\times 2`$ Schmidt-minor entanglement deficit (`I`-concurrence), & `iff` separability saturation** (`nSlit_schmidt_deficit_and_durr_duality_iff`, $`\forall N \ge 2, d \in \mathbb{N}`$: $`1 - \mathrm{Tr}(\rho_A^2) = \frac{1}{2}\sum_{a,a',k,j}\vert\Psi_{ak}\Psi_{a'j}-\Psi_{aj}\Psi_{a'k}\vert^2 \ge 0`$, $`\mathcal{D}_N^2 + \mathcal{V}_N^2 = \frac{N\mathrm{Tr}(\rho_A^2)-1}{N-1} \le 1`$, with equality $`= 1 \iff \forall a,a',k,j,\;\Psi_{ak}\Psi_{a'j}=\Psi_{aj}\Psi_{a'k}`$); and (5) **exact optimal rank-$`d`$ entanglement deficit ceiling $`\frac{d-1}{d}`$, unerasable $`N`$-slit coherence floor $`\frac{N-d}{d(N-1)}`$, & Clifford–Wehner $`m`$-observable hypersphere bound** (`schmidtMinorDeficit_sharp_rank_bound_and_unerasable_coherence` for $`1 \le d \le N`$, attained with exact equality by `maxEntangledRankWitness N d`, plus `clifford_wehner_anticommuting_hypersphere_bound`: $`\sum_{r=1}^m (\Re\langle\psi, A_r\psi\rangle)^2 \le \Vert\psi\Vert^4`$).

---

## 1. Geometric & Algebraic Proposal: From Singularity-Free Scattering to Quantum Complementarity on $`\mathbb{T}^2 \subset S^3`$

Where `dipolar-singularity-resolution` eliminates flat-space affine divergences and certifies single-mode unitary scattering ($`\vert S(E)\vert^2 = 1`$) and UV finiteness ($`\omega e^{-\omega/\omega_c} \le \omega_c/e`$), this work lifts **multi-path quantum interference** directly onto the compact phase geometry $`\mathbb{T}^2 \subset S^3`$ (the fiber base of $`\mathcal{M}^5 = (S^3/\Gamma_{120}) \times \mathbb{T}^2`$):

### Geometric Structure on $`\mathbb{T}^2 \subset S^3`$ and the Bloch Sphere
- **Clifford Torus Equator = Maximum Visibility:** Lifting normalized two-slit complex amplitudes onto the Clifford Torus $`\mathbb{T}^2 \subset S^3`$ preserves unit $`S^3`$ norm identically; the balanced equator ($`p_1 = p_2 = 1/2`$) is locked to zero distinguishability ($`D = 0`$) and maximal interference visibility ($`V = 1`$).
- **Bloch-Sphere Purity Invariance:** Unitary 3-axis phase rotations conserve $`x^2 + y^2 + z^2 = 1`$ identically, while exponential decoherence $`\gamma(\tau) = e^{-\tau/\tau_d}`$ contracts the qubit state smoothly from the unit sphere toward the maximally mixed center ($`\mathrm{Tr}(\rho^2) = 1/2`$).

### Algebraic Complementarity, Eraser No-Signaling & Bell–CHSH Violation
- **Born & Englert–Greenberger–Yasin Duality:** Coherent superposition yields $`I(\Delta\phi) = A_1^2 + A_2^2 + 2 A_1 A_2 \cos(\Delta\phi)`$ with exact duality $`V^2 + D^2 = 1`$ (pure) and $`V^2 + D^2 \le 1`$ under partial coherence $`\gamma \in [0, 1]`$.
- **Quantum Eraser No-Signaling:** Post-selected orthogonal channels $`I_\pm(\Delta\phi) = \tfrac{1}{2}(A_1^2 + A_2^2 \pm 2 A_1 A_2 \cos\Delta\phi)`$ each restore 100% fringe visibility while their sum $`I_+ + I_- = A_1^2 + A_2^2`$ cancels all phase dependence identically.
- **Bell–CHSH vs. Tsirelson Ceiling:** Every local bounded hidden-variable model satisfies $`\vert ab + ab' + a'b - a'b'\vert \le 2`$, whereas optimal quantum phase correlations strictly violate the classical ceiling at $`S_Q = 2\sqrt{2} > 2`$ ($`S_Q^2 = 8 > 4`$).

---

## 2. Visual & Dynamical Evidence

![Figure 1: Englert Complementarity, Quantum Eraser No-Signaling, and Bell–CHSH Violation](figures/fig1_double_slit_chsh_and_eraser.svg)

### Dynamical Visualization 1: Live Phase Decoherence Sweep, Englert Duality & Sharp $`N`$-Slit Coherence Floor
*Left: simulated 2D detector screen fringes + quantum intensity $`I_{\text{dec}}(\gamma)`$ (cyan) vs. classical sum (red dashed). Right: Englert circle $`V^2 + D^2 \le 1`$ and Module 9's sharp unerasable coherence floor $`\mathcal{D}_N^2 + \mathcal{V}_N^2 \ge \frac{N-d}{d(N-1)}`$.*
<p align="center">
  <img src="figures/animations/01_double_slit_decoherence_sweep.gif" alt="Double-Slit Decoherence Sweep Animation" width="100%" />
</p>

### Dynamical Visualization 2: Quantum Eraser $`U(d)`$ Marginal No-Signaling & Bell–CHSH Tsirelson Violation
*Left: post-selected orthogonal channels $`I_+(\Delta\phi)`$ (cyan) and $`I_-(\Delta\phi)`$ (red) vs. exact flat sum $`I_+ + I_-`$ (`U(d)` marginal no-signaling). Right: commuting LHV bound $`\le 2`$ vs. non-commuting Hilbert Tsirelson peak $`2\sqrt{2} \approx 2.8284`$.*
<p align="center">
  <img src="figures/animations/02_quantum_eraser_and_chsh.gif" alt="Quantum Eraser Split Animation" width="100%" />
</p>

---

## 3. Formal Verification in Lean 4 (All 9 Modules, `0 sorry`) & Python Verifier

| Mod. | Verified Law in Lean 4 | Formal Level & Meaning |
| :-: | :--- | :--- |
| **1** | $`(A_1-A_2)^2 \le I(\Delta\phi) \le (A_1+A_2)^2`$, $`I(A, A, \pi)=0`$ | Scalar trigonometric interference envelope & cancellation |
| **2** | $`V^2 + D^2 = 1`$ (pure) & $`V^2 + D^2 \le 1`$ ($`0 \le \gamma \le 1`$) | Englert–Greenberger–Yasin visibility–distinguishability inequality |
| **3** | $`\gamma(\tau) = e^{-\tau/\tau_d} \in (0, 1]`$ & $`I_{\text{dec}}(0) = A_1^2 + A_2^2`$ | Exponential visibility damping to classical sum |
| **4** | Unit $`S^3`$ norm $`1`$ & equator $`p_1=p_2=1/2 \implies V=1, D=0`$ | Clifford Torus $`\mathbb{T}^2 \subset S^3`$ state lift & equatorial visibility |
| **5** | `double_slit_phase_synthesis` | Master synthesis of scalar & $`S^3`$ interferometry laws |
| **6** | 3-axis Bloch-sphere norm $`x^2 + y^2 + z^2 = 1`$ | Orthogonal `SO(3)` Bloch-vector purity conservation |
| **7** | $`\vert ab+ab'+a'b-a'b'\vert \le 2 < 2\sqrt{2}`$, $`(2\sqrt{2})^2 = 8`$ | Local hidden-variable CHSH scalar inequality vs. $`2\sqrt{2}`$ value |
| **8** | $`I_+ + I_- = A_1^2 + A_2^2`$, $`\frac{1}{2} \le \mathrm{Tr}(\rho^2) \le 1`$ | Eraser channel algebraic sum & qubit purity bounds |
| **9** | `hilbert_commuting_diagonal_chsh_bound_two`, `hilbert_tsirelson_operator_bound`, `general_bipartite_unitary_marginal_no_signaling`, `twoSlit_reduced_purity_decomposition` | **Complex Hilbert `ℂⁿ` Born law, commuting `≤ 2` vs. Tsirelson `≤ 2√2` bounds, Pauli `ℂ²⊗ℂ²` saturation, arbitrary-dim `ℂ^m⊗ℂ^d` `U(d)` marginal no-signaling, & exact reduced purity `Tr(ρ_A²) = ½(1 + D² + V²)`** |

- **Lean 4 Modules (`lean_project/DoubleSlitPhase/`):** `PhasorSuperpositionAndBornRule`, `WaveParticleComplementarityEnglert`, `DecoherenceAndClassicalLimit`, `CliffordTorusTwoSlitLift`, `MasterDoubleSlitSynthesis`, `BlochSpherePurityAndPhaseRotation`, `BellCHSHAndTsirelsonBound`, `QuantumEraserAndEntropy`, `HilbertSpacePauliTsirelsonAndMarginals`.

### Reproducible Verification Commands

```bash
# 1. Formally verify all 9 Lean 4 modules (6,588 Lake jobs, 0 sorry)
cd lean_project
lake exe cache get
lake build

# 2. Run pure-Python numerical verifier (zero external dependencies)
cd ..
python3 scripts/verify_double_slit_phase.py
```

### Manuscripts, Metadata & Dipolar Geometry Series
- **English Edition:** [`PDF`](papers/DOUBLE_SLIT_PHASE_GEOMETRY.pdf) · [`Markdown`](papers/DOUBLE_SLIT_PHASE_GEOMETRY.md) · [`LaTeX (.tex)`](papers/DOUBLE_SLIT_PHASE_GEOMETRY.tex)
- **Spanish Edition:** [`PDF (ES)`](papers/GEOMETRIA_DE_FASE_DOBLE_RENDIJA_ES.pdf) · [`Markdown (ES)`](papers/GEOMETRIA_DE_FASE_DOBLE_RENDIJA_ES.md)
- **Citation & License:** [`CITATION.cff`](CITATION.cff) · [`.zenodo.json`](.zenodo.json) · [`LICENSE`](LICENSE) (Apache-2.0)
- **Umbrella & Companion Series:** Part of **[`dipolar-geometry`](https://github.com/airoman/dipolar-geometry)** (`10` modules; hardware benchmark protocol in [`BENCHMARK_PROTOCOL.md`](https://github.com/airoman/dipolar-geometry/blob/main/docs/BENCHMARK_PROTOCOL.md)) alongside [`dipolar-singularity-resolution`](https://github.com/airoman/dipolar-singularity-resolution) (`16` modules, DOI [`10.5281/zenodo.24639842`](https://doi.org/10.5281/zenodo.24639842)), [`dipolar-gpu-shaders`](https://github.com/airoman/dipolar-gpu-shaders), [`dipolar-coquaternion-geometry`](https://github.com/airoman/dipolar-coquaternion-geometry) (`16` modules), [`dipolar-octonion-geometry`](https://github.com/airoman/dipolar-octonion-geometry) (`16` modules), [`dipolar-past-future-algebra`](https://github.com/airoman/dipolar-past-future-algebra) (`12` modules, DOI [`10.5281/zenodo.24639811`](https://doi.org/10.5281/zenodo.24639811)), and [`riemann-dipolar-geometry`](https://github.com/airoman/riemann-dipolar-geometry) (`42` modules, DOI [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170)).
