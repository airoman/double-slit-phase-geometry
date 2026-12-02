# Double-Slit Phase Geometry on $`\mathbb{T}^2 \subset S^3`$
### *Born Superposition, Englert Complementarity, Quantum Eraser No-Signaling, and Bell–CHSH Violation — Machine-Verified in Lean 4*

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24639898.svg)](https://doi.org/10.5281/zenodo.24639898)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0%20%2B%20Mathlib4-blue.svg)](lean_project/)
[![Modules Verified](https://img.shields.io/badge/Modules-8%20Verified%20(0%20sorry)-brightgreen.svg)](lean_project/DoubleSlitPhase.lean)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-informational.svg)](lean_project/DoubleSlitPhase.lean)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--6194--1845-a6ce39.svg)](https://orcid.org/0009-0005-6194-1845)

**Date:** November 27, 2026  
**Formal Verification:** Lean 4 v4.36.0 + Mathlib4 (`8` unconditional modules, `6,584` Lake jobs passed, `0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`)  
**Series:** Dipolar Geometry

> [!NOTE]
> **Formal Scope & Place in the Four-Paper Series:** This repository is the **direct quantum-mechanics continuation** linking [`dipolar-singularity-resolution`](https://github.com/airoman/dipolar-singularity-resolution) (16 Lean 4 modules establishing Feynman/Sokhotski–Plemelj propagators, Breit–Wigner resonance, Wigner time delay, UV cutoffs, and Cayley $`S`$-matrix unitarity $`\vert S(E)\vert^2 = 1`$), [`riemann-dipolar-geometry`](https://github.com/airoman/riemann-dipolar-geometry) (DOI [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170) — $`\mathbb{T}^2 \subset S^3`$ and $`\mathcal{M}^5`$), and [`dipolar-past-future-algebra`](https://github.com/airoman/dipolar-past-future-algebra) (11 Lean 4 modules — Hankel–Turán moment exclusion). Here we machine-verify the exact finite-dimensional geometric and algebraic laws of two-slit quantum interference, Englert complementarity, decoherence, quantum eraser no-signaling, qubit purity, and Bell–CHSH non-locality in Lean 4 strictly under canonical axioms `[propext, Classical.choice, Quot.sound]`.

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

### Dynamical Visualization 1: Live Phase Decoherence Sweep ($`\gamma: 1 \to 0`$)
*Top strip: simulated detector screen fringes. Cyan: quantum intensity $`I_{\text{dec}}(\gamma)`$; crimson dashed: classical particle sum $`A_1^2 + A_2^2`$.*
<p align="center">
  <img src="figures/animations/01_double_slit_decoherence_sweep.gif" alt="Double-Slit Decoherence Sweep Animation" width="100%" />
</p>

### Dynamical Visualization 2: Quantum Eraser Channel Split ($`I_+ + I_- = \text{const}`$)
*Cyan curve: post-selected bright channel $`I_+(\Delta\phi)`$. Crimson curve: orthogonal dark channel $`I_-(\Delta\phi)`$. Dashed white line: exact flat classical sum $`I_+ + I_-`$ certifying no-signaling.*
<p align="center">
  <img src="figures/animations/02_quantum_eraser_and_chsh.gif" alt="Quantum Eraser Split Animation" width="100%" />
</p>

---

## 3. Formal Verification in Lean 4 (All 8 Modules, `0 sorry`) & Python Verifier

| Mod. | Quantum / Geometric Law Verified in Lean 4 | Physical & Geometric Meaning |
| :-: | :--- | :--- |
| **1** | $`(A_1-A_2)^2 \le I(\Delta\phi) \le (A_1+A_2)^2`$, $`I(A, A, \pi)=0`$ | Exact Born interference fringes & destructive cancellation |
| **2** | $`V^2 + D^2 = 1`$ (pure) & $`V^2 + D^2 \le 1`$ ($`0 \le \gamma \le 1`$) | Exact Englert–Greenberger–Yasin wave–particle duality |
| **3** | $`\gamma(\tau) = e^{-\tau/\tau_d} \in (0, 1]`$ & $`I_{\text{dec}}(0) = A_1^2 + A_2^2`$ | Smooth transition from quantum fringes to classical particle sum |
| **4** | Unit $`S^3`$ norm $`1`$ & equator $`p_1=p_2=1/2 \implies V=1, D=0`$ | Clifford Torus $`\mathbb{T}^2`$ equator = maximum visibility |
| **5** | `double_slit_phase_synthesis` | Kernel-verified master synthesis theorem |
| **6** | 3-axis Bloch-sphere purity $`x^2 + y^2 + z^2 = 1`$ | Exact unitary purity conservation on the Bloch sphere |
| **7** | $`\vert ab+ab'+a'b-a'b'\vert \le 2 < 2\sqrt{2}`$, $`(2\sqrt{2})^2 = 8`$ | Classical Bell–CHSH ceiling vs. strict Tsirelson violation |
| **8** | $`I_+ + I_- = A_1^2 + A_2^2`$, $`\frac{1}{2} \le \mathrm{Tr}(\rho^2) \le 1`$ | Quantum eraser no-signaling & universal qubit purity bounds |

- **Lean 4 Modules (`lean_project/DoubleSlitPhase/`):** `PhasorSuperpositionAndBornRule`, `WaveParticleComplementarityEnglert`, `DecoherenceAndClassicalLimit`, `CliffordTorusTwoSlitLift`, `MasterDoubleSlitSynthesis`, `BlochSpherePurityAndPhaseRotation`, `BellCHSHAndTsirelsonBound`, `QuantumEraserAndEntropy`.

### Reproducible Verification Commands

```bash
# 1. Formally verify all 8 Lean 4 modules (6,584 Lake jobs, 0 sorry)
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
- **Umbrella & Companion Series:** Part of **[`dipolar-geometry`](https://github.com/airoman/dipolar-geometry)** alongside [`dipolar-singularity-resolution`](https://github.com/airoman/dipolar-singularity-resolution) (DOI [`10.5281/zenodo.24639842`](https://doi.org/10.5281/zenodo.24639842)), [`dipolar-gpu-shaders`](https://github.com/airoman/dipolar-gpu-shaders), [`dipolar-coquaternion-geometry`](https://github.com/airoman/dipolar-coquaternion-geometry), [`dipolar-octonion-geometry`](https://github.com/airoman/dipolar-octonion-geometry), [`dipolar-past-future-algebra`](https://github.com/airoman/dipolar-past-future-algebra) (DOI [`10.5281/zenodo.24639811`](https://doi.org/10.5281/zenodo.24639811)), [`nbody-dipolar-phase-geometry`](https://github.com/airoman/nbody-dipolar-phase-geometry), [`navier-stokes-phase-geometry`](https://github.com/airoman/navier-stokes-phase-geometry), [`ramsey-dipolar-geometry`](https://github.com/airoman/ramsey-dipolar-geometry), and [`riemann-dipolar-geometry`](https://github.com/airoman/riemann-dipolar-geometry) (DOI [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170)).
