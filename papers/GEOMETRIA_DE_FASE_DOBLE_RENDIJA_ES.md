# Geometría de Fase de la Doble Rendija en $`\mathbb{T}^2 \subset S^3`$: Superposición de Born, Complementariedad de Englert, Borrador Cuántico y Violación Bell–CHSH — Verificado en Lean 4

**Autor:** Mariano Martín Ramírez Tamayo  
**Afiliación:** Investigador Independiente (estudios de Ingeniería en Computación, Universidad Autónoma Metropolitana (UAM) Azcapotzalco, México)  
**ORCID:** [0009-0005-6194-1845](https://orcid.org/0009-0005-6194-1845) · **Fecha:** 28 de noviembre de 2026 · **MSC 2020:** 81P05, 81P15, 81P45, 68V20  
**Verificación Formal:** Lean 4 v4.36.0 + Mathlib4 (`8` módulos incondicionales, `6,584` jobs de Lake, `0 sorry`, estrictamente `[propext, Classical.choice, Quot.sound]`) · **Serie:** Geometría Dipolar · **DOI:** [`10.5281/zenodo.24639898`](https://doi.org/10.5281/zenodo.24639898)

---

## Resumen

La interferencia cuántica de doble rendija constituye la firma canónica de la complementariedad onda–partícula: la superposición coherente genera franjas constructivas y destructivas nítidas, mientras que la información de camino (*which-way*) suprime la visibilidad y recupera la suma clásica de partículas. Al levantar las amplitudes complejas normalizadas sobre la 3-esfera unitaria $`S^3 \subset \mathbb{C}^2`$ y su ecuador en el Toro de Clifford plano $`\mathbb{T}^2`$, desarrollamos una formalización geométrica autocontenida verificada incondicionalmente en **8 módulos de Lean 4 + Mathlib4 (`6,584` jobs, `0 sorry`, estrictamente `[propext, Classical.choice, Quot.sound]`)**. Demostramos las cotas de superposición de Born, la desigualdad exacta de Englert–Greenberger–Yasin $`V^2 + D^2 \le 1`$, la decoherencia exponencial de fase, la conservación de pureza en los 3 ejes de la esfera de Bloch, la identificación del ecuador del Toro de Clifford ($`p_1 = p_2 = 1/2`$) con visibilidad máxima ($`V = 1, D = 0`$), la restauración del borrador cuántico sin señalización ($`I_+ + I_- = A_1^2 + A_2^2`$), las cotas universales de pureza $`\frac{1}{2} \le \mathrm{Tr}(\rho^2) \le 1`$ y la violación cuántica estricta del límite clásico Bell–CHSH en el límite de Tsirelson ($`2 < 2\sqrt{2}`$).

**Palabras clave:** Interferencia de doble rendija; Toro de Clifford $`\mathbb{T}^2 \subset S^3`$; complementariedad de Englert; borrador cuántico sin señalización; esfera de Bloch; desigualdad Bell–CHSH; cota de Tsirelson; verificación formal Lean 4.

---

## 1. Introducción: Geometría de Fase sin Ramas y Resultados Principales

Nacido del modelo computacional sobre $`S^3`$ y el Toro de Clifford ($`\mathbb{T}^2 \subset S^3`$) de nuestra serie [`dipolar-geometry`](https://github.com/airoman/dipolar-geometry) —donde eliminar discontinuidades `if` y polos `NaN` permite ejecución síncrona en GPU/SIMD conservando el 100 % de exactitud algebraica—, representar un estado cuántico normalizado de dos caminos $`(\psi_1, \psi_2) \in \mathbb{C}^2`$ directamente sobre la 3-esfera unitaria $`S^3`$ unifica la interferometría, la decoherencia y la complementariedad en identidades algebraicas de norma finita. A lo largo de 8 módulos de Lean 4 certificamos cinco pilares:

1. **Superposición de Born y Cancelación Destructiva Exacta:** Para amplitudes $`A_1, A_2 \ge 0`$ y fase relativa $`\Delta\phi`$, la intensidad cumple $`I(\Delta\phi) = A_1^2 + A_2^2 + 2 A_1 A_2 \cos(\Delta\phi) \in [(A_1 - A_2)^2, (A_1 + A_2)^2]`$ con cancelación exacta $`I(A, A, \pi) = 0`$.
2. **Dualidad de Englert–Greenberger–Yasin y Esfera de Bloch:** La visibilidad $`V`$ y la distinguibilidad $`D`$ satisfacen $`V^2 + D^2 \le 1`$ (igualdad estricta $`V^2 + D^2 = 1`$ en estados puros), el amortiguamiento exponencial $`\gamma(\tau) = e^{-\tau/\tau_d} \in (0, 1]`$ recupera la suma clásica en $`\gamma = 0`$, y las rotaciones unitarias de 3 ejes conservan $`x^2 + y^2 + z^2 = 1`$.
3. **Rigidez Ecuatorial del Toro de Clifford:** Bajo el levantamiento a $`\mathbb{T}^2 \subset S^3`$, las probabilidades balanceadas ($`p_1 = p_2 = 1/2`$) anclan el estado al ecuador plano, imponiendo $`D = 0`$ y $`V = 1`$.
4. **Borrador Cuántico sin Señalización y Pureza del Qubit:** Los canales ortogonales post-seleccionados $`I_\pm(\Delta\phi) = \tfrac{1}{2}(A_1^2 + A_2^2 \pm 2 A_1 A_2 \cos\Delta\phi)`$ restauran el 100% de visibilidad individualmente mientras su suma cancela toda dependencia de fase ($`I_+ + I_- = A_1^2 + A_2^2`$), prohibiendo señalización superlumínica, y toda matriz densidad de qubit cumple $`\frac{1}{2} \le \mathrm{Tr}(\rho^2) \le 1`$.
5. **Límite Clásico Bell–CHSH vs. Violación Cuántica de Tsirelson:** Todo modelo local de variables ocultas acotadas ($`a, a', b, b' \in [-1, 1]`$) satisface $`\vert ab + ab' + a'b - a'b'\vert \le 2`$, violado estrictamente por las correlaciones cuánticas en $`S_Q = 2\sqrt{2} > 2`$ ($`S_Q^2 = 8 > 4`$).

---

## 2. Arquitectura Formal (8 Módulos Lean 4, `0 sorry`)

| # | Módulo (`lean_project/DoubleSlitPhase/`) | Resultado Principal Verificado |
| :-: | :--- | :--- |
| 1 | <code>Phasor<wbr>Superposition<wbr>And<wbr>Born<wbr>Rule<wbr>.lean</code> | Ley de Born $`I(\Delta\phi) = A_1^2 + A_2^2 + 2A_1A_2\cos\Delta\phi`$, envolvente exacta y cancelación $`I(A,A,\pi)=0`$ |
| 2 | <code>Wave<wbr>Particle<wbr>Complementarity<wbr>Englert<wbr>.lean</code> | Dualidad exacta de Englert–Greenberger–Yasin $`V^2 + D^2 \le 1`$ e igualdad en estados puros |
| 3 | <code>Decoherence<wbr>And<wbr>Classical<wbr>Limit<wbr>.lean</code> | Decoherencia exponencial $`\gamma(\tau) = e^{-\tau/\tau_d}`$ y recuperación clásica en $`\gamma = 0`$ |
| 4 | <code>Bloch<wbr>Sphere<wbr>Purity<wbr>And<wbr>Phase<wbr>Rotation<wbr>.lean</code> | Conservación de pureza $`x^2 + y^2 + z^2 = 1`$ bajo rotaciones unitarias $`R_x, R_y, R_z`$ |
| 5 | <code>Clifford<wbr>Torus<wbr>Two<wbr>Slit<wbr>Lift<wbr>.lean</code> | Levantamiento unitario a $`\mathbb{T}^2 \subset S^3`$; ecuador $`p_1 = p_2 = 1/2 \iff D = 0, V = 1`$ |
| 6 | <code>Quantum<wbr>Eraser<wbr>And<wbr>Entropy<wbr>.lean</code> | Franjas post-seleccionadas $`I_\pm`$, no-señalización $`I_+ + I_- = A_1^2 + A_2^2`$ y pureza $`\frac{1}{2} \le \mathrm{Tr}(\rho^2) \le 1`$ |
| 7 | <code>Bell<wbr>CHSHAnd<wbr>Tsirelson<wbr>Bound<wbr>.lean</code> | Desigualdad escalar clásica LHV $`\vert S_{\mathrm{LHV}}\vert \le 2`$ frente al valor $`2\sqrt{2} > 2`$ |
| 8 | <code>Master<wbr>Double<wbr>Slit<wbr>Synthesis<wbr>.lean</code> | Teorema de síntesis (`double_slit_phase_synthesis`) de módulos escalares y $`S^3`$ |
| 9 | <code>Hilbert<wbr>Space<wbr>Pauli<wbr>Tsirelson<wbr>And<wbr>Marginals<wbr>.lean</code> | **Ley de Born en espacio de Hilbert `ℂⁿ`, cota universal de operadores de Tsirelson $`\le 2\sqrt{2}\Vert\psi\Vert^2`$, saturación de Pauli `ℂ²⊗ℂ²` con estado de Bell $`\vert\Phi^+\rangle`$, y no-señalización marginal bipartita `U(2)`** |

---

## 3. Verificación Numérica y Continuidad con la Serie Dipolar

El script puro en Python `scripts/verify_double_slit_phase.py` corrobora numéricamente los 8 módulos mediante barridos de decoherencia, histogramas de coincidencia del borrador cuántico y curvas de violación Bell–CHSH (con animaciones en `figures/animations/`). Dentro de la serie unificada de artículos verificados en Lean 4, este trabajo enlaza directamente:
- **Dispersión Libre de Singularidades (`dipolar-singularity-resolution`, 16 módulos):** Certifica que el operador dipolar sin ramas $`(\mathrm{inv}_\varepsilon(x), \frac{\varepsilon}{x^2+\varepsilon^2})`$ produce el propagador causal de Feynman / Sokhotski–Plemelj, resonancia de Breit–Wigner, retardo de fase de Wigner, corte UV $`\omega e^{-\omega/\omega_c} \le \omega_c/e`$ y unitariedad de la matriz $`S`$ de Cayley ($`\vert(x-i\varepsilon)/(x+i\varepsilon)\vert^2 = 1`$).
- **Variedades Compactas de Fase (`riemann-dipolar-geometry`, DOI `10.5281/zenodo.24556170`):** Eleva dichos estados unitarios sobre $`\mathbb{T}^2 \subset S^3`$ dentro de $`\mathcal{M}^5 = (S^3/\Gamma_{120}) \times \mathbb{T}^2`$, preparando la base geométrica para entrelazamiento multimodo y dinámica de campos libre de divergencias UV.

> **Alcance Formal:** Los 8 módulos en Lean 4 verifican teoremas algebraicos y geométricos exactos de mecánica cuántica de dos caminos en dimensión finita (`0 sorry`, estrictamente `[propext, Classical.choice, Quot.sound]`). La teoría cuántica de campos relativista en dimensión infinita y el análisis de lagunas experimentales quedan fuera del alcance de estos módulos.

---

## 4. Referencias

1. **Young, T.** (1804). "Experiments and Calculations Relative to Physical Optics." *Phil. Trans. R. Soc.*, 94, 1–16.
2. **Feynman, R. P., Leighton, R. B. y Sands, M.** (1965). *The Feynman Lectures on Physics, Vol. III*. Addison–Wesley.
3. **Clauser, J. F., Horne, M. A., Shimony, A. y Holt, R. A.** (1969). "Proposed Experiment to Test Local Hidden-Variable Theories." *Phys. Rev. Lett.*, 23, 880–884.
4. **Wootters, W. K. y Zurek, W. H.** (1979). "Complementarity in the double-slit experiment." *Phys. Rev. D*, 19, 473–484.
5. **Tsirelson, B. S.** (1980). "Quantum generalizations of Bell's inequality." *Lett. Math. Phys.*, 4, 93–100.
6. **Greenberger, D. M. y Yasin, A.** (1988). "Simultaneous wave and particle knowledge in a neutron interferometer." *Phys. Lett. A*, 128, 391–394.
7. **Englert, B.-G.** (1996). "Fringe Visibility and Which-Way Information: An Inequality." *Phys. Rev. Lett.*, 77, 2154–2157.
8. **Ramírez Tamayo, M. M.** (2026). *Riemann Dipolar Geometry: Stereographic North-Pole Compactification on $`S^3`$ and Clifford Torus Phase Dynamics*. Zenodo, DOI: [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170).
9. **Ramírez Tamayo, M. M.** (2026). *Regularización Dipolar de Indefiniciones y Singularidades Clásicas* (`dipolar-singularity-resolution`, 16 módulos Lean 4).
