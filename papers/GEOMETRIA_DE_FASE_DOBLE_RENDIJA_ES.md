# Geometría de Fase de la Doble Rendija en $`\mathbb{T}^2 \subset S^3`$: Superposición de Born, Complementariedad de Englert, Borrador Cuántico y Violación Bell–CHSH — Verificado en Lean 4

**Autor:** Mariano Martín Ramírez Tamayo  
**Afiliación:** Investigador Independiente (estudios de Ingeniería en Computación, Universidad Autónoma Metropolitana (UAM) Azcapotzalco, México)  
**ORCID:** [0009-0005-6194-1845](https://orcid.org/0009-0005-6194-1845) · **Fecha:** 28 de noviembre de 2026 · **MSC 2020:** 81P05, 81P15, 81P45, 68V20  
**Verificación Formal:** Lean 4 v4.36.0 + Mathlib4 (`9` módulos incondicionales, `6,588` jobs de Lake, `0 sorry`, estrictamente `[propext, Classical.choice, Quot.sound]`) · **Serie:** Geometría Dipolar · **DOI:** [`10.5281/zenodo.24639898`](https://doi.org/10.5281/zenodo.24639898)

---

## Resumen

La interferencia cuántica de doble rendija constituye la firma canónica de la complementariedad onda–partícula: la superposición coherente genera franjas constructivas y destructivas nítidas, mientras que la información de camino (*which-way*) suprime la visibilidad y recupera la suma clásica de partículas. Al levantar las amplitudes complejas normalizadas sobre la 3-esfera unitaria $`S^3 \subset \mathbb{C}^2`$ y su ecuador en el Toro de Clifford plano $`\mathbb{T}^2`$, desarrollamos una formalización geométrica y en espacios de Hilbert complejos de dimensión finita verificada incondicionalmente en **9 módulos de Lean 4 + Mathlib4 (`6,588` jobs, `0 sorry`, con candados `#guard_msgs` estrictamente `[propext, Classical.choice, Quot.sound]`)**. Los Módulos 1–8 certifican las leyes escalares y en $`S^3`$ (cotas de Born, desigualdad de Englert–Greenberger–Yasin $`V^2 + D^2 \le 1`$, decoherencia exponencial, rotación en la esfera de Bloch, ecuador $`p_1 = p_2 = 1/2 \iff V = 1, D = 0`$, suma de canales post-seleccionados $`I_+ + I_- = A_1^2 + A_2^2`$, pureza $`\frac{1}{2} \le \mathrm{Tr}(\rho^2) \le 1`$ y cota escalar LHV $`\le 2`$). El Módulo 9 eleva estos resultados a operadores sobre `ℂⁿ` y `ℂ² ⊗ ℂ²`, demostrando en el mismo marco de Hilbert tanto la cota conmutativa $`\le 2\Vert\psi\Vert^2`$ como la cota no conmutativa de Tsirelson $`\le 2\sqrt{2}\Vert\psi\Vert^2`$, su saturación exacta con matrices de Pauli sobre $`|\Phi^+\rangle`$, y la no-señalización marginal incondicional bajo rotaciones locales `U(2)`.

**Palabras clave:** Interferencia de doble rendija; Toro de Clifford $`\mathbb{T}^2 \subset S^3`$; complementariedad de Englert; borrador cuántico sin señalización; esfera de Bloch; desigualdad Bell–CHSH; cota de Tsirelson; verificación formal Lean 4.

---

## 1. Introducción: Geometría de Fase sin Ramas y Resultados Principales

Nacido del modelo computacional sobre $`S^3`$ y el Toro de Clifford ($`\mathbb{T}^2 \subset S^3`$) de nuestra serie [`dipolar-geometry`](https://github.com/airoman/dipolar-geometry) —donde eliminar discontinuidades `if` y polos `NaN` permite ejecución síncrona en GPU/SIMD conservando el 100 % de exactitud algebraica—, representar un estado cuántico normalizado de dos caminos $`(\psi_1, \psi_2) \in \mathbb{C}^2`$ directamente sobre la 3-esfera unitaria $`S^3`$ unifica la interferometría, la decoherencia y la complementariedad en teoremas algebraicos y de operadores de Hilbert. A lo largo de 9 módulos de Lean 4 certificamos cinco pilares:

1. **Superposición de Born y Cancelación Destructiva Exacta:** Para amplitudes $`A_1, A_2 \ge 0`$ y fase relativa $`\Delta\phi`$, la intensidad cumple $`I(\Delta\phi) = A_1^2 + A_2^2 + 2 A_1 A_2 \cos(\Delta\phi) \in [(A_1 - A_2)^2, (A_1 + A_2)^2]`$ con cancelación exacta $`I(A, A, \pi) = 0`$, extendida en el Módulo 9 al producto interno complejo en `ℂⁿ`.
2. **Dualidad de Englert–Greenberger–Yasin y Esfera de Bloch:** La visibilidad $`V`$ y la distinguibilidad $`D`$ satisfacen $`V^2 + D^2 \le 1`$ (igualdad estricta $`V^2 + D^2 = 1`$ en estados puros), el amortiguamiento exponencial $`\gamma(\tau) = e^{-\tau/\tau_d} \in (0, 1]`$ recupera la suma clásica en $`\gamma = 0`$, y las rotaciones unitarias de 3 ejes conservan $`x^2 + y^2 + z^2 = 1`$.
3. **Rigidez Ecuatorial del Toro de Clifford:** Bajo el levantamiento a $`\mathbb{T}^2 \subset S^3`$, las probabilidades balanceadas ($`p_1 = p_2 = 1/2`$) anclan el estado al ecuador plano, imponiendo $`D = 0`$ y $`V = 1`$.
4. **Canales Post-Seleccionados vs. No-Señalización Marginal Bipartita `U(2)`:** Los canales post-seleccionados $`I_\pm(\Delta\phi) = \tfrac{1}{2}(A_1^2 + A_2^2 \pm 2 A_1 A_2 \cos\Delta\phi)`$ restauran franjas mediante coincidencia clásica mientras su suma cancela la fase ($`I_+ + I_- = A_1^2 + A_2^2`$); el Módulo 9 demuestra en `ℂ² ⊗ ℂ²` que la distribución marginal **incondicional** de Alice $`\sum_b |(I \otimes U)\psi(a,b)|^2`$ es invariante frente a cualquier cambio unitario de base `U(2)` de Bob.
5. **Techo Conmutativo (`≤ 2`) vs. Cota de Tsirelson (`≤ 2√2`) en `ℂⁿ`:** Mediante la identidad de Landau $`\mathcal{C}^2 = 4I - [A_0, A_1][B_0, B_1]`$, el Módulo 9 demuestra en el mismo espacio de Hilbert `ℂⁿ` que involucio­nes conmutativas satisfacen $`|\langle\psi, \mathcal{C}\psi\rangle| \le 2\Vert\psi\Vert^2`$, involucio­nes no conmutativas satisfacen $`\le 2\sqrt{2}\Vert\psi\Vert^2`$, y los observables de Pauli sobre $`|\Phi^+\rangle`$ alcanzan $`2\sqrt{2}`$.

---

## 2. Arquitectura Formal (9 Módulos Lean 4, `0 sorry`)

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
| 9 | <code>Hilbert<wbr>Space<wbr>Pauli<wbr>Tsirelson<wbr>And<wbr>Marginals<wbr>.lean</code> | **Tsirelson (`≤ 2√2`) en `ℂⁿ`, dualidad `N`-rendijas de Dürr `iff` separabilidad, constante óptima alcanzada `(d-1)/d` y piso imborrable de coherencia `(N-d)/(d(N-1))`, y cota hiperesférica de Clifford–Wehner** |

---

## 3. Verificación Numérica y Continuidad con la Serie Dipolar

El script puro en Python `scripts/verify_double_slit_phase.py` corrobora numéricamente los 9 módulos mediante barridos de decoherencia, histogramas de coincidencia del borrador cuántico y curvas de violación Bell–CHSH (con animaciones en `figures/animations/`). Dentro de la serie unificada de artículos verificados en Lean 4, este trabajo enlaza directamente:
- **Dispersión Libre de Singularidades (`dipolar-singularity-resolution`, 16 módulos):** Certifica que el operador dipolar sin ramas $`(\mathrm{inv}_\varepsilon(x), \frac{\varepsilon}{x^2+\varepsilon^2})`$ produce el propagador causal de Feynman / Sokhotski–Plemelj, resonancia de Breit–Wigner, retardo de fase de Wigner, corte UV $`\omega e^{-\omega/\omega_c} \le \omega_c/e`$ y unitariedad de la matriz $`S`$ de Cayley ($`\vert(x-i\varepsilon)/(x+i\varepsilon)\vert^2 = 1`$).
- **Variedades Compactas de Fase (`riemann-dipolar-geometry`, DOI `10.5281/zenodo.24556170`):** Eleva dichos estados unitarios sobre $`\mathbb{T}^2 \subset S^3`$ dentro de $`\mathcal{M}^5 = (S^3/\Gamma_{120}) \times \mathbb{T}^2`$, preparando la base geométrica para entrelazamiento multimodo y dinámica de campos libre de divergencias UV.

> **Alcance Formal:** Los Módulos 1–8 verifican identidades escalares y geométricas en $`S^3`$, mientras que el Módulo 9 demuestra teoremas de operadores sobre espacios de Hilbert complejos de dimensión finita (`ℂⁿ`, `ℂ² ⊗ ℂ²`, `0 sorry`, estrictamente `[propext, Classical.choice, Quot.sound]`). La teoría cuántica de campos relativista en dimensión infinita y el análisis de lagunas experimentales quedan fuera del alcance de estos módulos.

---

## 4. Referencias

1. **Young, T.** (1804). "Experiments and Calculations Relative to Physical Optics." *Phil. Trans. R. Soc.*, 94, 1–16.
2. **Feynman, R. P., Leighton, R. B. y Sands, M.** (1965). *The Feynman Lectures on Physics, Vol. III*. Addison–Wesley.
3. **Clauser, J. F., Horne, M. A., Shimony, A. y Holt, R. A.** (1969). "Proposed Experiment to Test Local Hidden-Variable Theories." *Phys. Rev. Lett.*, 23, 880–884.
4. **Wootters, W. K. y Zurek, W. H.** (1979). "Complementarity in the double-slit experiment." *Phys. Rev. D*, 19, 473–484.
5. **Tsirelson, B. S.** (1980). "Quantum generalizations of Bell's inequality." *Lett. Math. Phys.*, 4, 93–100.
6. **Greenberger, D. M. y Yasin, A.** (1988). "Simultaneous wave and particle knowledge in a neutron interferometer." *Phys. Lett. A*, 128, 391–394.
7. **Englert, B.-G.** (1996). "Fringe Visibility and Which-Way Information: An Inequality." *Phys. Rev. Lett.*, 77, 2154–2157.
8. **Dürr, S.** (2001). "Quantitative wave-particle duality in multibeam interferometers." *Phys. Rev. A*, 64(4), 042113.
9. **Wehner, S. y Winter, A.** (2008). "Higher entropic uncertainty relations for anti-commuting observables." *J. Math. Phys.*, 49, 062105.
10. **Ramírez Tamayo, M. M.** (2026). *Riemann Dipolar Geometry: Stereographic North-Pole Compactification on $`S^3`$ and Clifford Torus Phase Dynamics*. Zenodo, DOI: [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170).
11. **Ramírez Tamayo, M. M.** (2026). *Regularización Dipolar de Indefiniciones y Singularidades Clásicas* (`dipolar-singularity-resolution`, 16 módulos Lean 4).
