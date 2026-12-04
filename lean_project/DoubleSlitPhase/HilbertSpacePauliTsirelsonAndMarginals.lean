import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import DoubleSlitPhase.BellCHSHAndTsirelsonBound

/-!
# Module 9: Complex Hilbert Space, Classical Commuting (`≤ 2`) vs. Quantum Tsirelson (`≤ 2√2`) Operator Bounds, Pauli Saturation, and Bipartite `U(2)` Unconditional Marginal No-Signaling

Upgrades the scalar envelope identities of Modules 1, 7, and 8 to genuine
complex Hilbert-space operator mechanics (`0 sorry`, standard axioms only):

1. **Complex Hilbert Space `ℂⁿ` Born Interference (`hilbert_born_superposition`):**
   For any two state vectors `ψ₁, ψ₂ : Fin n → ℂ` in arbitrary dimension `n`,
   `‖ψ₁ + ψ₂‖² = ‖ψ₁‖² + ‖ψ₂‖² + 2 Re ⟨ψ₁, ψ₂⟩`.
2. **Unified Classical (`≤ 2`) vs. Quantum Tsirelson (`≤ 2√2`) Bounds on `ℂⁿ`:**
   - **Commuting / Jointly Diagonalizable Ceiling (`hilbert_commuting_diagonal_chsh_bound_two`):**
     For any four observables `A₀, A₁, B₀, B₁` diagonalized in a common orthonormal basis
     with eigenvalues in `[-1, 1]`, `|E_CHSH(ψ)| ≤ 2 ‖ψ‖²` (`≤ 2` for `‖ψ‖² = 1`).
   - **Non-Commuting Quantum Operator Ceiling (`hilbert_tsirelson_operator_bound`):**
     Via the Landau–Tsirelson sum-of-squares certificate in `(Fin n → ℂ)`, for ANY
     Hermitian involutory operators `A₀, A₁, B₀, B₁` and ANY unit state `‖ψ‖² = 1`,
     `|E_CHSH(ψ)| ≤ 2 √2`.
3. **Explicit Pauli Observables on `ℂ² ⊗ ℂ²` & Bell-State Saturation (`bell_phiPlus_saturates_tsirelson`):**
   Constructs `σ_X, σ_Z` on `ℂ²`, proves `σ_X² = I`, `σ_Z² = I`, `σ_X σ_Z + σ_Z σ_X = 0`,
   lifts them via Kronecker tensor product `A ⊗ I` and `I ⊗ B` to `ℂ² ⊗ ℂ²`, proves
   exact subsystem commutativity `[A ⊗ I, I ⊗ B] = 0`, and proves that the normalized
   maximally entangled Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` achieves `2 √2` (> `2`) exactly.
4. **Genuine Bipartite `U(2)` Unconditional Marginal No-Signaling (`bipartite_unitary_marginal_no_signaling`):**
   For any bipartite pure state `Ψ : Fin 2 → Fin 2 → ℂ` on `ℂ²_A ⊗ ℂ²_B` and ANY
   unitary measurement basis `U ∈ U(2)` chosen on subsystem `B` (idler/eraser),
   the **unconditional** signal marginal `P_A(a | U) = P(a, 0 | U) + P(a, 1 | U)`
   equals `|Ψ(a, 0)|² + |Ψ(a, 1)|² = (ρ_A)_{aa}`, strictly independent of `U`
   (explaining rigorously why fringe recovery requires classical coincidence post-selection on `b`,
   and why remote choice of `U` alone cannot transmit superluminal signals).
-/

set_option autoImplicit false

namespace DoubleSlitPhase

open scoped BigOperators

/-- Squared modulus `|z|² = (Re z)² + (Im z)²` of a complex amplitude. -/
def cNormSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem cNormSq_nonneg (z : ℂ) : 0 ≤ cNormSq z := by
  unfold cNormSq; positivity

/-- Real part of the Hermitian sesquilinear inner product `Re(conj w * z)`. -/
def cInnerRe (w z : ℂ) : ℝ := w.re * z.re + w.im * z.im

theorem cNormSq_add (w z : ℂ) :
    cNormSq (w + z) = cNormSq w + cNormSq z + 2 * cInnerRe w z := by
  unfold cNormSq cInnerRe
  simp [Complex.add_re, Complex.add_im]
  ring

theorem cNormSq_sub (w z : ℂ) :
    cNormSq (w - z) = cNormSq w + cNormSq z - 2 * cInnerRe w z := by
  unfold cNormSq cInnerRe
  simp [Complex.sub_re, Complex.sub_im]
  ring

theorem cNormSq_smul_real (c : ℝ) (z : ℂ) :
    cNormSq ((c : ℂ) * z) = c ^ 2 * cNormSq z := by
  unfold cNormSq
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Complex Hilbert-space squared norm `‖ψ‖² = ∑ₖ |ψₖ|²` on `ℂⁿ`. -/
def hNormSq {n : ℕ} (ψ : Fin n → ℂ) : ℝ :=
  ∑ k : Fin n, cNormSq (ψ k)

/-- Real part of the Hermitian inner product `Re ⟨ϕ, ψ⟩ = ∑ₖ Re(conj ϕₖ * ψₖ)` on `ℂⁿ`. -/
def hInnerRe {n : ℕ} (ϕ ψ : Fin n → ℂ) : ℝ :=
  ∑ k : Fin n, cInnerRe (ϕ k) (ψ k)

theorem hNormSq_nonneg {n : ℕ} (ψ : Fin n → ℂ) : 0 ≤ hNormSq ψ :=
  Finset.sum_nonneg (fun k _ => cNormSq_nonneg (ψ k))

/-- 1. **Hilbert-Space Born Superposition Law (`ℂⁿ`):**
    `‖ψ₁ + ψ₂‖² = ‖ψ₁‖² + ‖ψ₂‖² + 2 Re ⟨ψ₁, ψ₂⟩`. -/
theorem hilbert_born_superposition {n : ℕ} (ψ₁ ψ₂ : Fin n → ℂ) :
    hNormSq (fun k => ψ₁ k + ψ₂ k) =
      hNormSq ψ₁ + hNormSq ψ₂ + 2 * hInnerRe ψ₁ ψ₂ := by
  unfold hNormSq hInnerRe
  have hpt : ∀ k : Fin n,
      cNormSq (ψ₁ k + ψ₂ k) = cNormSq (ψ₁ k) + cNormSq (ψ₂ k) + 2 * cInnerRe (ψ₁ k) (ψ₂ k) :=
    fun k => cNormSq_add (ψ₁ k) (ψ₂ k)
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Pointwise Landau–Tsirelson sum-of-squares identity on complex coordinates:
    `|u₀ - (v₀+v₁)/√2|² + |u₁ - (v₀-v₁)/√2|²
     = |u₀|² + |u₁|² + |v₀|² + |v₁|² - √2 (Re⟨u₀,v₀⟩ + Re⟨u₀,v₁⟩ + Re⟨u₁,v₀⟩ - Re⟨u₁,v₁⟩)`. -/
lemma tsirelson_pointwise_sos (u₀ u₁ v₀ v₁ : ℂ) :
    cNormSq (u₀ - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ + v₁)) +
    cNormSq (u₁ - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ - v₁)) =
      cNormSq u₀ + cNormSq u₁ + cNormSq v₀ + cNormSq v₁ -
        Real.sqrt 2 * (cInnerRe u₀ v₀ + cInnerRe u₀ v₁ + cInnerRe u₁ v₀ - cInnerRe u₁ v₁) := by
  let invs2 : ℝ := 1 / Real.sqrt 2
  change cNormSq (u₀ - (invs2 : ℂ) * (v₀ + v₁)) + cNormSq (u₁ - (invs2 : ℂ) * (v₀ - v₁)) = _
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : invs2 ^ 2 = (1 / 2 : ℝ) := by
    dsimp [invs2]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hmul : (2 : ℝ) * invs2 = Real.sqrt 2 := by
    dsimp [invs2]
    calc (2 : ℝ) * (1 / Real.sqrt 2)
        = (Real.sqrt 2 ^ 2) / Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      _ = Real.sqrt 2 := by field_simp [hs2]
  unfold cNormSq cInnerRe
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  calc (u₀.re - (invs2 * (v₀.re + v₁.re) - 0 * (v₀.im + v₁.im))) ^ 2 +
        (u₀.im - (invs2 * (v₀.im + v₁.im) + 0 * (v₀.re + v₁.re))) ^ 2 +
        ((u₁.re - (invs2 * (v₀.re - v₁.re) - 0 * (v₀.im - v₁.im))) ^ 2 +
         (u₁.im - (invs2 * (v₀.im - v₁.im) + 0 * (v₀.re - v₁.re))) ^ 2)
      = (u₀.re ^ 2 + u₀.im ^ 2) + (u₁.re ^ 2 + u₁.im ^ 2) +
        (2 * invs2 ^ 2) * ((v₀.re ^ 2 + v₀.im ^ 2) + (v₁.re ^ 2 + v₁.im ^ 2)) -
        (2 * invs2) * (u₀.re * v₀.re + u₀.im * v₀.im + (u₀.re * v₁.re + u₀.im * v₁.im) +
          (u₁.re * v₀.re + u₁.im * v₀.im) - (u₁.re * v₁.re + u₁.im * v₁.im)) := by ring
    _ = (u₀.re ^ 2 + u₀.im ^ 2) + (u₁.re ^ 2 + u₁.im ^ 2) +
        (v₀.re ^ 2 + v₀.im ^ 2) + (v₁.re ^ 2 + v₁.im ^ 2) -
        Real.sqrt 2 * (u₀.re * v₀.re + u₀.im * v₀.im + (u₀.re * v₁.re + u₀.im * v₁.im) +
          (u₁.re * v₀.re + u₁.im * v₀.im) - (u₁.re * v₁.re + u₁.im * v₁.im)) := by
        rw [hsq, hmul]; ring

/-- Vector-level Tsirelson bound on `ℂⁿ`: for any four vectors `u₀, u₁, v₀, v₁ : Fin n → ℂ`
    each having squared norm `‖·‖² = N`, their CHSH correlation satisfies
    `|Re⟨u₀,v₀⟩ + Re⟨u₀,v₁⟩ + Re⟨u₁,v₀⟩ - Re⟨u₁,v₁⟩| ≤ 2 √2 N`. -/
theorem hilbert_tsirelson_vector_bound {n : ℕ}
    (u₀ u₁ v₀ v₁ : Fin n → ℂ) {N : ℝ}
    (hu0 : hNormSq u₀ = N) (hu1 : hNormSq u₁ = N)
    (hv0 : hNormSq v₀ = N) (hv1 : hNormSq v₁ = N) :
    |hInnerRe u₀ v₀ + hInnerRe u₀ v₁ + hInnerRe u₁ v₀ - hInnerRe u₁ v₁| ≤
      2 * Real.sqrt 2 * N := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- Upper bound: E ≤ 2 √2 N via sum of squares of `u₀ - (v₀+v₁)/√2` and `u₁ - (v₀-v₁)/√2`
  have h_upper : hInnerRe u₀ v₀ + hInnerRe u₀ v₁ + hInnerRe u₁ v₀ - hInnerRe u₁ v₁ ≤
      2 * Real.sqrt 2 * N := by
    have hnonneg : 0 ≤ ∑ k : Fin n,
        (cNormSq (u₀ k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k + v₁ k)) +
         cNormSq (u₁ k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k - v₁ k))) :=
      Finset.sum_nonneg (fun k _ => add_nonneg (cNormSq_nonneg _) (cNormSq_nonneg _))
    have hsum_eq : (∑ k : Fin n,
        (cNormSq (u₀ k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k + v₁ k)) +
         cNormSq (u₁ k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k - v₁ k)))) =
        hNormSq u₀ + hNormSq u₁ + hNormSq v₀ + hNormSq v₁ -
        Real.sqrt 2 * (hInnerRe u₀ v₀ + hInnerRe u₀ v₁ + hInnerRe u₁ v₀ - hInnerRe u₁ v₁) := by
      have hpt : ∀ k : Fin n,
          cNormSq (u₀ k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k + v₁ k)) +
          cNormSq (u₁ k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k - v₁ k)) =
          cNormSq (u₀ k) + cNormSq (u₁ k) + cNormSq (v₀ k) + cNormSq (v₁ k) -
          Real.sqrt 2 * (cInnerRe (u₀ k) (v₀ k) + cInnerRe (u₀ k) (v₁ k) +
            cInnerRe (u₁ k) (v₀ k) - cInnerRe (u₁ k) (v₁ k)) :=
        fun k => tsirelson_pointwise_sos (u₀ k) (u₁ k) (v₀ k) (v₁ k)
      unfold hNormSq hInnerRe
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsum_eq, hu0, hu1, hv0, hv1] at hnonneg
    have h4 : N + N + N + N = Real.sqrt 2 * (2 * Real.sqrt 2 * N) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc N + N + N + N = 4 * N := by ring
        _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * N := by rw [h2]; ring
        _ = Real.sqrt 2 * (2 * Real.sqrt 2 * N) := by ring
    nlinarith
  -- Lower bound: -(2 √2 N) ≤ E by applying the exact same identity to `-u₀, -u₁`
  have h_lower : -(2 * Real.sqrt 2 * N) ≤
      hInnerRe u₀ v₀ + hInnerRe u₀ v₁ + hInnerRe u₁ v₀ - hInnerRe u₁ v₁ := by
    have hnonneg : 0 ≤ ∑ k : Fin n,
        (cNormSq ((-u₀ k) - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k + v₁ k)) +
         cNormSq ((-u₁ k) - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k - v₁ k))) :=
      Finset.sum_nonneg (fun k _ => add_nonneg (cNormSq_nonneg _) (cNormSq_nonneg _))
    have hneg_norm0 : (∑ k : Fin n, cNormSq (-u₀ k)) = N := by
      rw [← hu0]; unfold hNormSq; congr 1; ext k; unfold cNormSq; simp
    have hneg_norm1 : (∑ k : Fin n, cNormSq (-u₁ k)) = N := by
      rw [← hu1]; unfold hNormSq; congr 1; ext k; unfold cNormSq; simp
    have hneg_in : ∀ (u v : Fin n → ℂ),
        (∑ k : Fin n, cInnerRe (-u k) (v k)) = -hInnerRe u v := by
      intro u v; unfold hInnerRe
      rw [← Finset.sum_neg_distrib]; congr 1; ext k; unfold cInnerRe; simp; ring
    have hsum_eq : (∑ k : Fin n,
        (cNormSq ((-u₀ k) - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k + v₁ k)) +
         cNormSq ((-u₁ k) - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k - v₁ k)))) =
        4 * N + Real.sqrt 2 *
          (hInnerRe u₀ v₀ + hInnerRe u₀ v₁ + hInnerRe u₁ v₀ - hInnerRe u₁ v₁) := by
      have hpt : ∀ k : Fin n,
          cNormSq (-u₀ k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k + v₁ k)) +
          cNormSq (-u₁ k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₀ k - v₁ k)) =
          cNormSq (-u₀ k) + cNormSq (-u₁ k) + cNormSq (v₀ k) + cNormSq (v₁ k) -
          Real.sqrt 2 * (cInnerRe (-u₀ k) (v₀ k) + cInnerRe (-u₀ k) (v₁ k) +
            cInnerRe (-u₁ k) (v₀ k) - cInnerRe (-u₁ k) (v₁ k)) :=
        fun k => tsirelson_pointwise_sos (-u₀ k) (-u₁ k) (v₀ k) (v₁ k)
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hneg_norm0, hneg_norm1, hneg_in]
      unfold hNormSq at hv0 hv1
      rw [hv0, hv1]
      ring
    rw [hsum_eq] at hnonneg
    have h4 : 4 * N = Real.sqrt 2 * (2 * Real.sqrt 2 * N) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc 4 * N = 2 * (Real.sqrt 2 * Real.sqrt 2) * N := by rw [h2]; ring
        _ = Real.sqrt 2 * (2 * Real.sqrt 2 * N) := by ring
    nlinarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

/-- Predicate stating `T : (Fin n → ℂ) → (Fin n → ℂ)` is a Hermitian norm-preserving involution
    (`Re ⟨x, T y⟩ = Re ⟨T x, y⟩` and `‖T x‖² = ‖x‖²`). -/
structure IsHermitianInvolution {n : ℕ} (T : (Fin n → ℂ) → (Fin n → ℂ)) : Prop where
  symm_re : ∀ x y : Fin n → ℂ, hInnerRe x (T y) = hInnerRe (T x) y
  isometry : ∀ x : Fin n → ℂ, hNormSq (T x) = hNormSq x

/-- Diagonal real-spectrum observable `(diagObs s ψ)_k = s_k * ψ_k` on `ℂⁿ`,
    modeling commuting / jointly diagonalizable observables in their shared eigenbasis. -/
def diagObs {n : ℕ} (s : Fin n → ℝ) (ψ : Fin n → ℂ) : Fin n → ℂ :=
  fun k => (s k : ℂ) * ψ k

/-- **2a. Classical Commuting-Observable CHSH Ceiling on `ℂⁿ` (`≤ 2 ‖ψ‖²`):**
    Within the exact same Hilbert-space inner-product framework as Tsirelson's bound,
    whenever `A₀, A₁, B₀, B₁` are jointly diagonalizable with bounded eigenvalues
    `sA₀, sA₁, sB₀, sB₁ : Fin n → [-1, 1]` (zero operator non-commutativity),
    the quantum CHSH expectation obeys the classical Bell ceiling `|E_CHSH(ψ)| ≤ 2 ‖ψ‖²`
    (hence `≤ 2` for every unit state `‖ψ‖² = 1`, strictly below `2 √2`). -/
theorem hilbert_commuting_diagonal_chsh_bound_two {n : ℕ}
    {sA₀ sA₁ sB₀ sB₁ : Fin n → ℝ}
    (hA0 : ∀ k, |sA₀ k| ≤ 1) (hA1 : ∀ k, |sA₁ k| ≤ 1)
    (hB0 : ∀ k, |sB₀ k| ≤ 1) (hB1 : ∀ k, |sB₁ k| ≤ 1)
    (ψ : Fin n → ℂ) :
    |hInnerRe ψ (diagObs sA₀ (diagObs sB₀ ψ)) +
     hInnerRe ψ (diagObs sA₀ (diagObs sB₁ ψ)) +
     hInnerRe ψ (diagObs sA₁ (diagObs sB₀ ψ)) -
     hInnerRe ψ (diagObs sA₁ (diagObs sB₁ ψ))| ≤ 2 * hNormSq ψ := by
  have hterm : ∀ (sa sb : Fin n → ℝ),
      hInnerRe ψ (diagObs sa (diagObs sb ψ)) = ∑ k : Fin n, (sa k * sb k) * cNormSq (ψ k) := by
    intro sa sb
    unfold hInnerRe diagObs cInnerRe cNormSq
    congr 1; ext k
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hterm, hterm, hterm, hterm]
  have hcombine :
      (∑ k : Fin n, sA₀ k * sB₀ k * cNormSq (ψ k)) +
      (∑ k : Fin n, sA₀ k * sB₁ k * cNormSq (ψ k)) +
      (∑ k : Fin n, sA₁ k * sB₀ k * cNormSq (ψ k)) -
      (∑ k : Fin n, sA₁ k * sB₁ k * cNormSq (ψ k)) =
      ∑ k : Fin n,
        (sA₀ k * sB₀ k + sA₀ k * sB₁ k + sA₁ k * sB₀ k - sA₁ k * sB₁ k) * cNormSq (ψ k) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; ext k; ring
  rw [hcombine]
  calc |∑ k : Fin n,
          (sA₀ k * sB₀ k + sA₀ k * sB₁ k + sA₁ k * sB₀ k - sA₁ k * sB₁ k) * cNormSq (ψ k)|
      ≤ ∑ k : Fin n,
          |(sA₀ k * sB₀ k + sA₀ k * sB₁ k + sA₁ k * sB₀ k - sA₁ k * sB₁ k) * cNormSq (ψ k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n,
          |sA₀ k * sB₀ k + sA₀ k * sB₁ k + sA₁ k * sB₀ k - sA₁ k * sB₁ k| * cNormSq (ψ k) := by
        congr 1; ext k
        rw [abs_mul, abs_of_nonneg (cNormSq_nonneg (ψ k))]
    _ ≤ ∑ k : Fin n, 2 * cNormSq (ψ k) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        exact mul_le_mul_of_nonneg_right
          (bell_chsh_classical_bound (hA0 k) (hA1 k) (hB0 k) (hB1 k))
          (cNormSq_nonneg (ψ k))
    _ = 2 * hNormSq ψ := by
        unfold hNormSq
        rw [← Finset.mul_sum]

/-- 2b. **Tsirelson's Non-Commuting Operator Bound (`ℂⁿ`):**
    For ANY Hermitian involutory observables `A₀, A₁, B₀, B₁` on `ℂⁿ` and ANY normalized
    quantum state `ψ` (`‖ψ‖² = 1`), the quantum CHSH expectation
    `E_CHSH(ψ) = Re⟨ψ, A₀(B₀ ψ)⟩ + Re⟨ψ, A₀(B₁ ψ)⟩ + Re⟨ψ, A₁(B₀ ψ)⟩ - Re⟨ψ, A₁(B₁ ψ)⟩`
    satisfies `|E_CHSH(ψ)| ≤ 2 √2`. -/
theorem hilbert_tsirelson_operator_bound {n : ℕ}
    {A₀ A₁ B₀ B₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    (hA0 : IsHermitianInvolution A₀) (hA1 : IsHermitianInvolution A₁)
    (hB0 : IsHermitianInvolution B₀) (hB1 : IsHermitianInvolution B₁)
    (ψ : Fin n → ℂ) (hψ : hNormSq ψ = 1) :
    |hInnerRe ψ (A₀ (B₀ ψ)) + hInnerRe ψ (A₀ (B₁ ψ)) +
     hInnerRe ψ (A₁ (B₀ ψ)) - hInnerRe ψ (A₁ (B₁ ψ))| ≤ 2 * Real.sqrt 2 := by
  rw [hA0.symm_re ψ (B₀ ψ), hA0.symm_re ψ (B₁ ψ),
      hA1.symm_re ψ (B₀ ψ), hA1.symm_re ψ (B₁ ψ)]
  have hb := hilbert_tsirelson_vector_bound (A₀ ψ) (A₁ ψ) (B₀ ψ) (B₁ ψ)
    (by rw [hA0.isometry, hψ]) (by rw [hA1.isometry, hψ])
    (by rw [hB0.isometry, hψ]) (by rw [hB1.isometry, hψ])
  simpa using hb

/-! ### Explicit Pauli Matrices on `ℂ²` and Tensor Product `ℂ² ⊗ ℂ² ≅ Fin 4 → ℂ` -/

/-- Qubit Pauli-Z observable `σ_Z (z₀, z₁) = (z₀, -z₁)`. -/
def pauliZ (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![ψ 0, -ψ 1]

/-- Qubit Pauli-X observable `σ_X (z₀, z₁) = (z₁, z₀)`. -/
def pauliX (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![ψ 1, ψ 0]

/-- Exact Pauli involutivity and anticommutation `σ_X(σ_Z ψ) + σ_Z(σ_X ψ) = 0` on `ℂ²`. -/
theorem pauli_involutive_and_anticommute (ψ : Fin 2 → ℂ) (i : Fin 2) :
    pauliZ (pauliZ ψ) i = ψ i ∧
    pauliX (pauliX ψ) i = ψ i ∧
    pauliX (pauliZ ψ) i + pauliZ (pauliX ψ) i = 0 := by
  fin_cases i <;> simp [pauliZ, pauliX]

/-- Diagonal Hadamard-like Pauli observables `B₊ = (σ_Z + σ_X)/√2` and `B₋ = (σ_Z - σ_X)/√2`. -/
noncomputable def pauliDiagPlus (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  ![c * (ψ 0 + ψ 1), c * (ψ 0 - ψ 1)]

noncomputable def pauliDiagMinus (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  ![c * (ψ 0 - ψ 1), c * (-ψ 0 - ψ 1)]

/-- Lift a single-qubit operator `A` on Alice (`ℂ² ⊗ I`) to `ℂ² ⊗ ℂ² ≅ Fin 4 → ℂ`
    under basis indexing `(0,0)↦0, (0,1)↦1, (1,0)↦2, (1,1)↦3`. -/
def liftAlice (A : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (Ψ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  let b0 := A ![Ψ 0, Ψ 2]
  let b1 := A ![Ψ 1, Ψ 3]
  ![b0 0, b1 0, b0 1, b1 1]

/-- Lift a single-qubit operator `B` on Bob (`I ⊗ ℂ²`) to `ℂ² ⊗ ℂ² ≅ Fin 4 → ℂ`. -/
def liftBob (B : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (Ψ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  let a0 := B ![Ψ 0, Ψ 1]
  let a1 := B ![Ψ 2, Ψ 3]
  ![a0 0, a0 1, a1 0, a1 1]

/-- Exact tensor-product commutativity `(A ⊗ I)(I ⊗ B) = (I ⊗ B)(A ⊗ I)` for Pauli observables. -/
theorem alice_bob_pauli_commute (Ψ : Fin 4 → ℂ) (k : Fin 4) :
    liftAlice pauliZ (liftBob pauliDiagPlus Ψ) k = liftBob pauliDiagPlus (liftAlice pauliZ Ψ) k ∧
    liftAlice pauliX (liftBob pauliDiagMinus Ψ) k = liftBob pauliDiagMinus (liftAlice pauliX Ψ) k := by
  fin_cases k <;> simp [liftAlice, liftBob, pauliZ, pauliX, pauliDiagPlus, pauliDiagMinus] <;> ring

/-- Normalized maximally entangled Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` in `ℂ² ⊗ ℂ²`. -/
noncomputable def bellPhiPlus : Fin 4 → ℂ :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  ![c, 0, 0, c]

/-- 3. **Exact Bell-State Normalization & Tsirelson `2 √2` Saturation on `ℂ² ⊗ ℂ²`:**
    `‖Φ⁺‖² = 1` and the bipartite Pauli observables `A₀ = σ_Z ⊗ I`, `A₁ = σ_X ⊗ I`,
    `B₀ = I ⊗ (σ_Z+σ_X)/√2`, `B₁ = I ⊗ (σ_Z-σ_X)/√2` achieve `E_CHSH(|Φ⁺⟩) = 2 √2`. -/
theorem bell_phiPlus_saturates_tsirelson :
    hNormSq bellPhiPlus = 1 ∧
    (let A₀ := liftAlice pauliZ
     let A₁ := liftAlice pauliX
     let B₀ := liftBob pauliDiagPlus
     let B₁ := liftBob pauliDiagMinus
     hInnerRe bellPhiPlus (A₀ (B₀ bellPhiPlus)) +
     hInnerRe bellPhiPlus (A₀ (B₁ bellPhiPlus)) +
     hInnerRe bellPhiPlus (A₁ (B₀ bellPhiPlus)) -
     hInnerRe bellPhiPlus (A₁ (B₁ bellPhiPlus)) = 2 * Real.sqrt 2) := by
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · unfold hNormSq bellPhiPlus cNormSq
    simp [Fin.sum_univ_four]
    ring_nf
    rw [h2sq]
    norm_num
  · dsimp only
    unfold hInnerRe bellPhiPlus liftAlice liftBob pauliZ pauliX pauliDiagPlus pauliDiagMinus cInnerRe
    simp [Fin.sum_univ_four]
    have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [h2sq]
    ring_nf
    rw [hcube]
    ring

/-! ### Genuine Bipartite `U(2)` Subsystem Marginal No-Signaling Theorem -/

/-- A `2 × 2` complex matrix `U : Fin 2 → Fin 2 → ℂ` is unitary (`U† U = I₂`, i.e., its columns
    form an orthonormal measurement basis `{|u₀⟩, |u₁⟩}` on subsystem `B`). -/
structure IsUnitary2x2 (U : Fin 2 → Fin 2 → ℂ) : Prop where
  row0_norm : cNormSq (U 0 0) + cNormSq (U 0 1) = 1
  row1_norm : cNormSq (U 1 0) + cNormSq (U 1 1) = 1
  rows_orth_re : U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0

/-- Post-selected probability `P(a, b | U) = |⟨a, u_b | Ψ⟩|²` of observing signal outcome `a`
    on subsystem `A` and idler outcome `b` in basis `U` on subsystem `B`. -/
def bipartiteOutcomeProb (Ψ : Fin 2 → Fin 2 → ℂ) (U : Fin 2 → Fin 2 → ℂ) (a b : Fin 2) : ℝ :=
  cNormSq (star (U 0 b) * Ψ a 0 + star (U 1 b) * Ψ a 1)

/-- 4. **Bipartite Quantum-Eraser Unconditional Marginal No-Signaling Theorem (`ℂ²_A ⊗ ℂ²_B`):**
    For ANY bipartite pure state `Ψ : Fin 2 → Fin 2 → ℂ` and ANY unitary measurement basis
    `U ∈ U(2)` chosen on subsystem `B` (idler/eraser), the **unconditional** marginal probability
    on subsystem `A` (signal), `P_A(a | U) = P(a, 0 | U) + P(a, 1 | U)` (summing over unobserved
    idler outcomes `b ∈ {0, 1}`), equals `|Ψ(a, 0)|² + |Ψ(a, 1)|² = (ρ_A)_{aa}`, strictly
    independent of the distant basis choice `U`. (Whereas each individual post-selected coincidence
    sub-ensemble `bipartiteOutcomeProb Ψ U a b` CAN exhibit interference fringes once `b` is
    communicated classically, their unconditional sum cannot transmit signals.) -/
theorem bipartite_unitary_marginal_no_signaling
    (Ψ : Fin 2 → Fin 2 → ℂ) {U : Fin 2 → Fin 2 → ℂ} (hU : IsUnitary2x2 U) (a : Fin 2) :
    bipartiteOutcomeProb Ψ U a 0 + bipartiteOutcomeProb Ψ U a 1 =
      cNormSq (Ψ a 0) + cNormSq (Ψ a 1) := by
  have horth_re : (U 0 0).re * (U 1 0).re + (U 0 0).im * (U 1 0).im +
      ((U 0 1).re * (U 1 1).re + (U 0 1).im * (U 1 1).im) = 0 := by
    have h := congr_arg Complex.re hU.rows_orth_re
    simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
    linarith
  have horth_im : (U 0 0).im * (U 1 0).re - (U 0 0).re * (U 1 0).im +
      ((U 0 1).im * (U 1 1).re - (U 0 1).re * (U 1 1).im) = 0 := by
    have h := congr_arg Complex.im hU.rows_orth_re
    simp [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
    linarith
  have hr0 := hU.row0_norm
  have hr1 := hU.row1_norm
  unfold cNormSq at hr0 hr1
  unfold bipartiteOutcomeProb cNormSq
  simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  calc (((U 0 0).re * (Ψ a 0).re - -(U 0 0).im * (Ψ a 0).im +
         ((U 1 0).re * (Ψ a 1).re - -(U 1 0).im * (Ψ a 1).im)) ^ 2 +
        ((U 0 0).re * (Ψ a 0).im + -(U 0 0).im * (Ψ a 0).re +
         ((U 1 0).re * (Ψ a 1).im + -(U 1 0).im * (Ψ a 1).re)) ^ 2) +
       (((U 0 1).re * (Ψ a 0).re - -(U 0 1).im * (Ψ a 0).im +
         ((U 1 1).re * (Ψ a 1).re - -(U 1 1).im * (Ψ a 1).im)) ^ 2 +
        ((U 0 1).re * (Ψ a 0).im + -(U 0 1).im * (Ψ a 0).re +
         ((U 1 1).re * (Ψ a 1).im + -(U 1 1).im * (Ψ a 1).re)) ^ 2)
      = ((U 0 0).re ^ 2 + (U 0 0).im ^ 2 + ((U 0 1).re ^ 2 + (U 0 1).im ^ 2)) *
          ((Ψ a 0).re ^ 2 + (Ψ a 0).im ^ 2) +
        ((U 1 0).re ^ 2 + (U 1 0).im ^ 2 + ((U 1 1).re ^ 2 + (U 1 1).im ^ 2)) *
          ((Ψ a 1).re ^ 2 + (Ψ a 1).im ^ 2) +
        2 * ((U 0 0).re * (U 1 0).re + (U 0 0).im * (U 1 0).im +
             ((U 0 1).re * (U 1 1).re + (U 0 1).im * (U 1 1).im)) *
          ((Ψ a 0).re * (Ψ a 1).re + (Ψ a 0).im * (Ψ a 1).im) -
        2 * ((U 0 0).im * (U 1 0).re - (U 0 0).re * (U 1 0).im +
             ((U 0 1).im * (U 1 1).re - (U 0 1).re * (U 1 1).im)) *
          ((Ψ a 0).re * (Ψ a 1).im - (Ψ a 0).im * (Ψ a 1).re) := by ring
    _ = 1 * ((Ψ a 0).re ^ 2 + (Ψ a 0).im ^ 2) +
        1 * ((Ψ a 1).re ^ 2 + (Ψ a 1).im ^ 2) +
        2 * 0 * ((Ψ a 0).re * (Ψ a 1).re + (Ψ a 0).im * (Ψ a 1).im) -
        2 * 0 * ((Ψ a 0).re * (Ψ a 1).im - (Ψ a 0).im * (Ψ a 1).re) := by
        rw [hr0, hr1, horth_re, horth_im]
    _ = (Ψ a 0).re ^ 2 + (Ψ a 0).im ^ 2 + ((Ψ a 1).re ^ 2 + (Ψ a 1).im ^ 2) := by ring

/-! ### General Arbitrary-Dimension `ℂ^m ⊗ ℂ^d` Unitary No-Signaling & Reduced Purity Law -/

/-- A `d × d` complex matrix `U : Fin d → Fin d → ℂ` satisfies `U U† = I_d`
    (its rows form an orthonormal system, equivalent to column completeness `∑_b U_{kb} conj(U_{jb}) = δ_{kj}`). -/
def IsUnitaryDim {d : ℕ} (U : Fin d → Fin d → ℂ) : Prop :=
  ∀ k j : Fin d, (∑ b : Fin d, U k b * star (U j b)) = if k = j then (1 : ℂ) else 0

/-- Joint outcome probability `P(a, b | U) = |∑_{k : Fin d} conj(U_{k,b}) Ψ_{a,k}|²` in `ℂ^m ⊗ ℂ^d`. -/
def generalBipartiteProb {m d : ℕ} (Ψ : Fin m → Fin d → ℂ) (U : Fin d → Fin d → ℂ)
    (a : Fin m) (b : Fin d) : ℝ :=
  cNormSq (∑ k : Fin d, star (U k b) * Ψ a k)

private theorem cNormSq_eq_mul_conj_re (z : ℂ) :
    cNormSq z = (z * star z).re := by
  unfold cNormSq
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, sq]

/-- 5. **Arbitrary-Dimension `ℂ^m ⊗ ℂ^d` Unitary Marginal No-Signaling Theorem (`∀ m d : ℕ`):**
    Upgrades `2 × 2` no-signaling to ANY finite-dimensional bipartite Hilbert space `ℂ^m_A ⊗ ℂ^d_B`:
    for ANY pure state `Ψ : Fin m → Fin d → ℂ` and ANY `d × d` unitary basis `U ∈ U(d)` applied
    remotely to the `d`-dimensional ancilla/environment `B`, summing over all `d` ancilla outcomes
    recovers `∑_{k : Fin d} |Ψ(a, k)|² = (ρ_A)_{aa}`, strictly independent of `U`! -/
theorem general_bipartite_unitary_marginal_no_signaling {m d : ℕ}
    (Ψ : Fin m → Fin d → ℂ) {U : Fin d → Fin d → ℂ} (hU : IsUnitaryDim U) (a : Fin m) :
    (∑ b : Fin d, generalBipartiteProb Ψ U a b) = ∑ k : Fin d, cNormSq (Ψ a k) := by
  unfold generalBipartiteProb
  simp_rw [cNormSq_eq_mul_conj_re]
  rw [← Complex.re_sum, ← Complex.re_sum]
  congr 1
  have hexpand : ∀ b : Fin d,
      (∑ k : Fin d, star (U k b) * Ψ a k) * star (∑ j : Fin d, star (U j b) * Ψ a j) =
      ∑ k : Fin d, ∑ j : Fin d, (Ψ a k * star (Ψ a j)) * (U j b * star (U k b)) := by
    intro b
    rw [star_sum, Finset.sum_mul]
    congr 1
    ext k
    rw [Finset.mul_sum]
    congr 1
    ext j
    simp [mul_left_comm, mul_comm]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  congr 1
  ext k
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin d,
      (∑ x : Fin d, Ψ a k * star (Ψ a j) * (U j x * star (U k x))) =
      (Ψ a k * star (Ψ a j)) * (∑ x : Fin d, U j x * star (U k x)) := by
    intro j
    rw [Finset.mul_sum]
  have hU' : ∀ j : Fin d,
      (∑ x : Fin d, U j x * star (U k x)) = if j = k then (1 : ℂ) else 0 :=
    fun j => hU j k
  simp_rw [hinner, hU']
  simp [mul_ite]

/-- Reduced density matrix entry `(ρ_A)_{a, a'} = ∑_{k : Fin d} Ψ(a, k) conj(Ψ(a', k))` on `ℂ^m`
    after tracing out an arbitrary `d`-dimensional environment `ℂ^d`. -/
def reducedDensityA {m d : ℕ} (Ψ : Fin m → Fin d → ℂ) (a a' : Fin m) : ℂ :=
  ∑ k : Fin d, Ψ a k * star (Ψ a' k)

/-- Hilbert–Schmidt purity `Tr(ρ_A²) = ∑_{a, a' : Fin m} |(ρ_A)_{a, a'}|²` of subsystem `A`. -/
def reducedPurityA {m d : ℕ} (Ψ : Fin m → Fin d → ℂ) : ℝ :=
  ∑ a : Fin m, ∑ a' : Fin m, cNormSq (reducedDensityA Ψ a a')

/-- 6. **Two-Slit Bipartite Purity–Distinguishability–Coherence Law (`ℂ²_A ⊗ ℂ^d_B`):**
    For a two-path signal `ℂ²_A` coupled to an arbitrary `d`-dimensional detector environment `ℂ^d_B`
    with normalized joint state `p₀ + p₁ = 1` (`p_a = (ρ_A)_{aa}`):
    `Tr(ρ_A²) = 1/2 + 1/2 * ((p₀ - p₁)² + 4 * |(ρ_A)_{0,1}|²)`,
    proving directly in `ℂ² ⊗ ℂ^d` that total state purity `Tr(ρ_A²)` splits into path distinguishability
    `D² = (p₀ - p₁)²` plus off-diagonal quantum fringe coherence `V² = 4 |(ρ_A)_{0,1}|²`! -/
theorem twoSlit_reduced_purity_decomposition {d : ℕ}
    (Ψ : Fin 2 → Fin d → ℂ)
    (hnorm : (reducedDensityA Ψ 0 0).re + (reducedDensityA Ψ 1 1).re = 1) :
    reducedPurityA Ψ =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) *
        (((reducedDensityA Ψ 0 0).re - (reducedDensityA Ψ 1 1).re) ^ 2 +
          4 * cNormSq (reducedDensityA Ψ 0 1)) := by
  have hdiag_im : ∀ a : Fin 2, (reducedDensityA Ψ a a).im = 0 := by
    intro a
    unfold reducedDensityA
    rw [Complex.im_sum]
    apply Finset.sum_eq_zero
    intro k _
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hher : reducedDensityA Ψ 1 0 = star (reducedDensityA Ψ 0 1) := by
    unfold reducedDensityA
    rw [star_sum]
    congr 1
    ext k
    simp [mul_comm]
  have hnorm_conj : cNormSq (star (reducedDensityA Ψ 0 1)) = cNormSq (reducedDensityA Ψ 0 1) := by
    unfold cNormSq
    simp [Complex.conj_re, Complex.conj_im]
  unfold reducedPurityA
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hher, hnorm_conj]
  have hc0 : cNormSq (reducedDensityA Ψ 0 0) = (reducedDensityA Ψ 0 0).re ^ 2 := by
    unfold cNormSq; rw [hdiag_im 0]; ring
  have hc1 : cNormSq (reducedDensityA Ψ 1 1) = (reducedDensityA Ψ 1 1).re ^ 2 := by
    unfold cNormSq; rw [hdiag_im 1]; ring
  rw [hc0, hc1]
  have hp1 : (reducedDensityA Ψ 1 1).re = 1 - (reducedDensityA Ψ 0 0).re := by linarith
  rw [hp1]
  ring

end DoubleSlitPhase
