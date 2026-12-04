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

/-! ### Universal `N`-Slit Schmidt-Minor Entanglement Deficit, Dürr Duality (`iff`), & Clifford–Wehner Bounds -/

/-- Marginal slit probability `p_a = ∑_{k : Fin d} |Ψ(a, k)|²` for an `N`-slit state in `ℂ^N_A ⊗ ℂ^d_B`. -/
def slitProb {N d : ℕ} (Ψ : Fin N → Fin d → ℂ) (a : Fin N) : ℝ :=
  ∑ k : Fin d, cNormSq (Ψ a k)

/-- Dürr (2001) normalized `N`-slit path predictability `D_N²(Ψ) = (N / (N - 1)) ∑_a (p_a - 1/N)²`. -/
noncomputable def durrPredictabilitySq {N d : ℕ} (Ψ : Fin N → Fin d → ℂ) : ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) * ∑ a : Fin N, (slitProb Ψ a - 1 / (N : ℝ)) ^ 2

/-- Dürr (2001) normalized `N`-slit `L²` quantum fringe coherence `V_N²(Ψ) = (N / (N - 1)) ∑_{a ≠ a'} |(ρ_A)_{a,a'}|²`. -/
noncomputable def durrCoherenceSq {N d : ℕ} (Ψ : Fin N → Fin d → ℂ) : ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) *
    ∑ a : Fin N, ∑ a' : Fin N, if a = a' then (0 : ℝ) else cNormSq (reducedDensityA Ψ a a')

/-- Total squared `2 × 2` Schmidt-minor entanglement deficit (`I`-concurrence) across `ℂ^N_A ⊗ ℂ^d_B`:
    `E_{N,d}(Ψ) = (1/2) ∑_{a, a' : Fin N} ∑_{k, j : Fin d} |Ψ(a,k) Ψ(a',j) - Ψ(a,j) Ψ(a',k)|²`. -/
noncomputable def schmidtMinorDeficit {N d : ℕ} (Ψ : Fin N → Fin d → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin N, ∑ a' : Fin N, ∑ k : Fin d, ∑ j : Fin d,
    cNormSq (Ψ a k * Ψ a' j - Ψ a j * Ψ a' k)

private theorem cNormSq_eq_zero_iff (z : ℂ) : cNormSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold cNormSq at h
    have hr : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hi : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact Complex.ext hr hi
  · intro hz; subst hz; unfold cNormSq; simp

private theorem pairwise_schmidt_lagrange {d : ℕ} (u v : Fin d → ℂ) :
    (∑ k : Fin d, cNormSq (u k)) * (∑ j : Fin d, cNormSq (v j)) -
      cNormSq (∑ k : Fin d, u k * star (v k)) =
    (1 / 2 : ℝ) * ∑ k : Fin d, ∑ j : Fin d, cNormSq (u k * v j - u j * v k) := by
  have hterm1 : (∑ k : Fin d, cNormSq (u k)) * (∑ j : Fin d, cNormSq (v j)) =
      ∑ k : Fin d, ∑ j : Fin d, cNormSq (u k) * cNormSq (v j) := by
    rw [Finset.sum_mul]
    congr 1; ext k; rw [Finset.mul_sum]
  have hterm2 : cNormSq (∑ k : Fin d, u k * star (v k)) =
      ∑ k : Fin d, ∑ j : Fin d, ((u k * star (v k)) * star (u j * star (v j))).re := by
    rw [cNormSq_eq_mul_conj_re, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    congr 1; ext k; rw [Complex.re_sum]
  have hsymm : (∑ k : Fin d, ∑ j : Fin d, cNormSq (u j) * cNormSq (v k)) =
      ∑ k : Fin d, ∑ j : Fin d, cNormSq (u k) * cNormSq (v j) := by
    rw [Finset.sum_comm]
  have hpt : ∀ k j : Fin d,
      cNormSq (u k * v j - u j * v k) =
      cNormSq (u k) * cNormSq (v j) + cNormSq (u j) * cNormSq (v k) -
        2 * ((u k * star (v k)) * star (u j * star (v j))).re := by
    intro k j
    unfold cNormSq
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, sq]
    ring
  have h2sum : (∑ k : Fin d, ∑ j : Fin d, 2 * ((u k * star (v k)) * star (u j * star (v j))).re) =
      2 * ∑ k : Fin d, ∑ j : Fin d, ((u k * star (v k)) * star (u j * star (v j))).re := by
    rw [Finset.mul_sum]; congr 1; ext k; rw [Finset.mul_sum]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsymm, h2sum]
  rw [hterm1, hterm2]
  ring

/-- 7. **Universal `N`-Slit Dürr Complementarity, Exact Schmidt-Minor Deficit & Separability `iff` (`∀ N d : ℕ`):**
    For ANY `N`-slit interferometer (`2 ≤ N`) coupled to ANY `d`-dimensional environment `ℂ^d_B`
    with normalized state `∑_{a : Fin N} p_a = 1`:
    1. Exact purity–entanglement conservation: `1 - Tr(ρ_A²) = schmidtMinorDeficit Ψ ≥ 0`.
    2. Exact `N`-slit Dürr identity: `D_N²(Ψ) + V_N²(Ψ) = (N * Tr(ρ_A²) - 1) / (N - 1) ≤ 1`.
    3. **Exact Separability Saturation (`iff`):** `D_N²(Ψ) + V_N²(Ψ) = 1` holds **if and only if**
       every `2 × 2` Schmidt minor vanishes (`∀ a a' k j, Ψ(a,k)*Ψ(a',j) = Ψ(a,j)*Ψ(a',k)`). -/
theorem nSlit_schmidt_deficit_and_durr_duality_iff {N d : ℕ} (hN : 2 ≤ N)
    (Ψ : Fin N → Fin d → ℂ) (hnorm : (∑ a : Fin N, slitProb Ψ a) = 1) :
    (1 - reducedPurityA Ψ = schmidtMinorDeficit Ψ) ∧
    (durrPredictabilitySq Ψ + durrCoherenceSq Ψ =
      ((N : ℝ) * reducedPurityA Ψ - 1) / ((N : ℝ) - 1)) ∧
    (durrPredictabilitySq Ψ + durrCoherenceSq Ψ ≤ 1) ∧
    (durrPredictabilitySq Ψ + durrCoherenceSq Ψ = 1 ↔
      ∀ (a a' : Fin N) (k j : Fin d), Ψ a k * Ψ a' j = Ψ a j * Ψ a' k) := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hNm1_pos
  -- Step 1: 1 - Tr(ρ_A²) = schmidtMinorDeficit Ψ
  have hpurity_def : 1 - reducedPurityA Ψ = schmidtMinorDeficit Ψ := by
    have h1 : (1 : ℝ) = ∑ a : Fin N, ∑ a' : Fin N, slitProb Ψ a * slitProb Ψ a' := by
      calc (1 : ℝ) = (∑ a : Fin N, slitProb Ψ a) * (∑ a' : Fin N, slitProb Ψ a') := by
            rw [hnorm]; ring
        _ = ∑ a : Fin N, ∑ a' : Fin N, slitProb Ψ a * slitProb Ψ a' := by
            rw [Finset.sum_mul]; congr 1; ext a; rw [Finset.mul_sum]
    have hsub : (∑ a : Fin N, ∑ a' : Fin N, slitProb Ψ a * slitProb Ψ a') -
        reducedPurityA Ψ = schmidtMinorDeficit Ψ := by
      unfold reducedPurityA schmidtMinorDeficit
      rw [Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; ext a; congr 1; ext a'
      simp_rw [← Finset.mul_sum]
      exact pairwise_schmidt_lagrange (Ψ a) (Ψ a')
    linarith [h1, hsub]
  -- Step 2: Diagonal of reducedDensityA equals slitProb
  have hdiag_norm : ∀ a : Fin N, cNormSq (reducedDensityA Ψ a a) = (slitProb Ψ a) ^ 2 := by
    intro a
    have him : (reducedDensityA Ψ a a).im = 0 := by
      unfold reducedDensityA
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero; intro k _
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have hre : (reducedDensityA Ψ a a).re = slitProb Ψ a := by
      unfold reducedDensityA slitProb cNormSq
      rw [Complex.re_sum]
      congr 1; ext k
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, sq]
    unfold cNormSq
    rw [him, hre]; ring
  -- Step 3: D_N² + V_N² = (N * Tr(ρ_A²) - 1) / (N - 1)
  have hdurr_eq : durrPredictabilitySq Ψ + durrCoherenceSq Ψ =
      ((N : ℝ) * reducedPurityA Ψ - 1) / ((N : ℝ) - 1) := by
    unfold durrPredictabilitySq durrCoherenceSq reducedPurityA
    have hpred : (∑ a : Fin N, (slitProb Ψ a - 1 / (N : ℝ)) ^ 2) =
        (∑ a : Fin N, (slitProb Ψ a) ^ 2) - 1 / (N : ℝ) := by
      have hexp : ∀ a : Fin N,
          (slitProb Ψ a - 1 / (N : ℝ)) ^ 2 =
          (slitProb Ψ a) ^ 2 - (2 / (N : ℝ)) * slitProb Ψ a + (1 / (N : ℝ)) ^ 2 := by
        intro a; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hnorm]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      field_simp [hN_ne]
      ring
    have hcoh : (∑ a : Fin N, ∑ a' : Fin N,
          if a = a' then (0 : ℝ) else cNormSq (reducedDensityA Ψ a a')) =
        (∑ a : Fin N, ∑ a' : Fin N, cNormSq (reducedDensityA Ψ a a')) -
          ∑ a : Fin N, (slitProb Ψ a) ^ 2 := by
      have hsplit : ∀ a : Fin N,
          (∑ a' : Fin N, cNormSq (reducedDensityA Ψ a a')) =
          (slitProb Ψ a) ^ 2 +
            ∑ a' : Fin N, if a = a' then (0 : ℝ) else cNormSq (reducedDensityA Ψ a a') := by
        intro a
        have hpt : ∀ a' : Fin N,
            cNormSq (reducedDensityA Ψ a a') =
            (if a = a' then cNormSq (reducedDensityA Ψ a a') else 0) +
            (if a = a' then (0 : ℝ) else cNormSq (reducedDensityA Ψ a a')) := by
          intro a'; split_ifs <;> ring
        conv_lhs => arg 2; ext a'; rw [hpt a']
        rw [Finset.sum_add_distrib]
        simp [hdiag_norm a]
      have hsum_split : (∑ a : Fin N, ∑ a' : Fin N, cNormSq (reducedDensityA Ψ a a')) =
          (∑ a : Fin N, (slitProb Ψ a) ^ 2) +
          ∑ a : Fin N, ∑ a' : Fin N,
            if a = a' then (0 : ℝ) else cNormSq (reducedDensityA Ψ a a') := by
        simp_rw [hsplit, Finset.sum_add_distrib]
      linarith
    rw [hpred, hcoh]
    field_simp [hN_ne, hNm1_ne]
    ring
  -- Step 4: Nonnegativity of schmidtMinorDeficit & inequality ≤ 1 + iff saturation
  have hdef_nonneg : 0 ≤ schmidtMinorDeficit Ψ := by
    unfold schmidtMinorDeficit
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun a' _ =>
      Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun j _ => cNormSq_nonneg _))))
  have hgap : 1 - (durrPredictabilitySq Ψ + durrCoherenceSq Ψ) =
      ((N : ℝ) / ((N : ℝ) - 1)) * schmidtMinorDeficit Ψ := by
    rw [hdurr_eq, ← hpurity_def]
    field_simp [hNm1_ne]
    ring
  have hle1 : durrPredictabilitySq Ψ + durrCoherenceSq Ψ ≤ 1 := by
    have hprod_nonneg : 0 ≤ ((N : ℝ) / ((N : ℝ) - 1)) * schmidtMinorDeficit Ψ :=
      mul_nonneg (div_nonneg (le_of_lt hN_pos) (le_of_lt hNm1_pos)) hdef_nonneg
    linarith [hgap]
  refine ⟨hpurity_def, hdurr_eq, hle1, ?_⟩
  have hfac_ne : ((N : ℝ) / ((N : ℝ) - 1)) * (1 / 2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro hsat
    have hdef_zero : schmidtMinorDeficit Ψ = 0 := by
      have h0 : ((N : ℝ) / ((N : ℝ) - 1)) * schmidtMinorDeficit Ψ = 0 := by linarith [hgap, hsat]
      exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero hN_ne hNm1_ne)
    unfold schmidtMinorDeficit at hdef_zero
    have hsum0 : (∑ a : Fin N, ∑ a' : Fin N, ∑ k : Fin d, ∑ j : Fin d,
        cNormSq (Ψ a k * Ψ a' j - Ψ a j * Ψ a' k)) = 0 :=
      (mul_eq_zero.mp hdef_zero).resolve_left (by norm_num)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun a' _ =>
      Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun j _ => cNormSq_nonneg _))))] at hsum0
    intro a a' k j
    have ha := hsum0 a (Finset.mem_univ a)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun a' _ =>
      Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun j _ => cNormSq_nonneg _)))] at ha
    have ha' := ha a' (Finset.mem_univ a')
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      Finset.sum_nonneg (fun j _ => cNormSq_nonneg _))] at ha'
    have hk := ha' k (Finset.mem_univ k)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => cNormSq_nonneg _)] at hk
    have hj := hk j (Finset.mem_univ j)
    exact sub_eq_zero.mp ((cNormSq_eq_zero_iff _).mp hj)
  · intro hsep
    have hdef_zero : schmidtMinorDeficit Ψ = 0 := by
      unfold schmidtMinorDeficit
      have hpt : ∀ (a a' : Fin N) (k j : Fin d),
          cNormSq (Ψ a k * Ψ a' j - Ψ a j * Ψ a' k) = 0 := by
        intro a a' k j
        rw [sub_eq_zero.mpr (hsep a a' k j)]
        exact (cNormSq_eq_zero_iff 0).mpr rfl
      simp [hpt]
    linarith [hgap, show ((N : ℝ) / ((N : ℝ) - 1)) * schmidtMinorDeficit Ψ = 0 by
      rw [hdef_zero, mul_zero]]

/-- Helper: Clifford anticommutation `A r (A s ψ) + A s (A r ψ) = 0` of Hermitian operators
    implies exact real-inner-product orthogonality `Re ⟨A r ψ, A s ψ⟩ = 0` on every state `ψ`. -/
theorem anticommuting_hermitian_orthog {n : ℕ}
    {T S : (Fin n → ℂ) → (Fin n → ℂ)}
    (hT : IsHermitianInvolution T) (hS : IsHermitianInvolution S)
    (hanti : ∀ x : Fin n → ℂ, ∀ k : Fin n, T (S x) k + S (T x) k = 0)
    (ψ : Fin n → ℂ) :
    hInnerRe (T ψ) (S ψ) = 0 := by
  have h1 : hInnerRe (T ψ) (S ψ) = hInnerRe ψ (T (S ψ)) := (hT.symm_re ψ (S ψ)).symm
  have hsymm : hInnerRe (T ψ) (S ψ) = hInnerRe (S ψ) (T ψ) := by
    unfold hInnerRe cInnerRe; congr 1; ext k; ring
  have h2 : hInnerRe (T ψ) (S ψ) = hInnerRe ψ (S (T ψ)) := by
    rw [hsymm]; exact (hS.symm_re ψ (T ψ)).symm
  have hsum : hInnerRe ψ (T (S ψ)) + hInnerRe ψ (S (T ψ)) = 0 := by
    unfold hInnerRe cInnerRe
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro k _
    have hk := hanti ψ k
    have hre : (T (S ψ) k + S (T ψ) k).re = 0 := by rw [hk]; simp
    have him : (T (S ψ) k + S (T ψ) k).im = 0 := by rw [hk]; simp
    simp [Complex.add_re, Complex.add_im] at hre him
    calc (ψ k).re * (T (S ψ) k).re + (ψ k).im * (T (S ψ) k).im +
          ((ψ k).re * (S (T ψ) k).re + (ψ k).im * (S (T ψ) k).im)
        = (ψ k).re * ((T (S ψ) k).re + (S (T ψ) k).re) +
          (ψ k).im * ((T (S ψ) k).im + (S (T ψ) k).im) := by ring
      _ = 0 := by rw [hre, him]; ring
  linarith

/-- 8. **Clifford–Wehner Arbitrary-`m` Anticommuting Observable Hypersphere Theorem (`∀ m n : ℕ`):**
    For ANY `m : ℕ` pairwise anticommuting Hermitian involutions `A_0, ..., A_{m-1}` on `ℂ^n`
    (`A_r² = I` via `‖A_r ψ‖² = ‖ψ‖²` and `A_r A_s + A_s A_r = 0` for `r ≠ s`) and ANY `ψ ∈ ℂ^n`:
    1. **Quadratic Hypersphere Uncertainty Bound:** `∑_{r : Fin m} (Re ⟨ψ, A_r ψ⟩)² ≤ ‖ψ‖⁴`
       (so for unit states `‖ψ‖² = 1`, the expectation vector `(⟨A_0⟩, ..., ⟨A_{m-1}⟩)` is trapped inside
       the Euclidean unit ball `B^m`, in sharp contrast to `m` commuting involutions reaching `∑ ⟨A_r⟩² = m`!).
    2. **Weighted Clifford Bell / Uncertainty Ceiling:** For any real weights `c : Fin m → ℝ`,
       `|∑_{r : Fin m} c_r Re ⟨ψ, A_r ψ⟩| ≤ √(∑_{r : Fin m} c_r²) * ‖ψ‖²` (`≤ √m` for `c_r = ±1`). -/
theorem clifford_wehner_anticommuting_hypersphere_bound {m n : ℕ}
    (A : Fin m → (Fin n → ℂ) → (Fin n → ℂ))
    (hInv : ∀ r : Fin m, IsHermitianInvolution (A r))
    (hAnti : ∀ r s : Fin m, r ≠ s → ∀ x : Fin n → ℂ, ∀ k : Fin n,
      A r (A s x) k + A s (A r x) k = 0)
    (ψ : Fin n → ℂ) :
    (∑ r : Fin m, (hInnerRe ψ (A r ψ)) ^ 2 ≤ (hNormSq ψ) ^ 2) ∧
    (∀ c : Fin m → ℝ,
      |∑ r : Fin m, c r * hInnerRe ψ (A r ψ)| ≤
        Real.sqrt (∑ r : Fin m, (c r) ^ 2) * hNormSq ψ) := by
  have horth : ∀ r s : Fin m, r ≠ s → hInnerRe (A r ψ) (A s ψ) = 0 :=
    fun r s hrs => anticommuting_hermitian_orthog (hInv r) (hInv s) (hAnti r s hrs) ψ
  -- Norm of any real linear combination `W_d(k) = ∑ r, d_r (A_r ψ)(k)` equals `(∑ d_r²) * ‖ψ‖²`
  have hcomb_norm : ∀ d : Fin m → ℝ,
      hNormSq (fun k => ∑ r : Fin m, ((d r : ℝ) : ℂ) * A r ψ k) =
        (∑ r : Fin m, (d r) ^ 2) * hNormSq ψ := by
    intro d
    have hpt : ∀ k : Fin n,
        cNormSq (∑ r : Fin m, ((d r : ℝ) : ℂ) * A r ψ k) =
        ∑ r : Fin m, ∑ s : Fin m, (d r * d s) * cInnerRe (A r ψ k) (A s ψ k) := by
      intro k
      rw [cNormSq_eq_mul_conj_re, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      congr 1; ext r; rw [Complex.re_sum]; congr 1; ext s
      unfold cInnerRe
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    unfold hNormSq
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hswap : (∑ r : Fin m, ∑ k : Fin n, ∑ s : Fin m,
          (d r * d s) * cInnerRe (A r ψ k) (A s ψ k)) =
        ∑ r : Fin m, ∑ s : Fin m, (d r * d s) * hInnerRe (A r ψ) (A s ψ) := by
      congr 1; ext r; rw [Finset.sum_comm]
      congr 1; ext s; unfold hInnerRe; rw [Finset.mul_sum]
    rw [hswap]
    have hdiag : ∀ r : Fin m,
        (∑ s : Fin m, (d r * d s) * hInnerRe (A r ψ) (A s ψ)) = (d r) ^ 2 * hNormSq ψ := by
      intro r
      have hite : ∀ s : Fin m,
          (d r * d s) * hInnerRe (A r ψ) (A s ψ) =
          if s = r then (d r) ^ 2 * hNormSq ψ else 0 := by
        intro s
        by_cases hsr : s = r
        · subst hsr
          have hiso : hInnerRe (A s ψ) (A s ψ) = hNormSq ψ := by
            have hn : hInnerRe (A s ψ) (A s ψ) = hNormSq (A s ψ) := by
              unfold hInnerRe hNormSq cInnerRe cNormSq; congr 1; ext k; ring
            rw [hn, (hInv s).isometry ψ]
          simp [hiso, sq]
        · simp [hsr, horth r s (Ne.symm hsr)]
      simp_rw [hite]
      simp
    simp_rw [hdiag, ← Finset.sum_mul]
    rfl
  -- Inner product `Re ⟨ψ, W_d⟩ = ∑ r, d_r Re ⟨ψ, A_r ψ⟩`
  have hcomb_inner : ∀ d : Fin m → ℝ,
      hInnerRe ψ (fun k => ∑ r : Fin m, ((d r : ℝ) : ℂ) * A r ψ k) =
        ∑ r : Fin m, d r * hInnerRe ψ (A r ψ) := by
    intro d
    unfold hInnerRe
    have hpt : ∀ k : Fin n,
        cInnerRe (ψ k) (∑ r : Fin m, ((d r : ℝ) : ℂ) * A r ψ k) =
        ∑ r : Fin m, d r * cInnerRe (ψ k) (A r ψ k) := by
      intro k
      unfold cInnerRe
      rw [Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext r
      simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    congr 1; ext r; rw [← Finset.mul_sum]
  -- Part 1: Quadratic hypersphere bound via `0 ≤ hNormSq (N • ψ - W_e)`
  have hquad : ∑ r : Fin m, (hInnerRe ψ (A r ψ)) ^ 2 ≤ (hNormSq ψ) ^ 2 := by
    let N := hNormSq ψ
    let e : Fin m → ℝ := fun r => hInnerRe ψ (A r ψ)
    let W : Fin n → ℂ := fun k => ∑ r : Fin m, ((e r : ℝ) : ℂ) * A r ψ k
    by_cases hN0 : N = 0
    · dsimp [N] at hN0
      have hψ0 : ∀ k : Fin n, ψ k = 0 := by
        have hsum0 : ∑ k : Fin n, cNormSq (ψ k) = 0 := hN0
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => cNormSq_nonneg (ψ k))] at hsum0
        intro k
        exact (cNormSq_eq_zero_iff (ψ k)).mp (hsum0 k (Finset.mem_univ k))
      have he0 : ∀ r : Fin m, e r = 0 := by
        intro r; dsimp [e]; unfold hInnerRe cInnerRe; simp [hψ0]
      simp [e, he0, hN0]
    · have hN_pos : 0 < N := lt_of_le_of_ne (hNormSq_nonneg ψ) (Ne.symm hN0)
      have hdiff_nonneg : 0 ≤ hNormSq (fun k => ((N : ℝ) : ℂ) * ψ k - W k) :=
        hNormSq_nonneg _
      have hdiff_expand : hNormSq (fun k => ((N : ℝ) : ℂ) * ψ k - W k) =
          N * (N ^ 2 - ∑ r : Fin m, (e r) ^ 2) := by
        have hpt : ∀ k : Fin n,
            cNormSq (((N : ℝ) : ℂ) * ψ k - W k) =
            N ^ 2 * cNormSq (ψ k) + cNormSq (W k) - 2 * N * cInnerRe (ψ k) (W k) := by
          intro k
          rw [cNormSq_sub, cNormSq_smul_real]
          have hin : cInnerRe (((N : ℝ) : ℂ) * ψ k) (W k) = N * cInnerRe (ψ k) (W k) := by
            unfold cInnerRe
            simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [hin]; ring
        unfold hNormSq
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        change N ^ 2 * hNormSq ψ + hNormSq W - 2 * N * hInnerRe ψ W =
          N * (N ^ 2 - ∑ r : Fin m, (e r) ^ 2)
        rw [hcomb_norm e, hcomb_inner e]
        have he_sq : (∑ r : Fin m, e r * hInnerRe ψ (A r ψ)) = ∑ r : Fin m, (e r) ^ 2 := by
          congr 1; ext r; dsimp [e]; ring
        rw [he_sq]
        dsimp [N]
        ring
      rw [hdiff_expand] at hdiff_nonneg
      have hsub_nonneg : 0 ≤ N ^ 2 - ∑ r : Fin m, (e r) ^ 2 :=
        nonneg_of_mul_nonneg_right hdiff_nonneg hN_pos
      dsimp [e, N] at hsub_nonneg
      linarith
  refine ⟨hquad, ?_⟩
  -- Part 2: Weighted bound via Cauchy–Schwarz on `Fin m` + Part 1
  intro c
  have hcs : (∑ r : Fin m, c r * hInnerRe ψ (A r ψ)) ^ 2 ≤
      (∑ r : Fin m, (c r) ^ 2) * (∑ r : Fin m, (hInnerRe ψ (A r ψ)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun r => hInnerRe ψ (A r ψ))
  have hprod : (∑ r : Fin m, (c r) ^ 2) * (∑ r : Fin m, (hInnerRe ψ (A r ψ)) ^ 2) ≤
      (Real.sqrt (∑ r : Fin m, (c r) ^ 2) * hNormSq ψ) ^ 2 := by
    have hc_nonneg : 0 ≤ ∑ r : Fin m, (c r) ^ 2 :=
      Finset.sum_nonneg (fun r _ => sq_nonneg (c r))
    rw [mul_pow, Real.sq_sqrt hc_nonneg]
    exact mul_le_mul_of_nonneg_left hquad hc_nonneg
  have hsq_le : (∑ r : Fin m, c r * hInnerRe ψ (A r ψ)) ^ 2 ≤
      (Real.sqrt (∑ r : Fin m, (c r) ^ 2) * hNormSq ψ) ^ 2 := le_trans hcs hprod
  have hrhs_nonneg : 0 ≤ Real.sqrt (∑ r : Fin m, (c r) ^ 2) * hNormSq ψ :=
    mul_nonneg (Real.sqrt_nonneg _) (hNormSq_nonneg ψ)
  exact abs_le_of_sq_le_sq' hsq_le hrhs_nonneg |>.2 |> fun h => by
    have ⟨hl, hu⟩ := abs_le_of_sq_le_sq' hsq_le hrhs_nonneg
    exact abs_le.mpr ⟨hl, hu⟩

/-! ### Exact Optimal Rank-`d` Deficit Ceiling `(d-1)/d` & Unerasable `N`-Slit Coherence Floor `(N-d)/(d(N-1))` -/

/-- Reduced density matrix entry `(ρ_B)_{k, j} = ∑_{a : Fin N} conj(Ψ(a, k)) * Ψ(a, j)` of the `d`-dimensional detector `B`. -/
def reducedDensityB {N d : ℕ} (Ψ : Fin N → Fin d → ℂ) (k j : Fin d) : ℂ :=
  ∑ a : Fin N, star (Ψ a k) * Ψ a j

/-- Marginal detector probability `q_k = ∑_{a : Fin N} |Ψ(a, k)|²`. -/
def ancillaProb {N d : ℕ} (Ψ : Fin N → Fin d → ℂ) (k : Fin d) : ℝ :=
  ∑ a : Fin N, cNormSq (Ψ a k)

/-- Explicit normalized rank-`d` maximally entangled witness `Ψ*(a, k) = δ_{a.val, k.val} / √d` in `ℂ^N_A ⊗ ℂ^d_B`. -/
noncomputable def maxEntangledRankWitness (N d : ℕ) : Fin N → Fin d → ℂ :=
  fun a k => if a.val = k.val then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0

private theorem schmidt_purity_symmetry {N d : ℕ} (Ψ : Fin N → Fin d → ℂ) :
    reducedPurityA Ψ = ∑ k : Fin d, ∑ j : Fin d, cNormSq (reducedDensityB Ψ k j) := by
  unfold reducedPurityA reducedDensityA reducedDensityB
  simp_rw [cNormSq_eq_mul_conj_re, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [Complex.re_sum]
  have hptA : ∀ (a a' : Fin N) (k j : Fin d),
      (Ψ a k * star (Ψ a' k) * star (Ψ a j * star (Ψ a' j))).re =
      ((star (Ψ a k) * Ψ a j) * star (star (Ψ a' k) * Ψ a' j)).re := by
    intro a a' k j
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hptA]
  calc
    (∑ a : Fin N, ∑ a' : Fin N, ∑ k : Fin d, ∑ j : Fin d,
        ((star (Ψ a k) * Ψ a j) * star (star (Ψ a' k) * Ψ a' j)).re)
      = ∑ a : Fin N, ∑ k : Fin d, ∑ a' : Fin N, ∑ j : Fin d,
          ((star (Ψ a k) * Ψ a j) * star (star (Ψ a' k) * Ψ a' j)).re := by
        congr 1; ext a; rw [Finset.sum_comm]
    _ = ∑ a : Fin N, ∑ k : Fin d, ∑ j : Fin d, ∑ a' : Fin N,
          ((star (Ψ a k) * Ψ a j) * star (star (Ψ a' k) * Ψ a' j)).re := by
        congr 1; ext a; congr 1; ext k; rw [Finset.sum_comm]
    _ = ∑ k : Fin d, ∑ a : Fin N, ∑ j : Fin d, ∑ a' : Fin N,
          ((star (Ψ a k) * Ψ a j) * star (star (Ψ a' k) * Ψ a' j)).re := by
        rw [Finset.sum_comm]
    _ = ∑ k : Fin d, ∑ j : Fin d, ∑ a : Fin N, ∑ a' : Fin N,
          ((star (Ψ a k) * Ψ a j) * star (star (Ψ a' k) * Ψ a' j)).re := by
        congr 1; ext k; rw [Finset.sum_comm]

/-- 9. **Exact Optimal Rank-`d` Entanglement Deficit `(d - 1) / d` & Unerasable `N`-Slit Coherence Floor (`∀ N d : ℕ`):**
    Whenever an `N`-slit interferometer (`2 ≤ N`) interacts with a `d`-dimensional detector/environment
    with `1 ≤ d ≤ N`:
    1. **Sharp Universal Entanglement Deficit Ceiling:** Every normalized state `Ψ ∈ ℂ^N_A ⊗ ℂ^d_B` obeys
       `schmidtMinorDeficit Ψ ≤ (d - 1) / d` (strictly `< (N - 1)/N` whenever `d < N`).
    2. **Unerasable Quantum Coherence / Duality Floor (`(N - d) / (d(N - 1))`):**
       `durrPredictabilitySq Ψ + durrCoherenceSq Ψ ≥ (N - d) / (d * (N - 1))` (in particular, if all `N`
       slits are equally illuminated so `durrPredictabilitySq Ψ = 0`, no `d < N` detector can erase fringe
       coherence below `durrCoherenceSq Ψ ≥ (N - d) / (d * (N - 1)) > 0`!).
    3. **Exact Attainment (`maxEntangledRankWitness`):** The normalized state `Ψ* = maxEntangledRankWitness N d`
       attains BOTH constants with exact equality:
       `schmidtMinorDeficit Ψ* = (d - 1) / d` and
       `durrPredictabilitySq Ψ* + durrCoherenceSq Ψ* = (N - d) / (d * (N - 1))`! -/
theorem schmidtMinorDeficit_sharp_rank_bound_and_unerasable_coherence
    {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hN : 2 ≤ N) :
    (∀ Ψ : Fin N → Fin d → ℂ, (∑ a : Fin N, slitProb Ψ a) = 1 →
      schmidtMinorDeficit Ψ ≤ ((d : ℝ) - 1) / (d : ℝ) ∧
      ((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1)) ≤
        durrPredictabilitySq Ψ + durrCoherenceSq Ψ) ∧
    (let ΨStar := maxEntangledRankWitness N d;
      (∑ a : Fin N, slitProb ΨStar a) = 1 ∧
      schmidtMinorDeficit ΨStar = ((d : ℝ) - 1) / (d : ℝ) ∧
      durrPredictabilitySq ΨStar + durrCoherenceSq ΨStar =
        ((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1))) := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hNm1_pos
  -- Part 1: Universal sharp bounds for every normalized Ψ
  have huniv : ∀ Ψ : Fin N → Fin d → ℂ, (∑ a : Fin N, slitProb Ψ a) = 1 →
      schmidtMinorDeficit Ψ ≤ ((d : ℝ) - 1) / (d : ℝ) ∧
      ((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1)) ≤
        durrPredictabilitySq Ψ + durrCoherenceSq Ψ := by
    intro Ψ hnorm
    have hanc_sum : (∑ k : Fin d, ancillaProb Ψ k) = 1 := by
      unfold ancillaProb
      rw [Finset.sum_comm]
      exact hnorm
    have hdiagB : ∀ k : Fin d, cNormSq (reducedDensityB Ψ k k) = (ancillaProb Ψ k) ^ 2 := by
      intro k
      have him : (reducedDensityB Ψ k k).im = 0 := by
        unfold reducedDensityB
        rw [Complex.im_sum]
        apply Finset.sum_eq_zero; intro a _
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      have hre : (reducedDensityB Ψ k k).re = ancillaProb Ψ k := by
        unfold reducedDensityB ancillaProb cNormSq
        rw [Complex.re_sum]
        congr 1; ext a
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, sq]
      unfold cNormSq; rw [him, hre]; ring
    have hpur_ge_diag : (∑ k : Fin d, (ancillaProb Ψ k) ^ 2) ≤ reducedPurityA Ψ := by
      rw [schmidt_purity_symmetry Ψ]
      apply Finset.sum_le_sum
      intro k _
      have hsplit : (ancillaProb Ψ k) ^ 2 ≤ ∑ j : Fin d, cNormSq (reducedDensityB Ψ k j) := by
        rw [← hdiagB k]
        exact Finset.single_le_sum (fun j _ => cNormSq_nonneg _) (Finset.mem_univ k)
      exact hsplit
    have hcs : (1 : ℝ) ≤ (d : ℝ) * ∑ k : Fin d, (ancillaProb Ψ k) ^ 2 := by
      have h1 : (1 : ℝ) = (∑ k : Fin d, (1 : ℝ) * ancillaProb Ψ k) ^ 2 := by
        simp [hanc_sum]
      rw [h1]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (ancillaProb Ψ)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h2
    have hpur_floor : 1 / (d : ℝ) ≤ reducedPurityA Ψ := by
      rw [div_le_iff₀ hd_pos]
      have hmul : (d : ℝ) * ∑ k : Fin d, (ancillaProb Ψ k) ^ 2 ≤ (d : ℝ) * reducedPurityA Ψ :=
        mul_le_mul_of_nonneg_left hpur_ge_diag (le_of_lt hd_pos)
      linarith
    have ⟨hdef_eq, hdurr_eq, _, _⟩ := nSlit_schmidt_deficit_and_durr_duality_iff hN Ψ hnorm
    refine ⟨?_, ?_⟩
    · have h1 : schmidtMinorDeficit Ψ ≤ 1 - 1 / (d : ℝ) := by linarith [hdef_eq, hpur_floor]
      have h2 : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd_ne]
      linarith
    · rw [hdurr_eq, div_le_div_iff₀ (mul_pos hd_pos hNm1_pos) hNm1_pos]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hmulN : (N : ℝ) * (1 / (d : ℝ)) ≤ (N : ℝ) * reducedPurityA Ψ :=
        mul_le_mul_of_nonneg_left hpur_floor (le_of_lt hN_pos)
      have hmul_d : (N : ℝ) - (d : ℝ) ≤ ((N : ℝ) * reducedPurityA Ψ - 1) * (d : ℝ) := by
        have hstep : (N : ℝ) = ((N : ℝ) * (1 / (d : ℝ))) * (d : ℝ) := by field_simp [hd_ne]
        nlinarith
      nlinarith
  refine ⟨huniv, ?_⟩
  -- Part 2: Exact attainment by `ΨStar = maxEntangledRankWitness N d`
  intro ΨStar
  have hsq_inv_d : cNormSq (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)) = 1 / (d : ℝ) := by
    rw [show (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)) = ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * 1 by ring,
      cNormSq_smul_real]
    have hc1 : cNormSq 1 = 1 := by unfold cNormSq; simp
    rw [hc1, mul_one, div_pow, one_pow, Real.sq_sqrt (le_of_lt hd_pos)]
  have hanc_star : ∀ k : Fin d, ancillaProb ΨStar k = 1 / (d : ℝ) := by
    intro k
    let embk : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hdN⟩
    unfold ancillaProb
    have hpt : ∀ a : Fin N, cNormSq (ΨStar a k) = if a = embk then 1 / (d : ℝ) else 0 := by
      intro a
      dsimp [ΨStar, maxEntangledRankWitness]
      have heq_iff : (a.val = k.val) ↔ (a = embk) :=
        ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
      by_cases ha : a = embk
      · subst ha
        simp only [embk, ↓reduceIte]
        exact hsq_inv_d
      · have hne : a.val ≠ k.val := fun h => ha (heq_iff.mp h)
        simp [hne, ha, cNormSq]
    simp_rw [hpt]
    simp
  have hnorm_star : (∑ a : Fin N, slitProb ΨStar a) = 1 := by
    have hcomm : (∑ a : Fin N, slitProb ΨStar a) = ∑ k : Fin d, ancillaProb ΨStar k := by
      unfold slitProb ancillaProb
      rw [Finset.sum_comm]
    rw [hcomm]
    simp_rw [hanc_star]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd_ne]
  have hB_star : ∀ k j : Fin d,
      cNormSq (reducedDensityB ΨStar k j) = if j = k then (1 / (d : ℝ)) ^ 2 else 0 := by
    intro k j
    let embk : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hdN⟩
    by_cases hjk : j = k
    · subst hjk
      have him : (reducedDensityB ΨStar j j).im = 0 := by
        unfold reducedDensityB; rw [Complex.im_sum]
        apply Finset.sum_eq_zero; intro a _
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      have hre : (reducedDensityB ΨStar j j).re = ancillaProb ΨStar j := by
        unfold reducedDensityB ancillaProb cNormSq; rw [Complex.re_sum]
        congr 1; ext a
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, sq]
      unfold cNormSq; rw [him, hre, hanc_star j]; simp [sq]
    · have hzero : reducedDensityB ΨStar k j = 0 := by
        unfold reducedDensityB
        apply Finset.sum_eq_zero; intro a _
        dsimp [ΨStar, maxEntangledRankWitness]
        by_cases hak : a.val = k.val
        · have hk_ne_j : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
          simp [hak, hk_ne_j]
        · simp [hak]
      simp [hjk, hzero, cNormSq]
  have hpur_star : reducedPurityA ΨStar = 1 / (d : ℝ) := by
    rw [schmidt_purity_symmetry ΨStar]
    simp_rw [hB_star]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    field_simp [hd_ne]
  have ⟨hdef_eq, hdurr_eq, _, _⟩ := nSlit_schmidt_deficit_and_durr_duality_iff hN ΨStar hnorm_star
  refine ⟨hnorm_star, ?_, ?_⟩
  · rw [← hdef_eq, hpur_star]; field_simp [hd_ne]
  · rw [hdurr_eq, hpur_star]; field_simp [hd_ne, hNm1_ne]

end DoubleSlitPhase
