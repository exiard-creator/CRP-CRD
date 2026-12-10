import Mathlib

/-!
# Finite spectral sectors and block-preserving coupling

A finite-dimensional algebraic analogue of Theorem 9.4 and
Corollary 9.5 in "Omnidirectional Complementary Relational Dynamics".

A diagonal mode operator assigns a spectral value to each finite
mode. Eigenvectors are supported only on modes with the matching
spectral value. A coupling matrix with no entries between distinct
spectral sectors preserves each such sector. This is a finite
coordinate model, not the continuum spherical-harmonic theorem.
-/

namespace CRPCRD.Omnidirectional

/--
The scalar degree eigenvalue ℓ(ℓ+1) appearing in the spherical
Laplacian spectrum. This records the degree dependence only; it
does not construct spherical harmonics.
-/
def sphereDegreeEigenvalue (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + 1)

/-- The scalar spherical degree eigenvalue is nonnegative. -/
theorem sphereDegreeEigenvalue_nonneg (ℓ : ℕ) :
    0 ≤ sphereDegreeEigenvalue ℓ := by
  positivity

/-- Only the zero degree has zero scalar spherical eigenvalue. -/
theorem sphereDegreeEigenvalue_eq_zero_iff (ℓ : ℕ) :
    sphereDegreeEigenvalue ℓ = 0 ↔ ℓ = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < (ℓ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hplus : 0 < (ℓ : ℝ) + 1 := by positivity
    have hprod := mul_pos hpos hplus
    dsimp [sphereDegreeEigenvalue] at h
    linarith
  · rintro rfl
    simp [sphereDegreeEigenvalue]

/-- The degree eigenvalue is strictly increasing with ℓ. -/
theorem sphereDegreeEigenvalue_strictMono :
    StrictMono sphereDegreeEigenvalue := by
  intro ℓ m hℓm
  have hcast : (ℓ : ℝ) < (m : ℝ) := by exact_mod_cast hℓm
  have hsum : 0 < (m : ℝ) + (ℓ : ℝ) + 1 := by positivity
  have hprod := mul_pos hcast hsum
  dsimp [sphereDegreeEigenvalue]
  nlinarith

/-- Distinct nonnegative degrees have distinct scalar eigenvalues. -/
theorem sphereDegreeEigenvalue_injective :
    Function.Injective sphereDegreeEigenvalue :=
  sphereDegreeEigenvalue_strictMono.injective

/-- A diagonal operator specified by a spectral value for each mode. -/
def finiteDiagonalModeOperator {n : ℕ}
    (λ : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => λ i * x i

/--
An eigenvector of the diagonal mode operator has zero coordinates
outside the level set of its eigenvalue.
-/
theorem finiteModeEigenvector_support
    {n : ℕ} (λ x : Fin n → ℝ) (μ : ℝ)
    (heigen :
      finiteDiagonalModeOperator λ x = fun i => μ * x i) :
    ∀ i, λ i ≠ μ → x i = 0 := by
  intro i hi
  have hcoord := congrFun heigen i
  dsimp [finiteDiagonalModeOperator] at hcoord
  have hzero : (λ i - μ) * x i = 0 := by
    nlinarith [hcoord]
  have hne : λ i - μ ≠ 0 := sub_ne_zero.mpr hi
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- A finite mode-coupling operator represented by a real matrix. -/
def finiteModeCoupling {n : ℕ}
    (V : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, V i j * x j

/--
A coupling with no matrix entries between distinct spectral values
preserves every spectral sector. Any vector supported on λ = μ is
mapped to another vector supported on λ = μ.
-/
theorem finiteModeCoupling_preserves_spectral_sector
    {n : ℕ} (λ : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ : ℝ)
    (hsupport : ∀ j, λ j ≠ μ → x j = 0)
    (hblock : ∀ i j, λ i ≠ λ j → V i j = 0) :
    ∀ i, λ i ≠ μ → finiteModeCoupling V x i = 0 := by
  intro i hi
  unfold finiteModeCoupling
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hEq : λ i = λ j
  · have hjneq : λ j ≠ μ := by
      intro h
      exact hi (hEq.trans h)
    simp [hsupport j hjneq]
  · simp [hblock i j hEq]

end CRPCRD.Omnidirectional
