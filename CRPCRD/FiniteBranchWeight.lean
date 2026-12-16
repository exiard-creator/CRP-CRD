import Mathlib
import CRPCRD.PairExchange

/-!
# Rotation-invariant quadratic pair weights and orthogonal branch additivity

Finite-coordinate formalization of Proposition 8.13 and the elementary
orthogonal-additivity mechanism used in Theorem 8.14 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

The uniqueness result uses invariance under every normalized planar
rotation only through its quarter-turn member. It is a quadratic-form
classification on the real pair plane, not the full Hilbert-space
functional-equation theorem 8.14.
-/

namespace CRPCRD

/-- A general real quadratic form on the balance–contrast pair plane. -/
def finitePairQuadraticForm (α β γ : ℝ) (x : RealPair) : ℝ :=
  α * x.1 ^ 2 + 2 * β * x.1 * x.2 + γ * x.2 ^ 2

/-- Invariance of a quadratic pair weight under all normalized rotations. -/
def finitePairRotationInvariant (q : RealPair → ℝ) : Prop :=
  ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
    ∀ x : RealPair, q (pairRotation c s x) = q x

/--
Finite-coordinate form of Proposition 8.13: a quadratic form invariant
under every oriented planar rotation and normalized at (1,0) is the
Euclidean squared norm. The proof needs only the quarter-turn rotation.
-/
theorem finitePairQuadratic_rotationInvariant_eq_normSq
    (α β γ : ℝ)
    (hinv : finitePairRotationInvariant
      (finitePairQuadraticForm α β γ))
    (hnorm : finitePairQuadraticForm α β γ (1, 0) = 1) :
    ∀ x : RealPair,
      finitePairQuadraticForm α β γ x = pairNormSq x := by
  have hquarter := hinv 0 1 (by norm_num) (1, 0)
  have hdiag : γ = α := by
    simpa [finitePairQuadraticForm, pairRotation] using hquarter
  have hcross := hinv 0 1 (by norm_num) (1, 1)
  have hβ : β = 0 := by
    simp [finitePairQuadraticForm, pairRotation] at hcross
    linarith
  have hα : α = 1 := by
    simpa [finitePairQuadraticForm] using hnorm
  intro x
  simp [finitePairQuadraticForm, pairNormSq, hα, hβ, hdiag]

/-- The Euclidean inner product on the real pair plane. -/
def finitePairInner (x y : RealPair) : ℝ :=
  x.1 * y.1 + x.2 * y.2

/--
Squared norm is additive for orthogonal pairs. This is the finite
Pythagorean branch-additivity identity underlying Theorem 8.14.
-/
theorem finitePairNormSq_add_of_orthogonal
    (x y : RealPair) (horth : finitePairInner x y = 0) :
    pairNormSq (x.1 + y.1, x.2 + y.2) =
      pairNormSq x + pairNormSq y := by
  simp [pairNormSq, finitePairInner] at *
  nlinarith

/-- Pair squared norm is nonnegative. -/
theorem finitePairNormSq_nonneg (x : RealPair) :
    0 ≤ pairNormSq x := by
  simp [pairNormSq]
  positivity


/-- Homogeneity of the finite squared branch weight:
rescaling a pair by r rescales its weight by r squared. -/
theorem finitePairNormSq_smul (r : ℝ) (x : RealPair) :
    pairNormSq (r * x.1, r * x.2) =
      r ^ 2 * pairNormSq x := by
  simp [pairNormSq]
  ring

/-- Parallelogram identity for the finite pair-plane branch weight. -/
theorem finitePairNormSq_parallelogram
    (x y : RealPair) :
    pairNormSq (x.1 + y.1, x.2 + y.2) +
      pairNormSq (x.1 - y.1, x.2 - y.2) =
      2 * pairNormSq x + 2 * pairNormSq y := by
  simp [pairNormSq]
  ring

/-- The squared pair norm vanishes exactly at the zero pair. -/
theorem finitePairNormSq_eq_zero_iff (x : RealPair) :
    pairNormSq x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h
    have h₁ : x.1 ^ 2 = 0 := by
      have hsum : x.1 ^ 2 + x.2 ^ 2 = 0 := by
        simpa [pairNormSq] using h
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have h₂ : x.2 ^ 2 = 0 := by
      have hsum : x.1 ^ 2 + x.2 ^ 2 = 0 := by
        simpa [pairNormSq] using h
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    apply Prod.ext
    · have hx : x.1 * x.1 = 0 := by simpa [pow_two] using h₁
      exact mul_self_eq_zero.mp hx
    · have hy : x.2 * x.2 = 0 := by simpa [pow_two] using h₂
      exact mul_self_eq_zero.mp hy
  · rintro rfl
    simp [pairNormSq]



/-- Polarization identity: the pair inner product is recovered from
the difference of the two squared branch weights. -/
theorem finitePairInner_polarization (x y : RealPair) :
    4 * finitePairInner x y =
      pairNormSq (x.1 + y.1, x.2 + y.2) -
        pairNormSq (x.1 - y.1, x.2 - y.2) := by
  unfold finitePairInner pairNormSq
  ring



/-- Symmetry of the real pair inner product. -/
theorem finitePairInner_comm (x y : RealPair) :
    finitePairInner x y = finitePairInner y x := by
  simp [finitePairInner]
  ring

/-- The pair inner product with itself is the squared pair norm. -/
theorem finitePairInner_self (x : RealPair) :
    finitePairInner x x = pairNormSq x := by
  simp [finitePairInner, pairNormSq] <;> ring

/-- Cauchy–Schwarz in squared form for the finite pair plane. -/
theorem finitePairInner_sq_le (x y : RealPair) :
    (finitePairInner x y) ^ 2 ≤
      pairNormSq x * pairNormSq y := by
  simp [finitePairInner, pairNormSq]
  nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]



/-- Additivity of the pair inner product in its first argument. -/
theorem finitePairInner_add_left (x y z : RealPair) :
    finitePairInner (x.1 + y.1, x.2 + y.2) z =
      finitePairInner x z + finitePairInner y z := by
  simp [finitePairInner]
  ring

/-- Additivity of the pair inner product in its second argument. -/
theorem finitePairInner_add_right (x y z : RealPair) :
    finitePairInner x (y.1 + z.1, y.2 + z.2) =
      finitePairInner x y + finitePairInner x z := by
  simp [finitePairInner]
  ring

/-- Real scalar linearity of the pair inner product in its first argument. -/
theorem finitePairInner_smul_left (r : ℝ) (x y : RealPair) :
    finitePairInner (r * x.1, r * x.2) y =
      r * finitePairInner x y := by
  simp [finitePairInner]
  ring

/-- Real scalar linearity of the pair inner product in its second argument. -/
theorem finitePairInner_smul_right (r : ℝ) (x y : RealPair) :
    finitePairInner x (r * y.1, r * y.2) =
      r * finitePairInner x y := by
  simp [finitePairInner]
  ring



/--
Lagrange's identity on the real pair plane: the Cauchy–Schwarz
remainder is exactly the square of the two-dimensional determinant.
-/
theorem finitePairInner_lagrange_identity (x y : RealPair) :
    pairNormSq x * pairNormSq y - (finitePairInner x y) ^ 2 =
      (x.1 * y.2 - x.2 * y.1) ^ 2 := by
  simp [finitePairInner, pairNormSq]
  ring

/--
Equality in the squared Cauchy–Schwarz inequality for two real pairs
holds exactly when their coordinate determinant vanishes.
-/
theorem finitePairInner_sq_eq_iff_det_eq_zero (x y : RealPair) :
    (finitePairInner x y) ^ 2 = pairNormSq x * pairNormSq y ↔
      x.1 * y.2 - x.2 * y.1 = 0 := by
  constructor
  · intro h
    have hid := finitePairInner_lagrange_identity x y
    have hsq : (x.1 * y.2 - x.2 * y.1) ^ 2 = 0 := by
      nlinarith
    nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
  · intro h
    have hid := finitePairInner_lagrange_identity x y
    rw [h] at hid
    nlinarith

end CRPCRD
