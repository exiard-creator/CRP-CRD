import Mathlib
import CRPCRD.CrossProduct
import CRPCRD.SingletCorrelation

/-!
# Finite CHSH algebra

A finite scalar formalization of the deterministic and local-hidden-
variable parts of Theorem 16.7 in "Complementary Relational Dynamics
and Three-Dimensional Closure".

For predetermined binary outcomes, the CHSH expression has absolute
value exactly two. Finite probabilistic mixtures therefore obey the
classical bound. The quantum operator identity and Tsirelson bound
are not formalized in this module.
-/

namespace CRPCRD

noncomputable section

/-- The scalar CHSH expression for four predetermined outcomes. -/
def chshScalar (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)

/--
For four predetermined binary values, the CHSH expression is
always either 2 or -2.
-/
theorem chsh_deterministic_abs_eq_two
    (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : a₀ ^ 2 = 1) (ha₁ : a₁ ^ 2 = 1)
    (hb₀ : b₀ ^ 2 = 1) (hb₁ : b₁ ^ 2 = 1) :
    |chshScalar a₀ a₁ b₀ b₁| = 2 := by
  have hprod : (b₀ + b₁) * (b₀ - b₁) = 0 := by
    calc
      (b₀ + b₁) * (b₀ - b₁) = b₀ ^ 2 - b₁ ^ 2 := by ring
      _ = 0 := by rw [hb₀, hb₁]; ring
  rcases mul_eq_zero.mp hprod with hsum | hdiff
  · have hb₁' : b₁ = -b₀ := by linarith
    have hvalue :
        chshScalar a₀ a₁ b₀ b₁ = 2 * (a₁ * b₀) := by
      simp [chshScalar, hb₁']
      ring
    have hproduct : (a₁ * b₀) ^ 2 = 1 := by
      calc
        (a₁ * b₀) ^ 2 = a₁ ^ 2 * b₀ ^ 2 := by ring
        _ = 1 := by rw [ha₁, hb₀]; norm_num
    have hfactor : (a₁ * b₀ - 1) * (a₁ * b₀ + 1) = 0 := by
      calc
        (a₁ * b₀ - 1) * (a₁ * b₀ + 1) =
            (a₁ * b₀) ^ 2 - 1 := by ring
        _ = 0 := by rw [hproduct]; ring
    have hsign : a₁ * b₀ = 1 ∨ a₁ * b₀ = -1 := by
      rcases mul_eq_zero.mp hfactor with h | h
      · left
        linarith
      · right
        linarith
    rw [hvalue]
    rcases hsign with h | h <;> simp [h]
  · have hb₁' : b₁ = b₀ := by linarith
    have hvalue :
        chshScalar a₀ a₁ b₀ b₁ = 2 * (a₀ * b₀) := by
      simp [chshScalar, hb₁']
      ring
    have hproduct : (a₀ * b₀) ^ 2 = 1 := by
      calc
        (a₀ * b₀) ^ 2 = a₀ ^ 2 * b₀ ^ 2 := by ring
        _ = 1 := by rw [ha₀, hb₀]; norm_num
    have hfactor : (a₀ * b₀ - 1) * (a₀ * b₀ + 1) = 0 := by
      calc
        (a₀ * b₀ - 1) * (a₀ * b₀ + 1) =
            (a₀ * b₀) ^ 2 - 1 := by ring
        _ = 0 := by rw [hproduct]; ring
    have hsign : a₀ * b₀ = 1 ∨ a₀ * b₀ = -1 := by
      rcases mul_eq_zero.mp hfactor with h | h
      · left
        linarith
      · right
        linarith
    rw [hvalue]
    rcases hsign with h | h <;> simp [h]

/-- A local hidden-variable sample consists of predetermined binary outcomes. -/
def chshLocalAverage {n : ℕ}
    (w a₀ a₁ b₀ b₁ : Fin n → ℝ) : ℝ :=
  ∑ i, w i * chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i)

/--
Any finite probabilistic mixture of predetermined binary outcomes
obeys the classical CHSH bound |S| ≤ 2.
-/
theorem chsh_local_average_abs_le_two
    {n : ℕ} (w a₀ a₁ b₀ b₁ : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hwsum : ∑ i, w i = 1)
    (ha₀ : ∀ i, a₀ i ^ 2 = 1)
    (ha₁ : ∀ i, a₁ i ^ 2 = 1)
    (hb₀ : ∀ i, b₀ i ^ 2 = 1)
    (hb₁ : ∀ i, b₁ i ^ 2 = 1) :
    |chshLocalAverage w a₀ a₁ b₀ b₁| ≤ 2 := by
  have hupper :
      chshLocalAverage w a₀ a₁ b₀ b₁ ≤ ∑ i, 2 * w i := by
    unfold chshLocalAverage
    apply Finset.sum_le_sum
    intro i hi
    have hbinary := chsh_deterministic_abs_eq_two
      (a₀ i) (a₁ i) (b₀ i) (b₁ i)
      (ha₀ i) (ha₁ i) (hb₀ i) (hb₁ i)
    have hbinary_le : |chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i)| ≤ 2 :=
      le_of_eq hbinary
    have hle : chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i) ≤ 2 :=
      (abs_le.mp hbinary_le).2
    have hmul := mul_le_mul_of_nonneg_left hle (hw i)
    nlinarith
  have hlower :
      -(∑ i, 2 * w i) ≤ chshLocalAverage w a₀ a₁ b₀ b₁ := by
    unfold chshLocalAverage
    have hterm :
        ∀ i, -(2 * w i) ≤
          w i * chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i) := by
      intro i
      have hbinary := chsh_deterministic_abs_eq_two
        (a₀ i) (a₁ i) (b₀ i) (b₁ i)
        (ha₀ i) (ha₁ i) (hb₀ i) (hb₁ i)
      have hbinary_le : |chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i)| ≤ 2 :=
        le_of_eq hbinary
      have hge : -2 ≤ chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i) :=
        (abs_le.mp hbinary_le).1
      have hmul := mul_le_mul_of_nonneg_left hge (hw i)
      nlinarith
    have hsum :
        (∑ i : Fin n, -(2 * w i)) ≤
          ∑ i : Fin n, w i * chshScalar (a₀ i) (a₁ i) (b₀ i) (b₁ i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hterm i
    simpa only [Finset.sum_neg_distrib] using hsum
  have hweight : (∑ i, 2 * w i) = 2 := by
    calc
      (∑ i, 2 * w i) = 2 * (∑ i, w i) := by
        rw [Finset.mul_sum]
      _ = 2 := by rw [hwsum]; ring
  rw [hweight] at hupper hlower
  exact abs_le.mpr ⟨hlower, hupper⟩


namespace SpatialClosure

/--
Singlet correlation obtained from the explicit two-qubit Pauli
expectation in SingletCorrelation.lean.
-/
def singletCorrelation3 (a b : Vec3) : ℝ :=
  _root_.CRPCRD.singletPauliExpectation a b

/-- The two-qubit expectation reduces to the coordinate formula −a·b. -/
theorem singletCorrelation3_eq_neg_dot3 (a b : Vec3) :
    singletCorrelation3 a b = -dot3 a b := by
  exact _root_.CRPCRD.singletPauliExpectation_eq_neg_dot3 a b

/-- CHSH combination for the singlet dot-product correlation. -/
def singletCHSH3 (a₀ a₁ b₀ b₁ : Vec3) : ℝ :=
  -(dot3 a₀ (b₀ + b₁) + dot3 a₁ (b₀ - b₁))

/-- The grouped CHSH expression equals the four singlet correlations. -/
theorem singletCHSH3_eq_correlation_sum
    (a₀ a₁ b₀ b₁ : Vec3) :
    singletCHSH3 a₀ a₁ b₀ b₁ =
      singletCorrelation3 a₀ b₀ +
        singletCorrelation3 a₀ b₁ +
        singletCorrelation3 a₁ b₀ -
        singletCorrelation3 a₁ b₁ := by
  simp [singletCHSH3, singletCorrelation3_eq_neg_dot3, dot3]
  ring

/-- CHSH combination of the four explicit singlet Pauli expectations. -/
def singletPauliCHSH3 (a₀ a₁ b₀ b₁ : Vec3) : ℝ :=
  singletCorrelation3 a₀ b₀ +
    singletCorrelation3 a₀ b₁ +
    singletCorrelation3 a₁ b₀ -
    singletCorrelation3 a₁ b₁

/-- Cauchy–Schwarz in the coordinate model with a unit first vector. -/
theorem abs_dot3_le_sqrt_normSq
    (a b : Vec3) (ha : normSq3 a = 1) :
    |dot3 a b| ≤ Real.sqrt (normSq3 b) := by
  have hcs := dot3_cauchy_schwarz_sq a b
  have hsq : (dot3 a b) ^ 2 ≤ normSq3 b := by
    nlinarith [hcs, ha]
  exact Real.abs_le_sqrt hsq

/--
For unit singlet measurement directions, the CHSH expression is
bounded by 2√2. The coordinate expression is linked by
singletCHSH3_eq_correlation_sum to the explicit Pauli expectation;
the general CHSH operator identity remains separate.
-/
theorem singletCHSH3_abs_le_two_sqrt_two
    (a₀ a₁ b₀ b₁ : Vec3)
    (ha₀ : normSq3 a₀ = 1) (ha₁ : normSq3 a₁ = 1)
    (hb₀ : normSq3 b₀ = 1) (hb₁ : normSq3 b₁ = 1) :
    |singletCHSH3 a₀ a₁ b₀ b₁| ≤ 2 * Real.sqrt 2 := by
  have hpar :
      normSq3 (b₀ + b₁) + normSq3 (b₀ - b₁) =
        2 * normSq3 b₀ + 2 * normSq3 b₁ := by
    simp [normSq3, dot3]
    ring
  have hsum :
      normSq3 (b₀ + b₁) + normSq3 (b₀ - b₁) = 4 := by
    rw [hpar, hb₀, hb₁]
    norm_num
  let u := Real.sqrt (normSq3 (b₀ + b₁))
  let v := Real.sqrt (normSq3 (b₀ - b₁))
  have hu : 0 ≤ u := by
    dsimp [u]
    exact Real.sqrt_nonneg _
  have hv : 0 ≤ v := by
    dsimp [v]
    exact Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = normSq3 (b₀ + b₁) := by
    dsimp [u]
    exact Real.sq_sqrt (normSq3_nonneg _)
  have hv_sq : v ^ 2 = normSq3 (b₀ - b₁) := by
    dsimp [v]
    exact Real.sq_sqrt (normSq3_nonneg _)
  have huv_sq : (u + v) ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (u - v), hu_sq, hv_sq, hsum]
  have hsqrt_two : (2 * Real.sqrt 2) ^ 2 = 8 := by
    have h := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    nlinarith
  have huv : u + v ≤ 2 * Real.sqrt 2 := by
    have htarget : 0 ≤ 2 * Real.sqrt 2 := by positivity
    nlinarith [hu, hv, htarget, huv_sq, hsqrt_two,
      sq_nonneg (u + v - 2 * Real.sqrt 2)]
  have h₀ := abs_dot3_le_sqrt_normSq a₀ (b₀ + b₁) ha₀
  have h₁ := abs_dot3_le_sqrt_normSq a₁ (b₀ - b₁) ha₁
  have htriangle :
      |dot3 a₀ (b₀ + b₁) + dot3 a₁ (b₀ - b₁)| ≤ u + v := by
    calc
      |dot3 a₀ (b₀ + b₁) + dot3 a₁ (b₀ - b₁)| ≤
          |dot3 a₀ (b₀ + b₁)| + |dot3 a₁ (b₀ - b₁)| :=
        abs_add_le _ _
      _ ≤ u + v := by
        dsimp [u, v]
        exact add_le_add h₀ h₁
  have hbound := htriangle.trans huv
  change |-(dot3 a₀ (b₀ + b₁) + dot3 a₁ (b₀ - b₁))| ≤
    2 * Real.sqrt 2
  rw [abs_neg]
  exact hbound



/-- First orthogonal measurement direction for the attaining CHSH setting. -/
def chshA₀ : Vec3 := ![1, 0, 0]

/-- Second orthogonal measurement direction for the attaining setting. -/
def chshA₁ : Vec3 := ![0, 1, 0]

/-- First bisecting measurement direction. -/
def chshB₀ : Vec3 :=
  ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0]

/-- Second bisecting measurement direction. -/
def chshB₁ : Vec3 :=
  ![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0]

/--
The singlet-correlation CHSH bound is attained by the standard
coplanar 45-degree measurement arrangement.
-/
theorem singletCHSH3_attains_two_sqrt_two :
    |singletCHSH3 chshA₀ chshA₁ chshB₀ chshB₁| =
      2 * Real.sqrt 2 := by
  have hvalue :
      singletCHSH3 chshA₀ chshA₁ chshB₀ chshB₁ =
        -(2 * Real.sqrt 2) := by
    simp [singletCHSH3, chshA₀, chshA₁, chshB₀, chshB₁, dot3]
    ring
  rw [hvalue]
  rw [abs_neg]
  exact abs_of_nonneg (by positivity)


/--
Tsirelson's 2√2 bound for the explicit two-qubit singlet Pauli
expectation, for unit measurement directions.
-/
theorem singletPauliCHSH3_abs_le_two_sqrt_two
    (a₀ a₁ b₀ b₁ : Vec3)
    (ha₀ : normSq3 a₀ = 1) (ha₁ : normSq3 a₁ = 1)
    (hb₀ : normSq3 b₀ = 1) (hb₁ : normSq3 b₁ = 1) :
    |singletPauliCHSH3 a₀ a₁ b₀ b₁| ≤ 2 * Real.sqrt 2 := by
  simp only [singletPauliCHSH3]
  rw [← singletCHSH3_eq_correlation_sum]
  exact singletCHSH3_abs_le_two_sqrt_two
    a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁

/-- The explicit Pauli-expectation CHSH value attains 2√2 in the coplanar setting. -/
theorem singletPauliCHSH3_attains_two_sqrt_two :
    |singletPauliCHSH3 chshA₀ chshA₁ chshB₀ chshB₁| =
      2 * Real.sqrt 2 := by
  simp only [singletPauliCHSH3]
  rw [← singletCHSH3_eq_correlation_sum]
  exact singletCHSH3_attains_two_sqrt_two

/-- The attaining singlet setting strictly exceeds the local bound 2. -/
theorem singletCHSH3_exceeds_classical_bound :
    2 < |singletCHSH3 chshA₀ chshA₁ chshB₀ chshB₁| := by
  rw [singletCHSH3_attains_two_sqrt_two]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsqrt_sq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have hsqrt : 1 < Real.sqrt 2 := by
    by_contra h
    have hle : Real.sqrt 2 ≤ 1 := le_of_not_gt h
    nlinarith [hsqrt_nonneg, hsqrt_sq]
  nlinarith


/-- The explicit Pauli-expectation CHSH value strictly exceeds 2. -/
theorem singletPauliCHSH3_exceeds_classical_bound :
    2 < |singletPauliCHSH3 chshA₀ chshA₁ chshB₀ chshB₁| := by
  simp only [singletPauliCHSH3]
  rw [← singletCHSH3_eq_correlation_sum]
  exact singletCHSH3_exceeds_classical_bound

end SpatialClosure

end

end CRPCRD
