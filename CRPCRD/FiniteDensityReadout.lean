import Mathlib

/-!
# A finite real density-matrix readout example

This module gives an explicit two-dimensional real symmetric
positive-semidefinite trace-one example for the information-loss
phenomenon in Proposition 5.1 of "Omnidirectional Complementary
Relational Dynamics".

The detector reads only the first diagonal entry. Two distinct
density matrices have the same detector value. This is an explicit
counterexample to injectivity on this finite real state space.

This is not the full complex trace-class theorem: no complex Hilbert
space, general rank-one detector, or infinite-dimensional operator
is formalized here.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

private theorem abs_quarter_le_half :
    |(1 / 4 : ℝ)| ≤ 1 / 2 := by
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

private theorem abs_zero_le_half :
    |(0 : ℝ)| ≤ 1 / 2 := by
  norm_num

private theorem quarter_ne_zero : (1 / 4 : ℝ) ≠ 0 := by
  norm_num

private theorem quarter_disk_bound :
    (1 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 / 4 := by
  norm_num

/-- A real symmetric 2×2 matrix represented by its three entries. -/
structure RealSymmetricMatrix2 where
  a : ℝ
  b : ℝ
  c : ℝ

/-- The quadratic form associated with [[a,b],[b,c]]. -/
def RealSymmetricMatrix2.quadratic (M : RealSymmetricMatrix2)
    (x y : ℝ) : ℝ :=
  M.a * x ^ 2 + 2 * M.b * x * y + M.c * y ^ 2

/-- Positive semidefiniteness, stated through the quadratic form. -/
def RealSymmetricMatrix2.IsPositiveSemidefinite
    (M : RealSymmetricMatrix2) : Prop :=
  ∀ x y : ℝ, 0 ≤ M.quadratic x y

/-- Trace-one condition for a symmetric 2×2 matrix. -/
def RealSymmetricMatrix2.HasTraceOne
    (M : RealSymmetricMatrix2) : Prop :=
  M.a + M.c = 1

/-- A finite real density matrix in the symmetric 2×2 model. -/
structure FiniteRealDensity2 where
  matrix : RealSymmetricMatrix2
  positive : matrix.IsPositiveSemidefinite
  trace_one : matrix.HasTraceOne

/-- The fixed detector measures the first diagonal entry. -/
def firstCoordinateDetector (ρ : FiniteRealDensity2) : ℝ :=
  ρ.matrix.a

/-- A diagonal maximally mixed state. -/
def densityStateA : FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ), 0, (1 / 2 : ℝ)⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    positivity
  trace_one := by
    norm_num [RealSymmetricMatrix2.HasTraceOne] <;> first | ring | trivial

/-- A distinct positive state with the same diagonal entries. -/
def densityStateB : FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  trace_one := by
    norm_num [RealSymmetricMatrix2.HasTraceOne] <;> first | ring | trivial

/-- The two density matrices give the same fixed detector result. -/
theorem densityStateA_B_same_detector :
    firstCoordinateDetector densityStateA =
      firstCoordinateDetector densityStateB := by
  rfl

/-- The two density matrices are nevertheless distinct. -/
theorem densityStateA_ne_densityStateB :
    densityStateA ≠ densityStateB := by
  intro h
  have hb := congrArg
    (fun ρ : FiniteRealDensity2 => ρ.matrix.b) h
  norm_num [densityStateA, densityStateB] at hb

/-- The fixed detector is not injective on this finite density-state model. -/
theorem firstCoordinateDetector_not_injective :
    ¬ Function.Injective firstCoordinateDetector := by
  intro hinj
  exact densityStateA_ne_densityStateB
    (hinj densityStateA_B_same_detector)

/--
A one-parameter family of real density matrices with fixed diagonal
entries and variable off-diagonal coherence.
-/
def densityStateOffDiagonal (t : ℝ) (ht : |t| ≤ 1 / 2) :
    FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ), t, (1 / 2 : ℝ)⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    have ht' := abs_le.mp ht
    rcases ht' with ⟨htlo, hthi⟩
    nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]
  trace_one := by
    norm_num [RealSymmetricMatrix2.HasTraceOne] <;> first | ring | trivial

/-- The diagonal detector is independent of the coherence parameter. -/
theorem offDiagonal_family_same_detector
    (s t : ℝ) (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) :
    firstCoordinateDetector (densityStateOffDiagonal s hs) =
      firstCoordinateDetector (densityStateOffDiagonal t ht) := by
  rfl

/-- A nonzero coherence parameter gives a state distinct from the
maximally mixed state, without changing the diagonal detector output. -/
theorem offDiagonal_family_noninjective
    {t : ℝ} (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    densityStateOffDiagonal t ht ≠ densityStateOffDiagonal 0 abs_zero_le_half ∧
      firstCoordinateDetector (densityStateOffDiagonal t ht) =
        firstCoordinateDetector (densityStateOffDiagonal 0 abs_zero_le_half) := by
  constructor
  · intro h
    have hb := congrArg
      (fun ρ : FiniteRealDensity2 => ρ.matrix.b) h
    exact ht0 hb
  · rfl

/-- The detector that reads the second diagonal entry. -/
def secondCoordinateDetector (ρ : FiniteRealDensity2) : ℝ :=
  ρ.matrix.c

/-- The detector that reads the off-diagonal entry. -/
def offDiagonalDetector (ρ : FiniteRealDensity2) : ℝ :=
  ρ.matrix.b

/--
A diagonal family of density matrices. The parameter range ensures
that both diagonal entries are nonnegative.
-/
def densityStateDiagonalShift (s : ℝ) (hs : |s| ≤ 1 / 2) :
    FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ) + s, 0, (1 / 2 : ℝ) - s⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    have hs' := abs_le.mp hs
    rcases hs' with ⟨hslo, hshi⟩
    have ha : 0 ≤ (1 / 2 : ℝ) + s := by linarith
    have hc : 0 ≤ (1 / 2 : ℝ) - s := by linarith
    simpa using add_nonneg (mul_nonneg ha (sq_nonneg x))
      (mul_nonneg hc (sq_nonneg y))
  trace_one := by
    norm_num [RealSymmetricMatrix2.HasTraceOne] <;> first | ring | trivial

/-- The second diagonal detector also ignores off-diagonal coherence. -/
theorem offDiagonal_family_same_second_detector
    (s t : ℝ) (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) :
    secondCoordinateDetector (densityStateOffDiagonal s hs) =
      secondCoordinateDetector (densityStateOffDiagonal t ht) := by
  rfl

/-- Every nonzero off-diagonal coherence gives a counterexample for
the second-diagonal detector as well. -/
theorem secondCoordinateDetector_not_injective :
    ¬ Function.Injective secondCoordinateDetector := by
  intro hinj
  have hEq :
      secondCoordinateDetector
        (densityStateOffDiagonal (1 / 4) abs_quarter_le_half) =
      secondCoordinateDetector
        (densityStateOffDiagonal 0 abs_zero_le_half) := by
    rfl
  have hstates :=
    hinj hEq
  have hb := congrArg
    (fun ρ : FiniteRealDensity2 => ρ.matrix.b) hstates
  norm_num [densityStateOffDiagonal] at hb

/-- A diagonal shift does not change the off-diagonal detector output. -/
theorem diagonal_family_same_offDiagonal_detector
    (s t : ℝ) (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) :
    offDiagonalDetector (densityStateDiagonalShift s hs) =
      offDiagonalDetector (densityStateDiagonalShift t ht) := by
  rfl

/-- The off-diagonal detector is not injective on finite real density states. -/
theorem offDiagonalDetector_not_injective :
    ¬ Function.Injective offDiagonalDetector := by
  intro hinj
  have hEq :
      offDiagonalDetector
        (densityStateDiagonalShift (1 / 4) abs_quarter_le_half) =
      offDiagonalDetector
        (densityStateDiagonalShift 0 abs_zero_le_half) := by
    rfl
  have hstates := hinj hEq
  have ha := congrArg
    (fun ρ : FiniteRealDensity2 => ρ.matrix.a) hstates
  norm_num [densityStateDiagonalShift] at ha

/-- The first diagonal detector ignores off-diagonal coherence, as
already shown by the parameterized family. -/
theorem firstCoordinateDetector_family_noninjective :
    ∃ ρ₁ ρ₂ : FiniteRealDensity2,
      ρ₁ ≠ ρ₂ ∧ firstCoordinateDetector ρ₁ =
        firstCoordinateDetector ρ₂ :=
  ⟨densityStateOffDiagonal (1 / 4) abs_quarter_le_half,
    densityStateOffDiagonal 0 abs_zero_le_half,
    (offDiagonal_family_noninjective abs_quarter_le_half quarter_ne_zero).1,
    (offDiagonal_family_noninjective abs_quarter_le_half quarter_ne_zero).2⟩

/--
The rank-one detector associated with the real unit vector (u,v):
D(ρ) = (u,v) ρ (u,v)ᵀ.
-/
def realRankOneDetector (u v : ℝ) (ρ : FiniteRealDensity2) : ℝ :=
  u ^ 2 * ρ.matrix.a + (2 * u * v) * ρ.matrix.b +
    v ^ 2 * ρ.matrix.c

/--
A pure density state whose detector vector has overlap 1/√2.
Its matrix entries are written without square roots.
-/
def densityStateForVectorPlus (u v : ℝ)
    (hunit : u ^ 2 + v ^ 2 = 1) : FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ) - u * v,
    (u ^ 2 - v ^ 2) / 2, (1 / 2 : ℝ) + u * v⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    nlinarith [
      sq_nonneg ((u - v) * x + (u + v) * y)
    ]
  trace_one := by
    norm_num [RealSymmetricMatrix2.HasTraceOne] <;> first | ring | trivial <;> first | ring | trivial

/--
The second pure state has the same rank-one detector value, but the
opposite off-diagonal coherence.
-/
def densityStateForVectorMinus (u v : ℝ)
    (hunit : u ^ 2 + v ^ 2 = 1) : FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ) + u * v,
    -(u ^ 2 - v ^ 2) / 2, (1 / 2 : ℝ) - u * v⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    nlinarith [
      sq_nonneg ((u + v) * x + (v - u) * y)
    ]
  trace_one := by
    norm_num [RealSymmetricMatrix2.HasTraceOne] <;> first | ring | trivial <;> first | ring | trivial

/-- Both distinct states give exactly one-half for the same
normalized real rank-one detector. -/
theorem realRankOneDetector_same_on_constructed_states
    (u v : ℝ) (hunit : u ^ 2 + v ^ 2 = 1) :
    realRankOneDetector u v (densityStateForVectorPlus u v hunit) =
      realRankOneDetector u v (densityStateForVectorMinus u v hunit) := by
  simp [realRankOneDetector, densityStateForVectorPlus,
    densityStateForVectorMinus]
  nlinarith [hunit]

/-- The two constructed density matrices are distinct for every
normalized real detector vector. -/
theorem densityStateForVectorPlus_ne_minus
    (u v : ℝ) (hunit : u ^ 2 + v ^ 2 = 1) :
    densityStateForVectorPlus u v hunit ≠
      densityStateForVectorMinus u v hunit := by
  intro h
  have ha := congrArg
    (fun ρ : FiniteRealDensity2 => ρ.matrix.a) h
  have hb := congrArg
    (fun ρ : FiniteRealDensity2 => ρ.matrix.b) h
  simp [densityStateForVectorPlus, densityStateForVectorMinus] at ha hb
  have huv : u * v = 0 := by nlinarith [ha]
  have huv2 : u ^ 2 = v ^ 2 := by nlinarith [hb]
  rcases mul_eq_zero.mp huv with hu | hv
  · rw [hu] at huv2 hunit
    nlinarith
  · rw [hv] at huv2 hunit
    nlinarith

/--
No normalized real rank-one detector is injective on the finite
real 2×2 density-state space.
-/
theorem realRankOneDetector_not_injective
    (u v : ℝ) (hunit : u ^ 2 + v ^ 2 = 1) :
    ¬ Function.Injective (realRankOneDetector u v) := by
  intro hinj
  exact densityStateForVectorPlus_ne_minus u v hunit
    (hinj (realRankOneDetector_same_on_constructed_states u v hunit))

/--
A trace-one perturbation of the maximally mixed state. The disk
condition s²+t² ≤ 1/4 is a sufficient positivity condition.
-/
def densityStateDisk (s t : ℝ) (h : s ^ 2 + t ^ 2 ≤ 1 / 4) :
    FiniteRealDensity2 where
  matrix := ⟨(1 / 2 : ℝ) + s, t, (1 / 2 : ℝ) - s⟩
  positive := by
    intro x y
    simp [RealSymmetricMatrix2.quadratic]
    let X : ℝ := x ^ 2 - y ^ 2
    let Y : ℝ := 2 * x * y
    let R : ℝ := x ^ 2 + y ^ 2
    have hXY : X ^ 2 + Y ^ 2 = R ^ 2 := by
      dsimp [X, Y, R]
      ring
    have hCauchy :
        (s * X + t * Y) ^ 2 ≤
          (s ^ 2 + t ^ 2) * (X ^ 2 + Y ^ 2) := by
      nlinarith [sq_nonneg (s * Y - t * X)]
    have hBound :
        (s * X + t * Y) ^ 2 ≤ (R / 2) ^ 2 := by
      calc
        (s * X + t * Y) ^ 2 ≤
            (s ^ 2 + t ^ 2) * (X ^ 2 + Y ^ 2) := hCauchy
        _ ≤ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2) :=
          mul_le_mul_of_nonneg_right h
            (add_nonneg (sq_nonneg X) (sq_nonneg Y))
        _ = (R / 2) ^ 2 := by rw [hXY]; ring
    have hR : 0 ≤ R := by
      dsimp [R]
      positivity
    have hLower : -(R / 2) ≤ s * X + t * Y := by
      nlinarith [hBound, hR]
    dsimp [X, Y, R] at hLower
    nlinarith
  trace_one := by
    norm_num [RealSymmetricMatrix2.HasTraceOne] <;> first | ring | trivial <;> first | ring | trivial

/-- Every real linear functional of the three matrix entries. -/
def realEntryLinearDetector (α β γ : ℝ)
    (ρ : FiniteRealDensity2) : ℝ :=
  α * ρ.matrix.a + β * ρ.matrix.b + γ * ρ.matrix.c

/--
On the trace-one real 2×2 density-state space, every linear
combination of the three matrix entries is non-injective.
The proof constructs a sufficiently small nonzero perturbation
orthogonal to the detector's coefficient vector on the trace-one plane.
-/
theorem realEntryLinearDetector_not_injective
    (α β γ : ℝ) :
    ¬ Function.Injective (realEntryLinearDetector α β γ) := by
  intro hinj
  let A : ℝ := α - γ
  by_cases hconstant : β = 0 ∧ A = 0
  · rcases hconstant with ⟨hβzero, hAzero⟩
    have hαγ : α = γ := by
      dsimp [A] at hAzero
      linarith
    let ρ₀ : FiniteRealDensity2 := densityStateA
    let ρ₁ : FiniteRealDensity2 :=
      densityStateDisk (1 / 4) 0 quarter_disk_bound
    have hread :
        realEntryLinearDetector α β γ ρ₀ =
          realEntryLinearDetector α β γ ρ₁ := by
      change α * (1 / 2 : ℝ) + β * 0 + γ * (1 / 2) =
        α * (1 / 2 + 1 / 4) + β * 0 + γ * (1 / 2 - 1 / 4)
      rw [hβzero, hαγ]
      ring
    have hstates : ρ₀ = ρ₁ := hinj hread
    have ha := congrArg
      (fun ρ : FiniteRealDensity2 => ρ.matrix.a) hstates
    norm_num [ρ₀, ρ₁, densityStateA, densityStateDisk] at ha
  · let scale : ℝ := 1 / (4 * (1 + |β| + |A|))
    have hden : 0 < 4 * (1 + |β| + |A|) := by positivity
    have hscale : 0 < scale := by
      dsimp [scale]
      positivity
    have hβ : |β| ≤ 1 + |β| + |A| := by
      nlinarith [abs_nonneg A]
    have hAabs : |A| ≤ 1 + |β| + |A| := by
      nlinarith [abs_nonneg β]
    have hsAbs : |scale * β| ≤ 1 / 4 := by
      calc
        |scale * β| = |β| / (4 * (1 + |β| + |A|)) := by
          rw [abs_mul, abs_of_pos hscale]
          dsimp [scale]
          ring
        _ ≤ 1 / 4 :=
          (div_le_iff₀ hden).2 (by nlinarith [hβ])
    have htAbs : |scale * A| ≤ 1 / 4 := by
      calc
        |scale * A| = |A| / (4 * (1 + |β| + |A|)) := by
          rw [abs_mul, abs_of_pos hscale]
          dsimp [scale]
          ring
        _ ≤ 1 / 4 :=
          (div_le_iff₀ hden).2 (by nlinarith [hAabs])
    have hsAbsBounds := abs_le.mp hsAbs
    have hsSq : (scale * β) ^ 2 ≤ 1 / 16 := by
      nlinarith [hsAbsBounds.1, hsAbsBounds.2]
    have htAbsBounds := abs_le.mp htAbs
    have htSq : (scale * A) ^ 2 ≤ 1 / 16 := by
      nlinarith [htAbsBounds.1, htAbsBounds.2]
    have hdisk : (scale * β) ^ 2 + (scale * A) ^ 2 ≤ 1 / 4 := by
      nlinarith
    have hnonzero : scale * β ≠ 0 ∨ scale * A ≠ 0 := by
      by_cases hβprod : scale * β = 0
      · by_cases hAprod : scale * A = 0
        · have hβzero : β = 0 :=
            (mul_eq_zero.mp hβprod).resolve_left (ne_of_gt hscale)
          have hAzero : A = 0 :=
            (mul_eq_zero.mp hAprod).resolve_left (ne_of_gt hscale)
          exact (hconstant ⟨hβzero, hAzero⟩).elim
        · exact Or.inr hAprod
      · exact Or.inl hβprod
    let ρ₀ : FiniteRealDensity2 := densityStateA
    let ρ₁ : FiniteRealDensity2 := densityStateDisk
      (scale * β) (-scale * A) (by nlinarith [hdisk])
    have hread :
        realEntryLinearDetector α β γ ρ₀ =
          realEntryLinearDetector α β γ ρ₁ := by
      change α * (1 / 2 : ℝ) + β * 0 + γ * (1 / 2) =
        α * (1 / 2 + scale * β) +
          β * (-scale * A) + γ * (1 / 2 - scale * β)
      dsimp [A]
      ring
    have hstates : ρ₀ = ρ₁ := hinj hread
    have ha := congrArg
      (fun ρ : FiniteRealDensity2 => ρ.matrix.a) hstates
    have hb := congrArg
      (fun ρ : FiniteRealDensity2 => ρ.matrix.b) hstates
    change (1 / 2 : ℝ) = 1 / 2 + scale * β at ha
    change (0 : ℝ) = -scale * A at hb
    rcases hnonzero with hs | ht
    · have : scale * β = 0 := by linarith [ha]
      exact hs this
    · have : scale * A = 0 := by linarith [hb]
      exact ht this

/--
A real entry-linear detector is constant on the entire trace-one
density-state space exactly when its diagonal coefficients agree
and its off-diagonal coefficient vanishes.
-/
theorem realEntryLinearDetector_constant_iff
    (α β γ : ℝ) :
    (∀ ρ₁ ρ₂ : FiniteRealDensity2,
      realEntryLinearDetector α β γ ρ₁ =
        realEntryLinearDetector α β γ ρ₂) ↔
      α = γ ∧ β = 0 := by
  constructor
  · intro h
    have hdiag := h densityStateA
      (densityStateDiagonalShift (1 / 4) abs_quarter_le_half)
    have hoff := h densityStateA
      (densityStateOffDiagonal (1 / 4) abs_quarter_le_half)
    constructor
    · simp [realEntryLinearDetector, densityStateA,
        densityStateDiagonalShift] at hdiag
      nlinarith
    · simp [realEntryLinearDetector, densityStateA,
        densityStateOffDiagonal] at hoff
      nlinarith
  · rintro ⟨hαγ, hβ⟩ ρ₁ ρ₂
    calc
      realEntryLinearDetector α β γ ρ₁ = α := by
        simp [realEntryLinearDetector, hβ, ← hαγ]
        rw [← mul_add, ρ₁.trace_one]
        ring
      _ = realEntryLinearDetector α β γ ρ₂ := by
        simp [realEntryLinearDetector, hβ, ← hαγ]
        rw [← mul_add, ρ₂.trace_one]
        ring

/--
A finite three-coordinate state constrained to the unit ball.
This is an abstract Bloch-ball state model; no complex matrix
representation is assumed in this definition.
-/
structure FiniteBlochBallState where
  x : ℝ
  y : ℝ
  z : ℝ
  valid : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1

/-- A real linear detector on the three Bloch-ball coordinates. -/
def blochBallLinearDetector (α β γ : ℝ)
    (ρ : FiniteBlochBallState) : ℝ :=
  α * ρ.x + β * ρ.y + γ * ρ.z

/-- The center of the unit Bloch ball. -/
def blochBallCenter : FiniteBlochBallState where
  x := 0
  y := 0
  z := 0
  valid := by norm_num

/--
Every real linear scalar detector on the three-dimensional unit ball
is non-injective. The proof uses a small nonzero perturbation
orthogonal to the detector coefficient vector.
-/
theorem blochBallLinearDetector_not_injective
    (α β γ : ℝ) :
    ¬ Function.Injective (blochBallLinearDetector α β γ) := by
  intro hinj
  by_cases hconstant : α = 0 ∧ β = 0
  · let ρ₁ : FiniteBlochBallState :=
      { x := 1 / 2, y := 0, z := 0, valid := by norm_num }
    have hread :
        blochBallLinearDetector α β γ blochBallCenter =
          blochBallLinearDetector α β γ ρ₁ := by
      simp [blochBallLinearDetector, blochBallCenter, ρ₁,
        hconstant.1, hconstant.2]
    have hstates : blochBallCenter = ρ₁ := hinj hread
    have hx := congrArg FiniteBlochBallState.x hstates
    norm_num [blochBallCenter, ρ₁] at hx
  · let scale : ℝ := 1 / (4 * (1 + |α| + |β| + |γ|))
    have hden : 0 < 4 * (1 + |α| + |β| + |γ|) := by positivity
    have hscale : 0 < scale := by
      dsimp [scale]
      positivity
    have hα : |α| ≤ 1 + |α| + |β| + |γ| := by
      nlinarith [abs_nonneg β, abs_nonneg γ]
    have hβ' : |β| ≤ 1 + |α| + |β| + |γ| := by
      nlinarith [abs_nonneg α, abs_nonneg γ]
    have hαAbs : |scale * α| ≤ 1 / 4 := by
      calc
        |scale * α| = |α| / (4 * (1 + |α| + |β| + |γ|)) := by
          rw [abs_mul, abs_of_pos hscale]
          dsimp [scale]
          ring
        _ ≤ 1 / 4 :=
          (div_le_iff₀ hden).2 (by nlinarith [hα])
    have hβAbs : |scale * β| ≤ 1 / 4 := by
      calc
        |scale * β| = |β| / (4 * (1 + |α| + |β| + |γ|)) := by
          rw [abs_mul, abs_of_pos hscale]
          dsimp [scale]
          ring
        _ ≤ 1 / 4 :=
          (div_le_iff₀ hden).2 (by nlinarith [hβ'])
    have hαAbsBounds := abs_le.mp hαAbs
    have hαSq : (scale * α) ^ 2 ≤ 1 / 16 := by
      nlinarith [hαAbsBounds.1, hαAbsBounds.2]
    have hβAbsBounds := abs_le.mp hβAbs
    have hβSq : (scale * β) ^ 2 ≤ 1 / 16 := by
      nlinarith [hβAbsBounds.1, hβAbsBounds.2]
    have hball : (scale * β) ^ 2 + (-scale * α) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 := by
      nlinarith
    have hnonzero : scale * β ≠ 0 ∨ scale * α ≠ 0 := by
      by_cases hβprod : scale * β = 0
      · by_cases hαprod : scale * α = 0
        · have hαzero : α = 0 :=
            (mul_eq_zero.mp hαprod).resolve_left (ne_of_gt hscale)
          have hβzero : β = 0 :=
            (mul_eq_zero.mp hβprod).resolve_left (ne_of_gt hscale)
          exact (hconstant ⟨hαzero, hβzero⟩).elim
        · exact Or.inr hαprod
      · exact Or.inl hβprod
    let ρ₁ : FiniteBlochBallState :=
      { x := scale * β, y := -scale * α, z := 0, valid := hball }
    have hread :
        blochBallLinearDetector α β γ blochBallCenter =
          blochBallLinearDetector α β γ ρ₁ := by
      change α * 0 + β * 0 + γ * 0 =
        α * (scale * β) + β * (-scale * α) + γ * 0
      ring
    have hstates : blochBallCenter = ρ₁ := hinj hread
    have hx := congrArg FiniteBlochBallState.x hstates
    have hy := congrArg FiniteBlochBallState.y hstates
    change (0 : ℝ) = scale * β at hx
    change (0 : ℝ) = -scale * α at hy
    rcases hnonzero with hβnz | hαnz
    · exact hβnz hx.symm
    · exact hαnz (by linarith [hy])

/--
A linear detector is constant on the entire unit ball exactly when
all three of its coefficients vanish.
-/
theorem blochBallLinearDetector_constant_iff
    (α β γ : ℝ) :
    (∀ ρ₁ ρ₂ : FiniteBlochBallState,
      blochBallLinearDetector α β γ ρ₁ =
        blochBallLinearDetector α β γ ρ₂) ↔
      α = 0 ∧ β = 0 ∧ γ = 0 := by
  constructor
  · intro h
    have hx := h blochBallCenter
      ({ x := 1 / 2, y := 0, z := 0, valid := by norm_num } :
        FiniteBlochBallState)
    have hy := h blochBallCenter
      ({ x := 0, y := 1 / 2, z := 0, valid := by norm_num } :
        FiniteBlochBallState)
    have hz := h blochBallCenter
      ({ x := 0, y := 0, z := 1 / 2, valid := by norm_num } :
        FiniteBlochBallState)
    simp [blochBallLinearDetector, blochBallCenter] at hx hy hz
    constructor
    · nlinarith
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨rfl, rfl, rfl⟩ ρ₁ ρ₂
    simp [blochBallLinearDetector]

/--
Rank-one intensity detector in Bloch coordinates for the normalized
complex vector (p + i q, r + i s). This is the real-coordinate
expansion of the expectation value against its rank-one projector.
-/
def complexRankOneBlochDetector (p q r s : ℝ)
    (ρ : FiniteBlochBallState) : ℝ :=
  ((p ^ 2 + q ^ 2) * (1 + ρ.z) +
    (r ^ 2 + s ^ 2) * (1 - ρ.z)) / 2 +
    (p * r + q * s) * ρ.x + (p * s - q * r) * ρ.y

/--
For a normalized complex detector vector, its Bloch-coordinate
intensity is one-half plus a real linear functional of the Bloch vector.
-/
theorem complexRankOneBlochDetector_eq_const_add_linear
    (p q r s : ℝ) (ρ : FiniteBlochBallState) :
    complexRankOneBlochDetector p q r s ρ =
      ((p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2) +
        blochBallLinearDetector
          (p * r + q * s) (p * s - q * r)
          ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ := by
  simp [complexRankOneBlochDetector, blochBallLinearDetector]
  ring

/--
Every complex rank-one intensity detector, expressed in Bloch
coordinates, is non-injective on the three-dimensional unit ball.
This remains a Bloch-coordinate statement; the state-to-Hermitian-
matrix equivalence is not formalized in this module.
-/
theorem complexRankOneBlochDetector_not_injective
    (p q r s : ℝ) :
    ¬ Function.Injective (complexRankOneBlochDetector p q r s) := by
  intro hinj
  let α : ℝ := p * r + q * s
  let β : ℝ := p * s - q * r
  let γ : ℝ := (p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2
  have hlin : Function.Injective (blochBallLinearDetector α β γ) := by
    intro ρ₁ ρ₂ hread
    apply hinj
    calc
      complexRankOneBlochDetector p q r s ρ₁ =
          (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 +
            blochBallLinearDetector α β γ ρ₁ := by
              simpa [α, β, γ] using
                complexRankOneBlochDetector_eq_const_add_linear
                  p q r s ρ₁
      _ = (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 +
            blochBallLinearDetector α β γ ρ₂ :=
              congrArg
                (fun x : ℝ => (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 + x)
                hread
      _ = complexRankOneBlochDetector p q r s ρ₂ := by
              simpa [α, β, γ] using
                (complexRankOneBlochDetector_eq_const_add_linear
                  p q r s ρ₂).symm
  exact blochBallLinearDetector_not_injective α β γ hlin

/--
The three Bloch coefficients of a normalized complex rank-one
detector form a unit vector. This is the finite two-component
pure-state/Bloch-sphere identity.
-/
theorem complexRankOneBlochCoefficients_unit
    (p q r s : ℝ)
    (hunit : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 1) :
    (2 * (p * r + q * s)) ^ 2 +
      (2 * (p * s - q * r)) ^ 2 +
      (p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) ^ 2 = 1 := by
  calc
    (2 * (p * r + q * s)) ^ 2 +
        (2 * (p * s - q * r)) ^ 2 +
        (p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) ^ 2 =
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hunit]; norm_num

/--
A trace-one 2×2 Hermitian matrix encoded by its real diagonal entries
and the real and imaginary parts of its off-diagonal entry. The
positivity field is the determinant criterion
re² + im² ≤ a*d for this trace-one Hermitian model.
-/
structure FiniteHermitianDensity2 where
  a : ℝ
  d : ℝ
  re : ℝ
  im : ℝ
  trace_one : a + d = 1
  positive : re ^ 2 + im ^ 2 ≤ a * d

/-- The first diagonal entry of a trace-one positive Hermitian state is nonnegative. -/
theorem finiteHermitianDensity_a_nonneg
    (ρ : FiniteHermitianDensity2) : 0 ≤ ρ.a := by
  by_contra h
  have ha : ρ.a < 0 := lt_of_not_ge h
  have hd : 0 < ρ.d := by linarith [ρ.trace_one]
  have hprod : ρ.a * ρ.d < 0 := mul_neg_of_neg_of_pos ha hd
  have hprod_nonneg : 0 ≤ ρ.a * ρ.d :=
    le_trans (add_nonneg (sq_nonneg ρ.re) (sq_nonneg ρ.im))
      ρ.positive
  linarith

/-- The second diagonal entry of a trace-one positive Hermitian state is nonnegative. -/
theorem finiteHermitianDensity_d_nonneg
    (ρ : FiniteHermitianDensity2) : 0 ≤ ρ.d := by
  by_contra h
  have hd : ρ.d < 0 := lt_of_not_ge h
  have ha : 0 < ρ.a := by linarith [ρ.trace_one]
  have hprod : ρ.a * ρ.d < 0 := mul_neg_of_pos_of_neg ha hd
  have hprod_nonneg : 0 ≤ ρ.a * ρ.d :=
    le_trans (add_nonneg (sq_nonneg ρ.re) (sq_nonneg ρ.im))
      ρ.positive
  linarith


/--
The real quadratic form of the encoded Hermitian matrix
[[a, re - i im], [re + i im, d]] on a complex vector
(u₁ + i u₂, v₁ + i v₂).
-/
def FiniteHermitianDensity2.quadratic
    (ρ : FiniteHermitianDensity2)
    (u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  ρ.a * (u₁ ^ 2 + u₂ ^ 2) +
    ρ.d * (v₁ ^ 2 + v₂ ^ 2) +
    2 * ρ.re * (u₁ * v₁ + u₂ * v₂) +
    2 * ρ.im * (u₁ * v₂ - u₂ * v₁)

/--
The determinant positivity condition for a trace-one Hermitian 2×2
matrix implies nonnegativity of its quadratic form on every complex
two-component vector.
-/
theorem finiteHermitianDensity_quadratic_nonneg
    (ρ : FiniteHermitianDensity2)
    (u₁ u₂ v₁ v₂ : ℝ) :
    0 ≤ ρ.quadratic u₁ u₂ v₁ v₂ := by
  by_cases ha : 0 < ρ.a
  · have hcoef :
        0 ≤ ρ.d - (ρ.re ^ 2 + ρ.im ^ 2) / ρ.a := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ ha).2
      nlinarith [ρ.positive]
    have hfactor :
        ρ.quadratic u₁ u₂ v₁ v₂ =
          ρ.a *
            ((u₁ + (ρ.re * v₁ + ρ.im * v₂) / ρ.a) ^ 2 +
             (u₂ + (ρ.re * v₂ - ρ.im * v₁) / ρ.a) ^ 2) +
          (ρ.d - (ρ.re ^ 2 + ρ.im ^ 2) / ρ.a) *
            (v₁ ^ 2 + v₂ ^ 2) := by
      unfold FiniteHermitianDensity2.quadratic
      field_simp [ne_of_gt ha]
      ring
    rw [hfactor]
    exact add_nonneg
      (mul_nonneg (le_of_lt ha)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hcoef (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  · have ha0 : ρ.a = 0 := by
      have hnonneg := finiteHermitianDensity_a_nonneg ρ
      linarith
    have hpos := ρ.positive
    rw [ha0] at hpos
    have hre : ρ.re = 0 := by
      nlinarith [sq_nonneg ρ.im]
    have him : ρ.im = 0 := by
      nlinarith [sq_nonneg ρ.re]
    have hd : ρ.d = 1 := by
      linarith [ρ.trace_one]
    simp [FiniteHermitianDensity2.quadratic, ha0, hre, him, hd] <;>
      positivity


/-- Quadratic-form definition of positive semidefiniteness for this Hermitian model. -/
def FiniteHermitianDensity2.IsPositiveSemidefinite
    (ρ : FiniteHermitianDensity2) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : ℝ, 0 ≤ ρ.quadratic u₁ u₂ v₁ v₂

/-- Every encoded Hermitian density state is positive semidefinite. -/
theorem finiteHermitianDensity_isPositiveSemidefinite
    (ρ : FiniteHermitianDensity2) :
    ρ.IsPositiveSemidefinite := by
  intro u₁ u₂ v₁ v₂
  exact finiteHermitianDensity_quadratic_nonneg ρ u₁ u₂ v₁ v₂

/--
Convert a valid Bloch-ball point to the corresponding trace-one
Hermitian 2×2 matrix data.
-/
def blochBallToHermitianDensity
    (ρ : FiniteBlochBallState) : FiniteHermitianDensity2 where
  a := (1 + ρ.z) / 2
  d := (1 - ρ.z) / 2
  re := ρ.x / 2
  im := ρ.y / 2
  trace_one := by ring
  positive := by
    have h := ρ.valid
    nlinarith

/--
Convert trace-one Hermitian 2×2 matrix data satisfying the determinant
positivity criterion to its Bloch-ball coordinates.
-/
def hermitianDensityToBlochBall
    (ρ : FiniteHermitianDensity2) : FiniteBlochBallState where
  x := 2 * ρ.re
  y := 2 * ρ.im
  z := ρ.a - ρ.d
  valid := by
    have h := ρ.positive
    have ht := ρ.trace_one
    nlinarith [sq_nonneg (ρ.a + ρ.d)]

/-- Bloch conversion followed by matrix conversion recovers the state. -/
theorem hermitianDensity_bloch_roundtrip
    (ρ : FiniteHermitianDensity2) :
    blochBallToHermitianDensity (hermitianDensityToBlochBall ρ) = ρ := by
  cases ρ with
  | mk a d re im trace_one positive =>
    simp [blochBallToHermitianDensity, hermitianDensityToBlochBall]
    constructor <;> nlinarith [trace_one]

/-- Matrix conversion followed by Bloch conversion recovers the point. -/
theorem blochBall_hermitian_roundtrip
    (ρ : FiniteBlochBallState) :
    hermitianDensityToBlochBall (blochBallToHermitianDensity ρ) = ρ := by
  cases ρ with
  | mk x y z valid =>
    simp only [blochBallToHermitianDensity, hermitianDensityToBlochBall]
    constructor
    · ring
    constructor
    · ring
    · ring

/--
Rank-one intensity on Hermitian matrix data. The encoded matrix is
[[a, re - i im], [re + i im, d]], and the detector vector is
(p + i q, r + i s).
-/
def hermitianRankOneDetector (p q r s : ℝ)
    (ρ : FiniteHermitianDensity2) : ℝ :=
  (p ^ 2 + q ^ 2) * ρ.a +
    (r ^ 2 + s ^ 2) * ρ.d +
    2 * (p * r + q * s) * ρ.re +
    2 * (p * s - q * r) * ρ.im

/-- The Hermitian-matrix detector agrees with its Bloch-coordinate formula. -/
theorem hermitianRankOneDetector_eq_bloch
    (p q r s : ℝ) (ρ : FiniteBlochBallState) :
    hermitianRankOneDetector p q r s
        (blochBallToHermitianDensity ρ) =
      complexRankOneBlochDetector p q r s ρ := by
  simp [hermitianRankOneDetector, blochBallToHermitianDensity,
    complexRankOneBlochDetector]
  ring

/--
For every complex two-component detector vector, the rank-one
intensity detector is non-injective on the finite trace-one Hermitian
2×2 density-state model.
-/
theorem hermitianRankOneDetector_not_injective
    (p q r s : ℝ) :
    ¬ Function.Injective (hermitianRankOneDetector p q r s) := by
  intro hinj
  have hlin : Function.Injective (complexRankOneBlochDetector p q r s) := by
    intro ρ₁ ρ₂ hread
    have hmatrix :
        blochBallToHermitianDensity ρ₁ =
          blochBallToHermitianDensity ρ₂ := hinj (by
      calc
        hermitianRankOneDetector p q r s
            (blochBallToHermitianDensity ρ₁) =
            complexRankOneBlochDetector p q r s ρ₁ :=
          hermitianRankOneDetector_eq_bloch p q r s ρ₁
        _ = complexRankOneBlochDetector p q r s ρ₂ := hread
        _ = hermitianRankOneDetector p q r s
            (blochBallToHermitianDensity ρ₂) :=
          (hermitianRankOneDetector_eq_bloch p q r s ρ₂).symm)
    have hstate := congrArg hermitianDensityToBlochBall hmatrix
    simpa [blochBall_hermitian_roundtrip] using hstate
  exact complexRankOneBlochDetector_not_injective p q r s hlin

/--
Expectation of a general Hermitian 2×2 observable
[[α, β - i γ], [β + i γ, δ]] on a Hermitian density state.
-/
def hermitianLinearDetector (α β γ δ : ℝ)
    (ρ : FiniteHermitianDensity2) : ℝ :=
  α * ρ.a + δ * ρ.d + 2 * β * ρ.re + 2 * γ * ρ.im

/-- A Hermitian observable expectation is affine-linear in Bloch coordinates. -/
theorem hermitianLinearDetector_eq_bloch
    (α β γ δ : ℝ) (ρ : FiniteBlochBallState) :
    hermitianLinearDetector α β γ δ
        (blochBallToHermitianDensity ρ) =
      (α + δ) / 2 +
        blochBallLinearDetector β γ ((α - δ) / 2) ρ := by
  simp [hermitianLinearDetector, blochBallToHermitianDensity,
    blochBallLinearDetector]
  ring

/--
No single real-valued Hermitian observable expectation can distinguish
all states in the finite 2×2 complex Hermitian density-state model.
This includes rank-one intensity detectors as a special case.
-/
theorem hermitianLinearDetector_not_injective
    (α β γ δ : ℝ) :
    ¬ Function.Injective (hermitianLinearDetector α β γ δ) := by
  intro hinj
  have hlin : Function.Injective
      (blochBallLinearDetector β γ ((α - δ) / 2)) := by
    intro ρ₁ ρ₂ hread
    have hmatrix :
        blochBallToHermitianDensity ρ₁ =
          blochBallToHermitianDensity ρ₂ := hinj (by
      calc
        hermitianLinearDetector α β γ δ
            (blochBallToHermitianDensity ρ₁) =
            (α + δ) / 2 +
              blochBallLinearDetector β γ ((α - δ) / 2) ρ₁ :=
          hermitianLinearDetector_eq_bloch α β γ δ ρ₁
        _ = (α + δ) / 2 +
              blochBallLinearDetector β γ ((α - δ) / 2) ρ₂ := by
          rw [hread]
        _ = hermitianLinearDetector α β γ δ
            (blochBallToHermitianDensity ρ₂) :=
          (hermitianLinearDetector_eq_bloch α β γ δ ρ₂).symm)
    have hstate := congrArg hermitianDensityToBlochBall hmatrix
    simpa [blochBall_hermitian_roundtrip] using hstate
  exact blochBallLinearDetector_not_injective β γ ((α - δ) / 2) hlin

/-- A rank-one intensity detector is a special Hermitian observable. -/
theorem hermitianRankOneDetector_eq_hermitianLinearDetector
    (p q r s : ℝ) (ρ : FiniteHermitianDensity2) :
    hermitianRankOneDetector p q r s ρ =
      hermitianLinearDetector
        (p ^ 2 + q ^ 2) (p * r + q * s)
        (p * s - q * r) (r ^ 2 + s ^ 2) ρ := by
  rfl

/-- Rank-one detector non-injectivity follows from the general
Hermitian-observable theorem. -/
theorem hermitianRankOneDetector_not_injective_of_general
    (p q r s : ℝ) :
    ¬ Function.Injective (hermitianRankOneDetector p q r s) := by
  intro hinj
  have hgen : Function.Injective
      (hermitianLinearDetector
        (p ^ 2 + q ^ 2) (p * r + q * s)
        (p * s - q * r) (r ^ 2 + s ^ 2)) := by
    intro ρ₁ ρ₂ hread
    apply hinj
    calc
      hermitianRankOneDetector p q r s ρ₁ =
          hermitianLinearDetector
            (p ^ 2 + q ^ 2) (p * r + q * s)
            (p * s - q * r) (r ^ 2 + s ^ 2) ρ₁ :=
        hermitianRankOneDetector_eq_hermitianLinearDetector p q r s ρ₁
      _ = hermitianLinearDetector
            (p ^ 2 + q ^ 2) (p * r + q * s)
            (p * s - q * r) (r ^ 2 + s ^ 2) ρ₂ := hread
      _ = hermitianRankOneDetector p q r s ρ₂ :=
        (hermitianRankOneDetector_eq_hermitianLinearDetector p q r s ρ₂).symm
  exact hermitianLinearDetector_not_injective
    (p ^ 2 + q ^ 2) (p * r + q * s)
    (p * s - q * r) (r ^ 2 + s ^ 2) hgen

/-- Raw real-coordinate data for a 2×2 Hermitian matrix. -/
structure HermitianMatrix2Entries where
  a : ℝ
  d : ℝ
  re : ℝ
  im : ℝ

/-- Trace-one condition for raw Hermitian matrix entries. -/
def HermitianMatrix2Entries.HasTraceOne
    (H : HermitianMatrix2Entries) : Prop :=
  H.a + H.d = 1

/-- The complex-vector quadratic form of raw Hermitian matrix entries. -/
def HermitianMatrix2Entries.quadratic
    (H : HermitianMatrix2Entries)
    (u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  H.a * (u₁ ^ 2 + u₂ ^ 2) +
    H.d * (v₁ ^ 2 + v₂ ^ 2) +
    2 * H.re * (u₁ * v₁ + u₂ * v₂) +
    2 * H.im * (u₁ * v₂ - u₂ * v₁)

/-- Quadratic-form positive semidefiniteness for raw Hermitian entries. -/
def HermitianMatrix2Entries.IsPositiveSemidefinite
    (H : HermitianMatrix2Entries) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : ℝ, 0 ≤ H.quadratic u₁ u₂ v₁ v₂

/--
For a trace-one 2×2 Hermitian matrix, positive semidefiniteness
implies the nonnegative determinant condition.
-/
theorem HermitianMatrix2Entries.det_nonneg_of_positive
    (H : HermitianMatrix2Entries)
    (htrace : H.HasTraceOne)
    (hpos : H.IsPositiveSemidefinite) :
    H.re ^ 2 + H.im ^ 2 ≤ H.a * H.d := by
  have ha : 0 ≤ H.a := by
    have h := hpos 1 0 0 0
    simp [HermitianMatrix2Entries.quadratic] at h
    simpa using h
  by_cases hapos : 0 < H.a
  · have htest := hpos (-H.re / H.a) (H.im / H.a) 1 0
    have hcalc :
        H.quadratic (-H.re / H.a) (H.im / H.a) 1 0 =
          H.d - (H.re ^ 2 + H.im ^ 2) / H.a := by
      unfold HermitianMatrix2Entries.quadratic
      field_simp [ne_of_gt hapos]
      ring
    rw [hcalc] at htest
    have hdiv : (H.re ^ 2 + H.im ^ 2) / H.a ≤ H.d := by
      linarith
    have hmul := (div_le_iff₀ hapos).mp hdiv
    nlinarith
  · have ha0 : H.a = 0 := by linarith
    have hd : H.d = 1 := by
      dsimp [HermitianMatrix2Entries.HasTraceOne] at htrace
      linarith
    have hre : H.re = 0 := by
      by_contra hne
      have htest := hpos (-1 / H.re) 0 1 0
      have hcalc :
          H.quadratic (-1 / H.re) 0 1 0 = -1 := by
        unfold HermitianMatrix2Entries.quadratic
        rw [ha0, hd]
        field_simp [hne]
        ring
      rw [hcalc] at htest
      norm_num at htest
    have him : H.im = 0 := by
      by_contra hne
      have htest := hpos 0 (1 / H.im) 1 0
      have hcalc :
          H.quadratic 0 (1 / H.im) 1 0 = -1 := by
        unfold HermitianMatrix2Entries.quadratic
        rw [ha0, hd]
        field_simp [hne]
        ring
      rw [hcalc] at htest
      norm_num at htest
    rw [hre, him, ha0]
    simp

/--
The determinant condition on trace-one Hermitian entries implies
quadratic-form positive semidefiniteness.
-/
theorem HermitianMatrix2Entries.positive_of_det_nonneg
    (H : HermitianMatrix2Entries)
    (htrace : H.HasTraceOne)
    (hdet : H.re ^ 2 + H.im ^ 2 ≤ H.a * H.d) :
    H.IsPositiveSemidefinite := by
  let ρ : FiniteHermitianDensity2 :=
    ⟨H.a, H.d, H.re, H.im, htrace, hdet⟩
  intro u₁ u₂ v₁ v₂
  have h := finiteHermitianDensity_quadratic_nonneg ρ u₁ u₂ v₁ v₂
  simpa [ρ, FiniteHermitianDensity2.quadratic,
    HermitianMatrix2Entries.quadratic] using h

/--
Exact 2×2 Hermitian positivity criterion at trace one:
the matrix is positive semidefinite exactly when
re² + im² ≤ a*d.
-/
theorem HermitianMatrix2Entries.positive_iff_det_nonneg
    (H : HermitianMatrix2Entries)
    (htrace : H.HasTraceOne) :
    H.IsPositiveSemidefinite ↔
      H.re ^ 2 + H.im ^ 2 ≤ H.a * H.d := by
  constructor
  · exact H.det_nonneg_of_positive htrace
  · exact H.positive_of_det_nonneg htrace

/--
A Hermitian observable has constant expectation on every trace-one
density state exactly when it is a scalar multiple of the identity.
-/
theorem hermitianLinearDetector_constant_iff
    (α β γ δ : ℝ) :
    (∀ ρ₁ ρ₂ : FiniteHermitianDensity2,
      hermitianLinearDetector α β γ δ ρ₁ =
        hermitianLinearDetector α β γ δ ρ₂) ↔
      α = δ ∧ β = 0 ∧ γ = 0 := by
  constructor
  · intro h
    have hBloch :
        ∀ ρ₁ ρ₂ : FiniteBlochBallState,
          blochBallLinearDetector β γ ((α - δ) / 2) ρ₁ =
            blochBallLinearDetector β γ ((α - δ) / 2) ρ₂ := by
      intro ρ₁ ρ₂
      have hdet := h
        (blochBallToHermitianDensity ρ₁)
        (blochBallToHermitianDensity ρ₂)
      have hleft :=
        hermitianLinearDetector_eq_bloch α β γ δ ρ₁
      have hright :=
        hermitianLinearDetector_eq_bloch α β γ δ ρ₂
      rw [hleft, hright] at hdet
      linarith
    have hcoeff :=
      (blochBallLinearDetector_constant_iff
        β γ ((α - δ) / 2)).mp hBloch
    exact ⟨by linarith [hcoeff.2.2], hcoeff.1, hcoeff.2.1⟩
  · rintro ⟨hαδ, hβ, hγ⟩ ρ₁ ρ₂
    calc
      hermitianLinearDetector α β γ δ ρ₁ = α := by
        simp [hermitianLinearDetector, hβ, hγ, hαδ]
        rw [← mul_add, ρ₁.trace_one]
        ring
      _ = hermitianLinearDetector α β γ δ ρ₂ := by
        simp [hermitianLinearDetector, hβ, hγ, hαδ]
        rw [← mul_add, ρ₂.trace_one]
        ring

end

end CRPCRD.Omnidirectional
