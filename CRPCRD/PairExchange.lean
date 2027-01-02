import Mathlib

/-!
# Oriented exchange on the real pair plane

This module formalizes the coordinate model of Sections 7.1–7.4 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

The quarter-turn exchange on a real pair plane is orthogonal,
orientation-preserving, and squares to minus the identity. Every
2×2 real skew-symmetric generator is a unique real multiple of this
exchange. The results are coordinate statements on ℝ²; they do not
derive the physical postulates of CRP.
-/

namespace CRPCRD

noncomputable section

/-- A real pair in balance–contrast coordinates. -/
abbrev RealPair := ℝ × ℝ

/-- The squared Euclidean norm of a real pair. -/
def pairNormSq (x : RealPair) : ℝ :=
  x.1 ^ 2 + x.2 ^ 2

/-- The oriented quarter-turn exchange (b,c) ↦ (-c,b). -/
def pairExchange (x : RealPair) : RealPair :=
  (-x.2, x.1)

/-- The exchange squares to minus the identity. -/
theorem pairExchange_square (x : RealPair) :
    pairExchange (pairExchange x) = -x := by
  rcases x with ⟨a, b⟩
  rfl

/-- The exchange preserves the positive quadratic norm. -/
theorem pairExchange_normSq (x : RealPair) :
    pairNormSq (pairExchange x) = pairNormSq x := by
  simp [pairNormSq, pairExchange]
  ring

/-- The exchange matrix in the standard ordered basis of ℝ². -/
def pairJMatrix (i j : Fin 2) : ℝ :=
  if i = 0 then
    if j = 1 then -1 else 0
  else if j = 0 then 1 else 0

/-- The exchange matrix has determinant one. -/
theorem pairJMatrix_det :
    pairJMatrix 0 0 * pairJMatrix 1 1 -
      pairJMatrix 0 1 * pairJMatrix 1 0 = 1 := by
  norm_num [pairJMatrix]

/-- A scalar multiple of the oriented exchange matrix. -/
def pairGenerator (ω : ℝ) (i j : Fin 2) : ℝ :=
  ω * pairJMatrix i j

/--
Every real 2×2 skew-symmetric matrix has zero diagonal and opposite
off-diagonal entries.
-/
theorem skew2_matrix_entries
    (G : Fin 2 → Fin 2 → ℝ)
    (hskew : ∀ i j, G i j = -G j i) :
    G 0 0 = 0 ∧ G 0 1 = -G 1 0 ∧ G 1 1 = 0 := by
  have h00 := hskew 0 0
  have h01 := hskew 0 1
  have h11 := hskew 1 1
  constructor
  · linarith
  constructor
  · exact h01
  · linarith

/--
Coordinate form of Theorem 7.3: every skew-symmetric generator on
the real pair plane is a scalar multiple of the oriented exchange.
-/
theorem skew2_generator_is_pair_exchange
    (G : Fin 2 → Fin 2 → ℝ)
    (hskew : ∀ i j, G i j = -G j i) :
    ∃ ω : ℝ, ∀ i j, G i j = pairGenerator ω i j := by
  obtain ⟨h00, h01, h11⟩ := skew2_matrix_entries G hskew
  refine ⟨G 1 0, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pairGenerator, pairJMatrix] <;> linarith

/-- The angular rate in the skew-generator representation is unique. -/
theorem skew2_generator_parameter_unique
    (G : Fin 2 → Fin 2 → ℝ) (ω₁ ω₂ : ℝ)
    (h₁ : ∀ i j, G i j = pairGenerator ω₁ i j)
    (h₂ : ∀ i j, G i j = pairGenerator ω₂ i j) :
    ω₁ = ω₂ := by
  have h₁₀ := h₁ 1 0
  have h₂₀ := h₂ 1 0
  simp [pairGenerator, pairJMatrix] at h₁₀ h₂₀
  exact h₁₀.symm.trans h₂₀


/-- A real two-dimensional matrix has a unique scalar representation
by the oriented pair-exchange generator exactly when it is
skew-symmetric. This combines existence and parameter uniqueness into
a complete finite-dimensional classification.

**Assumptions:** an arbitrary real matrix indexed by Fin 2; no
continuity, norm, or nonzero-generator assumption is imposed. -/
theorem skew2_generator_existsUnique_iff_skew
    (G : Fin 2 → Fin 2 → ℝ) :
    (∃! ω : ℝ, ∀ i j, G i j = pairGenerator ω i j) ↔
      ∀ i j, G i j = -G j i := by
  constructor
  · rintro ⟨ω, hω, huniq⟩ i j
    have h00 := hω 0 0
    have h01 := hω 0 1
    have h10 := hω 1 0
    have h11 := hω 1 1
    simp [pairGenerator, pairJMatrix] at h00 h01 h10 h11
    fin_cases i <;> fin_cases j <;>
      simp [h00, h01, h10, h11]
  · intro hskew
    obtain ⟨ω, hω⟩ := skew2_generator_is_pair_exchange G hskew
    refine ⟨ω, hω, ?_⟩
    intro ω' hω'
    exact (skew2_generator_parameter_unique G ω ω' hω hω').symm

/-- The complex number corresponding to a real pair. -/
def pairToComplex (x : RealPair) : ℂ :=
  ⟨x.1, x.2⟩

/--
Under the balance–contrast identification, oriented pair exchange
is multiplication by the imaginary unit.
-/
theorem pairExchange_complexCorrespondence (x : RealPair) :
    pairToComplex (pairExchange x) =
      Complex.I * pairToComplex x := by
  apply Complex.ext <;> simp [pairToComplex, pairExchange, Complex.mul_re, Complex.mul_im]

/--
A rotation with coefficients c and s preserves the pair norm whenever
c²+s²=1. This is the algebraic norm-preservation identity underlying
the continuous pair-exchange flow.
-/
def pairRotation (c s : ℝ) (x : RealPair) : RealPair :=
  (c * x.1 - s * x.2, s * x.1 + c * x.2)

theorem pairRotation_normSq
    (c s : ℝ) (hunit : c ^ 2 + s ^ 2 = 1)
    (x : RealPair) :
    pairNormSq (pairRotation c s x) = pairNormSq x := by
  simp [pairNormSq, pairRotation]
  nlinarith

/-- A planar pair rotation preserves the squared Euclidean norm
for every vector if and only if its determinant factor is one. Thus
the unit-circle condition on the coefficients is not merely sufficient
but is forced by global norm preservation.

**Assumptions:** arbitrary real coefficients and all vectors in the
finite real pair plane; no prior normalization is assumed. -/
theorem pairRotation_normSq_iff_unit_determinant
    (c s : ℝ) :
    (∀ x : RealPair,
      pairNormSq (pairRotation c s x) = pairNormSq x) ↔
        c ^ 2 + s ^ 2 = 1 := by
  constructor
  · intro h
    have h₁ := h (1, 0)
    simp [pairNormSq, pairRotation] at h₁
    nlinarith
  · intro h x
    exact pairRotation_normSq c s h x

/-- A planar pair rotation preserves the Euclidean inner product
of every ordered pair of vectors if and only if its determinant
factor is one. This characterizes orthogonality through the full
bilinear pairing, rather than only through diagonal norm values.

**Assumptions:** arbitrary real rotation coefficients and all pairs
of vectors in the finite real pair plane; no normalization is assumed. -/
theorem pairRotation_innerProduct_iff_unit_determinant
    (c s : ℝ) :
    (∀ x y : RealPair,
      (pairRotation c s x).1 * (pairRotation c s y).1 +
          (pairRotation c s x).2 * (pairRotation c s y).2 =
        x.1 * y.1 + x.2 * y.2) ↔
      c ^ 2 + s ^ 2 = 1 := by
  constructor
  · intro h
    have hdiag := h (1, 0) (1, 0)
    simp [pairRotation] at hdiag
    nlinarith
  · intro h x y
    have hscale :
        (pairRotation c s x).1 * (pairRotation c s y).1 +
            (pairRotation c s x).2 * (pairRotation c s y).2 =
          (c ^ 2 + s ^ 2) * (x.1 * y.1 + x.2 * y.2) := by
      simp [pairRotation]
      ring
    rw [hscale, h]
    ring

/-- Composition law for two real planar rotations. -/
theorem pairRotation_compose
    (c₁ s₁ c₂ s₂ : ℝ) (x : RealPair) :
    pairRotation c₁ s₁ (pairRotation c₂ s₂ x) =
      pairRotation (c₁ * c₂ - s₁ * s₂)
        (s₁ * c₂ + c₁ * s₂) x := by
  ext <;> simp [pairRotation] <;> ring

/-- Pointwise equality of two planar pair rotations forces equality
of both rotation coefficients, and conversely equal coefficients give
the same transformation.

**Assumptions:** arbitrary real coefficient pairs and equality on every
vector of the finite real pair plane; no unit-determinant or
nondegeneracy condition is imposed. -/
theorem pairRotation_pointwise_eq_iff_coefficients_eq
    (c₁ s₁ c₂ s₂ : ℝ) :
    (∀ x : RealPair, pairRotation c₁ s₁ x = pairRotation c₂ s₂ x) ↔
      c₁ = c₂ ∧ s₁ = s₂ := by
  constructor
  · intro h
    have h₁ := h (1, 0)
    simpa [pairRotation] using h₁
  · rintro ⟨hc, hs⟩ x
    simp [pairRotation, hc, hs]

/-- A planar pair rotation scales every oriented two-vector area
by the determinant factor c²+s². In particular, the unit-circle
coefficients of the exchange flow preserve oriented area, not only
individual vector norms.

**Assumptions:** arbitrary real rotation coefficients and two real
balance–contrast vectors; no unit-norm condition is needed for the
scaling identity. -/
theorem pairRotation_determinant_scaling
    (c s : ℝ) (x y : RealPair) :
    (pairRotation c s x).1 * (pairRotation c s y).2 -
        (pairRotation c s x).2 * (pairRotation c s y).1 =
      (c ^ 2 + s ^ 2) * (x.1 * y.2 - x.2 * y.1) := by
  simp [pairRotation]
  ring

/-- A planar pair rotation preserves every oriented two-vector area
if and only if its determinant factor is one. Unlike the scaling identity,
this characterizes area preservation from its action on all pairs.

**Assumptions:** arbitrary real coefficients and all pairs of vectors
in the finite real pair plane; no normalization is assumed. -/
theorem pairRotation_orientedArea_iff_unit_determinant
    (c s : ℝ) :
    (∀ x y : RealPair,
      (pairRotation c s x).1 * (pairRotation c s y).2 -
          (pairRotation c s x).2 * (pairRotation c s y).1 =
        x.1 * y.2 - x.2 * y.1) ↔
      c ^ 2 + s ^ 2 = 1 := by
  constructor
  · intro h
    have hxy := h (1, 0) (0, 1)
    rw [pairRotation_determinant_scaling] at hxy
    norm_num at hxy
    exact hxy
  · intro h x y
    rw [pairRotation_determinant_scaling, h]
    ring

/-- Two successive planar pair rotations scale every oriented
two-vector area by the product of their determinant factors. This is
the multiplicative composition law for area distortion and does not
require either rotation to preserve the Euclidean norm.

**Assumptions:** arbitrary real coefficients for both rotations and
two arbitrary real balance–contrast vectors. -/
theorem pairRotation_compose_area_scaling
    (c₁ s₁ c₂ s₂ : ℝ) (x y : RealPair) :
    (pairRotation c₁ s₁ (pairRotation c₂ s₂ x)).1 *
        (pairRotation c₁ s₁ (pairRotation c₂ s₂ y)).2 -
      (pairRotation c₁ s₁ (pairRotation c₂ s₂ x)).2 *
        (pairRotation c₁ s₁ (pairRotation c₂ s₂ y)).1 =
      ((c₁ ^ 2 + s₁ ^ 2) * (c₂ ^ 2 + s₂ ^ 2)) *
        (x.1 * y.2 - x.2 * y.1) := by
  rw [pairRotation_compose c₁ s₁ c₂ s₂ x,
    pairRotation_compose c₁ s₁ c₂ s₂ y]
  rw [pairRotation_determinant_scaling]
  ring

/-- Continuous-angle rotation written in balance–contrast coordinates. -/
def pairExchangeFlow (ω t : ℝ) (x : RealPair) : RealPair :=
  pairRotation (Real.cos (ω * t)) (Real.sin (ω * t)) x

/-- A real planar rotation is bijective exactly when its determinant
factor is nonzero. In the degenerate case both coefficients vanish and
the map collapses the plane; otherwise the inverse is the rotation with
coefficients (c / (c²+s²), -s / (c²+s²)).

**Assumptions:** arbitrary real coefficients and finite pair coordinates. -/
theorem pairRotation_bijective_iff_nonzero_determinant_factor
    (c s : ℝ) :
    Function.Bijective (pairRotation c s) ↔
      c ^ 2 + s ^ 2 ≠ 0 := by
  constructor
  · intro hbij hq
    have hc : c = 0 := by
      nlinarith [sq_nonneg c, sq_nonneg s]
    have hs : s = 0 := by
      nlinarith [sq_nonneg c, sq_nonneg s]
    have hEq :
        pairRotation c s (0, 0) =
          pairRotation c s (1, 0) := by
      simp [pairRotation, hc, hs]
    have h := hbij.1 hEq
    have hfst := congrArg Prod.fst h
    simp at hfst
  · intro hq
    constructor
    · intro x y hxy
      have hfst := congrArg Prod.fst hxy
      have hsnd := congrArg Prod.snd hxy
      simp [pairRotation] at hfst hsnd
      have hdx :
          c * (x.1 - y.1) - s * (x.2 - y.2) = 0 := by
        linarith
      have hdy :
          s * (x.1 - y.1) + c * (x.2 - y.2) = 0 := by
        linarith
      have hx :
          (c ^ 2 + s ^ 2) * (x.1 - y.1) = 0 := by
        calc
          (c ^ 2 + s ^ 2) * (x.1 - y.1) =
              c * (c * (x.1 - y.1) - s * (x.2 - y.2)) +
                s * (s * (x.1 - y.1) + c * (x.2 - y.2)) := by ring
          _ = 0 := by rw [hdx, hdy]; ring
      have hy :
          (c ^ 2 + s ^ 2) * (x.2 - y.2) = 0 := by
        calc
          (c ^ 2 + s ^ 2) * (x.2 - y.2) =
              -s * (c * (x.1 - y.1) - s * (x.2 - y.2)) +
                c * (s * (x.1 - y.1) + c * (x.2 - y.2)) := by ring
          _ = 0 := by rw [hdx, hdy]; ring
      have hx0 : x.1 - y.1 = 0 :=
        (mul_eq_zero.mp hx).resolve_left hq
      have hy0 : x.2 - y.2 = 0 :=
        (mul_eq_zero.mp hy).resolve_left hq
      exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)
    · intro y
      refine ⟨pairRotation (c / (c ^ 2 + s ^ 2))
          (-s / (c ^ 2 + s ^ 2)) y, ?_⟩
      ext <;> simp [pairRotation] <;> field_simp [hq] <;> ring

/-- When the determinant factor is nonzero, the inverse of a
real planar pair rotation is explicitly the rotation with coefficients
(c / (c²+s²), -s / (c²+s²)). The identity holds on both sides, so it
provides a concrete inverse rather than only a bijectivity criterion.

**Assumptions:** arbitrary real coefficients with c²+s² ≠ 0 and an
arbitrary vector in the finite real pair plane. -/
theorem pairRotation_inverse_formula
    (c s : ℝ) (hq : c ^ 2 + s ^ 2 ≠ 0) (x : RealPair) :
    pairRotation (c / (c ^ 2 + s ^ 2)) (-s / (c ^ 2 + s ^ 2))
        (pairRotation c s x) = x ∧
      pairRotation c s
        (pairRotation (c / (c ^ 2 + s ^ 2))
          (-s / (c ^ 2 + s ^ 2)) x) = x := by
  constructor
  · ext <;> simp [pairRotation] <;> field_simp [hq] <;> ring
  · ext <;> simp [pairRotation] <;> field_simp [hq] <;> ring

/-- The trigonometric pair-exchange flow is a one-parameter group. -/
theorem pairExchangeFlow_add (ω t s : ℝ) (x : RealPair) :
    pairExchangeFlow ω (t + s) x =
      pairExchangeFlow ω t (pairExchangeFlow ω s x) := by
  have hangle : ω * (t + s) = ω * t + ω * s := by ring
  unfold pairExchangeFlow
  rw [hangle, Real.cos_add, Real.sin_add]
  exact (pairRotation_compose
    (Real.cos (ω * t)) (Real.sin (ω * t))
    (Real.cos (ω * s)) (Real.sin (ω * s)) x).symm

/-- The trigonometric pair-exchange flow preserves the positive norm. -/
theorem pairExchangeFlow_normSq (ω t : ℝ) (x : RealPair) :
    pairNormSq (pairExchangeFlow ω t x) = pairNormSq x := by
  apply pairRotation_normSq
  nlinarith [Real.sin_sq_add_cos_sq (ω * t)]

end


/-- The negative-time pair-exchange flow is a two-sided inverse of the
positive-time flow. -/
theorem pairExchangeFlow_inverse (ω t : ℝ) (x : RealPair) :
    pairExchangeFlow ω (-t) (pairExchangeFlow ω t x) = x ∧
      pairExchangeFlow ω t (pairExchangeFlow ω (-t) x) = x := by
  have hz : pairExchangeFlow ω 0 x = x := by
    simp [pairExchangeFlow, pairRotation]
  constructor
  · have h := pairExchangeFlow_add ω (-t) t x
    rw [show -t + t = 0 by ring, hz] at h
    exact h.symm
  · have h := pairExchangeFlow_add ω t (-t) x
    rw [show t + -t = 0 by ring, hz] at h
    exact h.symm


/-- Simultaneous pair-exchange flows with two angular rates commute
and combine into the flow whose angular rate is their sum. This is
the finite two-generator composition law for the abelian rotation
group, with no restriction on either rate, elapsed time, or initial
balance--contrast pair.

**Assumptions:** arbitrary real angular rates, a real elapsed time,
and an arbitrary vector in the finite real pair plane. -/
theorem pairExchangeFlow_frequency_add
    (ω ν t : ℝ) (x : RealPair) :
    pairExchangeFlow ω t (pairExchangeFlow ν t x) =
      pairExchangeFlow (ω + ν) t x := by
  unfold pairExchangeFlow
  rw [pairRotation_compose]
  have hangle : ω * t + ν * t = (ω + ν) * t := by ring
  rw [← hangle, Real.cos_add, Real.sin_add]

/-- Pair-exchange flows with arbitrary angular rates and arbitrary
elapsed times commute. This expresses the abelian character of the
full two-parameter family, not only the equal-time frequency-addition
special case.

**Assumptions:** any two real angular rates, any two real elapsed
times, and any initial vector in the real balance--contrast plane. -/
theorem pairExchangeFlow_different_times_commute
    (ω ν t s : ℝ) (x : RealPair) :
    pairExchangeFlow ω t (pairExchangeFlow ν s x) =
      pairExchangeFlow ν s (pairExchangeFlow ω t x) := by
  unfold pairExchangeFlow
  have h₁ := pairRotation_compose
    (Real.cos (ω * t)) (Real.sin (ω * t))
    (Real.cos (ν * s)) (Real.sin (ν * s)) x
  have h₂ := pairRotation_compose
    (Real.cos (ν * s)) (Real.sin (ν * s))
    (Real.cos (ω * t)) (Real.sin (ω * t)) x
  rw [h₁, h₂]
  congr 1 <;> ring


/-- The composition of two pair-exchange flows with independent
angular rates and elapsed times is exactly the unit-rate flow at the
sum of their accumulated phases. Thus the full two-parameter action
factors through the additive phase map (ω,t) ↦ ωt, not merely through
equal-time frequency addition.

**Assumptions:** arbitrary real angular rates and elapsed times, and
an arbitrary initial vector in the finite real pair plane. -/
theorem pairExchangeFlow_compose_as_single_phase
    (ω ν t s : ℝ) (x : RealPair) :
    pairExchangeFlow ω t (pairExchangeFlow ν s x) =
      pairExchangeFlow 1 (ω * t + ν * s) x := by
  unfold pairExchangeFlow
  rw [pairRotation_compose]
  have hangle : 1 * (ω * t + ν * s) = ω * t + ν * s := by ring
  rw [hangle, Real.cos_add, Real.sin_add]

/-- The continuous pair-exchange flow preserves the oriented area
of every ordered pair of balance--contrast vectors. Together with
norm preservation, this identifies the finite flow as an
orientation-preserving orthogonal action on the pair plane.

**Assumptions:** arbitrary real angular rate and elapsed time, and
two arbitrary real vectors in the finite pair plane. -/
theorem pairExchangeFlow_orientedArea_invariant
    (ω t : ℝ) (x y : RealPair) :
    (pairExchangeFlow ω t x).1 * (pairExchangeFlow ω t y).2 -
        (pairExchangeFlow ω t x).2 * (pairExchangeFlow ω t y).1 =
      x.1 * y.2 - x.2 * y.1 := by
  unfold pairExchangeFlow
  rw [pairRotation_determinant_scaling]
  rw [Real.cos_sq_add_sin_sq (ω * t)]
  ring


/-- The pair-exchange flow preserves the Euclidean inner product
of every two real balance--contrast vectors. This follows by
polarization from norm preservation and the linearity of the
coordinate rotation.

**Assumptions:** arbitrary real angular rate and elapsed time,
and two arbitrary vectors in the finite real pair plane. -/
theorem pairExchangeFlow_innerProduct_invariant
    (ω t : ℝ) (x y : RealPair) :
    (pairExchangeFlow ω t x).1 * (pairExchangeFlow ω t y).1 +
        (pairExchangeFlow ω t x).2 * (pairExchangeFlow ω t y).2 =
      x.1 * y.1 + x.2 * y.2 := by
  have hxy : pairExchangeFlow ω t (x + y) =
      pairExchangeFlow ω t x + pairExchangeFlow ω t y := by
    unfold pairExchangeFlow pairRotation
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    simp
    constructor <;> ring
  have hx := pairExchangeFlow_normSq ω t x
  have hy := pairExchangeFlow_normSq ω t y
  have hsum := pairExchangeFlow_normSq ω t (x + y)
  rw [hxy] at hsum
  change
    (pairExchangeFlow ω t x).1 ^ 2 +
      (pairExchangeFlow ω t x).2 ^ 2 =
        x.1 ^ 2 + x.2 ^ 2 at hx
  change
    (pairExchangeFlow ω t y).1 ^ 2 +
      (pairExchangeFlow ω t y).2 ^ 2 =
        y.1 ^ 2 + y.2 ^ 2 at hy
  change
    ((pairExchangeFlow ω t x).1 + (pairExchangeFlow ω t y).1) ^ 2 +
      ((pairExchangeFlow ω t x).2 + (pairExchangeFlow ω t y).2) ^ 2 =
        (x.1 + y.1) ^ 2 + (x.2 + y.2) ^ 2 at hsum
  nlinarith


/-- Any finite schedule of pair-exchange phases is exactly equivalent
to one exchange flow whose phase is the sum of the scheduled phases.
This is a finite-composition law for an arbitrary list, rather than
only a two-flow identity.

**Assumptions:** an arbitrary finite list of real phases and an
arbitrary initial vector in the real balance--contrast plane. -/
theorem pairExchangeFlow_finite_phase_schedule
    (phases : List ℝ) (x : RealPair) :
    phases.foldr
        (fun θ state => pairExchangeFlow 1 θ state) x =
      pairExchangeFlow 1 phases.sum x := by
  induction phases generalizing x with
  | nil =>
      simp [pairExchangeFlow, pairRotation]
  | cons θ rest ih =>
      simp only [List.foldr_cons, List.sum_cons]
      rw [ih]
      simpa using
        (pairExchangeFlow_compose_as_single_phase
          1 1 θ rest.sum x)


/--
Every finite phase schedule has an explicit inverse schedule: reversing
the phase list and negating each phase cancels the original schedule
exactly, for every initial balance--contrast vector.

**Assumptions:** an arbitrary finite list of real phases and an
arbitrary initial vector in the real pair plane. No restrictions on
phase values or list length are imposed.
-/
theorem pairExchangeFlow_finite_phase_schedule_inverse
    (phases : List ℝ) (x : RealPair) :
    (phases.reverse.map (fun θ => -θ)).foldr
        (fun θ state => pairExchangeFlow 1 θ state)
        (phases.foldr
          (fun θ state => pairExchangeFlow 1 θ state) x) = x := by
  rw [pairExchangeFlow_finite_phase_schedule,
    pairExchangeFlow_finite_phase_schedule]
  have hsum : (phases.reverse.map (fun θ => -θ)).sum =
      -phases.sum := by
    have hneg : (phases.map (fun θ => -θ)).sum = -phases.sum := by
      induction phases with
      | nil => simp
      | cons θ rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [List.map_reverse, List.sum_reverse]
    exact hneg
  rw [hsum]
  have hcancel :
      pairExchangeFlow 1 (-phases.sum)
          (pairExchangeFlow 1 phases.sum x) = x := by
    have h := pairExchangeFlow_compose_as_single_phase
      1 1 (-phases.sum) phases.sum x
    rw [show 1 * (-phases.sum) + 1 * phases.sum = 0 by ring] at h
    simpa [pairExchangeFlow, pairRotation] using h
  exact hcancel


/-- The inverse finite phase schedule also cancels the original schedule
when applied first. Together with
`pairExchangeFlow_finite_phase_schedule_inverse`, this gives a genuine
two-sided inverse law for every finite schedule.

**Assumptions:** an arbitrary finite list of real phases and an
arbitrary initial vector in the real pair plane. No restrictions on
phase values or list length are imposed.
-/
theorem pairExchangeFlow_finite_phase_schedule_inverse_right
    (phases : List ℝ) (x : RealPair) :
    phases.foldr
        (fun θ state => pairExchangeFlow 1 θ state)
        ((phases.reverse.map (fun θ => -θ)).foldr
          (fun θ state => pairExchangeFlow 1 θ state) x) = x := by
  rw [pairExchangeFlow_finite_phase_schedule,
    pairExchangeFlow_finite_phase_schedule]
  have hsum : (phases.reverse.map (fun θ => -θ)).sum =
      -phases.sum := by
    have hneg : (phases.map (fun θ => -θ)).sum = -phases.sum := by
      induction phases with
      | nil => simp
      | cons θ rest ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
    rw [List.map_reverse, List.sum_reverse]
    exact hneg
  rw [hsum]
  have hcancel :
      pairExchangeFlow 1 phases.sum
          (pairExchangeFlow 1 (-phases.sum) x) = x := by
    have h := pairExchangeFlow_compose_as_single_phase
      1 1 phases.sum (-phases.sum) x
    rw [show 1 * phases.sum + 1 * (-phases.sum) = 0 by ring] at h
    simpa [pairExchangeFlow, pairRotation] using h
  exact hcancel


 
/--
Every finite schedule of pair-exchange phases preserves the oriented
area of every ordered pair of balance--contrast vectors. Thus the
finite composition acts as an orientation-preserving isometry on the
entire pair plane, not merely as a map preserving each vector's norm.

**Assumptions:** an arbitrary finite list of real phases and two
arbitrary real vectors in the finite pair plane. No restriction on
phase values or schedule length is required.
-/
theorem pairExchangeFlow_finite_phase_schedule_orientedArea_invariant
    (phases : List ℝ) (x y : RealPair) :
    (phases.foldr
        (fun θ state => pairExchangeFlow 1 θ state) x).1 *
        (phases.foldr
          (fun θ state => pairExchangeFlow 1 θ state) y).2 -
      (phases.foldr
        (fun θ state => pairExchangeFlow 1 θ state) x).2 *
        (phases.foldr
          (fun θ state => pairExchangeFlow 1 θ state) y).1 =
      x.1 * y.2 - x.2 * y.1 := by
  rw [pairExchangeFlow_finite_phase_schedule,
    pairExchangeFlow_finite_phase_schedule]
  exact pairExchangeFlow_orientedArea_invariant 1 phases.sum x y




/-- Every finite schedule of pair-exchange phases preserves the
Euclidean inner product of every ordered pair of balance--contrast
vectors. Thus the finite schedule acts as an orthogonal transformation,
not merely as a norm-preserving map on individual states.

**Assumptions:** an arbitrary finite list of real phases and two
arbitrary real vectors in the finite pair plane. No restriction on
phase values or schedule length is required. -/
theorem pairExchangeFlow_finite_phase_schedule_innerProduct_invariant
    (phases : List ℝ) (x y : RealPair) :
    (phases.foldr
        (fun θ state => pairExchangeFlow 1 θ state) x).1 *
        (phases.foldr
          (fun θ state => pairExchangeFlow 1 θ state) y).1 +
      (phases.foldr
        (fun θ state => pairExchangeFlow 1 θ state) x).2 *
        (phases.foldr
          (fun θ state => pairExchangeFlow 1 θ state) y).2 =
      x.1 * y.1 + x.2 * y.2 := by
  rw [pairExchangeFlow_finite_phase_schedule,
    pairExchangeFlow_finite_phase_schedule]
  exact pairExchangeFlow_innerProduct_invariant 1 phases.sum x y


/-- Reordering a finite schedule of pair-exchange phases does not
change its action on any balance--contrast vector. The schedule therefore
depends only on the multiset of phases, not on their execution order.

**Assumptions:** two finite real phase lists related by list permutation
and an arbitrary initial vector in the real pair plane. No restriction
on phase values, repetitions, or list length is imposed. -/
theorem pairExchangeFlow_finite_phase_schedule_permutation_invariant
    (phases phases' : List ℝ) (hperm : phases.Perm phases')
    (x : RealPair) :
    phases.foldr
        (fun θ state => pairExchangeFlow 1 θ state) x =
      phases'.foldr
        (fun θ state => pairExchangeFlow 1 θ state) x := by
  rw [pairExchangeFlow_finite_phase_schedule,
    pairExchangeFlow_finite_phase_schedule]
  have hsum : phases.sum = phases'.sum := hperm.sum_eq
  rw [hsum]



/-- A finite schedule of pair-exchange flows with independently
varying angular rates and elapsed times is exactly one unit-rate
flow whose phase is the sum of the individual rate-time products.
This extends phase-list composition to heterogeneous time/rate
schedules and makes explicit that the action depends only on the
accumulated phase, not on how each phase was generated.

**Assumptions:** an arbitrary finite list of pairs of real angular
rates and elapsed times, and an arbitrary initial vector in the
finite real balance--contrast plane. No sign, nonzero-rate, or
equal-time condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule
    (schedule : List (ℝ × ℝ)) (x : RealPair) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x =
      pairExchangeFlow 1
        (schedule.map (fun p => p.1 * p.2)).sum x := by
  induction schedule generalizing x with
  | nil =>
      simp [pairExchangeFlow, pairRotation]
  | cons p rest ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simpa using
        (pairExchangeFlow_compose_as_single_phase
          p.1 1 p.2
          (List.map (fun q : ℝ × ℝ => q.1 * q.2) rest).sum x)


/-- Reordering a finite schedule of independently specified angular
rates and elapsed times does not change its pair-exchange action.
This is stronger than permuting a list of phases: each schedule entry
retains its own rate and time, and only the accumulated products
determine the resulting transformation.

**Assumptions:** two finite lists of real rate-time pairs related by
list permutation, and an arbitrary initial vector in the real
balance--contrast plane. Rates and times may be zero, negative, or
different at every entry; repeated pairs are allowed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_permutation_invariant
    (schedule schedule' : List (ℝ × ℝ))
    (hperm : schedule.Perm schedule')
    (x : RealPair) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x =
      schedule'.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x := by
  rw [pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule]
  have hmapped :
      List.Perm (schedule.map (fun p : ℝ × ℝ => p.1 * p.2))
        (schedule'.map (fun p : ℝ × ℝ => p.1 * p.2)) :=
    hperm.map _
  have hsum :=
    hmapped.sum_eq
  rw [hsum]


/-- A finite schedule of pair-exchange flows with independently
varying angular rates and elapsed times preserves the Euclidean inner
product of every ordered pair of balance--contrast vectors. This
extends orthogonality from phase lists to schedules whose phase at
each stage is generated by its own rate-time pair.

**Assumptions:** an arbitrary finite list of real angular-rate/time
pairs and two arbitrary real vectors in the pair plane. Rates and
times may have any sign and may vary independently; no normalization
or nonzero condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_innerProduct_invariant
    (schedule : List (ℝ × ℝ)) (x y : RealPair) :
    (schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x).1 *
        (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) y).1 +
      (schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x).2 *
        (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) y).2 =
      x.1 * y.1 + x.2 * y.2 := by
  rw [pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule]
  exact pairExchangeFlow_innerProduct_invariant
    1 (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum x y



/-- A finite schedule of pair-exchange flows with independently
varying angular rates and elapsed times preserves the oriented area
of every ordered pair of balance--contrast vectors. This strengthens
the corresponding norm and inner-product invariance to preservation
of orientation as well.

**Assumptions:** an arbitrary finite list of real angular-rate/time
pairs and two arbitrary real vectors in the pair plane. Rates and
times may vary independently and may be zero or negative; no
normalization or nonzero condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_orientedArea_invariant
    (schedule : List (ℝ × ℝ)) (x y : RealPair) :
    (schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x).1 *
        (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) y).2 -
      (schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x).2 *
        (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) y).1 =
      x.1 * y.2 - x.2 * y.1 := by
  rw [pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule]
  exact pairExchangeFlow_orientedArea_invariant
    1 (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum x y



/-- The reversed finite rate-time schedule with each elapsed time
negated cancels the original schedule when applied first. Combined
with the corresponding forward cancellation law, this gives an
explicit two-sided inverse schedule even when every stage has its
own independently chosen angular rate and elapsed time.

**Assumptions:** an arbitrary finite list of real angular-rate/time
pairs and an arbitrary initial vector in the real pair plane. Rates
and times may be zero, negative, or vary independently; no
normalization or nonzero condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_inverse_right
    (schedule : List (ℝ × ℝ)) (x : RealPair) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state)
        ((schedule.reverse.map
          (fun p : ℝ × ℝ => (p.1, -p.2))).foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x) = x := by
  rw [pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule]
  have hneg :
      (schedule.map
        (fun p : ℝ × ℝ => p.1 * (-p.2))).sum =
        - (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum := by
    induction schedule with
    | nil => simp
    | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
  have hsum :
      (schedule.reverse.map
        (fun p : ℝ × ℝ => p.1 * (-p.2))).sum =
        - (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum := by
    rw [List.map_reverse, List.sum_reverse]
    exact hneg
  have hmap :
      (List.map (fun p : ℝ × ℝ => p.1 * p.2)
        (List.map (fun p : ℝ × ℝ => (p.1, -p.2))
          schedule.reverse)).sum =
        - (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum := by
    rw [List.map_map]
    exact hsum
  rw [hmap]
  have hcancel :
      pairExchangeFlow 1
          ((schedule.map
            (fun p : ℝ × ℝ => p.1 * p.2)).sum)
          (pairExchangeFlow 1
            (- (schedule.map
              (fun p : ℝ × ℝ => p.1 * p.2)).sum) x) = x := by
    have h := pairExchangeFlow_compose_as_single_phase
      1 1
      ((schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum)
      (- (schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum) x
    rw [show 1 *
        (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum +
        1 * (- (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum) = 0 by ring] at h
    simpa [pairExchangeFlow, pairRotation] using h
  exact hcancel


/-- The reversed finite rate-time schedule with each elapsed time
negated cancels the original schedule when applied afterwards.
Together with the inverse-right law, this gives a genuine two-sided
inverse action for every heterogeneous finite schedule.

**Assumptions:** an arbitrary finite list of real angular-rate/time
pairs and an arbitrary initial vector in the real pair plane. Rates
and times may be zero, negative, or vary independently; no
normalization or nonzero condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_inverse
    (schedule : List (ℝ × ℝ)) (x : RealPair) :
    (schedule.reverse.map
      (fun p : ℝ × ℝ => (p.1, -p.2))).foldr
        (fun p state => pairExchangeFlow p.1 p.2 state)
        (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x) = x := by
  rw [pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule]
  have hneg :
      (schedule.map
        (fun p : ℝ × ℝ => p.1 * (-p.2))).sum =
        - (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum := by
    induction schedule with
    | nil => simp
    | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
  have hsum :
      (schedule.reverse.map
        (fun p : ℝ × ℝ => p.1 * (-p.2))).sum =
        - (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum := by
    rw [List.map_reverse, List.sum_reverse]
    exact hneg
  have hmap :
      (List.map (fun p : ℝ × ℝ => p.1 * p.2)
        (List.map (fun p : ℝ × ℝ => (p.1, -p.2))
          schedule.reverse)).sum =
        - (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum := by
    rw [List.map_map]
    exact hsum
  rw [hmap]
  have hcancel :
      pairExchangeFlow 1
          (- (schedule.map
            (fun p : ℝ × ℝ => p.1 * p.2)).sum)
          (pairExchangeFlow 1
            (schedule.map
              (fun p : ℝ × ℝ => p.1 * p.2)).sum x) = x := by
    have h := pairExchangeFlow_compose_as_single_phase
      1 1
      (- (schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum)
      (schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum x
    rw [show 1 *
        (- (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum) +
        1 * (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum = 0 by ring] at h
    simpa [pairExchangeFlow, pairRotation] using h
  exact hcancel


/-- Every finite heterogeneous rate-time schedule acts as a bijection
of the real pair plane. Its inverse is the reversed schedule with each
elapsed time negated, so the result is an automorphism of the finite
pair state space, without restrictions on the rates or times.

**Assumptions:** an arbitrary finite list of real angular-rate/time
pairs. Rates and times may be zero, negative, or vary independently;
the initial and target vectors are arbitrary real pairs. -/
theorem pairExchangeFlow_finite_rate_time_schedule_bijective
    (schedule : List (ℝ × ℝ)) :
    Function.Bijective
      (fun x : RealPair =>
        schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun x : RealPair =>
    (schedule.reverse.map
      (fun p : ℝ × ℝ => (p.1, -p.2))).foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x, ?_, ?_⟩
  · intro x
    exact pairExchangeFlow_finite_rate_time_schedule_inverse
      schedule x
  · intro x
    exact pairExchangeFlow_finite_rate_time_schedule_inverse_right
      schedule x

/-- Concatenating two finite heterogeneous rate-time schedules adds
their accumulated phases exactly. Equivalently, applying the second
schedule and then the first is a single pair-exchange flow whose phase
is the sum of the two segment phase totals. This gives an exact
finite-horizon composition law independent of how the schedule is
partitioned into segments.

**Assumptions:** two arbitrary finite lists of real angular-rate/time
pairs and an arbitrary initial vector in the real balance--contrast
plane. Rates and elapsed times may vary independently and may be
zero, negative, or repeated; no sign or nondegeneracy condition is
required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_append_phase_additive
    (schedule tail : List (ℝ × ℝ)) (x : RealPair) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state)
        (tail.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x) =
      pairExchangeFlow 1
        ((schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum +
          (tail.map (fun p : ℝ × ℝ => p.1 * p.2)).sum) x := by
  rw [← List.foldr_append,
    pairExchangeFlow_finite_rate_time_schedule]
  simp only [List.map_append, List.sum_append]



/-- Any two finite heterogeneous rate-time schedules commute as
transformations of the real pair plane. Each block may contain
arbitrarily many independently chosen rates and elapsed times; the
order of the two complete blocks does not affect the resulting state.

**Assumptions:** two arbitrary finite lists of real rate-time pairs
and an arbitrary initial real pair. No sign, nonzero, or
equal-rate condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_block_commute
    (schedule tail : List (ℝ × ℝ)) (x : RealPair) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state)
        (tail.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x) =
      tail.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state)
        (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x) := by
  rw [pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule]
  calc
    pairExchangeFlow 1
        (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum
        (pairExchangeFlow 1
          (tail.map (fun p : ℝ × ℝ => p.1 * p.2)).sum x) =
      pairExchangeFlow 1
        ((schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum +
          (tail.map (fun p : ℝ × ℝ => p.1 * p.2)).sum) x := by
      simpa using pairExchangeFlow_compose_as_single_phase
        1 1
        (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum
        (tail.map (fun p : ℝ × ℝ => p.1 * p.2)).sum x
    _ =
      pairExchangeFlow 1
        ((tail.map (fun p : ℝ × ℝ => p.1 * p.2)).sum +
          (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum) x := by
          rw [add_comm]
    _ =
      pairExchangeFlow 1
        (tail.map (fun p : ℝ × ℝ => p.1 * p.2)).sum
        (pairExchangeFlow 1
          (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum x) := by
      simpa using (pairExchangeFlow_compose_as_single_phase
        1 1
        (tail.map (fun p : ℝ × ℝ => p.1 * p.2)).sum
        (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum x).symm



/-- Two finite heterogeneous rate-time schedules induce the same
transformation on every real pair exactly when their accumulated
phases have equal cosine and equal sine. This characterizes equality
of the complete schedule actions while retaining the full periodic
phase ambiguity, rather than imposing equality of the raw phase sums.

**Assumptions:** two arbitrary finite lists of real angular-rate/time
pairs. Rates and times may be zero, negative, or vary independently;
the characterization quantifies over every initial real pair and
assumes no normalization or nondegeneracy condition. -/
theorem pairExchangeFlow_finite_rate_time_schedule_pointwise_eq_iff_trigonometric_phase_eq
    (schedule schedule' : List (ℝ × ℝ)) :
    (∀ x : RealPair,
      schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x =
        schedule'.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x) ↔
      Real.cos (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum =
          Real.cos (schedule'.map
            (fun p : ℝ × ℝ => p.1 * p.2)).sum ∧
        Real.sin (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum =
          Real.sin (schedule'.map
            (fun p : ℝ × ℝ => p.1 * p.2)).sum := by
  simp only [pairExchangeFlow_finite_rate_time_schedule]
  simpa [pairExchangeFlow] using
    (pairRotation_pointwise_eq_iff_coefficients_eq
      (Real.cos (schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum)
      (Real.sin (schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum)
      (Real.cos (schedule'.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum)
      (Real.sin (schedule'.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum))



/-- A finite heterogeneous rate-time schedule that fixes one nonzero
pair must act as the identity on the entire real pair plane. In two
dimensions a nontrivial rotation has no nonzero fixed vector, so a
single nonzero stationary state characterizes trivial total holonomy.

**Assumptions:** an arbitrary finite list of real rate-time pairs.
Rates and times may be zero, negative, or vary independently. The
fixed vector is required to be nonzero; no assumptions are made on
the individual schedule entries. -/
theorem pairExchangeFlow_finite_rate_time_schedule_nonzero_fixed_point_iff_identity
    (schedule : List (ℝ × ℝ)) :
    (∃ x : RealPair, x ≠ (0, 0) ∧
      schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x = x) ↔
    ∀ x : RealPair,
      schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x = x := by
  simp only [pairExchangeFlow_finite_rate_time_schedule]
  constructor
  · rintro ⟨⟨a, b⟩, hx, hfix⟩ x
    have hfirst := congrArg Prod.fst hfix
    have hsecond := congrArg Prod.snd hfix
    simp only [pairExchangeFlow, pairRotation, one_mul] at hfirst hsecond
    have hnorm : a ^ 2 + b ^ 2 ≠ 0 := by
      intro hzero
      apply hx
      have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact Prod.ext (pow_eq_zero ha) (pow_eq_zero hb)
    have hfirst_mul :
        (Real.cos (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum * a -
          Real.sin (schedule.map
            (fun p : ℝ × ℝ => p.1 * p.2)).sum * b) * a =
          a * a := by
      exact congrArg (fun z : ℝ => z * a) hfirst
    have hsecond_mul :
        (Real.sin (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum * a +
          Real.cos (schedule.map
            (fun p : ℝ × ℝ => p.1 * p.2)).sum * b) * b =
          b * b := by
      exact congrArg (fun z : ℝ => z * b) hsecond
    have hscale :
        (Real.cos (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum - 1) *
          (a ^ 2 + b ^ 2) = 0 := by
      nlinarith [hfirst_mul, hsecond_mul]
    have hcos :
        Real.cos (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hscale).resolve_right hnorm)
    have hsin :
        Real.sin (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq
        (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum]
    simp [pairExchangeFlow, pairRotation, hcos, hsin]
  · intro h
    exact ⟨(1, 0), by norm_num, h (1, 0)⟩


/-- The squared displacement produced by an arbitrary finite
heterogeneous rate-time schedule is exactly determined by its
accumulated phase and the initial squared norm. In particular, the
identity gives a quantitative finite-time rigidity measure: the
schedule moves a state by zero precisely when the phase has unit
cosine (including all periodic returns).

**Assumptions:** an arbitrary finite list of real rate-time pairs
and an arbitrary initial real pair. Rates and times may be zero,
negative, or vary independently; no normalization or nonzero
condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_displacement_normSq
    (schedule : List (ℝ × ℝ)) (x : RealPair) :
    pairNormSq
        ((schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state) x).1 - x.1,
         (schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state) x).2 - x.2) =
      2 * (1 - Real.cos
        (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum) *
        pairNormSq x := by
  rw [pairExchangeFlow_finite_rate_time_schedule]
  simp only [pairExchangeFlow, pairRotation, pairNormSq, one_mul]
  nlinarith [Real.sin_sq_add_cos_sq
    (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum]


/-- A finite heterogeneous rate-time schedule leaves a state
unchanged exactly when the initial state is zero or the accumulated
phase has cosine one. This separates the zero-state degeneracy from
all periodic return phases and gives a necessary-and-sufficient
criterion for vanishing displacement.

**Assumptions:** an arbitrary finite list of real rate-time pairs
and an arbitrary initial real pair. Rates and times may be zero,
negative, or vary independently; no normalization or nonzero
condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_zero_displacement_iff_zero_state_or_unit_cosine
    (schedule : List (ℝ × ℝ)) (x : RealPair) :
    pairNormSq
        ((schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state) x).1 - x.1,
         (schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state) x).2 - x.2) = 0 ↔
      pairNormSq x = 0 ∨
        Real.cos (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum = 1 := by
  rw [pairExchangeFlow_finite_rate_time_schedule_displacement_normSq]
  constructor
  · intro h
    have hprod :
        (1 - Real.cos
          (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum) *
          pairNormSq x = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with hphase | hnorm
    · right
      linarith
    · exact Or.inl hnorm
  · rintro (hnorm | hphase)
    · simp [hnorm]
    · simp [hphase]


/-- The finite-schedule displacement reaches the sharp upper bound
four times the initial squared norm exactly when the initial state
is zero or the accumulated rotation is a half-turn (cosine -1).
Thus the bound is not merely an estimate: its equality cases are
completely characterized for arbitrary heterogeneous schedules.

**Assumptions:** an arbitrary finite list of real rate-time pairs
and an arbitrary initial real pair. Rates and times may be zero,
negative, or vary independently; no normalization or nonzero
condition is required. -/
theorem pairExchangeFlow_finite_rate_time_schedule_max_displacement_iff_zero_state_or_opposite_phase
    (schedule : List (ℝ × ℝ)) (x : RealPair) :
    pairNormSq
        ((schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state) x).1 - x.1,
         (schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state) x).2 - x.2) ≤
        4 * pairNormSq x ∧
      (pairNormSq
          ((schedule.foldr
              (fun p state => pairExchangeFlow p.1 p.2 state) x).1 - x.1,
           (schedule.foldr
              (fun p state => pairExchangeFlow p.1 p.2 state) x).2 - x.2) =
          4 * pairNormSq x ↔
        pairNormSq x = 0 ∨
          Real.cos (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum = -1) := by
  rw [pairExchangeFlow_finite_rate_time_schedule_displacement_normSq]
  have hn : 0 ≤ pairNormSq x := by
    unfold pairNormSq
    positivity
  have hc : -1 ≤ Real.cos
      (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum :=
    Real.neg_one_le_cos _
  constructor
  · nlinarith
  · constructor
    · intro heq
      have hprod :
          (1 + Real.cos
            (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum) *
            pairNormSq x = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hprod with hcos | hnorm
      · exact Or.inr (by linarith)
      · exact Or.inl hnorm
    · rintro (hnorm | hcos)
      · simp [hnorm]
      · rw [hcos]; ring


/-- The displacement of a state under a finite heterogeneous
rate-time schedule has an exact bilinear decomposition against any
probe state. Its component parallel to the initial state is governed
by the cosine defect, while the oriented transverse component is
governed by the sine of the accumulated phase.

**Assumptions:** an arbitrary finite list of real rate-time pairs
and arbitrary initial and probe real pairs. Rates and times may be
zero, negative, or vary independently; no normalization or
nondegeneracy assumption is imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_displacement_bilinear_decomposition
    (schedule : List (ℝ × ℝ)) (x y : RealPair) :
    (((schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x).1 - x.1) * y.1 +
      ((schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x).2 - x.2) * y.2) =
      (Real.cos (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum - 1) *
          (x.1 * y.1 + x.2 * y.2) +
        Real.sin (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum *
          (x.1 * y.2 - x.2 * y.1) := by
  rw [pairExchangeFlow_finite_rate_time_schedule]
  simp only [pairExchangeFlow, pairRotation, one_mul]
  ring



/-- Every finite heterogeneous rate-time schedule preserves the
Euclidean separation between any two initial pair states. This
establishes that the complete schedule acts as a rigid isometry, not
merely that it preserves distances from the origin. The result is
independent of the order, signs, and values of the individual rates
and durations.

**Assumptions:** an arbitrary finite list of real rate-time pairs and
two arbitrary real pair states. No nonzero, positivity, or
normalization condition is imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_pairwise_distance_invariant
    (schedule : List (ℝ × ℝ)) (x y : RealPair) :
    pairNormSq
        (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x -
         schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) y) =
      pairNormSq (x - y) := by
  rw [pairExchangeFlow_finite_rate_time_schedule schedule x,
    pairExchangeFlow_finite_rate_time_schedule schedule y]
  let θ := (schedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum
  have hlinear :
      pairRotation (Real.cos θ) (Real.sin θ) x -
          pairRotation (Real.cos θ) (Real.sin θ) y =
        pairRotation (Real.cos θ) (Real.sin θ) (x - y) := by
    ext <;> simp [pairRotation] <;> ring
  simp only [pairExchangeFlow, one_mul]
  rw [hlinear]
  exact pairRotation_normSq (Real.cos θ) (Real.sin θ)
    (Real.cos_sq_add_sin_sq θ) (x - y)


 
/-- A finite heterogeneous rate-time schedule preserves every
real-weighted graph energy built from pairwise squared separations.
Each edge may connect arbitrary vertices, and edge weights may have
either sign; the result gives invariance of arbitrary finite weighted
interaction networks, not only individual distances.

**Assumptions:** a finite edge-index type, arbitrary source and target
vertex maps, arbitrary real edge weights and vertex states, and an
arbitrary finite list of real rate-time pairs. No positivity,
normalization, or nonzero assumptions are imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_graph_energy_invariant
    {ι V : Type*}
    (schedule : List (ℝ × ℝ)) (edges : Finset ι)
    (weight : ι → ℝ) (source target : ι → V)
    (state : V → RealPair) :
    (∑ e ∈ edges, weight e *
      pairNormSq
        (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (source e)) -
         schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (target e)))) =
    ∑ e ∈ edges, weight e *
      pairNormSq (state (source e) - state (target e)) := by
  apply Finset.sum_congr rfl
  intro e he
  rw [pairExchangeFlow_finite_rate_time_schedule_pairwise_distance_invariant]



/--
A finite weighted graph preserves its total pairwise-distance energy
even when every edge is transported by its own independently chosen
finite heterogeneous rate-time schedule. Thus the network invariant
does not require a globally synchronized schedule: each interaction
edge may have a distinct finite history.

**Assumptions:** arbitrary edge and vertex types, a finite edge set,
arbitrary source and target maps, arbitrary real edge weights and
vertex states, and an edge-indexed family of finite real rate-time
schedules. No positivity, normalization, or nonzero assumptions are
required.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_graph_edgewise_schedule_energy_invariant
    {ι V : Type*}
    (schedules : ι → List (ℝ × ℝ)) (edges : Finset ι)
    (weight : ι → ℝ) (source target : ι → V)
    (state : V → RealPair) :
    (∑ e ∈ edges, weight e *
      pairNormSq
        ((schedules e).foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (source e)) -
         (schedules e).foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (target e)))) =
    ∑ e ∈ edges, weight e *
      pairNormSq (state (source e) - state (target e)) := by
  apply Finset.sum_congr rfl
  intro e he
  rw [pairExchangeFlow_finite_rate_time_schedule_pairwise_distance_invariant]



/-- A finite heterogeneous rate-time schedule preserves the
real-weighted cross inner product between two independent assignments
of pair states on any finite vertex family. Unlike a self-energy
invariant, this controls the mixed bilinear interaction between two
distinct configurations and permits arbitrary signed vertex weights.

**Assumptions:** an arbitrary finite vertex set, two arbitrary
vertex-to-pair assignments, arbitrary real vertex weights, and an
arbitrary finite schedule of real rate-time pairs. No positivity,
normalization, or nonzero assumptions are imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_vertex_cross_inner_product_invariant
    {V : Type*} (schedule : List (ℝ × ℝ))
    (vertices : Finset V) (weight : V → ℝ)
    (state₁ state₂ : V → RealPair) :
    (∑ v ∈ vertices, weight v *
      ((schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) (state₁ v)).1 *
       (schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) (state₂ v)).1 +
       (schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) (state₁ v)).2 *
       (schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) (state₂ v)).2)) =
    ∑ v ∈ vertices, weight v *
      ((state₁ v).1 * (state₂ v).1 +
       (state₁ v).2 * (state₂ v).2) := by
  apply Finset.sum_congr rfl
  intro v hv
  rw [pairExchangeFlow_finite_rate_time_schedule_innerProduct_invariant]

/-- Every finite heterogeneous rate-time schedule is additive in its
initial state: evolving a sum of two states is exactly the sum of the
separately evolved states. Thus the complete finite schedule defines
an additive endomorphism of the real balance--contrast plane, rather
than merely preserving norms or pairwise distances.

**Assumptions:** an arbitrary finite list of real angular-rate/time
pairs and two arbitrary real pair states. Rates and elapsed times may
be zero, negative, or vary independently; no normalization or
nondegeneracy condition is imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_additive
    (schedule : List (ℝ × ℝ)) (x y : RealPair) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) (x + y) =
      schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) x +
        schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) y := by
  rw [pairExchangeFlow_finite_rate_time_schedule schedule (x + y),
    pairExchangeFlow_finite_rate_time_schedule schedule x,
    pairExchangeFlow_finite_rate_time_schedule schedule y]
  simp only [pairExchangeFlow, one_mul]
  ext <;> simp [pairRotation] <;> ring


/-- A finite heterogeneous rate-time schedule preserves the
weighted cross-inner-product between two independently indexed finite
ensembles, even when the two ensembles have different vertex types,
weights, and state assignments. This is a bipartite interaction law:
it controls every weighted interaction across the two populations,
not only matched vertices in a single ensemble.

**Assumptions:** arbitrary finite index types and finite vertex sets,
two arbitrary real weight functions, two arbitrary pair-state maps,
and an arbitrary finite schedule of real rate-time pairs. Weights may
be signed or zero; no matching, positivity, normalization, or
nondegeneracy assumption is imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_bipartite_cross_inner_product_invariant
    {V W : Type*} (schedule : List (ℝ × ℝ))
    (leftVertices : Finset V) (rightVertices : Finset W)
    (leftWeight : V → ℝ) (rightWeight : W → ℝ)
    (leftState : V → RealPair) (rightState : W → RealPair) :
    (∑ v ∈ leftVertices, ∑ w ∈ rightVertices,
      (leftWeight v * rightWeight w) *
        ((schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (leftState v)).1 *
         (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (rightState w)).1 +
         (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (leftState v)).2 *
         (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (rightState w)).2)) =
    ∑ v ∈ leftVertices, ∑ w ∈ rightVertices,
      (leftWeight v * rightWeight w) *
        ((leftState v).1 * (rightState w).1 +
         (leftState v).2 * (rightState w).2) := by
  classical
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  rw [pairExchangeFlow_finite_rate_time_schedule_innerProduct_invariant]


/-- Two independently scheduled finite ensembles retain their weighted
bipartite cross-inner-product whenever the schedules have the same
accumulated rate-time phase. The left and right populations may have
different vertex types, finite supports, signed weights, and state
assignments; they need not share a schedule entry-by-entry.

**Assumptions:** two arbitrary finite lists of real rate-time pairs
whose sums of rate-time products agree, two arbitrary finite vertex
sets (possibly over different types), arbitrary real weight functions,
and arbitrary real pair-state assignments. No positivity,
normalization, or nondegeneracy assumption is imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedules_equal_total_phase_weighted_bipartite_cross_inner_product_invariant
    {V W : Type*} (leftSchedule rightSchedule : List (ℝ × ℝ))
    (hphase :
      (leftSchedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum =
        (rightSchedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum)
    (leftVertices : Finset V) (rightVertices : Finset W)
    (leftWeight : V → ℝ) (rightWeight : W → ℝ)
    (leftState : V → RealPair) (rightState : W → RealPair) :
    (∑ v ∈ leftVertices, ∑ w ∈ rightVertices,
      (leftWeight v * rightWeight w) *
        ((leftSchedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (leftState v)).1 *
         (rightSchedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (rightState w)).1 +
         (leftSchedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (leftState v)).2 *
         (rightSchedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (rightState w)).2)) =
    ∑ v ∈ leftVertices, ∑ w ∈ rightVertices,
      (leftWeight v * rightWeight w) *
        ((leftState v).1 * (rightState w).1 +
         (leftState v).2 * (rightState w).2) := by
  classical
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  rw [pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule, hphase]
  exact congrArg (fun z : ℝ => leftWeight v * rightWeight w * z)
    (pairExchangeFlow_innerProduct_invariant
      1 (rightSchedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum
      (leftState v) (rightState w))


/-- Every finite heterogeneous rate-time schedule is homogeneous under
real scalar multiplication of its initial state. Together with
`pairExchangeFlow_finite_rate_time_schedule_additive`, this identifies
the schedule action as a real-linear endomorphism of the balance--contrast
plane.

**Assumptions:** an arbitrary finite list of real angular-rate/time
pairs, a real scalar, and an arbitrary real pair state. Rates and
elapsed times may be zero, negative, or vary independently. -/
theorem pairExchangeFlow_finite_rate_time_schedule_smul
    (schedule : List (ℝ × ℝ)) (r : ℝ) (x : RealPair) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) (r • x) =
      r • schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x := by
  rw [pairExchangeFlow_finite_rate_time_schedule schedule (r • x),
    pairExchangeFlow_finite_rate_time_schedule schedule x]
  simp only [pairExchangeFlow, one_mul]
  ext <;> simp [pairRotation] <;> ring


/-- A finite heterogeneous rate-time schedule preserves every finite
real weighted superposition of pair states. Applying the schedule to
the weighted sum is exactly the same as applying it to each state
first and then taking the weighted sum. This is the finite ensemble
superposition law, with no restriction on the number of states or on
the real weights.

**Assumptions:** an arbitrary finite list of real-weight/state pairs,
where each weight is an arbitrary real number and each state is an
arbitrary real balance--contrast pair; the schedule is an arbitrary
finite list of real rate-time pairs. Zero and negative weights, as
well as zero and negative rates or times, are allowed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_sum
    (schedule : List (ℝ × ℝ))
    (samples : List (ℝ × RealPair)) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state)
        (samples.map (fun p => p.1 • p.2)).sum =
      (samples.map
        (fun p =>
          p.1 • schedule.foldr
            (fun q state => pairExchangeFlow q.1 q.2 state) p.2)).sum := by
  induction samples with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      rw [pairExchangeFlow_finite_rate_time_schedule]
      simp [pairExchangeFlow, pairRotation]
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [pairExchangeFlow_finite_rate_time_schedule_additive,
        pairExchangeFlow_finite_rate_time_schedule_smul, ih]


/-- A finite heterogeneous rate-time schedule preserves the weighted
squared spread of a finite family of pair states about its own weighted
center. The center is transported by the same schedule, so this
invariant controls the ensemble's internal dispersion rather than only
its pairwise distances or its energy about the origin.

**Assumptions:** an arbitrary finite vertex family, arbitrary real
vertex weights and pair states, and an arbitrary finite schedule of
real rate-time pairs. No positivity, normalization, or nonzero
assumptions are imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_centered_variance_invariant
    {V : Type*} (schedule : List (ℝ × ℝ))
    (vertices : Finset V) (weight : V → ℝ)
    (state : V → RealPair) :
    (vertices.toList.map (fun v =>
      weight v * pairNormSq
        (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state v) -
         (vertices.toList.map
           (fun w => weight w •
             schedule.foldr
               (fun p x => pairExchangeFlow p.1 p.2 x) (state w))).sum))).sum =
    (vertices.toList.map (fun v =>
      weight v * pairNormSq
        (state v -
         (vertices.toList.map
           (fun w => weight w • state w)).sum))).sum := by
  let center : RealPair :=
    (vertices.toList.map (fun w => weight w • state w)).sum
  let movedCenter : RealPair :=
    (vertices.toList.map (fun w =>
      weight w •
        schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state w))).sum
  have hcenter :
      schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) center =
        movedCenter := by
    simpa [center, movedCenter] using
      pairExchangeFlow_finite_rate_time_schedule_weighted_sum
        schedule (vertices.toList.map (fun w => (weight w, state w)))
  change
    (vertices.toList.map (fun v =>
      weight v * pairNormSq
        (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state v) -
         movedCenter))).sum =
    (vertices.toList.map (fun v =>
      weight v * pairNormSq (state v - center))).sum
  rw [← hcenter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _hv
  exact congrArg (fun z : ℝ => weight v * z)
    (pairExchangeFlow_finite_rate_time_schedule_pairwise_distance_invariant
      schedule (state v) center)




/-- A finite heterogeneous rate-time schedule transports the
normalized weighted center of a finite ensemble to the normalized
weighted center of the evolved ensemble. The total signed weight is
unchanged, and the statement therefore identifies the center itself
as an equivariant observable, not only its centered variance.

**Assumptions:** an arbitrary finite vertex family, arbitrary real
vertex weights and pair states, and an arbitrary finite schedule of
real rate-time pairs. The total weight must be nonzero so that the
normalized center is defined; individual weights may have either sign. -/
theorem pairExchangeFlow_finite_rate_time_schedule_normalized_weighted_center_equivariant
    {V : Type*} (schedule : List (ℝ × ℝ))
    (vertices : Finset V) (weight : V → ℝ)
    (state : V → RealPair)
    (hmass : (∑ v ∈ vertices, weight v) ≠ 0) :
    schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x)
        ((∑ v ∈ vertices, weight v)⁻¹ •
          (vertices.toList.map (fun v => weight v • state v)).sum) =
      (∑ v ∈ vertices, weight v)⁻¹ •
        (vertices.toList.map (fun v =>
          weight v • schedule.foldr
            (fun p x => pairExchangeFlow p.1 p.2 x) (state v))).sum := by
  rw [pairExchangeFlow_finite_rate_time_schedule_smul]
  simpa using congrArg
    (fun z : RealPair => (∑ v ∈ vertices, weight v)⁻¹ • z)
    (pairExchangeFlow_finite_rate_time_schedule_weighted_sum
      schedule (vertices.toList.map (fun v => (weight v, state v))))



/-- Every finite heterogeneous rate-time schedule preserves the
complex pairing of every ordered pair of real pair states. The real
and imaginary components encode, respectively, the Euclidean inner
product and oriented area, so this is a single invariant for the full
pairing rather than two unrelated scalar observations.

**Assumptions:** an arbitrary finite list of real rate-time pairs
and arbitrary real pair states. Rates and elapsed times may be zero,
negative, or vary independently; no normalization or
nondegeneracy condition is imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_complex_pairing_invariant
    (schedule : List (ℝ × ℝ)) (x y : RealPair) :
    star
        (pairToComplex
          (schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state) x)) *
      pairToComplex
        (schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) y) =
    star (pairToComplex x) * pairToComplex y := by
  apply Complex.ext
  · simpa [pairToComplex, Complex.mul_re, Complex.mul_im] using
      pairExchangeFlow_finite_rate_time_schedule_innerProduct_invariant
        schedule x y
  · simpa [pairToComplex, Complex.mul_re, Complex.mul_im] using
      pairExchangeFlow_finite_rate_time_schedule_orientedArea_invariant
        schedule x y



/--
A finite directed weighted graph preserves its total complex edge
pairing when each edge is transported by its own independently chosen
finite heterogeneous rate-time schedule. The invariant therefore
retains both the real cross-inner-product and oriented-area data under
edge-dependent, rather than globally synchronized, evolution.

**Assumptions:** arbitrary edge and vertex types, a finite edge set,
arbitrary source and target maps, arbitrary real edge weights and
vertex states, and an edge-indexed family of finite real rate-time
schedules. No positivity, normalization, or nonzero assumptions are
required.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_graph_edgewise_complex_pairing_invariant
    {ι V : Type*}
    (schedules : ι → List (ℝ × ℝ)) (edges : Finset ι)
    (weight : ι → ℝ) (source target : ι → V)
    (state : V → RealPair) :
    (∑ e ∈ edges, (weight e : ℂ) *
      (star (pairToComplex
          ((schedules e).foldr
            (fun p x => pairExchangeFlow p.1 p.2 x) (state (source e)))) *
        pairToComplex
          ((schedules e).foldr
            (fun p x => pairExchangeFlow p.1 p.2 x) (state (target e))))) =
    ∑ e ∈ edges, (weight e : ℂ) *
      (star (pairToComplex (state (source e))) *
        pairToComplex (state (target e))) := by
  apply Finset.sum_congr rfl
  intro e he
  exact congrArg (fun z => (weight e : ℂ) * z)
    (pairExchangeFlow_finite_rate_time_schedule_complex_pairing_invariant
      (schedules e) (state (source e)) (state (target e)))



/--
A finite heterogeneous rate-time schedule is an involution on the
entire balance--contrast plane exactly when its accumulated phase,
doubled by applying the schedule twice, has identity rotation
coefficients. This characterizes genuine order-two schedule actions,
including the identity as a degenerate involution, without imposing
conditions on any individual rate or duration.

**Assumptions:** an arbitrary finite list of real rate-time pairs.
Rates and durations may be zero, negative, or vary independently;
the equivalence concerns the action on every real pair state.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_involution_iff_double_phase_identity
    (schedule : List (ℝ × ℝ)) :
    (∀ x : RealPair,
      schedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state) x) = x) ↔
      Real.cos (2 * (schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum) = 1 ∧
        Real.sin (2 * (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum) = 0 := by
  let phase := (schedule.map
    (fun p : ℝ × ℝ => p.1 * p.2)).sum
  simp only [pairExchangeFlow_finite_rate_time_schedule]
  have hcompose (x : RealPair) :
      pairExchangeFlow 1 phase (pairExchangeFlow 1 phase x) =
        pairExchangeFlow 1 (2 * phase) x := by
    simpa [two_mul] using
      pairExchangeFlow_compose_as_single_phase 1 1 phase phase x
  constructor
  · intro h
    have hpoint : ∀ x : RealPair,
        pairRotation (Real.cos (2 * phase))
          (Real.sin (2 * phase)) x =
        pairRotation 1 0 x := by
      intro x
      have hx := h x
      rw [hcompose] at hx
      simpa [pairExchangeFlow, pairRotation] using hx
    have hcoeff :=
      (pairRotation_pointwise_eq_iff_coefficients_eq
        (Real.cos (2 * phase)) (Real.sin (2 * phase)) 1 0).mp hpoint
    simpa using hcoeff
  · rintro ⟨hcos, hsin⟩ x
    rw [hcompose]
    simp [pairExchangeFlow, pairRotation, phase, hcos, hsin]



/-- A finite heterogeneous rate-time schedule acts as the identity
on every real pair state if and only if its accumulated phase has
identity cosine and zero sine. This is a global operator criterion:
it distinguishes identity action from nontrivial rotations without
requiring any restriction on individual schedule entries.

**Assumptions:** an arbitrary finite list of real rate-time pairs.
Rates and durations may be zero, negative, or vary independently. -/
theorem pairExchangeFlow_finite_rate_time_schedule_identity_iff_phase_identity
    (schedule : List (ℝ × ℝ)) :
    (∀ x : RealPair,
      schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x = x) ↔
      Real.cos (schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum = 1 ∧
      Real.sin (schedule.map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum = 0 := by
  let phase := (schedule.map
    (fun p : ℝ × ℝ => p.1 * p.2)).sum
  simp only [pairExchangeFlow_finite_rate_time_schedule]
  have hpoint :
      (∀ x : RealPair,
        pairRotation (Real.cos phase) (Real.sin phase) x = x) ↔
      Real.cos phase = 1 ∧ Real.sin phase = 0 := by
    constructor
    · intro h
      have h' : ∀ x : RealPair,
          pairRotation (Real.cos phase) (Real.sin phase) x =
            pairRotation 1 0 x := fun x => by
        simpa [pairRotation] using h x
      have hcoeff :=
        (pairRotation_pointwise_eq_iff_coefficients_eq
          (Real.cos phase) (Real.sin phase) 1 0).mp h'
      simpa using hcoeff
    · rintro ⟨hcos, hsin⟩ x
      simp [pairRotation, hcos, hsin]
  simpa [phase, pairExchangeFlow] using hpoint


/--
The fixed-point set of a finite heterogeneous rate-time schedule is
exactly the zero state, unless its accumulated phase is an identity
rotation, in which case every state is fixed. This gives a complete
pointwise classification, not merely existence of a nonzero fixed
state.

**Assumptions:** an arbitrary finite list of real rate-time pairs
and an arbitrary real pair state. Rates and times may be zero,
negative, or vary independently.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_fixed_point_iff_zero_or_identity_phase
    (schedule : List (ℝ × ℝ)) (x : RealPair) :
    schedule.foldr
        (fun p state => pairExchangeFlow p.1 p.2 state) x = x ↔
      x = (0, 0) ∨
        (Real.cos (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum = 1 ∧
         Real.sin (schedule.map
          (fun p : ℝ × ℝ => p.1 * p.2)).sum = 0) := by
  constructor
  · intro hfix
    by_cases hx : x = (0, 0)
    · exact Or.inl hx
    · right
      have hglobal :=
        (pairExchangeFlow_finite_rate_time_schedule_nonzero_fixed_point_iff_identity
          schedule).mp ⟨x, hx, hfix⟩
      exact
        (pairExchangeFlow_finite_rate_time_schedule_identity_iff_phase_identity
          schedule).mp hglobal
  · rintro (hx | hphase)
    · subst x
      rw [pairExchangeFlow_finite_rate_time_schedule]
      simp [pairExchangeFlow, pairRotation]
    · exact
        (pairExchangeFlow_finite_rate_time_schedule_identity_iff_phase_identity
          schedule).mpr hphase x


/--
A finite heterogeneous rate-time schedule preserves the total
real-weighted oriented area of an arbitrary finite directed graph
whose vertices carry pair states. Each edge contributes the oriented
area of its ordered endpoint states, and edge weights may be signed.
This is a network-level conservation law: orientation-sensitive
interaction totals are invariant, not just individual pair areas or
squared-distance energies.

**Assumptions:** arbitrary vertex and edge types, a finite edge set,
arbitrary source and target maps, arbitrary real edge weights and
vertex states, and an arbitrary finite schedule of real rate-time
pairs. No positivity, normalization, or nonzero assumptions are
required.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_graph_oriented_area_invariant
    {ι V : Type*}
    (schedule : List (ℝ × ℝ)) (edges : Finset ι)
    (weight : ι → ℝ) (source target : ι → V)
    (state : V → RealPair) :
    (∑ e ∈ edges, weight e *
      ((schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (source e))).1 *
        (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (target e))).2 -
       (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (source e))).2 *
        (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (target e))).1)) =
    ∑ e ∈ edges, weight e *
      ( (state (source e)).1 * (state (target e)).2 -
        (state (source e)).2 * (state (target e)).1) := by
  apply Finset.sum_congr rfl
  intro e he
  rw [pairExchangeFlow_finite_rate_time_schedule_orientedArea_invariant]



/--
A finite heterogeneous rate-time schedule preserves the full
complex-valued edge pairing sum on every finite directed weighted
graph. This single invariant simultaneously packages the weighted
endpoint inner products and oriented areas, while allowing arbitrary
signed real edge weights and arbitrary directed incidence data.

**Assumptions:** arbitrary types of vertices and edge indices, a
finite edge set, arbitrary source and target maps, arbitrary real
edge weights, arbitrary vertex states in `RealPair`, and an
arbitrary finite list of real rate-time pairs. No positivity,
normalization, or nonzero assumptions are imposed.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_graph_complex_pairing_invariant
    {ι V : Type*}
    (schedule : List (ℝ × ℝ)) (edges : Finset ι)
    (weight : ι → ℝ) (source target : ι → V)
    (state : V → RealPair) :
    (∑ e ∈ edges, (weight e : ℂ) *
      (star (pairToComplex
          (schedule.foldr
            (fun p x => pairExchangeFlow p.1 p.2 x) (state (source e)))) *
        pairToComplex
          (schedule.foldr
            (fun p x => pairExchangeFlow p.1 p.2 x) (state (target e))))) =
    ∑ e ∈ edges, (weight e : ℂ) *
      (star (pairToComplex (state (source e))) *
        pairToComplex (state (target e))) := by
  apply Finset.sum_congr rfl
  intro e he
  rw [pairExchangeFlow_finite_rate_time_schedule_complex_pairing_invariant]


/--
A finite heterogeneous rate-time schedule preserves the complex
weighted cross-pairing between two independently assigned vertex
state fields on an arbitrary finite directed weighted graph. Unlike
the single-field graph invariant, the two endpoints may be drawn from
different state assignments, so the result controls mixed network
correlations as well as the diagonal graph energy.

**Assumptions:** arbitrary vertex and edge types, a finite edge set,
arbitrary source and target maps, arbitrary real edge weights, two
independent vertex-state maps into the real pair plane, and an
arbitrary finite schedule of real rate-time pairs. No positivity,
normalization, or nonzero assumptions are required.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_graph_cross_pairing_invariant
    {ι V : Type*}
    (schedule : List (ℝ × ℝ)) (edges : Finset ι)
    (weight : ι → ℝ) (source target : ι → V)
    (leftState rightState : V → RealPair) :
    (∑ e ∈ edges, (weight e : ℂ) *
      (star (pairToComplex
          (schedule.foldr
            (fun p x => pairExchangeFlow p.1 p.2 x)
            (leftState (source e)))) *
        pairToComplex
          (schedule.foldr
            (fun p x => pairExchangeFlow p.1 p.2 x)
            (rightState (target e))))) =
    ∑ e ∈ edges, (weight e : ℂ) *
      (star (pairToComplex (leftState (source e))) *
        pairToComplex (rightState (target e))) := by
  apply Finset.sum_congr rfl
  intro e he
  exact congrArg (fun z => (weight e : ℂ) * z)
    (pairExchangeFlow_finite_rate_time_schedule_complex_pairing_invariant
      schedule (leftState (source e)) (rightState (target e)))


/--
Two independently scheduled finite ensembles preserve their weighted
bipartite complex cross-pairing whenever the schedules have equal
accumulated rate-time phase. This retains both the real cross-inner
product and the oriented-area component, even when the two schedules
have different lengths and different entries.

**Assumptions:** two arbitrary finite lists of real rate-time pairs
with equal sums of rate-time products; two arbitrary finite vertex
sets over possibly different types; arbitrary real weights and
independent real-pair state assignments. Weights may be signed or
zero; no entrywise schedule matching is required.
-/
theorem pairExchangeFlow_finite_rate_time_schedules_equal_total_phase_weighted_bipartite_complex_cross_pairing_invariant
    {V W : Type*} (leftSchedule rightSchedule : List (ℝ × ℝ))
    (hphase :
      (leftSchedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum =
        (rightSchedule.map (fun p : ℝ × ℝ => p.1 * p.2)).sum)
    (leftVertices : Finset V) (rightVertices : Finset W)
    (leftWeight : V → ℝ) (rightWeight : W → ℝ)
    (leftState : V → RealPair) (rightState : W → RealPair) :
    (∑ v ∈ leftVertices, ∑ w ∈ rightVertices,
      (leftWeight v * rightWeight w : ℂ) *
        (star (pairToComplex
          (leftSchedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state)
            (leftState v))) *
         pairToComplex
          (rightSchedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state)
            (rightState w)))) =
    ∑ v ∈ leftVertices, ∑ w ∈ rightVertices,
      (leftWeight v * rightWeight w : ℂ) *
        (star (pairToComplex (leftState v)) *
          pairToComplex (rightState w)) := by
  classical
  let phase := (leftSchedule.map
    (fun p : ℝ × ℝ => p.1 * p.2)).sum
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  rw [pairExchangeFlow_finite_rate_time_schedule,
    pairExchangeFlow_finite_rate_time_schedule, ← hphase]
  have hpair :=
    pairExchangeFlow_finite_rate_time_schedule_complex_pairing_invariant
      [(1, phase)] (leftState v) (rightState w)
  simpa [phase, pairExchangeFlow_finite_rate_time_schedule] using
    congrArg (fun z : ℂ => (leftWeight v * rightWeight w : ℂ) * z) hpair


/-- A finite heterogeneous rate-time schedule preserves not only
weighted superpositions but also the exact zero-sum constraint of a
finite signed ensemble. The transported weighted sum vanishes if and
only if the original weighted sum vanishes; thus invertible pair
evolution cannot create or erase a balance constraint among samples.

**Assumptions:** an arbitrary finite list of real rate-time pairs
and an arbitrary finite list of real-weighted real-pair samples.
Weights, rates, and times may be zero or negative; no normalization
or nondegeneracy condition is imposed. -/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_sum_zero_iff_initial_sum_zero
    (schedule : List (ℝ × ℝ))
    (samples : List (ℝ × RealPair)) :
    (samples.map
      (fun p =>
        p.1 • schedule.foldr
          (fun q state => pairExchangeFlow q.1 q.2 state) p.2)).sum =
        (0, 0) ↔
      (samples.map (fun p => p.1 • p.2)).sum = (0, 0) := by
  rw [← pairExchangeFlow_finite_rate_time_schedule_weighted_sum]
  let inverseSchedule :=
    schedule.reverse.map (fun p : ℝ × ℝ => (p.1, -p.2))
  constructor
  · intro hzero
    have hinv := congrArg
      (fun z : RealPair =>
        inverseSchedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) z) hzero
    have hcancel :
        inverseSchedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state)
          (schedule.foldr
            (fun p state => pairExchangeFlow p.1 p.2 state)
            ((samples.map (fun p => p.1 • p.2)).sum)) =
          (samples.map (fun p => p.1 • p.2)).sum :=
      pairExchangeFlow_finite_rate_time_schedule_inverse
        schedule ((samples.map (fun p => p.1 • p.2)).sum)
    have hzeroInv :
        inverseSchedule.foldr
          (fun p state => pairExchangeFlow p.1 p.2 state) (0, 0) = (0, 0) := by
      rw [pairExchangeFlow_finite_rate_time_schedule]
      simp [pairExchangeFlow, pairRotation]
    simp only [] at hinv
    rw [hzeroInv] at hinv
    exact hcancel.symm.trans hinv
  · intro hzero
    rw [hzero]
    simp only [pairExchangeFlow_finite_rate_time_schedule]
    simp [pairExchangeFlow, pairRotation]




/--
A finite directed weighted graph preserves its complex edge pairing
when the source and target endpoint of each edge are transported by
independent finite rate-time schedules, provided those two schedules
have the same accumulated phase on that edge. Thus endpointwise
schedule equality is not required: only equality of the total phase
for each directed edge is needed.

**Assumptions:** arbitrary edge and vertex types, a finite edge set,
arbitrary source and target maps, arbitrary real edge weights and
vertex states, and two edge-indexed families of finite real
rate-time schedules. The accumulated phases of the two schedules
must agree separately on every edge. No positivity, normalization,
or nonzero assumptions are imposed.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_edgewise_equal_phase_complex_pairing_invariant
    {ι V : Type*}
    (sourceSchedules targetSchedules : ι → List (ℝ × ℝ))
    (hphase : ∀ e,
      ((sourceSchedules e).map (fun p : ℝ × ℝ => p.1 * p.2)).sum =
        ((targetSchedules e).map (fun p : ℝ × ℝ => p.1 * p.2)).sum)
    (edges : Finset ι) (weight : ι → ℝ)
    (source target : ι → V) (state : V → RealPair) :
    (∑ e ∈ edges, (weight e : ℂ) *
      (star (pairToComplex
        ((sourceSchedules e).foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (source e)))) *
       pairToComplex
        ((targetSchedules e).foldr
          (fun p x => pairExchangeFlow p.1 p.2 x) (state (target e))))) =
    ∑ e ∈ edges, (weight e : ℂ) *
      (star (pairToComplex (state (source e))) *
       pairToComplex (state (target e))) := by
  classical
  apply Finset.sum_congr rfl
  intro e he
  let phase := ((sourceSchedules e).map
    (fun p : ℝ × ℝ => p.1 * p.2)).sum
  have hpair :=
    pairExchangeFlow_finite_rate_time_schedule_complex_pairing_invariant
      [(1, phase)] (state (source e)) (state (target e))
  have htarget :
      ((targetSchedules e).map
        (fun p : ℝ × ℝ => p.1 * p.2)).sum = phase :=
    (hphase e).symm
  have hsourceAction :
      (sourceSchedules e).foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) (state (source e)) =
      pairExchangeFlow 1 phase (state (source e)) := by
    rw [pairExchangeFlow_finite_rate_time_schedule]
  have htargetAction :
      (targetSchedules e).foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) (state (target e)) =
      pairExchangeFlow 1 phase (state (target e)) := by
    rw [pairExchangeFlow_finite_rate_time_schedule]
    simp [phase, htarget]
  rw [hsourceAction, htargetAction]
  simpa [pairExchangeFlow_finite_rate_time_schedule] using
    congrArg (fun z : ℂ => (weight e : ℂ) * z) hpair


/--
A finite heterogeneous rate-time schedule preserves the weighted
centered cross-inner-product of two state fields on the same finite
vertex family. The two weighted centers are transported by the same
linear schedule, so the invariant measures cross-correlation about
the moving ensemble centers rather than about the origin.

**Assumptions:** an arbitrary finite vertex set, arbitrary real
vertex weights, two arbitrary real-pair state fields, and an
arbitrary finite list of real rate-time pairs. Weights may be signed
or zero; no normalization or nonzero-mass condition is imposed.
-/
theorem pairExchangeFlow_finite_rate_time_schedule_weighted_centered_cross_inner_product_invariant
    {V : Type*} (schedule : List (ℝ × ℝ))
    (vertices : Finset V) (weight : V → ℝ)
    (leftState rightState : V → RealPair) :
    (vertices.toList.map (fun v =>
      weight v *
        (((schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x)
          (leftState v -
            (vertices.toList.map
              (fun w => weight w • leftState w)).sum)).1 *
         (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x)
          (rightState v -
            (vertices.toList.map
              (fun w => weight w • rightState w)).sum)).1) +
        ((schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x)
          (leftState v -
            (vertices.toList.map
              (fun w => weight w • leftState w)).sum)).2 *
         (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x)
          (rightState v -
            (vertices.toList.map
              (fun w => weight w • rightState w)).sum)).2)))).sum =
    (vertices.toList.map (fun v =>
      weight v *
        ((leftState v -
          (vertices.toList.map
            (fun w => weight w • leftState w)).sum).1 *
         (rightState v -
          (vertices.toList.map
            (fun w => weight w • rightState w)).sum).1 +
         (leftState v -
          (vertices.toList.map
            (fun w => weight w • leftState w)).sum).2 *
         (rightState v -
          (vertices.toList.map
            (fun w => weight w • rightState w)).sum).2))).sum := by
  let leftCenter : RealPair :=
    (vertices.toList.map (fun w => weight w • leftState w)).sum
  let rightCenter : RealPair :=
    (vertices.toList.map (fun w => weight w • rightState w)).sum
  let movedLeftCenter : RealPair :=
    (vertices.toList.map (fun w =>
      weight w • schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) (leftState w))).sum
  let movedRightCenter : RealPair :=
    (vertices.toList.map (fun w =>
      weight w • schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) (rightState w))).sum
  have hleftCenter :
      schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) leftCenter =
        movedLeftCenter := by
    simpa [leftCenter, movedLeftCenter] using
      pairExchangeFlow_finite_rate_time_schedule_weighted_sum
        schedule (vertices.toList.map (fun w => (weight w, leftState w)))
  have hrightCenter :
      schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) rightCenter =
        movedRightCenter := by
    simpa [rightCenter, movedRightCenter] using
      pairExchangeFlow_finite_rate_time_schedule_weighted_sum
        schedule (vertices.toList.map (fun w => (weight w, rightState w)))
  have hleftDiff (v : V) :
      schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x)
        (leftState v - leftCenter) =
      schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) (leftState v) -
        movedLeftCenter := by
    rw [sub_eq_add_neg,
      pairExchangeFlow_finite_rate_time_schedule_additive,
      show (-leftCenter) = (-1 : ℝ) • leftCenter by simp,
      pairExchangeFlow_finite_rate_time_schedule_smul,
      hleftCenter]
    simp [sub_eq_add_neg]
  have hrightDiff (v : V) :
      schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x)
        (rightState v - rightCenter) =
      schedule.foldr
        (fun p x => pairExchangeFlow p.1 p.2 x) (rightState v) -
        movedRightCenter := by
    rw [sub_eq_add_neg,
      pairExchangeFlow_finite_rate_time_schedule_additive,
      show (-rightCenter) = (-1 : ℝ) • rightCenter by simp,
      pairExchangeFlow_finite_rate_time_schedule_smul,
      hrightCenter]
    simp [sub_eq_add_neg]
  change
    (vertices.toList.map (fun v =>
      weight v *
        (((schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x)
          (leftState v - leftCenter)).1 *
         (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x)
          (rightState v - rightCenter)).1) +
        ((schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x)
          (leftState v - leftCenter)).2 *
         (schedule.foldr
          (fun p x => pairExchangeFlow p.1 p.2 x)
          (rightState v - rightCenter)).2)))).sum =
    (vertices.toList.map (fun v =>
      weight v *
        ((leftState v - leftCenter).1 * (rightState v - rightCenter).1 +
         (leftState v - leftCenter).2 * (rightState v - rightCenter).2))).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  exact congrArg (fun z : ℝ => weight v * z)
    (pairExchangeFlow_finite_rate_time_schedule_innerProduct_invariant
      schedule (leftState v - leftCenter) (rightState v - rightCenter))


end CRPCRD
