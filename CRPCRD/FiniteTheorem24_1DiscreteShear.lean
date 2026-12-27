import Mathlib

noncomputable section

/-!
# Finite Boolean-cube product rule and current-curl shear identity

A finite 2x2x2 periodic Boolean grid is used as a discrete model.
Each coordinate difference is the oriented edge difference and each
edge average is the arithmetic mean of its two endpoint values.
The product rule is exact with these staggered averages.

The resulting curl decomposition is an algebraic finite-grid analogue
of Theorem 24.1(f). The density-weighted vorticity term uses the
directional edge averages of the density; it is not silently
identified with pointwise density times an unstaggered curl.
-/

namespace CRPCRD

/-- Vertices of the finite periodic three-dimensional grid. -/
abbrev FiniteShearGrid := Bool × Bool × Bool

/-- Flip the first periodic coordinate. -/
def finiteShearFlipX (p : FiniteShearGrid) : FiniteShearGrid :=
  (!p.1, p.2.1, p.2.2)

/-- Flip the second periodic coordinate. -/
def finiteShearFlipY (p : FiniteShearGrid) : FiniteShearGrid :=
  (p.1, !p.2.1, p.2.2)

/-- Flip the third periodic coordinate. -/
def finiteShearFlipZ (p : FiniteShearGrid) : FiniteShearGrid :=
  (p.1, p.2.1, !p.2.2)

/-- Oriented finite difference along the first coordinate. -/
def finiteShearDx (f : FiniteShearGrid → ℝ) (p : FiniteShearGrid) : ℝ :=
  f (finiteShearFlipX p) - f p

/-- Oriented finite difference along the second coordinate. -/
def finiteShearDy (f : FiniteShearGrid → ℝ) (p : FiniteShearGrid) : ℝ :=
  f (finiteShearFlipY p) - f p

/-- Oriented finite difference along the third coordinate. -/
def finiteShearDz (f : FiniteShearGrid → ℝ) (p : FiniteShearGrid) : ℝ :=
  f (finiteShearFlipZ p) - f p

/-- First-coordinate edge average. -/
def finiteShearAvgX (f : FiniteShearGrid → ℝ) (p : FiniteShearGrid) : ℝ :=
  (f (finiteShearFlipX p) + f p) / 2

/-- Second-coordinate edge average. -/
def finiteShearAvgY (f : FiniteShearGrid → ℝ) (p : FiniteShearGrid) : ℝ :=
  (f (finiteShearFlipY p) + f p) / 2

/-- Third-coordinate edge average. -/
def finiteShearAvgZ (f : FiniteShearGrid → ℝ) (p : FiniteShearGrid) : ℝ :=
  (f (finiteShearFlipZ p) + f p) / 2

/-- Exact product rule for an edge difference and its endpoint averages. -/
theorem finiteShearDx_mul
    (f g : FiniteShearGrid → ℝ) (p : FiniteShearGrid) :
    finiteShearDx (fun q => f q * g q) p =
      finiteShearAvgX f p * finiteShearDx g p +
        finiteShearAvgX g p * finiteShearDx f p := by
  simp [finiteShearDx, finiteShearAvgX]
  ring

/-- Exact product rule in the second coordinate. -/
theorem finiteShearDy_mul
    (f g : FiniteShearGrid → ℝ) (p : FiniteShearGrid) :
    finiteShearDy (fun q => f q * g q) p =
      finiteShearAvgY f p * finiteShearDy g p +
        finiteShearAvgY g p * finiteShearDy f p := by
  simp [finiteShearDy, finiteShearAvgY]
  ring

/-- Exact product rule in the third coordinate. -/
theorem finiteShearDz_mul
    (f g : FiniteShearGrid → ℝ) (p : FiniteShearGrid) :
    finiteShearDz (fun q => f q * g q) p =
      finiteShearAvgZ f p * finiteShearDz g p +
        finiteShearAvgZ g p * finiteShearDz f p := by
  simp [finiteShearDz, finiteShearAvgZ]
  ring

/-- A three-component real field on the finite three-dimensional Boolean cube. -/
abbrev FiniteShearVector :=
  (FiniteShearGrid → ℝ) ×
    (FiniteShearGrid → ℝ) ×
    (FiniteShearGrid → ℝ)

/-- Discrete curl using the three oriented edge differences. -/
def finiteShearCurl (F : FiniteShearVector) : FiniteShearVector :=
  (fun p => finiteShearDy F.2.2 p - finiteShearDz F.2.1 p,
    fun p => finiteShearDz F.1 p - finiteShearDx F.2.2 p,
    fun p => finiteShearDx F.2.1 p - finiteShearDy F.1 p)

/-- Pointwise product of a scalar density and a three-component field. -/
def finiteShearDensityProduct
    (rho : FiniteShearGrid → ℝ) (v : FiniteShearVector) :
    FiniteShearVector :=
  (fun p => rho p * v.1 p,
    fun p => rho p * v.2.1 p,
    fun p => rho p * v.2.2 p)

/-- The density-weighted vorticity contribution, with density averaged
on the particular oriented edges used by each curl component. -/
def finiteShearWeightedVorticity
    (rho : FiniteShearGrid → ℝ) (v : FiniteShearVector) :
    FiniteShearVector :=
  (fun p =>
    finiteShearAvgY rho p * finiteShearDy v.2.2 p -
      finiteShearAvgZ rho p * finiteShearDz v.2.1 p,
    fun p =>
    finiteShearAvgZ rho p * finiteShearDz v.1 p -
      finiteShearAvgX rho p * finiteShearDx v.2.2 p,
    fun p =>
    finiteShearAvgX rho p * finiteShearDx v.2.1 p -
      finiteShearAvgY rho p * finiteShearDy v.1 p)

/-- The density-gradient/phase-flow shear contribution. Its component
formula uses the endpoint average of the phase-flow component on the
same edge as the corresponding density difference. -/
def finiteShearDensityPhaseShear
    (rho : FiniteShearGrid → ℝ) (v : FiniteShearVector) :
    FiniteShearVector :=
  (fun p =>
    finiteShearAvgY v.2.2 p * finiteShearDy rho p -
      finiteShearAvgZ v.2.1 p * finiteShearDz rho p,
    fun p =>
    finiteShearAvgZ v.1 p * finiteShearDz rho p -
      finiteShearAvgX v.2.2 p * finiteShearDx rho p,
    fun p =>
    finiteShearAvgX v.2.1 p * finiteShearDx rho p -
      finiteShearAvgY v.1 p * finiteShearDy rho p)

/-- Exact finite-grid product decomposition:
curl(rho v) = density-weighted curl(v) + density/phase shear.
This follows solely from the three edge product rules above. -/
theorem finiteShearCurl_densityProduct
    (rho : FiniteShearGrid → ℝ) (v : FiniteShearVector) :
    finiteShearCurl (finiteShearDensityProduct rho v) =
      (fun p => (finiteShearWeightedVorticity rho v).1 p +
        (finiteShearDensityPhaseShear rho v).1 p,
       fun p => (finiteShearWeightedVorticity rho v).2.1 p +
        (finiteShearDensityPhaseShear rho v).2.1 p,
       fun p => (finiteShearWeightedVorticity rho v).2.2 p +
        (finiteShearDensityPhaseShear rho v).2.2 p) := by
  apply Prod.ext
  · funext p
    simp [finiteShearCurl, finiteShearDensityProduct,
      finiteShearWeightedVorticity, finiteShearDensityPhaseShear,
      finiteShearDy_mul, finiteShearDz_mul]
    ring
  · apply Prod.ext
    · funext p
      simp [finiteShearCurl, finiteShearDensityProduct,
        finiteShearWeightedVorticity, finiteShearDensityPhaseShear,
        finiteShearDz_mul, finiteShearDx_mul]
      ring
    · funext p
      simp [finiteShearCurl, finiteShearDensityProduct,
        finiteShearWeightedVorticity, finiteShearDensityPhaseShear,
        finiteShearDx_mul, finiteShearDy_mul]
      ring

/-- Scalar multiplication of a three-component finite field. -/
def finiteShearScale (c : ℝ) (F : FiniteShearVector) : FiniteShearVector :=
  (fun p => c * F.1 p, fun p => c * F.2.1 p, fun p => c * F.2.2 p)

/-- Discrete gauge-invariant phase-flow field dS/hbar - A,
formed from the three finite coordinate differences and a real
three-component link-potential field A. -/
def finiteTheorem24_1DiscretePhaseFlow
    (S : FiniteShearGrid → ℝ) (A : FiniteShearVector) (hbar : ℝ) :
    FiniteShearVector :=
  (fun p => hbar⁻¹ * finiteShearDx S p - A.1 p,
    fun p => hbar⁻¹ * finiteShearDy S p - A.2.1 p,
    fun p => hbar⁻¹ * finiteShearDz S p - A.2.2 p)

/-- Finite covariant current j = rho v / m. Here v is the
discrete gauge-invariant phase-flow input; no continuum derivative
or field equation is assumed. -/
def finiteTheorem24_1DiscreteCurrent
    (rho : FiniteShearGrid → ℝ) (v : FiniteShearVector) (m : ℝ) :
    FiniteShearVector :=
  finiteShearScale (m⁻¹) (finiteShearDensityProduct rho v)

/-- Finite density/phase shear C, normalized by 2 hbar as in the
continuous identity. -/
def finiteTheorem24_1DiscreteShear
    (rho : FiniteShearGrid → ℝ) (v : FiniteShearVector) (hbar : ℝ) :
    FiniteShearVector :=
  finiteShearScale ((2 * hbar)⁻¹)
    (finiteShearDensityPhaseShear rho v)

/-- Finite density-weighted vorticity term, normalized by m. -/
def finiteTheorem24_1DiscreteWeightedVorticity
    (rho : FiniteShearGrid → ℝ) (v : FiniteShearVector) (m : ℝ) :
    FiniteShearVector :=
  finiteShearScale (m⁻¹) (finiteShearWeightedVorticity rho v)

/-- The discrete gradient of a scalar potential has zero curl
on the finite periodic Boolean grid. Mixed coordinate differences
commute because the three coordinate flips act on independent bits. -/
def finiteShearGradient (S : FiniteShearGrid → ℝ) : FiniteShearVector :=
  (finiteShearDx S, finiteShearDy S, finiteShearDz S)

theorem finiteShearCurl_gradient_eq_zero
    (S : FiniteShearGrid → ℝ) :
    finiteShearCurl (finiteShearGradient S) =
      (fun _ => 0, fun _ => 0, fun _ => 0) := by
  apply Prod.ext
  · funext p
    simp [finiteShearCurl, finiteShearGradient, finiteShearDx,
      finiteShearDy, finiteShearDz, finiteShearFlipX,
      finiteShearFlipY, finiteShearFlipZ]
    ring
  · apply Prod.ext
    · funext p
      simp [finiteShearCurl, finiteShearGradient, finiteShearDx,
        finiteShearDy, finiteShearDz, finiteShearFlipX,
        finiteShearFlipY, finiteShearFlipZ]
      ring
    · funext p
      simp [finiteShearCurl, finiteShearGradient, finiteShearDx,
        finiteShearDy, finiteShearDz, finiteShearFlipX,
        finiteShearFlipY, finiteShearFlipZ]
      ring

/-- The curl of the finite gauge-invariant phase flow is exactly the
negative curl of the link connection: the scalar phase contributes
no curvature. This is the finite-grid identity d(dS)=0 expressed in
the Boolean-cube vector/curl model. No nonzero or normalization
assumption on hbar is needed for this algebraic identity. -/
theorem finiteTheorem24_1DiscretePhaseFlow_curl_eq_neg_connection
    (S : FiniteShearGrid → ℝ) (A : FiniteShearVector) (hbar : ℝ) :
    finiteShearCurl (finiteTheorem24_1DiscretePhaseFlow S A hbar) =
      - finiteShearCurl A := by
  apply Prod.ext
  · funext p
    simp [finiteTheorem24_1DiscretePhaseFlow, finiteShearCurl,
      finiteShearDx, finiteShearDy, finiteShearDz,
      finiteShearFlipX, finiteShearFlipY, finiteShearFlipZ]
    ring
  · apply Prod.ext
    · funext p
      simp [finiteTheorem24_1DiscretePhaseFlow, finiteShearCurl,
        finiteShearDx, finiteShearDy, finiteShearDz,
        finiteShearFlipX, finiteShearFlipY, finiteShearFlipZ]
      ring
    · funext p
      simp [finiteTheorem24_1DiscretePhaseFlow, finiteShearCurl,
        finiteShearDx, finiteShearDy, finiteShearDz,
        finiteShearFlipX, finiteShearFlipY, finiteShearFlipZ]
      ring

/-- The discrete curl commutes with constant scalar multiplication. -/
theorem finiteShearCurl_scale (c : ℝ) (F : FiniteShearVector) :
    finiteShearCurl (finiteShearScale c F) =
      finiteShearScale c (finiteShearCurl F) := by
  apply Prod.ext
  · funext p
    simp [finiteShearCurl, finiteShearScale, finiteShearDx,
      finiteShearDy, finiteShearDz]
    ring
  · apply Prod.ext
    · funext p
      simp [finiteShearCurl, finiteShearScale, finiteShearDx,
        finiteShearDy, finiteShearDz]
      ring
    · funext p
      simp [finiteShearCurl, finiteShearScale, finiteShearDx,
        finiteShearDy, finiteShearDz]
      ring

/-- Finite-grid counterpart of the current-curl shear decomposition
in Theorem 24.1(f). For nonzero m and hbar, the curl of the finite
covariant current is the sum of the normalized density/phase shear
and the density-weighted vorticity contribution.

The latter uses edge-averaged density, as required by the exact
finite-difference product rule. No additional paper-level physical
hypothesis is introduced; m and hbar are merely nonzero normalization
constants of this finite algebraic model. -/
theorem finiteTheorem24_1_discrete_current_curl_shear
    (rho : FiniteShearGrid → ℝ) (v : FiniteShearVector)
    (m hbar : ℝ) (hm : m ≠ 0) (hhbar : hbar ≠ 0) :
    finiteShearCurl (finiteTheorem24_1DiscreteCurrent rho v m) =
      finiteShearScale (2 * hbar / m)
        (finiteTheorem24_1DiscreteShear rho v hbar) +
      finiteTheorem24_1DiscreteWeightedVorticity rho v m := by
  rw [finiteTheorem24_1DiscreteCurrent, finiteShearCurl_scale,
    finiteShearCurl_densityProduct]
  apply Prod.ext
  · funext p
    simp [finiteTheorem24_1DiscreteShear,
      finiteTheorem24_1DiscreteWeightedVorticity,
      finiteShearScale]
    have hm0 : m ≠ 0 := hm
    have hh0 : 2 * hbar ≠ 0 := mul_ne_zero (by norm_num) hhbar
    field_simp
    ring
  · apply Prod.ext
    · funext p
      simp [finiteTheorem24_1DiscreteShear,
        finiteTheorem24_1DiscreteWeightedVorticity,
        finiteShearScale]
      have hm0 : m ≠ 0 := hm
      have hh0 : 2 * hbar ≠ 0 := mul_ne_zero (by norm_num) hhbar
      field_simp
      ring
    · funext p
      simp [finiteTheorem24_1DiscreteShear,
        finiteTheorem24_1DiscreteWeightedVorticity,
        finiteShearScale]
      have hm0 : m ≠ 0 := hm
      have hh0 : 2 * hbar ≠ 0 := mul_ne_zero (by norm_num) hhbar
      field_simp
      ring


/-! ## Finite discrete-time creation of transverse shear

The following witness is a kinematic finite-grid analogue of the
zero-shear creation mechanism in Proposition 24.1's dynamic discussion.
It is deliberately not presented as a solution of a discrete or
continuum Schrödinger equation: the potential-gradient phase update is
an explicit finite algebraic update rule.
-/

/-- A density profile varying only along the first Boolean coordinate. -/
def finiteShearSeedDensity (p : FiniteShearGrid) : ℝ :=
  if p.1 then 1 else 0

/-- A potential varying only along the transverse second coordinate. -/
def finiteShearTransversePotential (p : FiniteShearGrid) : ℝ :=
  if p.2.1 then 1 else 0

/-- Explicit finite phase-flow increment generated by a potential
gradient. The real coefficient lam includes the chosen update scale;
this is a kinematic update rule, not a discretized Schrödinger
equation. -/
def finiteShearPotentialPhaseUpdate (lam : ℝ)
    (V : FiniteShearGrid → ℝ) : FiniteShearVector :=
  finiteShearScale (-lam) (finiteShearGradient V)

/-- The initial zero phase flow has zero density/phase shear for the
finite seed density. -/
theorem finiteShearSeedDensity_zeroPhaseFlow_zero_shear :
    finiteShearDensityPhaseShear finiteShearSeedDensity
      (0, 0, 0) =
        (fun _ => 0, fun _ => 0, fun _ => 0) := by
  apply Prod.ext
  · funext p
    simp [finiteShearDensityPhaseShear,
      finiteShearAvgY, finiteShearAvgZ]
  · apply Prod.ext
    · funext p
      simp [finiteShearDensityPhaseShear,
        finiteShearAvgZ, finiteShearAvgX]
    · funext p
      simp [finiteShearDensityPhaseShear,
        finiteShearAvgX, finiteShearAvgY]

/-- A transverse potential-gradient update creates nonzero shear
from the preceding zero-shear state. At the vertex
(false,false,false), the third shear component is exactly -lam.

**Assumptions:** the periodic Boolean grid Bool × Bool × Bool, the
explicit first-coordinate density profile, the explicit second-
coordinate potential, and a nonzero real update coefficient lam.

**Scope:** this is a finite kinematic witness for shear generation
under a transverse potential-gradient phase-flow increment. It does
not derive that increment from a discrete Schrödinger equation and
does not prove the continuum Gaussian example or its time derivative. -/
theorem finiteShearPotentialPhaseUpdate_generates_nonzero_shear
    (lam : ℝ) (hlam : lam ≠ 0) :
    finiteShearDensityPhaseShear finiteShearSeedDensity
      (finiteShearPotentialPhaseUpdate lam
        finiteShearTransversePotential) ≠
      (fun _ => 0, fun _ => 0, fun _ => 0) := by
  intro hzero
  have hcomponent := congrArg
    (fun F : FiniteShearVector => F.2.2 (false, false, false))
    hzero
  have hvalue :
      (finiteShearDensityPhaseShear finiteShearSeedDensity
        (finiteShearPotentialPhaseUpdate lam
          finiteShearTransversePotential)).2.2
          (false, false, false) = -lam := by
    simp [finiteShearDensityPhaseShear,
      finiteShearPotentialPhaseUpdate, finiteShearSeedDensity,
      finiteShearTransversePotential, finiteShearScale,
      finiteShearGradient, finiteShearAvgX, finiteShearAvgY,
      finiteShearDx, finiteShearDy, finiteShearDz,
      finiteShearFlipX, finiteShearFlipY, finiteShearFlipZ]
  have : -lam = 0 := by simpa [hvalue] using hcomponent
  exact hlam (by linarith)


/-- Exact pointwise profile of the third shear component generated by
the transverse potential update. Its sign alternates independently
with the first and second Boolean coordinates, while its magnitude
is exactly the update coefficient. The identity holds for every
real coefficient, including zero, and at every vertex of the finite
periodic Boolean grid. -/
theorem finiteShearPotentialPhaseUpdate_thirdComponent_pointwise
    (lam : ℝ) (p : FiniteShearGrid) :
    (finiteShearDensityPhaseShear finiteShearSeedDensity
      (finiteShearPotentialPhaseUpdate lam
        finiteShearTransversePotential)).2.2 p =
      -lam * (if p.1 then -1 else 1) *
        (if p.2.1 then -1 else 1) := by
  simp [finiteShearDensityPhaseShear,
    finiteShearPotentialPhaseUpdate, finiteShearSeedDensity,
    finiteShearTransversePotential, finiteShearScale,
    finiteShearGradient, finiteShearAvgX, finiteShearAvgY,
    finiteShearDx, finiteShearDy, finiteShearDz,
    finiteShearFlipX, finiteShearFlipY, finiteShearFlipZ]
  cases h1 : p.1 <;> cases h2 : p.2.1 <;> simp [h1, h2] <;> ring


/-- Exact full-vector profile of the density/phase shear generated by
the transverse potential-gradient update. The first two components
vanish identically, and the third component has the signed
two-coordinate profile established above. This is an identity at
every vertex of the finite periodic Boolean grid. -/
theorem finiteShearPotentialPhaseUpdate_fullVector_pointwise
    (lam : ℝ) :
    finiteShearDensityPhaseShear finiteShearSeedDensity
      (finiteShearPotentialPhaseUpdate lam
        finiteShearTransversePotential) =
      (fun _ => 0, fun _ => 0, fun p =>
        -lam * (if p.1 then -1 else 1) *
          (if p.2.1 then -1 else 1)) := by
  apply Prod.ext
  · funext p
    simp [finiteShearDensityPhaseShear,
      finiteShearPotentialPhaseUpdate, finiteShearSeedDensity,
      finiteShearTransversePotential, finiteShearScale,
      finiteShearGradient, finiteShearAvgY, finiteShearAvgZ,
      finiteShearDy, finiteShearDz,
      finiteShearFlipY, finiteShearFlipZ]
  · apply Prod.ext
    · funext p
      simp [finiteShearDensityPhaseShear,
        finiteShearPotentialPhaseUpdate, finiteShearSeedDensity,
        finiteShearTransversePotential, finiteShearScale,
        finiteShearGradient, finiteShearAvgZ, finiteShearAvgX,
        finiteShearDz, finiteShearDx,
        finiteShearFlipZ, finiteShearFlipX]
    · funext p
      exact finiteShearPotentialPhaseUpdate_thirdComponent_pointwise lam p

end CRPCRD

end
