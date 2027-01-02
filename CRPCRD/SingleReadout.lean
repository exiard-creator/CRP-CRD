import Mathlib

/-!
# Finite-dimensional single-readout obstruction

This file formalizes a finite real linear-algebra analogue of the
information-loss point in Proposition 5.1 of
"Omnidirectional Complementary Relational Dynamics".

A scalar linear readout on a three-coordinate real state space has a
nontrivial kernel, hence cannot be injective. This is only a
finite-dimensional linear-functional lemma. It does not formalize
trace-class operators, density operators, complex Hilbert spaces, or
the rank-one detector construction in the paper.
-/

namespace CRPCRD.Omnidirectional

/-- A scalar linear readout specified by three real coefficients. -/
def singleScalarReadout (m x : Fin 3 → ℝ) : ℝ :=
  m 0 * x 0 + m 1 * x 1 + m 2 * x 2

/-- An explicit nonzero vector in the kernel of a scalar readout. -/
noncomputable def singleScalarReadoutKernelWitness (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if m 0 = 0 ∧ m 1 = 0 then
    fun i => if i = 0 then 1 else 0
  else
    fun i => if i = 0 then -m 1 else if i = 1 then m 0 else 0

/-- The constructed kernel witness is nonzero. -/
theorem singleScalarReadoutKernelWitness_ne_zero (m : Fin 3 → ℝ) :
    singleScalarReadoutKernelWitness m ≠ 0 := by
  by_cases h : m 0 = 0 ∧ m 1 = 0
  · intro hx
    have h0 := congrFun hx 0
    simp [singleScalarReadoutKernelWitness, h] at h0
  · intro hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp [singleScalarReadoutKernelWitness, h] at h0 h1
    exact h ⟨h1, h0⟩

/-- Every scalar linear readout on this three-coordinate space has a
nonzero kernel vector. -/
theorem singleScalarReadoutKernel_nontrivial (m : Fin 3 → ℝ) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ singleScalarReadout m x = 0 := by
  refine ⟨singleScalarReadoutKernelWitness m,
    singleScalarReadoutKernelWitness_ne_zero m, ?_⟩
  by_cases h : m 0 = 0 ∧ m 1 = 0
  · simp [singleScalarReadout, singleScalarReadoutKernelWitness, h]
  · have hformula :
        singleScalarReadout m
          (fun i => if i = 0 then -m 1 else if i = 1 then m 0 else 0) = 0 := by
      simp [singleScalarReadout]
      ring
    simpa [singleScalarReadoutKernelWitness, h] using hformula

/-- Consequently, a single scalar linear readout is not injective. -/
theorem singleScalarReadout_not_injective (m : Fin 3 → ℝ) :
    ¬ Function.Injective (singleScalarReadout m) := by
  intro hinj
  obtain ⟨x, hx, hzero⟩ := singleScalarReadoutKernel_nontrivial m
  have hEq : singleScalarReadout m x = singleScalarReadout m 0 := by
    simpa [singleScalarReadout] using hzero
  exact hx (hinj hEq)

/--
General finite-dimensional version of the single-scalar-readout
obstruction: a linear map from a real vector space of dimension at
least two into ℝ cannot be injective.
-/
theorem realScalarLinearMap_not_injective_of_finrank_gt_one
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] ℝ)
    (hdim : 1 < Module.finrank ℝ V) :
    ¬ Function.Injective B := by
  intro hinj
  have hrank := LinearMap.finrank_range_add_finrank_ker B
  have hrange : Module.finrank ℝ (LinearMap.range B) ≤ 1 := by
    simpa using (LinearMap.range B).finrank_le
  have hkerpos : 0 < Module.finrank ℝ (LinearMap.ker B) := by
    omega
  have hkerdim : 1 ≤ Module.finrank ℝ (LinearMap.ker B) := by
    omega
  have hkerne : LinearMap.ker B ≠ ⊥ :=
    (Submodule.one_le_finrank_iff).mp hkerdim
  obtain ⟨x, hxmem, hxne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hkerne
  have hzero : B x = 0 := LinearMap.mem_ker.mp hxmem
  have hEq : B x = B 0 := by simpa using hzero
  exact hxne (hinj hEq)

/--
Field-general version: over any division ring, a linear functional
from a finite-dimensional vector space of dimension at least two
into the scalar field has a nontrivial kernel.
-/
theorem scalarLinearMap_not_injective_of_finrank_gt_one
    {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : V →ₗ[K] K)
    (hdim : 1 < Module.finrank K V) :
    ¬ Function.Injective B := by
  intro hinj
  have hrank := LinearMap.finrank_range_add_finrank_ker B
  have hrange : Module.finrank K (LinearMap.range B) ≤ 1 := by
    simpa using (LinearMap.range B).finrank_le
  have hkerpos : 0 < Module.finrank K (LinearMap.ker B) := by
    omega
  have hkerdim : 1 ≤ Module.finrank K (LinearMap.ker B) := by
    omega
  have hkerne : LinearMap.ker B ≠ ⊥ :=
    (Submodule.one_le_finrank_iff).mp hkerdim
  obtain ⟨x, hxmem, hxne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hkerne
  have hzero : B x = 0 := LinearMap.mem_ker.mp hxmem
  have hEq : B x = B 0 := by simpa using hzero
  exact hxne (hinj hEq)


/--
A nonzero scalar linear readout on a finite-dimensional real vector
space has a kernel of codimension exactly one. Thus the dimension of
the invisible subspace is not merely positive: it is determined
exactly by the state-space dimension.

**Assumptions:** a finite-dimensional real vector space and a
nonzero real-linear scalar readout. No inner product or choice of
coordinates is required.
-/
theorem realScalarLinearMap_kernel_finrank
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] ℝ) (hB : B ≠ 0) :
    Module.finrank ℝ (LinearMap.ker B) + 1 =
      Module.finrank ℝ V := by
  have hnonzero : ∃ x : V, B x ≠ 0 := by
    by_contra h
    apply hB
    ext x
    exact not_ne_iff.mp (not_exists.mp h x)
  obtain ⟨x, hx⟩ := hnonzero
  have hrange_ne : LinearMap.range B ≠ ⊥ := by
    intro hrange
    have hmem : B x ∈ LinearMap.range B := ⟨x, rfl⟩
    rw [hrange] at hmem
    exact hx (by simpa using hmem)
  have hrange_lower :
      1 ≤ Module.finrank ℝ (LinearMap.range B) :=
    (Submodule.one_le_finrank_iff).mpr hrange_ne
  have hrange_upper :
      Module.finrank ℝ (LinearMap.range B) ≤ 1 := by
    simpa using (LinearMap.range B).finrank_le
  have hrank := LinearMap.finrank_range_add_finrank_ker B
  omega


/--
A nonzero scalar linear readout is injective exactly in the
one-dimensional case. Combined with the exact kernel-dimension
formula, this identifies the sharp dimensional boundary between
lossless and necessarily lossy scalar readout.

**Assumptions:** a finite-dimensional real vector space and a
nonzero real-linear functional to ℝ.
-/
theorem realScalarLinearMap_injective_iff_finrank_eq_one
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] ℝ) (hB : B ≠ 0) :
    Function.Injective B ↔ Module.finrank ℝ V = 1 := by
  constructor
  · intro hinj
    have hker : LinearMap.ker B = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hrank := realScalarLinearMap_kernel_finrank B hB
    rw [hker] at hrank
    simp at hrank
    omega
  · intro hdim
    have hrank := realScalarLinearMap_kernel_finrank B hB
    have hzero : Module.finrank ℝ (LinearMap.ker B) = 0 := by
      omega
    have hker : LinearMap.ker B = ⊥ := by
      by_contra hne
      have hpos : 1 ≤ Module.finrank ℝ (LinearMap.ker B) :=
        (Submodule.one_le_finrank_iff).mpr hne
      omega
    exact LinearMap.ker_eq_bot.mp hker


/--
A real scalar readout reaches every scalar value exactly when it is
not the zero linear map. This complements the kernel-dimension result:
a nonzero readout has both a codimension-one invisible subspace and
the full scalar line as its observable range.

**Assumptions:** a real-linear map from a real vector space to ℝ.
Finite-dimensionality is not needed for this range characterization.
-/
theorem realScalarLinearMap_surjective_iff_nonzero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) :
    Function.Surjective B ↔ B ≠ 0 := by
  constructor
  · intro hsurj hzero
    obtain ⟨x, hx⟩ := hsurj (1 : ℝ)
    have hBx : B x = 0 := by
      rw [hzero]
      simp
    rw [hBx] at hx
    norm_num at hx
  · intro hB y
    have hnonzero : ∃ x : V, B x ≠ 0 := by
      by_contra h
      apply hB
      ext x
      exact not_ne_iff.mp (not_exists.mp h x)
    obtain ⟨x, hx⟩ := hnonzero
    refine ⟨(y / B x) • x, ?_⟩
    rw [map_smul]
    field_simp [hx]


/--
Every state splits into an invisible component in the kernel of a
nonzero scalar readout and a component along one fixed visible
direction. The coefficient of the visible component is uniquely
determined by the readout value.

**Assumptions:** a real-linear scalar readout and one vector on which
it is nonzero. Finite-dimensionality and an inner product are not
required.
-/
theorem realScalarLinearMap_kernel_complement_decomposition
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) :
    ∀ v : V, ∃ k : V, B k = 0 ∧
      ∃ r : ℝ, v = k + r • x := by
  intro v
  refine ⟨v - (B v / B x) • x, ?_, B v / B x, ?_⟩
  · simp only [map_sub, map_smul]
    rw [smul_eq_mul, div_mul_cancel₀ (B v) hx]
    ring
  · abel


/--
The state space is linearly equivalent to the product of the invisible
kernel and one real observable coordinate. Thus the kernel decomposition
is a genuine direct-product splitting, not only an existential
representation of each state.

**Assumptions:** a real vector space, a real-linear scalar readout, and
one vector whose readout is nonzero. No finite-dimensionality or inner
product assumption is required.
-/
noncomputable def realScalarLinearMap_kernel_product_equiv
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) :
    (LinearMap.ker B × ℝ) ≃ₗ[ℝ] V := by
  let F : (LinearMap.ker B × ℝ) →ₗ[ℝ] V :=
    { toFun := fun p => (p.1 : V) + p.2 • x
      map_add' := by
        intro a b
        simp [add_smul]
        abel
      map_smul' := by
        intro c a
        simp [smul_add, mul_smul] }
  have hF_inj : Function.Injective F := by
    intro a b hab
    have hmul : a.2 * B x = b.2 * B x := by
      simpa [F, map_add, map_smul, smul_eq_mul,
        a.1.property, b.1.property] using congrArg B hab
    have hscalar : a.2 = b.2 := mul_right_cancel₀ hx hmul
    have hkernel : (a.1 : V) = (b.1 : V) := by
      have h := hab
      change (a.1 : V) + a.2 • x = (b.1 : V) + b.2 • x at h
      rw [hscalar] at h
      exact add_right_cancel h
    exact Prod.ext (Subtype.ext hkernel) hscalar
  have hF_surj : Function.Surjective F := by
    intro v
    obtain ⟨k, hk, r, hr⟩ :=
      realScalarLinearMap_kernel_complement_decomposition B x hx v
    refine ⟨⟨⟨k, hk⟩, r⟩, ?_⟩
    change (k : V) + r • x = v
    exact hr.symm
  exact LinearEquiv.ofBijective F ⟨hF_inj, hF_surj⟩


/--
The invisible component and the visible scalar coefficient in the
kernel-complement decomposition are both uniquely determined. In
particular, the decomposition is a direct sum with a canonical
coordinate, rather than merely an existence statement.

**Assumptions:** a real-linear scalar readout and a vector with
nonzero readout. No finite-dimensionality or inner product is needed.
-/
theorem realScalarLinearMap_kernel_complement_decomposition_unique
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0)
    (v k : V) (r : ℝ) :
    (B k = 0 ∧ v = k + r • x) ↔
      (k = v - (B v / B x) • x ∧ r = B v / B x) := by
  constructor
  · rintro ⟨hk, hv⟩
    have hBr : B v = r * B x := by
      rw [hv, map_add, hk, map_smul, smul_eq_mul]
      simp
    have hr : r = B v / B x := by
      calc
        r = (r * B x) / B x := by
          field_simp [hx]
        _ = B v / B x := by rw [← hBr]
    constructor
    · have hkv : k = v - r • x := by
        rw [hv]
        abel
      rw [hr] at hkv
      exact hkv
    · exact hr
  · rintro ⟨rfl, rfl⟩
    constructor
    · simp only [map_sub, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ (B v) hx]
      simp
    · abel


/--
Canonical projection of a state onto the invisible kernel along a
chosen visible direction. The accompanying theorem establishes that
this map lands in the kernel, fixes every kernel vector, and is
idempotent.

**Assumptions:** a real-linear scalar readout and a vector with
nonzero readout. No finite-dimensionality or inner product is needed.
-/
noncomputable def realScalarLinearMap_kernelProjection
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) : V → V :=
  fun v => v - (B v / B x) • x

/-- The canonical invisible-component projection is a retraction
onto the readout kernel, hence an idempotent projection. -/
theorem realScalarLinearMap_kernelProjection_properties
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) (v : V) :
    B (realScalarLinearMap_kernelProjection B x hx v) = 0 ∧
      (∀ k : V, B k = 0 →
        realScalarLinearMap_kernelProjection B x hx k = k) ∧
      realScalarLinearMap_kernelProjection B x hx
        (realScalarLinearMap_kernelProjection B x hx v) =
          realScalarLinearMap_kernelProjection B x hx v := by
  have hproj :
      B (realScalarLinearMap_kernelProjection B x hx v) = 0 := by
    simp only [realScalarLinearMap_kernelProjection, map_sub, map_smul,
      smul_eq_mul]
    rw [div_mul_cancel₀ (B v) hx]
    simp
  refine ⟨hproj, ?_, ?_⟩
  · intro k hk
    simp [realScalarLinearMap_kernelProjection, hk]
  · have hexpand :
        realScalarLinearMap_kernelProjection B x hx
            (realScalarLinearMap_kernelProjection B x hx v) =
          realScalarLinearMap_kernelProjection B x hx v -
            (B (realScalarLinearMap_kernelProjection B x hx v) /
              B x) • x := rfl
    rw [hexpand, hproj]
    simp



/-- The image of the canonical invisible-component projection is
exactly the kernel of the scalar readout. The projection is therefore
a surjective retraction onto the full invisible subspace, not merely
a map whose values happen to lie in that kernel.

**Assumptions:** a real-linear scalar readout and a chosen direction
with nonzero readout. No finite-dimensionality or inner product is
required. -/
theorem realScalarLinearMap_kernelProjection_range
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) :
    Set.range (realScalarLinearMap_kernelProjection B x hx) =
      {v : V | B v = 0} := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact (realScalarLinearMap_kernelProjection_properties
      B x hx u).1
  · intro hv
    exact ⟨v, (realScalarLinearMap_kernelProjection_properties
      B x hx v).2.1 v hv⟩


/--
A state is fixed by the canonical invisible-component projection
exactly when its scalar readout vanishes. Thus the fixed-point set of
the projection is precisely the invisible kernel.

**Assumptions:** a real-linear scalar readout and a chosen direction
with nonzero readout. No finite-dimensionality or inner product is
required.
-/
theorem realScalarLinearMap_kernelProjection_fixed_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) (v : V) :
    realScalarLinearMap_kernelProjection B x hx v = v ↔ B v = 0 := by
  constructor
  · intro h
    have hzero :=
      (realScalarLinearMap_kernelProjection_properties B x hx v).1
    rw [h] at hzero
    exact hzero
  · intro hv
    simp [realScalarLinearMap_kernelProjection, hv]




/-- The complementary visible component selected by a nonzero
scalar readout and a fixed visible direction. -/
noncomputable def realScalarLinearMap_visibleProjection
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) : V → V :=
  fun v => (B v / B x) • x

/--
The canonical invisible-kernel projection and its complementary
visible-direction projection form a pair of complementary
idempotents: they sum to the identity, each is idempotent, and their
two mixed compositions vanish. This upgrades the statewise kernel
decomposition to an operator-level direct-sum splitting.

**Assumptions:** a real-linear scalar readout and a chosen vector
whose readout is nonzero. No finite-dimensionality or inner product
is required.
-/
theorem realScalarLinearMap_kernel_visible_projections_complementary
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) (v : V) :
    realScalarLinearMap_kernelProjection B x hx v +
        realScalarLinearMap_visibleProjection B x hx v = v ∧
      realScalarLinearMap_kernelProjection B x hx
          (realScalarLinearMap_kernelProjection B x hx v) =
        realScalarLinearMap_kernelProjection B x hx v ∧
      realScalarLinearMap_visibleProjection B x hx
          (realScalarLinearMap_visibleProjection B x hx v) =
        realScalarLinearMap_visibleProjection B x hx v ∧
      realScalarLinearMap_kernelProjection B x hx
          (realScalarLinearMap_visibleProjection B x hx v) = 0 ∧
      realScalarLinearMap_visibleProjection B x hx
          (realScalarLinearMap_kernelProjection B x hx v) = 0 := by
  have hkernel :
      B (realScalarLinearMap_kernelProjection B x hx v) = 0 :=
    (realScalarLinearMap_kernelProjection_properties B x hx v).1
  have hvisible :
      B (realScalarLinearMap_visibleProjection B x hx v) = B v := by
    simp only [realScalarLinearMap_visibleProjection, map_smul,
      smul_eq_mul]
    exact div_mul_cancel₀ (B v) hx
  have hsum :
      realScalarLinearMap_kernelProjection B x hx v +
        realScalarLinearMap_visibleProjection B x hx v = v := by
    simp [realScalarLinearMap_kernelProjection,
      realScalarLinearMap_visibleProjection]
  have hP2 :=
    (realScalarLinearMap_kernelProjection_properties B x hx v).2.2
  have hPQ :
      realScalarLinearMap_kernelProjection B x hx
          (realScalarLinearMap_visibleProjection B x hx v) = 0 := by
    have hcoeff : B v / B x * B x / B x = B v / B x := by
      field_simp
    simp [realScalarLinearMap_kernelProjection,
      realScalarLinearMap_visibleProjection, hvisible, hcoeff]
  have hQP :
      realScalarLinearMap_visibleProjection B x hx
          (realScalarLinearMap_kernelProjection B x hx v) = 0 := by
    simp [realScalarLinearMap_visibleProjection, hkernel]
  have hQ2 :
      realScalarLinearMap_visibleProjection B x hx
          (realScalarLinearMap_visibleProjection B x hx v) =
        realScalarLinearMap_visibleProjection B x hx v := by
    have hcoeff : B v / B x * B x / B x = B v / B x := by
      field_simp
    simp [realScalarLinearMap_visibleProjection, hvisible, hcoeff]
  exact ⟨hsum, hP2, hQ2, hPQ, hQP⟩


/-- The canonical projection onto the invisible kernel is a real-linear
operator. Thus its pointwise decomposition properties are compatible
with addition and scalar superposition, allowing the invisible
component to be treated as a genuine linear observable complement.

**Assumptions:** a real-linear scalar readout and a chosen vector with
nonzero readout. No finite-dimensionality or inner product is required. -/
theorem realScalarLinearMap_kernelProjection_linear
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) :
    (∀ u v : V,
      realScalarLinearMap_kernelProjection B x hx (u + v) =
        realScalarLinearMap_kernelProjection B x hx u +
          realScalarLinearMap_kernelProjection B x hx v) ∧
    (∀ c : ℝ, ∀ v : V,
      realScalarLinearMap_kernelProjection B x hx (c • v) =
        c • realScalarLinearMap_kernelProjection B x hx v) := by
  constructor
  · intro u v
    simp only [realScalarLinearMap_kernelProjection, map_add,
      add_div, add_smul]
    abel
  · intro c v
    simp only [realScalarLinearMap_kernelProjection, map_smul,
      smul_sub, smul_smul, smul_eq_mul]
    congr 1
    field_simp


/--
Two canonical invisible-kernel projections defined using different
visible directions absorb one another: applying either projection
after the other leaves the latter result unchanged.

**Assumptions:** one real-linear scalar readout and two directions
whose readouts are nonzero. No finite-dimensionality or inner product
is required.
-/
theorem realScalarLinearMap_kernelProjection_absorption
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x y : V)
    (hx : B x ≠ 0) (hy : B y ≠ 0) (v : V) :
    realScalarLinearMap_kernelProjection B x hx
        (realScalarLinearMap_kernelProjection B y hy v) =
      realScalarLinearMap_kernelProjection B y hy v ∧
    realScalarLinearMap_kernelProjection B y hy
        (realScalarLinearMap_kernelProjection B x hx v) =
      realScalarLinearMap_kernelProjection B x hx v := by
  constructor
  · exact
      (realScalarLinearMap_kernelProjection_properties
        B x hx (realScalarLinearMap_kernelProjection B y hy v)).2.1
        (realScalarLinearMap_kernelProjection B y hy v)
        (realScalarLinearMap_kernelProjection_properties B y hy v).1
  · exact
      (realScalarLinearMap_kernelProjection_properties
        B y hy (realScalarLinearMap_kernelProjection B x hx v)).2.1
        (realScalarLinearMap_kernelProjection B x hx v)
        (realScalarLinearMap_kernelProjection_properties B x hx v).1


/--
The canonical visible-direction projection has image exactly equal
to the one-dimensional subspace generated by the chosen visible
direction. Together with the kernel projection, this identifies the
two complementary components as their exact operator ranges.

**Assumptions:** a real-linear scalar readout and a chosen direction
with nonzero readout. No finite-dimensionality or inner product is
required.
-/
theorem realScalarLinearMap_visibleProjection_range
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) :
    Set.range (realScalarLinearMap_visibleProjection B x hx) =
      {v : V | ∃ r : ℝ, v = r • x} := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨B u / B x, rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r • x, ?_⟩
    simp [realScalarLinearMap_visibleProjection, map_smul,
      smul_eq_mul, mul_div_cancel_right₀ r hx]



/--
A finite chronological sequence of canonical invisible-kernel
projections, all defined by the same scalar readout, has the same
action as its first projection. Every later projection fixes the
kernel-valued output of the first one.

**Assumptions:** a real vector space, one real-linear scalar readout,
a first direction with nonzero readout, and a finite list of further
directions each with nonzero readout. No finite-dimensionality or
inner product is required.
-/
theorem realScalarLinearMap_kernelProjection_finite_fold_absorption
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ)
    (d : {x : V // B x ≠ 0})
    (ds : List {x : V // B x ≠ 0}) (v : V) :
    List.foldl
        (fun w e =>
          realScalarLinearMap_kernelProjection B e.1 e.2 w)
        v (d :: ds) =
      realScalarLinearMap_kernelProjection B d.1 d.2 v := by
  have hfixed :
      ∀ (es : List {x : V // B x ≠ 0}) (w : V),
        B w = 0 →
        List.foldl
            (fun z e =>
              realScalarLinearMap_kernelProjection B e.1 e.2 z)
            w es = w := by
    intro es
    induction es with
    | nil =>
        intro w hw
        rfl
    | cons e es ih =>
        intro w hw
        simp only [List.foldl_cons]
        have hfix :=
          (realScalarLinearMap_kernelProjection_properties
            B e.1 e.2 w).2.1 w hw
        rw [hfix]
        exact ih w hw
  simp only [List.foldl_cons]
  exact hfixed ds
    (realScalarLinearMap_kernelProjection B d.1 d.2 v)
    (realScalarLinearMap_kernelProjection_properties
      B d.1 d.2 v).1


/--
A finite sequence of visible-direction projections sharing one scalar
readout, followed by a final visible projection, is equivalent to
that final projection alone. Earlier visible projections preserve
the scalar readout, so the last chosen visible direction determines
the final output.

**Assumptions:** a real vector space, one real-linear scalar readout,
a finite list of directions and a final direction, each with nonzero
readout. No finite-dimensionality or inner product is required.
-/
theorem realScalarLinearMap_visibleProjection_finite_fold_absorption
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ)
    (ds : List {x : V // B x ≠ 0})
    (d : {x : V // B x ≠ 0}) (v : V) :
    List.foldl
        (fun w e =>
          realScalarLinearMap_visibleProjection B e.1 e.2 w)
        v (ds ++ [d]) =
      realScalarLinearMap_visibleProjection B d.1 d.2 v := by
  have hreadout (e : {x : V // B x ≠ 0}) (w : V) :
      B (realScalarLinearMap_visibleProjection B e.1 e.2 w) = B w := by
    simp only [realScalarLinearMap_visibleProjection, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ (B w) e.2
  induction ds generalizing v with
  | nil =>
      simp [realScalarLinearMap_visibleProjection]
  | cons e es ih =>
      simp only [List.cons_append, List.foldl_cons]
      rw [ih]
      change
        (B (realScalarLinearMap_visibleProjection B e.1 e.2 v) /
          B d.1) • d.1 =
        (B v / B d.1) • d.1
      rw [hreadout]


/--
After any finite sequence of visible-direction projections with a
common scalar readout, the invisible-kernel projection along a fixed
direction is the folded visible output minus the component in that
fixed direction determined by the original readout. The finite visible
fold preserves the scalar readout, which determines exactly the
subtracted component.

**Assumptions:** a real vector space, one real-linear scalar readout,
a finite list of directions and a final direction, each with nonzero
readout. No finite-dimensionality or inner product is required.
-/
theorem realScalarLinearMap_kernelProjection_after_finite_visible_fold
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ)
    (ds : List {x : V // B x ≠ 0})
    (d : {x : V // B x ≠ 0}) (v : V) :
    realScalarLinearMap_kernelProjection B d.1 d.2
        (List.foldl
          (fun w e =>
            realScalarLinearMap_visibleProjection B e.1 e.2 w)
          v ds) =
      List.foldl
          (fun w e =>
            realScalarLinearMap_visibleProjection B e.1 e.2 w)
          v ds - (B v / B d.1) • d.1 := by
  have hreadout_fold :
      ∀ (es : List {x : V // B x ≠ 0}) (w : V),
        B (List.foldl
          (fun z e =>
            realScalarLinearMap_visibleProjection B e.1 e.2 z)
          w es) = B w := by
    intro es
    induction es with
    | nil =>
        intro w
        rfl
    | cons e es ih =>
        intro w
        simp only [List.foldl_cons]
        rw [ih]
        simp only [realScalarLinearMap_visibleProjection, map_smul,
          smul_eq_mul]
        exact div_mul_cancel₀ (B w) e.2
  change
    List.foldl
        (fun w e =>
          realScalarLinearMap_visibleProjection B e.1 e.2 w)
        v ds -
      (B (List.foldl
        (fun w e =>
          realScalarLinearMap_visibleProjection B e.1 e.2 w)
        v ds) / B d.1) • d.1 =
    List.foldl
        (fun w e =>
          realScalarLinearMap_visibleProjection B e.1 e.2 w)
        v ds - (B v / B d.1) • d.1
  rw [hreadout_fold]


/--
The complementary visible-direction projection is itself a real-linear
operator. Together with the linear invisible-kernel projection, this
makes both components of the finite-readout direct-sum splitting
compatible with arbitrary real superposition.

**Assumptions:** a real-linear scalar readout and a chosen direction
with nonzero readout. No finite-dimensionality or inner product is
required.
-/
theorem realScalarLinearMap_visibleProjection_linear
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ) (x : V) (hx : B x ≠ 0) :
    (∀ u v : V,
      realScalarLinearMap_visibleProjection B x hx (u + v) =
        realScalarLinearMap_visibleProjection B x hx u +
          realScalarLinearMap_visibleProjection B x hx v) ∧
    (∀ c : ℝ, ∀ v : V,
      realScalarLinearMap_visibleProjection B x hx (c • v) =
        c • realScalarLinearMap_visibleProjection B x hx v) := by
  constructor
  · intro u v
    simp only [realScalarLinearMap_visibleProjection, map_add,
      add_div, add_smul]
  · intro c v
    simp only [realScalarLinearMap_visibleProjection, map_smul,
      smul_smul, smul_eq_mul]
    congr 1
    ring


/--
Any finite sequence of invisible-kernel projections followed by any
finite sequence of visible-direction projections with the same scalar
readout annihilates the state. The first sequence places the state in
the readout kernel, and every subsequent visible projection therefore
returns zero.

**Assumptions:** a real vector space, one real-linear scalar readout,
and two nonempty finite lists of directions, each with nonzero
readout. No finite-dimensionality or inner product is required.
-/
theorem realScalarLinearMap_visibleProjection_finite_fold_after_kernelProjection_finite_fold_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ)
    (d : {x : V // B x ≠ 0})
    (ds : List {x : V // B x ≠ 0})
    (es : List {x : V // B x ≠ 0})
    (e : {x : V // B x ≠ 0}) (v : V) :
    List.foldl
        (fun w q =>
          realScalarLinearMap_visibleProjection B q.1 q.2 w)
        (List.foldl
          (fun w q =>
            realScalarLinearMap_kernelProjection B q.1 q.2 w)
          v (d :: ds))
        (es ++ [e]) = 0 := by
  rw [realScalarLinearMap_kernelProjection_finite_fold_absorption]
  rw [realScalarLinearMap_visibleProjection_finite_fold_absorption]
  have hkernel :
      B (realScalarLinearMap_kernelProjection B d.1 d.2 v) = 0 :=
    (realScalarLinearMap_kernelProjection_properties
      B d.1 d.2 v).1
  simp [realScalarLinearMap_visibleProjection, hkernel]


/--
A finite visible-projection fold followed by a finite invisible-kernel
projection fold has an exact closed form: the kernel fold reduces to
its first projection, while the visible fold preserves the original
scalar readout used in the subtracted component.

**Assumptions:** a real vector space, one real-linear scalar readout,
a finite list of visible directions with nonzero readout, and a
nonempty finite list of invisible-kernel projection directions with
nonzero readout. No finite-dimensionality or inner product is required.
-/
theorem realScalarLinearMap_kernelProjection_finite_fold_after_visibleProjection_finite_fold
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] ℝ)
    (vs : List {x : V // B x ≠ 0})
    (d : {x : V // B x ≠ 0})
    (ds : List {x : V // B x ≠ 0}) (v : V) :
    List.foldl
        (fun w q =>
          realScalarLinearMap_kernelProjection B q.1 q.2 w)
        (List.foldl
          (fun w q =>
            realScalarLinearMap_visibleProjection B q.1 q.2 w)
          v vs)
        (d :: ds) =
      List.foldl
          (fun w q =>
            realScalarLinearMap_visibleProjection B q.1 q.2 w)
          v vs - (B v / B d.1) • d.1 := by
  rw [realScalarLinearMap_kernelProjection_finite_fold_absorption]
  exact realScalarLinearMap_kernelProjection_after_finite_visible_fold
    B vs d v



end CRPCRD.Omnidirectional
