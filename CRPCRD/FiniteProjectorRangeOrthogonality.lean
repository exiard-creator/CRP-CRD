import Mathlib
import CRPCRD.FiniteProjectiveBornRule

/-!
# Finite projector-range orthogonality

This module proves the finite-coordinate projector criterion in
Proposition 16.3, equation (168), of
"Complementary Relational Dynamics and Three-Dimensional Closure":
for self-adjoint coordinate projectors, the product of two projectors
vanishes exactly when their ranges are orthogonal.

The result is stated for finite complex coordinate spaces. It does
not assert the corresponding theorem for arbitrary Hilbert spaces.
-/

namespace CRPCRD

/-- A coordinate basis vector at index i. -/
def finiteCoordinateBasisVector {κ : Type*} [DecidableEq κ]
    (i : κ) : κ → ℂ :=
  fun j => if j = i then 1 else 0

/-- Pairing against a coordinate basis vector reads the corresponding
coordinate. -/
theorem finiteComplexCoordinateInner_basis_left
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (i : κ) (z : κ → ℂ) :
    finiteComplexCoordinateInner (finiteCoordinateBasisVector i) z =
      z i := by
  classical
  simp [finiteComplexCoordinateInner, finiteCoordinateBasisVector]

/-- For finite self-adjoint coordinate projectors, vanishing product
is equivalent to orthogonality of their ranges. -/
theorem finiteCoordinateProjector_comp_eq_zero_iff_range_orthogonal
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P Q : FiniteCoordinateProjector κ) :
    P.map.comp Q.map = 0 ↔
      ∀ x y,
        finiteComplexCoordinateInner (P.map x) (Q.map y) = 0 := by
  constructor
  · intro h x y
    rw [P.selfAdjoint]
    have hzero : P.map (Q.map y) = 0 := by
      have h' := congrArg
        (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L y) h
      simpa using h'
    simp [hzero, finiteComplexCoordinateInner]
  · intro h
    apply LinearMap.ext
    intro y
    funext i
    have hcoord :
        finiteComplexCoordinateInner
          (finiteCoordinateBasisVector i) (P.map (Q.map y)) = 0 := by
      rw [← P.selfAdjoint]
      exact h (finiteCoordinateBasisVector i) y
    rw [finiteComplexCoordinateInner_basis_left] at hcoord
    exact hcoord


/-- The product of two finite-coordinate self-adjoint projectors
vanishes exactly when their ranges are orthogonal.  Range membership
is stated using the actual linear-map ranges, rather than only pairs
of vectors already written as projector outputs. -/
theorem finiteCoordinateProjector_comp_eq_zero_iff_ranges_orthogonal
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P Q : FiniteCoordinateProjector κ) :
    P.map.comp Q.map = 0 ↔
      ∀ x ∈ LinearMap.range P.map,
        ∀ y ∈ LinearMap.range Q.map,
          finiteComplexCoordinateInner x y = 0 := by
  constructor
  · intro h x hx y hy
    rcases LinearMap.mem_range.mp hx with ⟨x', rfl⟩
    rcases LinearMap.mem_range.mp hy with ⟨y', rfl⟩
    exact
      (finiteCoordinateProjector_comp_eq_zero_iff_range_orthogonal P Q).mp
        h x' y'
  · intro h
    apply
      (finiteCoordinateProjector_comp_eq_zero_iff_range_orthogonal P Q).mpr
    intro x y
    exact h (P.map x) (LinearMap.mem_range.mpr ⟨x, rfl⟩)
      (Q.map y) (LinearMap.mem_range.mpr ⟨y, rfl⟩)

theorem finiteCoordinateProjector_coarse_graining_weight
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P : ι → FiniteCoordinateProjector κ)
    (horthP : ∀ i j, i ≠ j →
      (P i).map.comp (P j).map = 0)
    (ψ : κ → ℂ) (s : Finset ι) :
    finiteProjectiveBranchWeight (∑ i ∈ s, (P i).map ψ) =
      ∑ i ∈ s, finiteProjectiveBranchWeight ((P i).map ψ) := by
  classical
  have hmain : ∀ s : Finset ι,
      finiteProjectiveBranchWeight (∑ i ∈ s, (P i).map ψ) =
        ∑ i ∈ s, finiteProjectiveBranchWeight ((P i).map ψ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp [finiteProjectiveBranchWeight,
          finiteComplexCoordinateNormSq, finiteComplexCoordinateInner]
    | @insert a t ha ih =>
        have hcross :
            finiteComplexCoordinateInner ((P a).map ψ)
              (∑ i ∈ t, (P i).map ψ) = 0 := by
          rw [(P a).selfAdjoint]
          rw [map_sum]
          unfold finiteComplexCoordinateInner
          simp only [Finset.sum_apply]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro i hi
          have hne : a ≠ i := by
            intro h
            subst i
            exact ha hi
          have hzero : (P a).map ((P i).map ψ) = 0 := by
            have h := congrArg
              (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L ψ)
              (horthP a i hne)
            simpa using h
          simp [hzero, finiteComplexCoordinateInner]
        have hnorm :=
          finiteComplexCoordinateNormSq_add_of_inner_eq_zero
            ((P a).map ψ) (∑ i ∈ t, (P i).map ψ) hcross
        have hstep :
            finiteProjectiveBranchWeight
                ((P a).map ψ + ∑ i ∈ t, (P i).map ψ) =
              finiteProjectiveBranchWeight ((P a).map ψ) +
                finiteProjectiveBranchWeight (∑ i ∈ t, (P i).map ψ) := by
          simpa [finiteProjectiveBranchWeight, Complex.add_re] using
            congrArg Complex.re hnorm
        calc
          finiteProjectiveBranchWeight (∑ i ∈ insert a t, (P i).map ψ) =
              finiteProjectiveBranchWeight
                ((P a).map ψ + ∑ i ∈ t, (P i).map ψ) := by
                  congr 1
                  simp [Finset.sum_insert, ha]
          _ = finiteProjectiveBranchWeight ((P a).map ψ) +
                finiteProjectiveBranchWeight (∑ i ∈ t, (P i).map ψ) :=
                  hstep
          _ = finiteProjectiveBranchWeight ((P a).map ψ) +
                ∑ i ∈ t, finiteProjectiveBranchWeight ((P i).map ψ) := by
                  rw [ih]
          _ = ∑ i ∈ insert a t,
                finiteProjectiveBranchWeight ((P i).map ψ) := by
                  simp [Finset.sum_insert, ha]
  exact hmain s


/-- Merging two orthogonal finite-coordinate projective outcomes
produces another finite-coordinate projector.  The two ordered zero
product assumptions express orthogonality of the two ranges. -/
noncomputable def finiteCoordinateProjector_merge
    {κ : Type*} [Fintype κ]
    (P Q : FiniteCoordinateProjector κ)
    (hPQ : P.map.comp Q.map = 0)
    (hQP : Q.map.comp P.map = 0) :
    FiniteCoordinateProjector κ where
  map := P.map + Q.map
  idempotent := by
    apply LinearMap.ext
    intro x
    have hpq := congrArg
      (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x) hPQ
    have hqp := congrArg
      (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x) hQP
    have hpp : P.map (P.map x) = P.map x := by
      have h := congrArg
        (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x) P.idempotent
      simpa using h
    have hqq : Q.map (Q.map x) = Q.map x := by
      have h := congrArg
        (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x) Q.idempotent
      simpa using h
    change P.map (P.map x + Q.map x) +
        Q.map (P.map x + Q.map x) =
      P.map x + Q.map x
    rw [map_add, map_add]
    have hpq' : P.map (Q.map x) = 0 := by simpa using hpq
    have hqp' : Q.map (P.map x) = 0 := by simpa using hqp
    rw [hpp, hqq, hpq', hqp']
    simp
  selfAdjoint := by
    intro x y
    show finiteComplexCoordinateInner ((P.map + Q.map) x) y =
      finiteComplexCoordinateInner x ((P.map + Q.map) y)
    simp only [LinearMap.add_apply]
    unfold finiteComplexCoordinateInner
    simp only [Pi.add_apply, star_add, add_mul, mul_add,
      Finset.sum_add_distrib]
    have hP := P.selfAdjoint x y
    have hQ := Q.selfAdjoint x y
    unfold finiteComplexCoordinateInner at hP hQ
    rw [hP, hQ]


/-- The complement of a finite-coordinate orthogonal projector is
again a finite-coordinate orthogonal projector.  This is the finite
two-outcome complement construction; no state or measurement
normalization assumption is needed. -/
noncomputable def finiteCoordinateProjector_complement
    {κ : Type*} [Fintype κ]
    (P : FiniteCoordinateProjector κ) :
    FiniteCoordinateProjector κ where
  map := LinearMap.id - P.map
  idempotent := by
    apply LinearMap.ext
    intro x
    have hP : P.map (P.map x) = P.map x := by
      have h := congrArg
        (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x) P.idempotent
      simpa using h
    simp only [LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub]
    rw [hP]
    abel
  selfAdjoint := by
    intro x y
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    unfold finiteComplexCoordinateInner
    simp only [Pi.sub_apply, star_sub, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    have hP := P.selfAdjoint x y
    unfold finiteComplexCoordinateInner at hP
    rw [hP]


/-- For any finite-coordinate orthogonal projector, the two complementary
branches satisfy the exact two-outcome Born-weight normalization:
their weights add to the squared-amplitude weight of the input.

No normalization of the input vector is assumed. -/
theorem finiteCoordinateProjector_complement_weight_add
    {κ : Type*} [Fintype κ]
    (P : FiniteCoordinateProjector κ) (ψ : κ → ℂ) :
    finiteProjectiveBranchWeight (P.map ψ) +
      finiteProjectiveBranchWeight
        ((finiteCoordinateProjector_complement P).map ψ) =
      finiteProjectiveBranchWeight ψ := by
  classical
  let Q := finiteCoordinateProjector_complement P
  have hPidem : P.map (P.map ψ) = P.map ψ := by
    have h := congrArg
      (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L ψ) P.idempotent
    simpa using h
  have hcross :
      finiteComplexCoordinateInner (P.map ψ) (Q.map ψ) = 0 := by
    rw [P.selfAdjoint]
    have hzero : P.map (Q.map ψ) = 0 := by
      change P.map (((LinearMap.id - P.map) : (κ → ℂ) →ₗ[ℂ] (κ → ℂ)) ψ) = 0
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
      rw [hPidem]
      simp
    simp [hzero, finiteComplexCoordinateInner]
  have hpyth :=
    finiteComplexCoordinateNormSq_add_of_inner_eq_zero
      (P.map ψ) (Q.map ψ) hcross
  have hsum : P.map ψ + Q.map ψ = ψ := by
    change P.map ψ + ((LinearMap.id - P.map) : (κ → ℂ) →ₗ[ℂ] (κ → ℂ)) ψ = ψ
    simp
  have hreal := congrArg Complex.re hpyth
  simpa [finiteProjectiveBranchWeight, Q,
    LinearMap.sub_apply, LinearMap.id_apply, hsum] using hreal.symm


/-- A finite-coordinate orthogonal projector cannot increase the
squared-amplitude weight of any input vector. Equivalently, its
Euclidean norm is contractive after taking square roots.

**Assumptions:** a finite complex coordinate type and one
self-adjoint idempotent complex-linear projector. No normalization
of the input vector or completeness of a measurement is required. -/
theorem finiteCoordinateProjector_branch_weight_le_input
    {κ : Type*} [Fintype κ]
    (P : FiniteCoordinateProjector κ) (ψ : κ → ℂ) :
    finiteProjectiveBranchWeight (P.map ψ) ≤
      finiteProjectiveBranchWeight ψ := by
  have hsplit := finiteCoordinateProjector_complement_weight_add P ψ
  have hnonneg := finiteProjectiveBranchWeight_nonneg
    ((finiteCoordinateProjector_complement P).map ψ)
  linarith


/-- Coarse-graining any finite subfamily of pairwise orthogonal
finite-coordinate projectors yields another self-adjoint idempotent
projector. The selected outcomes need not exhaust the full space.

**Assumptions:** finite outcome and coordinate types; each member is
a self-adjoint idempotent complex-linear projector; and distinct
members have zero ordered product. No completeness or state
normalization assumption is needed. -/
noncomputable def finiteCoordinateProjector_finite_coarse_graining
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → FiniteCoordinateProjector κ) (s : Finset ι)
    (horthP : ∀ i j, i ≠ j →
      (P i).map.comp (P j).map = 0) :
    FiniteCoordinateProjector κ where
  map := ∑ i ∈ s, (P i).map
  idempotent := by
    classical
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · have hid := congrArg
        (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x)
        (P i).idempotent
      simpa using hid
    · intro j hj hji
      have hzero : (P j).map ((P i).map x) = 0 := by
        have h := congrArg
          (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x)
          (horthP j i hji)
        simpa using h
      exact hzero
    · intro hnot
      exact (hnot hi).elim
  selfAdjoint := by
    classical
    intro x y
    change finiteComplexCoordinateInner
        ((∑ i ∈ s, (P i).map) x) y =
      finiteComplexCoordinateInner x
        ((∑ i ∈ s, (P i).map) y)
    simp only [finiteComplexCoordinateInner, LinearMap.sum_apply,
      Finset.sum_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ a, ∑ i ∈ s, star (((P i).map x) a) * y a) =
          ∑ i ∈ s, ∑ a, star (((P i).map x) a) * y a := by
            rw [Finset.sum_comm]
      _ = ∑ i ∈ s, ∑ a, star (x a) * ((P i).map y a) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (P i).selfAdjoint x y
      _ = ∑ a, ∑ i ∈ s, star (x a) * ((P i).map y a) := by
            rw [Finset.sum_comm]


/-- Coarse-graining a finite family of pairwise orthogonal
projectors preserves each selected branch: composing the coarse-grained
projector with any selected member returns that member.

**Assumptions:** finite outcome and coordinate types; self-adjoint
idempotent complex-linear projectors; pairwise zero ordered products;
and membership of the selected index in the coarse-graining set.
No completeness or input-state normalization is required. -/
theorem finiteCoordinateProjector_finite_coarse_graining_comp_member
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : ι → FiniteCoordinateProjector κ) (s : Finset ι)
    (horthP : ∀ i j, i ≠ j →
      (P i).map.comp (P j).map = 0)
    (i : ι) (hi : i ∈ s) :
    (finiteCoordinateProjector_finite_coarse_graining P s horthP).map.comp
      (P i).map = (P i).map := by
  classical
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,
    finiteCoordinateProjector_finite_coarse_graining]
  change (∑ j ∈ s, (P j).map ((P i).map x)) = (P i).map x
  rw [Finset.sum_eq_single i]
  · have hid := congrArg
      (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x) (P i).idempotent
    simpa using hid
  · intro j hj hji
    have hzero : (P j).map ((P i).map x) = 0 := by
      have h := congrArg
        (fun L : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) => L x)
        (horthP j i hji)
      simpa using h
    exact hzero
  · intro hnot
    exact (hnot hi).elim


/-- The total Born weight of any selected finite family of pairwise
orthogonal projective outcomes is bounded by the input weight, even
when the selected family is not complete. This is the finite
coarse-grained event-probability bound: omitted outcomes may carry the
remaining weight, but cannot make the selected event exceed one for a
normalized input.

**Assumptions:** finite outcome and coordinate types; self-adjoint
idempotent complex-linear projectors; zero ordered products for every
pair of distinct outcomes; an arbitrary selected finite subset; and
an arbitrary input vector. No completeness or normalization premise
is needed for the homogeneous weight inequality. -/
theorem finiteCoordinateProjector_finite_coarse_graining_weight_le_input
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P : ι → FiniteCoordinateProjector κ)
    (horthP : ∀ i j, i ≠ j →
      (P i).map.comp (P j).map = 0)
    (ψ : κ → ℂ) (s : Finset ι) :
    (∑ i ∈ s, finiteProjectiveBranchWeight ((P i).map ψ)) ≤
      finiteProjectiveBranchWeight ψ := by
  rw [← finiteCoordinateProjector_coarse_graining_weight P horthP ψ s]
  have h := finiteCoordinateProjector_branch_weight_le_input
    (finiteCoordinateProjector_finite_coarse_graining P s horthP) ψ
  simpa [finiteCoordinateProjector_finite_coarse_graining,
    LinearMap.sum_apply] using h

end CRPCRD
