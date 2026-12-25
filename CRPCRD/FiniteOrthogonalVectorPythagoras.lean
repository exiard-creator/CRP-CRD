import Mathlib

/-!
# Finite Pythagoras identity for orthogonal coordinate vectors

This is the finite-coordinate Pythagorean part of Proposition 16.3,
equation (169), in "Complementary Relational Dynamics and
Three-Dimensional Closure". It proves the squared-norm identity for
any finite family of pairwise orthogonal complex coordinate vectors.

The separate projector statement PᵢPⱼ = 0 iff their ranges are
orthogonal is not asserted here. In particular, this file does not
silently assume that projector condition in a definition. The vector
orthogonality premise is explicit in the theorem.
-/

namespace CRPCRD

noncomputable section

/-- The standard complex inner product on a finite coordinate space,
conjugate-linear in the first argument. -/
noncomputable def finiteComplexCoordinateInner {ι : Type*} [Fintype ι]
    (x y : ι → ℂ) : ℂ :=
  ∑ i, star (x i) * y i

/-- Squared norm in finite complex coordinates. -/
noncomputable def finiteComplexCoordinateNormSq {ι : Type*} [Fintype ι]
    (x : ι → ℂ) : ℂ :=
  finiteComplexCoordinateInner x x

/-- Two orthogonal finite complex coordinate vectors satisfy
Pythagoras. -/
theorem finiteComplexCoordinateNormSq_add_of_inner_eq_zero
    {ι : Type*} [Fintype ι] (x y : ι → ℂ)
    (hxy : finiteComplexCoordinateInner x y = 0) :
    finiteComplexCoordinateNormSq (x + y) =
      finiteComplexCoordinateNormSq x +
        finiteComplexCoordinateNormSq y := by
  classical
  have hxy' : (∑ i, star (x i) * y i) = 0 := hxy
  have hyx' : (∑ i, star (y i) * x i) = 0 := by
    calc
      (∑ i, star (y i) * x i) =
          ∑ i, star (star (x i) * y i) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [star_mul, mul_comm]
      _ = star (∑ i, star (x i) * y i) := by
            rw [star_sum]
      _ = 0 := by rw [hxy']; simp
  unfold finiteComplexCoordinateNormSq finiteComplexCoordinateInner
  calc
    (∑ i, star ((x + y) i) * (x + y) i) =
        ∑ i, (star (x i) * x i +
          star (x i) * y i +
          star (y i) * x i +
          star (y i) * y i) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp only [Pi.add_apply, star_add]
            ring
    _ = (∑ i, star (x i) * x i) +
        (∑ i, star (x i) * y i) +
        (∑ i, star (y i) * x i) +
        (∑ i, star (y i) * y i) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ i, star (x i) * x i) +
        (∑ i, star (y i) * y i) := by
          rw [hxy', hyx']
          simp

/-- Finite-family Pythagoras: the squared norm of a sum of pairwise
orthogonal vectors is the sum of their squared norms. -/
theorem finiteComplexCoordinateNormSq_sum_of_pairwise_orthogonal
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℂ)
    (horth : ∀ i j, i ≠ j →
      finiteComplexCoordinateInner (v i) (v j) = 0) :
    finiteComplexCoordinateNormSq (∑ i, v i) =
      ∑ i, finiteComplexCoordinateNormSq (v i) := by
  classical
  have hmain : ∀ s : Finset ι,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        finiteComplexCoordinateInner (v i) (v j) = 0) →
      finiteComplexCoordinateNormSq (∑ i ∈ s, v i) =
        ∑ i ∈ s, finiteComplexCoordinateNormSq (v i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        simp [finiteComplexCoordinateNormSq,
          finiteComplexCoordinateInner]
    | @insert a s ha ih =>
        intro hpair
        have hcross :
            finiteComplexCoordinateInner (v a) (∑ i ∈ s, v i) = 0 := by
          unfold finiteComplexCoordinateInner
          simp only [Finset.sum_apply]
          -- The scalar product is inside the outer coordinate sum.  Rewrite
          -- beneath that binder before exchanging the two summations.
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro i hi
          have hne : a ≠ i := by
            intro h
            subst i
            exact ha hi
          exact hpair a (by simp) i (by simp [hi]) hne
        have hpair_s :
            ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
              finiteComplexCoordinateInner (v i) (v j) = 0 := by
          intro i hi j hj hij
          exact hpair i (by simp [hi]) j (by simp [hj]) hij
        calc
          finiteComplexCoordinateNormSq (∑ i ∈ insert a s, v i) =
              finiteComplexCoordinateNormSq
                (v a + ∑ i ∈ s, v i) := by
                  congr 1
                  simp [Finset.sum_insert, ha]
          _ = finiteComplexCoordinateNormSq (v a) +
                finiteComplexCoordinateNormSq (∑ i ∈ s, v i) :=
                  finiteComplexCoordinateNormSq_add_of_inner_eq_zero
                    (v a) (∑ i ∈ s, v i) hcross
          _ = finiteComplexCoordinateNormSq (v a) +
                ∑ i ∈ s, finiteComplexCoordinateNormSq (v i) := by
                  rw [ih hpair_s]
          _ = ∑ i ∈ insert a s, finiteComplexCoordinateNormSq (v i) := by
                  simp [Finset.sum_insert, ha]
  simpa using hmain Finset.univ
    (by
      intro i hi j hj hij
      exact horth i j hij)

end

end CRPCRD
