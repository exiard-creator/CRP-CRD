import Mathlib

/-!
# Finite relational Dirichlet forms

A finite weighted analogue of Proposition 9.3 in
"Omnidirectional Complementary Relational Dynamics".

The symmetric nonnegative two-point weight defines a graph Laplacian
and a nonnegative Dirichlet energy. The same energy is expressible
through the diagonal and off-diagonal entries of the rank-one
relation kernel. The formalization is finite and algebraic; it does
not claim to construct the continuum sphere integral or its
spherical-harmonic evaluation.
-/

namespace CRPCRD.Omnidirectional

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of a finite two-point comparison weight. -/
def SymmetricWeight (W : ι → ι → ℝ) : Prop :=
  ∀ i j, W i j = W j i

/-- Pointwise nonnegativity of a finite two-point comparison weight. -/
def NonnegativeWeight (W : ι → ι → ℝ) : Prop :=
  ∀ i j, 0 ≤ W i j

/-- Finite weighted relational Laplacian. -/
def relationalLaplacian (W : ι → ι → ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, W i j * (w i - w j)

/-- Finite weighted Dirichlet energy, with the ordered-pair
normalization factor one half. -/
def relationalDirichletEnergy (W : ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, W i j * (w i - w j) ^ 2) / 2

/-- The rank-one two-point relation kernel associated with a real
field. -/
def realRelationKernel (w : ι → ℝ) (i j : ι) : ℝ :=
  w i * w j

/-- Kernel expression of the same Dirichlet energy. The diagonal
terms retain the pointwise intensities, while the off-diagonal term
retains the relational information. -/
def relationalKernelEnergy (W : ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, W i j *
    (realRelationKernel w i i + realRelationKernel w j j -
      2 * realRelationKernel w i j)) / 2

/-- The squared-difference and relation-kernel expressions agree. -/
theorem relationalDirichletEnergy_eq_kernelEnergy
    (W : ι → ι → ℝ) (w : ι → ℝ) :
    relationalDirichletEnergy W w = relationalKernelEnergy W w := by
  unfold relationalDirichletEnergy relationalKernelEnergy realRelationKernel
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Nonnegative comparison weights give nonnegative relational
Dirichlet energy. -/
theorem relationalDirichletEnergy_nonneg
    (W : ι → ι → ℝ) (w : ι → ℝ)
    (hW : NonnegativeWeight W) :
    0 ≤ relationalDirichletEnergy W w := by
  unfold relationalDirichletEnergy
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hW i j) (sq_nonneg (w i - w j))
  · norm_num

/-- The energy vanishes on a constant field. -/
theorem relationalDirichletEnergy_constant
    (W : ι → ι → ℝ) (c : ℝ) :
    relationalDirichletEnergy W (fun _ : ι => c) = 0 := by
  simp [relationalDirichletEnergy]

/-- If all comparison weights vanish, then the energy vanishes. -/
theorem relationalDirichletEnergy_zeroWeight
    (W : ι → ι → ℝ) (w : ι → ℝ)
    (hW : ∀ i j, W i j = 0) :
    relationalDirichletEnergy W w = 0 := by
  simp [relationalDirichletEnergy, hW]

/-- A two-point example: equal diagonal intensities do not determine
the relational Dirichlet energy. The constant and alternating fields
have the same pointwise squares, but different energies for the
strictly positive complete comparison weight. -/
def twoPointConstant : Fin 2 → ℝ := fun _ => 1

/-- The alternating two-point field. -/
def twoPointAlternating : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 else -1

/-- The complete unit comparison weight on two points. -/
def twoPointUnitWeight : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

theorem twoPoint_fields_same_intensity :
    ∀ i : Fin 2,
      (twoPointConstant i) ^ 2 = (twoPointAlternating i) ^ 2 := by
  intro i
  fin_cases i <;> norm_num [twoPointConstant, twoPointAlternating]

theorem twoPoint_constant_energy_zero :
    relationalDirichletEnergy twoPointUnitWeight twoPointConstant = 0 := by
  norm_num [relationalDirichletEnergy, twoPointUnitWeight, twoPointConstant]

theorem twoPoint_alternating_energy_positive :
    0 < relationalDirichletEnergy
      twoPointUnitWeight twoPointAlternating := by
  norm_num [relationalDirichletEnergy, twoPointUnitWeight,
    twoPointAlternating]

/-- The finite example makes the failure of intensity-only
determination explicit. -/
theorem equal_intensity_different_relational_energy :
    (∀ i : Fin 2,
      (twoPointConstant i) ^ 2 = (twoPointAlternating i) ^ 2) ∧
    relationalDirichletEnergy twoPointConstant twoPointUnitWeight = 0 ∧
    0 < relationalDirichletEnergy
      twoPointAlternating twoPointUnitWeight := by
  exact ⟨twoPoint_fields_same_intensity,
    twoPoint_constant_energy_zero,
    twoPoint_alternating_energy_positive⟩

end CRPCRD.Omnidirectional
