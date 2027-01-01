import Mathlib
import CRPCRD.FiniteContinuity

/-!
# Finite Hermitian-coupling quantum edge current

A finite graph specialization of the covariant-current structure in
Proposition 22.18 of "Complementary Relational Dynamics and
Three-Dimensional Closure".

For a complex amplitude at each vertex and a Hermitian coupling
matrix, the imaginary part of the amplitude-weighted edge coupling
defines an antisymmetric real current. Its total graph divergence
therefore vanishes. This captures the finite algebraic cancellation
behind current conservation, but does not derive the continuum
Schrödinger continuity equation or the covariant differential current.
-/

namespace CRPCRD

noncomputable section

/-- Finite Hamiltonian action on a complex vertex amplitude. -/
def finiteHamiltonianAction {n : ℕ}
    (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j, H i j * ψ j

/-- The finite-dimensional Schrödinger vector-field derivative
ψ̇ = −iHψ at a vertex. -/
def finiteSchrodingerDerivative {n : ℕ}
    (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ) (i : Fin n) : ℂ :=
  -Complex.I * finiteHamiltonianAction H ψ i

/-- Instantaneous derivative of the vertex density |ψᵢ|² along
the finite Schrödinger vector field. -/
def finiteQuantumDensityDerivative {n : ℕ}
    (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ) (i : Fin n) : ℝ :=
  2 * (star (ψ i) * finiteSchrodingerDerivative H ψ i).re

/-- Real edge current induced by a finite complex amplitude and
Hermitian pair coupling. The sign is chosen so that density rate
equals minus the outgoing-current divergence. -/
def finiteHermitianEdgeCurrent {n : ℕ}
    (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (i j : Fin n) : ℝ :=
  -2 * (star (ψ i) * (H i j * ψ j)).im

/-- Imaginary part commutes with a finite sum of complex numbers. -/
private theorem finiteComplex_im_sum {α : Type*}
    (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).im = ∑ a ∈ s, (f a).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp [ha, ih, Complex.add_im]

/-- Divergence of the finite Hermitian-coupling edge current. -/
def finiteHermitianCurrentDivergence {n : ℕ}
    (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ) (i : Fin n) : ℝ :=
  ∑ j, finiteHermitianEdgeCurrent H ψ i j

/-- The finite Schrödinger vector field satisfies the exact
discrete continuity equation: density rate plus outgoing-current
divergence is zero. No Hermiticity assumption is needed for this
algebraic identity; Hermiticity makes the edge current antisymmetric. -/
theorem finiteQuantumContinuityEquation
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ) (i : Fin n) :
    finiteQuantumDensityDerivative H ψ i +
      finiteHermitianCurrentDivergence H ψ i = 0 := by
  have hfactor :
      star (ψ i) * (∑ j, H i j * ψ j) =
        ∑ j, star (ψ i) * (H i j * ψ j) := by
    rw [Finset.mul_sum]
  have himsum :
      (star (ψ i) * (∑ j, H i j * ψ j)).im =
        ∑ j, (star (ψ i) * (H i j * ψ j)).im := by
    rw [hfactor]
    exact finiteComplex_im_sum Finset.univ
      (fun j => star (ψ i) * (H i j * ψ j))
  have hmul :
      (star (ψ i) *
        (-Complex.I * (∑ j, H i j * ψ j))).re =
      (star (ψ i) * (∑ j, H i j * ψ j)).im := by
    calc
      (star (ψ i) *
          (-Complex.I * (∑ j, H i j * ψ j))).re =
          (-Complex.I *
            (star (ψ i) * (∑ j, H i j * ψ j))).re := by
              congr 1
              ring
      _ = (star (ψ i) * (∑ j, H i j * ψ j)).im := by
        simp [Complex.mul_re]
  unfold finiteQuantumDensityDerivative finiteSchrodingerDerivative
    finiteHamiltonianAction finiteHermitianCurrentDivergence
    finiteHermitianEdgeCurrent
  have hscale :
      (∑ j, (-2 : ℝ) *
        (star (ψ i) * (H i j * ψ j)).im) =
      -2 * ∑ j,
        (star (ψ i) * (H i j * ψ j)).im := by
    rw [Finset.mul_sum]
  rw [hmul, himsum, hscale]
  ring

/-- Hermitian pair couplings induce an antisymmetric edge current. -/
theorem finiteHermitianEdgeCurrent_antisymmetric
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (i j : Fin n) :
    finiteHermitianEdgeCurrent H ψ j i =
      -finiteHermitianEdgeCurrent H ψ i j := by
  have hterm :
      star (ψ j) * (H j i * ψ i) =
        star (star (ψ i) * (H i j * ψ j)) := by
    simp [hH i j, mul_assoc, mul_comm, mul_left_comm]
  have him :
      (star (ψ j) * (H j i * ψ i)).im =
        -(star (ψ i) * (H i j * ψ j)).im := by
    have him' := congrArg Complex.im hterm
    simp only [Complex.star_def, Complex.conj_im] at him' ⊢
    nlinarith [him']
  unfold finiteHermitianEdgeCurrent
  nlinarith [him]

/-- A Hermitian coupling has real diagonal entries. -/
theorem finiteHermitianCoupling_diagonal_im_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (i : Fin n) :
    (H i i).im = 0 := by
  have him := congrArg Complex.im (hH i i)
  have hneg : (H i i).im = -(H i i).im := by
    simpa using him
  linarith

/-- Hermitian edge currents vanish on self-edges. -/
theorem finiteHermitianEdgeCurrent_self
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (i : Fin n) :
    finiteHermitianEdgeCurrent H ψ i i = 0 := by
  have h := finiteHermitianEdgeCurrent_antisymmetric H ψ hH i i
  linarith

/-- The two orientations of every Hermitian edge cancel exactly. -/
theorem finiteHermitianEdgeCurrent_pair_cancel
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (i j : Fin n) :
    finiteHermitianEdgeCurrent H ψ i j +
      finiteHermitianEdgeCurrent H ψ j i = 0 := by
  rw [finiteHermitianEdgeCurrent_antisymmetric H ψ hH j i]
  ring

/-- The total divergence of the Hermitian-coupling current vanishes. -/
theorem finiteHermitianCurrent_total_divergence_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j)) :
    ∑ i, finiteHermitianCurrentDivergence H ψ i = 0 := by
  exact finiteDivergence_total_zero
    (finiteHermitianEdgeCurrent H ψ)
    (finiteHermitianEdgeCurrent_antisymmetric H ψ hH)

/-- The net current through the boundary of the complete finite
vertex set is zero. -/
theorem finiteHermitianCurrent_net_flux_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j)) :
    ∑ i, ∑ j, finiteHermitianEdgeCurrent H ψ i j = 0 := by
  exact finiteHermitianCurrent_total_divergence_zero H ψ hH



/-- Hermiticity makes the total instantaneous rate of the finite
vertex density vanish. This is the global finite-graph consequence
of the local continuity equation; it is not a continuum norm-
conservation theorem for a differential evolution equation. -/
theorem finiteQuantumTotalDensityDerivative_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j)) :
    ∑ i, finiteQuantumDensityDerivative H ψ i = 0 := by
  have hlocal :
      ∑ i, (finiteQuantumDensityDerivative H ψ i +
        finiteHermitianCurrentDivergence H ψ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact finiteQuantumContinuityEquation H ψ i
  rw [Finset.sum_add_distrib] at hlocal
  rw [finiteHermitianCurrent_total_divergence_zero H ψ hH] at hlocal
  simpa using hlocal


/-- For an arbitrary complex coupling matrix, total instantaneous
density conservation in a fixed state is equivalent to the vanishing
of the imaginary part of its full quadratic amplitude pairing. This
is a statewise criterion and does not assume that the coupling is
Hermitian; non-Hermitian couplings may still conserve total density
for particular states.

**Assumptions:** a finite vertex set, an arbitrary complex coupling
matrix, and an arbitrary complex amplitude. -/
theorem finiteQuantumTotalDensityDerivative_zero_iff_imaginary_quadratic_form
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ) :
    (∑ i, finiteQuantumDensityDerivative H ψ i = 0) ↔
      (∑ i, ∑ j,
        (star (ψ i) * (H i j * ψ j)).im) = 0 := by
  have hlocal (i : Fin n) :
      finiteQuantumDensityDerivative H ψ i =
        2 * (∑ j, (star (ψ i) * (H i j * ψ j)).im) := by
    have h := finiteQuantumContinuityEquation H ψ i
    change finiteQuantumDensityDerivative H ψ i +
      (∑ j, -2 * (star (ψ i) * (H i j * ψ j)).im) = 0 at h
    rw [← Finset.mul_sum] at h
    linarith
  have htotal :
      (∑ i, finiteQuantumDensityDerivative H ψ i) =
        2 * (∑ i, ∑ j,
          (star (ψ i) * (H i j * ψ j)).im) := by
    calc
      (∑ i, finiteQuantumDensityDerivative H ψ i) =
          ∑ i, 2 * (∑ j,
            (star (ψ i) * (H i j * ψ j)).im) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hlocal i
      _ = 2 * (∑ i, ∑ j,
            (star (ψ i) * (H i j * ψ j)).im) := by
              rw [← Finset.mul_sum]
  rw [htotal]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro h
    rw [h]
    norm_num




/-- Universal conservation of the total finite density forces every
diagonal coupling coefficient to be real. Testing the universal
conservation hypothesis on a state supported at a single vertex
isolates the corresponding diagonal matrix entry.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix, and vanishing total density derivative for every complex
amplitude. No Hermiticity assumption is made. -/
theorem finiteQuantumTotalDensityDerivative_universal_zero_implies_real_diagonal
    {n : ℕ} (H : Fin n → Fin n → ℂ)
    (hzero : ∀ ψ : Fin n → ℂ,
      (∑ k, finiteQuantumDensityDerivative H ψ k) = 0)
    (i : Fin n) :
    (H i i).im = 0 := by
  let e : Fin n → ℂ := fun k => if k = i then 1 else 0
  have htotal := hzero e
  have hquad :=
    (finiteQuantumTotalDensityDerivative_zero_iff_imaginary_quadratic_form
      H e).mp htotal
  have hinner (k : Fin n) :
      (∑ j,
        (star (e k) * (H k j * e j)).im) =
        (if k = i then (H i i).im else 0) := by
    by_cases hk : k = i
    · subst k
      simp [e, apply_ite Complex.im]
    · simp [e, hk]
  have hsum :
      (∑ k, ∑ j,
        (star (e k) * (H k j * e j)).im) = (H i i).im := by
    calc
      (∑ k, ∑ j,
          (star (e k) * (H k j * e j)).im) =
          ∑ k, (if k = i then (H i i).im else 0) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hinner k
      _ = (H i i).im := by simp
  rw [hsum] at hquad
  exact hquad



/-- Universal conservation of the total finite density characterizes
Hermiticity of the coupling matrix. The diagonal probes force real
diagonal entries, while the two relative phases on each pair of
distinct vertices recover both real and imaginary parts of the
Hermitian symmetry relation.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix, and vanishing total density derivative for every complex
amplitude. -/
theorem finiteQuantumTotalDensityDerivative_universal_zero_iff_hermitian
    {n : ℕ} (H : Fin n → Fin n → ℂ) :
    (∀ ψ : Fin n → ℂ,
      (∑ k, finiteQuantumDensityDerivative H ψ k) = 0) ↔
      ∀ i j, H j i = star (H i j) := by
  constructor
  · intro hzero i j
    by_cases hij : i = j
    · subst j
      have him := finiteQuantumTotalDensityDerivative_universal_zero_implies_real_diagonal
        H hzero i
      apply Complex.ext
      · simp [Complex.star_def]
      · simp [Complex.star_def]
        linarith
    · let e : Fin n → ℂ :=
        fun k => if k = i then 1 else if k = j then 1 else 0
      have hplus :=
        (finiteQuantumTotalDensityDerivative_zero_iff_imaginary_quadratic_form
          H e).mp (hzero e)
      have hdiag_i :=
        finiteQuantumTotalDensityDerivative_universal_zero_implies_real_diagonal
          H hzero i
      have hdiag_j :=
        finiteQuantumTotalDensityDerivative_universal_zero_implies_real_diagonal
          H hzero j
      have hreduce (ψ : Fin n → ℂ)
          (hψ : ∀ k, k ≠ i → k ≠ j → ψ k = 0) :
          (∑ x, ∑ y, (star (ψ x) * (H x y * ψ y)).im) =
            (star (ψ i) * (H i i * ψ i)).im +
              (star (ψ i) * (H i j * ψ j)).im +
              ((star (ψ j) * (H j i * ψ i)).im +
                (star (ψ j) * (H j j * ψ j)).im) := by
        have hsub : ∀ x ∈ Finset.univ, x ∉ ({i, j} : Finset (Fin n)) →
            (∑ y, (star (ψ x) * (H x y * ψ y)).im) = 0 := by
          intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [hψ x hx.1 hx.2]
        rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hsub,
          Finset.sum_pair hij]
        have hinner : ∀ x : Fin n,
            (∑ y, (star (ψ x) * (H x y * ψ y)).im) =
              (star (ψ x) * (H x i * ψ i)).im +
                (star (ψ x) * (H x j * ψ j)).im := by
          intro x
          have hsub' : ∀ y ∈ Finset.univ, y ∉ ({i, j} : Finset (Fin n)) →
              (star (ψ x) * (H x y * ψ y)).im = 0 := by
            intro y _ hy
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            simp [hψ y hy.1 hy.2]
          rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hsub',
            Finset.sum_pair hij]
        rw [hinner i, hinner j]
      have hplus' :
          (H i j).im + (H j i).im = 0 := by
        rw [hreduce e (by
          intro k hki hkj
          simp [e, hki, hkj])] at hplus
        simp [e, hij, Ne.symm hij, hdiag_i, hdiag_j] at hplus
        linarith
      let f : Fin n → ℂ :=
        fun k => if k = i then 1 else if k = j then Complex.I else 0
      have himag :=
        (finiteQuantumTotalDensityDerivative_zero_iff_imaginary_quadratic_form
          H f).mp (hzero f)
      have himag' :
          (H i j).re - (H j i).re = 0 := by
        rw [hreduce f (by
          intro k hki hkj
          simp [f, hki, hkj])] at himag
        simp [f, hij, Ne.symm hij, hdiag_i, hdiag_j,
          Complex.mul_im, Complex.mul_re] at himag
        linarith
      apply Complex.ext
      · simp [Complex.star_def]
        linarith
      · simp [Complex.star_def]
        linarith
  · intro hH ψ
    exact finiteQuantumTotalDensityDerivative_zero H ψ hH



/-- In a finite region, the Hermitian quantum density rate equals
the negative outward flux of the induced edge current. This is the
finite-graph control-volume form of the local continuity equation. -/
theorem finiteQuantumDensityRate_eq_neg_boundaryFlux
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (S : Finset (Fin n)) :
    ∑ i ∈ S, finiteQuantumDensityDerivative H ψ i =
      -finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S := by
  have hrate (i : Fin n) :
      finiteQuantumDensityDerivative H ψ i =
        finiteDensityDerivative (finiteHermitianEdgeCurrent H ψ) i := by
    have hl := finiteQuantumContinuityEquation H ψ i
    change finiteQuantumDensityDerivative H ψ i =
      -∑ j, finiteHermitianEdgeCurrent H ψ i j
    change finiteQuantumDensityDerivative H ψ i +
      ∑ j, finiteHermitianEdgeCurrent H ψ i j = 0 at hl
    linarith
  calc
    (∑ i ∈ S, finiteQuantumDensityDerivative H ψ i) =
        ∑ i ∈ S,
          finiteDensityDerivative (finiteHermitianEdgeCurrent H ψ) i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hrate i
    _ = -finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S :=
      finiteDensityDerivative_sum_eq_neg_cutFlux
        (finiteHermitianEdgeCurrent H ψ)
        (finiteHermitianEdgeCurrent_antisymmetric H ψ hH) S


/-- A Hermitian finite region is pointwise stationary exactly when
every subregion has zero boundary flux. The forward direction sums
the vanishing density rates and applies the finite continuity balance;
the reverse direction tests each vertex with its singleton region.

**Assumptions:** a finite vertex type, a Hermitian complex coupling
matrix, an arbitrary complex amplitude, and a finite region. -/
theorem finiteQuantumDensityDerivative_region_pointwise_zero_iff_all_subregion_flux_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (S : Finset (Fin n)) :
    (∀ T : Finset (Fin n), T ⊆ S →
      finiteCutFlux (finiteHermitianEdgeCurrent H ψ) T = 0) ↔
      ∀ i ∈ S, finiteQuantumDensityDerivative H ψ i = 0 := by
  constructor
  · intro h i hi
    have hflux :=
      h ({i} : Finset (Fin n)) (Finset.singleton_subset_iff.mpr hi)
    have hbalance :=
      finiteQuantumDensityRate_eq_neg_boundaryFlux H ψ hH
        ({i} : Finset (Fin n))
    have hrate :
        finiteQuantumDensityDerivative H ψ i =
          -finiteCutFlux (finiteHermitianEdgeCurrent H ψ) ({i} : Finset (Fin n)) := by
      simpa using hbalance
    rw [hrate, hflux]
    simp
  · intro h T hTS
    have hsum :
        (∑ i ∈ T, finiteQuantumDensityDerivative H ψ i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact h i (hTS hi)
    have hbalance :=
      finiteQuantumDensityRate_eq_neg_boundaryFlux H ψ hH T
    rw [hsum] at hbalance
    linarith


/-- The Hermitian edge current crossing a region boundary changes
sign when the region and its complement are exchanged. -/
theorem finiteHermitianCurrent_cutFlux_complement
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (S : Finset (Fin n)) :
    finiteCutFlux (finiteHermitianEdgeCurrent H ψ) Sᶜ =
      -finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S := by
  exact finiteCutFlux_complement
    (finiteHermitianEdgeCurrent H ψ)
    (finiteHermitianEdgeCurrent_antisymmetric H ψ hH) S

/-- The instantaneous density rates in a region and in its
complement sum to zero for a Hermitian finite coupling. This is
the partition-level conservation consequence of the discrete
continuity equation. -/
theorem finiteQuantumDensityRate_region_complement
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (S : Finset (Fin n)) :
    (∑ i ∈ S, finiteQuantumDensityDerivative H ψ i) +
      (∑ i ∈ Sᶜ, finiteQuantumDensityDerivative H ψ i) = 0 := by
  rw [finiteQuantumDensityRate_eq_neg_boundaryFlux H ψ hH S,
    finiteQuantumDensityRate_eq_neg_boundaryFlux H ψ hH Sᶜ,
    finiteHermitianCurrent_cutFlux_complement H ψ hH S]
  ring


/-- Discrete integration by parts for the Hermitian quantum current:
the pairing of the density rate with any real vertex test function
equals one half of the edge-current pairing with the test-function
difference. This is the finite-graph weak form of the continuity
equation.

**Assumptions:** a finite vertex set, a Hermitian coupling matrix,
an arbitrary complex amplitude, and an arbitrary real test function.
-/
theorem finiteQuantumDensityRate_weighted_test_function_integration_by_parts
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (φ : Fin n → ℝ) :
    (∑ i, φ i * finiteQuantumDensityDerivative H ψ i) =
      -(1 / 2 : ℝ) *
        (∑ i, ∑ j,
          (φ i - φ j) * finiteHermitianEdgeCurrent H ψ i j) := by
  let J := finiteHermitianEdgeCurrent H ψ
  have hlocal (i : Fin n) :
      finiteQuantumDensityDerivative H ψ i =
        -finiteHermitianCurrentDivergence H ψ i := by
    have h := finiteQuantumContinuityEquation H ψ i
    change finiteQuantumDensityDerivative H ψ i +
      finiteHermitianCurrentDivergence H ψ i = 0 at h
    linarith
  have hdiv :
      (∑ i, φ i * finiteHermitianCurrentDivergence H ψ i) =
        ∑ i, ∑ j, φ i * J i j := by
    unfold finiteHermitianCurrentDivergence
    simp [J, Finset.mul_sum]
  have hswap :
      (∑ i, ∑ j, φ j * J i j) =
        ∑ i, ∑ j, φ i * J j i := by
    rw [Finset.sum_comm]
  have hreverse :
      (∑ i, ∑ j, φ i * J j i) =
        -(∑ i, ∑ j, φ i * J i j) := by
    calc
      (∑ i, ∑ j, φ i * J j i) =
          ∑ i, ∑ j, φ i * (-J i j) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            show φ i * finiteHermitianEdgeCurrent H ψ j i =
              φ i * -finiteHermitianEdgeCurrent H ψ i j
            rw [finiteHermitianEdgeCurrent_antisymmetric H ψ hH i j]
      _ = -(∑ i, ∑ j, φ i * J i j) := by
            simp [Finset.sum_neg_distrib]
  have hpair :
      (∑ i, ∑ j, (φ i - φ j) * J i j) =
        2 * (∑ i, ∑ j, φ i * J i j) := by
    calc
      (∑ i, ∑ j, (φ i - φ j) * J i j) =
          (∑ i, ∑ j, φ i * J i j) -
            (∑ i, ∑ j, φ j * J i j) := by
              simp [sub_mul, Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, φ i * J i j) -
            (-(∑ i, ∑ j, φ i * J i j)) := by
              rw [hswap, hreverse]
      _ = 2 * (∑ i, ∑ j, φ i * J i j) := by ring
  calc
    (∑ i, φ i * finiteQuantumDensityDerivative H ψ i) =
        -(∑ i, φ i * finiteHermitianCurrentDivergence H ψ i) := by
          simp_rw [hlocal]
          simp [Finset.sum_neg_distrib]
    _ = -(∑ i, ∑ j, φ i * J i j) := by rw [hdiv]
    _ = -(1 / 2 : ℝ) *
          (∑ i, ∑ j, (φ i - φ j) * J i j) := by
            rw [hpair]
            ring

/-- Complexification of the finite weak continuity identity:
the density-rate pairing against an arbitrary complex test function
is exactly the edge-current pairing against its endpoint difference.
The statement follows by applying the real identity separately to
the real and imaginary parts.

**Assumptions:** a finite vertex set, a Hermitian complex coupling
matrix, an arbitrary complex amplitude, and an arbitrary complex
test function. -/
theorem finiteQuantumDensityRate_complex_test_function_integration_by_parts
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (φ : Fin n → ℂ) :
    (∑ i, φ i *
        (finiteQuantumDensityDerivative H ψ i : ℂ)) =
      -((1 / 2 : ℝ) : ℂ) *
        (∑ i, ∑ j,
          (φ i - φ j) *
            (finiteHermitianEdgeCurrent H ψ i j : ℂ)) := by
  have hre :=
    finiteQuantumDensityRate_weighted_test_function_integration_by_parts
      H ψ hH (fun i => (φ i).re)
  have him :=
    finiteQuantumDensityRate_weighted_test_function_integration_by_parts
      H ψ hH (fun i => (φ i).im)
  apply Complex.ext
  · simpa [Complex.mul_re] using hre
  · simpa [Complex.mul_im] using him


/-- Localized discrete integration by parts on an arbitrary finite
region. The test function is extended by zero outside the region,
so the edge pairing includes both internal edges and the boundary
interaction with the complement.

**Assumptions:** a finite vertex set, a Hermitian coupling matrix,
an arbitrary complex amplitude, an arbitrary real test function,
and an arbitrary region. -/
theorem finiteQuantumDensityRate_region_weighted_test_function_integration_by_parts
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
      -(1 / 2 : ℝ) *
        (∑ i, ∑ j,
          ((if i ∈ S then φ i else 0) -
            (if j ∈ S then φ j else 0)) *
              finiteHermitianEdgeCurrent H ψ i j) := by
  classical
  have h := finiteQuantumDensityRate_weighted_test_function_integration_by_parts
    H ψ hH (fun i => if i ∈ S then φ i else 0)
  simpa [Finset.sum_ite_mem] using h

/-- The quantum density-rate balance is modular on arbitrary finite
regions: the rate on a union plus the rate on the overlap equals the
sum of the rates on the two regions. This is the regional
inclusion-exclusion law, valid even when the regions overlap.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, and two arbitrary finite regions. -/
theorem finiteQuantumDensityRate_region_union_intersection
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (S T : Finset (Fin n)) :
    (∑ i ∈ S ∪ T, finiteQuantumDensityDerivative H ψ i) +
      (∑ i ∈ S ∩ T, finiteQuantumDensityDerivative H ψ i) =
        (∑ i ∈ S, finiteQuantumDensityDerivative H ψ i) +
          (∑ i ∈ T, finiteQuantumDensityDerivative H ψ i) := by
  exact Finset.sum_union_inter


/-- The weak continuity pairing is insensitive to adding a global
constant to the real test function. The constant mode is annihilated
by total probability conservation, so the weighted density-rate
functional depends only on differences of the test function.

**Assumptions:** a finite vertex set, a Hermitian coupling matrix,
an arbitrary complex amplitude, a real test function, and a real
constant shift. -/
theorem finiteQuantumDensityRate_weighted_test_function_constant_shift_invariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (φ : Fin n → ℝ) (c : ℝ) :
    (∑ i, (φ i + c) * finiteQuantumDensityDerivative H ψ i) =
      ∑ i, φ i * finiteQuantumDensityDerivative H ψ i := by
  calc
    (∑ i, (φ i + c) * finiteQuantumDensityDerivative H ψ i) =
        (∑ i, φ i * finiteQuantumDensityDerivative H ψ i) +
          c * (∑ i, finiteQuantumDensityDerivative H ψ i) := by
            calc
              (∑ i, (φ i + c) * finiteQuantumDensityDerivative H ψ i) =
                  ∑ i, (φ i * finiteQuantumDensityDerivative H ψ i +
                    c * finiteQuantumDensityDerivative H ψ i) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      ring
              _ = (∑ i, φ i * finiteQuantumDensityDerivative H ψ i) +
                    ∑ i, c * finiteQuantumDensityDerivative H ψ i :=
                      Finset.sum_add_distrib
              _ = _ := by rw [← Finset.mul_sum]
    _ = ∑ i, φ i * finiteQuantumDensityDerivative H ψ i := by
          rw [finiteQuantumTotalDensityDerivative_zero H ψ hH]
          ring


/-- A vertex-dependent unitary phase change, applied covariantly to
both the Hermitian coupling and the amplitude, leaves every oriented
edge current unchanged. This is the finite local gauge-invariance
law for the current observable.

**Assumptions:** a finite vertex set, an arbitrary complex coupling
matrix and amplitude, and a unit-modulus phase at each vertex
expressed by the identity `star (g i) * g i = 1`. -/
theorem finiteHermitianEdgeCurrent_localPhaseGauge_invariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1) (i j : Fin n) :
    finiteHermitianEdgeCurrent
        (fun i j => g i * H i j * star (g j))
        (fun i => g i * ψ i) i j =
      finiteHermitianEdgeCurrent H ψ i j := by
  have hterm :
      star (g i * ψ i) *
          ((g i * H i j * star (g j)) * (g j * ψ j)) =
        star (ψ i) * (H i j * ψ j) := by
    calc
      star (g i * ψ i) *
          ((g i * H i j * star (g j)) * (g j * ψ j)) =
        (star (g i) * g i) *
          (star (ψ i) * (H i j * (star (g j) * g j) * ψ j)) := by
            simp only [star_mul]
            ring
      _ = star (ψ i) * (H i j * ψ j) := by
            rw [hg i, hg j]
            ring
  unfold finiteHermitianEdgeCurrent
  exact congrArg (fun z : ℂ => (-2 : ℝ) * z.im) hterm


/-- The total current crossing any finite region boundary is
unchanged by a simultaneous vertexwise unit-phase transformation of
the coupling matrix and the state. Thus the gauge invariance of each
edge current descends to every finite control-volume flux.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and state, a unit-modulus complex factor at each vertex, and
an arbitrary finite region. -/
theorem finiteHermitianCurrent_cutFlux_localPhaseGauge_invariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1)
    (S : Finset (Fin n)) :
    finiteCutFlux
        (finiteHermitianEdgeCurrent
          (fun i j => g i * H i j * star (g j))
          (fun i => g i * ψ i)) S =
      finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S := by
  classical
  unfold finiteCutFlux
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact finiteHermitianEdgeCurrent_localPhaseGauge_invariant
    H ψ g hg i j


/-- A vertex-dependent complex diagonal congruence preserves
Hermiticity of a finite coupling matrix. Unlike invariance of the
edge-current observable, this structural preservation law does not
require the vertex factors to have unit modulus.

**Assumptions:** a finite vertex set, a Hermitian complex coupling
matrix, and an arbitrary complex factor at each vertex. -/
theorem finiteHermitianCoupling_localPhaseGauge_preserves_hermitian
    {n : ℕ} (H : Fin n → Fin n → ℂ) (g : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j)) :
    ∀ i j,
      (fun i j => g i * H i j * star (g j)) j i =
        star ((fun i j => g i * H i j * star (g j)) i j) := by
  intro i j
  change g j * H j i * star (g i) =
    star (g i * H i j * star (g j))
  rw [hH j i]
  simp only [star_mul, star_star]
  ring


/-- Successive finite diagonal congruences compose by pointwise
multiplication of their vertex factors. This gives the exact action
composition law, without requiring either factor to be unitary.

**Assumptions:** a finite vertex set, a complex coupling matrix,
and two arbitrary complex-valued vertex factors. -/
theorem finiteHermitianCoupling_localPhaseGauge_comp
    {n : ℕ} (H : Fin n → Fin n → ℂ) (g h : Fin n → ℂ) :
    (fun i j => h i * (g i * H i j * star (g j)) * star (h j)) =
      (fun i j => (h i * g i) * H i j * star (h j * g j)) := by
  funext i
  funext j
  simp only [star_mul]
  ring


/-- Under a vertexwise unit-modulus gauge transformation of both the
coupling and the state, the instantaneous Schrödinger density derivative
at every vertex is unchanged.

**Assumptions:** a finite vertex set, an arbitrary complex coupling
matrix and state, and a unit-modulus complex factor at each vertex. -/
theorem finiteQuantumDensityDerivative_localPhaseGauge_invariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1) (i : Fin n) :
    finiteQuantumDensityDerivative
        (fun i j => g i * H i j * star (g j))
        (fun i => g i * ψ i) i =
      finiteQuantumDensityDerivative H ψ i := by
  have haction :
      finiteHamiltonianAction
          (fun i j => g i * H i j * star (g j))
          (fun i => g i * ψ i) i =
        g i * finiteHamiltonianAction H ψ i := by
    unfold finiteHamiltonianAction
    calc
      (∑ j, (g i * H i j * star (g j)) * (g j * ψ j)) =
          ∑ j, g i * (H i j * ψ j) := by
            apply Finset.sum_congr rfl
            intro j hj
            calc
              (g i * H i j * star (g j)) * (g j * ψ j) =
                  g i * (H i j * (star (g j) * g j) * ψ j) := by ring
              _ = g i * (H i j * ψ j) := by
                    rw [hg j]
                    ring
      _ = g i * (∑ j, H i j * ψ j) := by
            rw [← Finset.mul_sum]
  have hterm :
      star (g i * ψ i) *
          (-Complex.I *
            finiteHamiltonianAction
              (fun i j => g i * H i j * star (g j))
              (fun i => g i * ψ i) i) =
        star (ψ i) *
          (-Complex.I * finiteHamiltonianAction H ψ i) := by
    rw [haction]
    simp only [star_mul]
    calc
      star (ψ i) * star (g i) *
            (-Complex.I * (g i * finiteHamiltonianAction H ψ i)) =
          (star (g i) * g i) *
            (star (ψ i) * (-Complex.I * finiteHamiltonianAction H ψ i)) := by
              ring
      _ = star (ψ i) * (-Complex.I * finiteHamiltonianAction H ψ i) := by
            rw [hg i]
            ring
  unfold finiteQuantumDensityDerivative finiteSchrodingerDerivative
  exact congrArg (fun z : ℂ => 2 * z.re) hterm


/-- The pointwise quadratic amplitude density is invariant under a
vertexwise unit-modulus phase transformation.

**Assumptions:** a finite vertex set, a complex amplitude, and a
unit-modulus complex factor at each vertex. -/
theorem finiteQuantumAmplitudeDensity_localPhaseGauge_invariant
    {n : ℕ} (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1) (i : Fin n) :
    star (g i * ψ i) * (g i * ψ i) =
      star (ψ i) * ψ i := by
  simp only [star_mul]
  calc
    star (ψ i) * star (g i) * (g i * ψ i) =
        (star (g i) * g i) * (star (ψ i) * ψ i) := by ring
    _ = star (ψ i) * ψ i := by
          rw [hg i]
          ring


/-- The weighted density-rate pairing on any finite region is
invariant under a simultaneous vertexwise unit-phase transformation
of the coupling and the state. This lifts pointwise gauge invariance
to every finite regional weak observable.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and state, a unit-modulus complex factor at each vertex, a
real-valued vertex test function, and an arbitrary finite region. -/
theorem finiteQuantumDensityRate_weighted_region_localPhaseGauge_invariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1)
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S,
      φ i *
        finiteQuantumDensityDerivative
          (fun i j => g i * H i j * star (g j))
          (fun i => g i * ψ i) i) =
      ∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteQuantumDensityDerivative_localPhaseGauge_invariant
    H ψ g hg i]


end


/-- A common complex rescaling of the vertex amplitude scales every
Hermitian edge current by the squared modulus of that scalar. This is
the finite-graph intensity covariance of the current observable.

**Assumptions:** a finite vertex set, an arbitrary complex coupling
matrix and amplitude, and an arbitrary complex scalar. -/
theorem finiteHermitianEdgeCurrent_commonScalar_scale
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (c : ℂ) (i j : Fin n) :
    finiteHermitianEdgeCurrent H (fun k => c * ψ k) i j =
      (star c * c).re * finiteHermitianEdgeCurrent H ψ i j := by
  have hfactor :
      star (c * ψ i) * (H i j * (c * ψ j)) =
        (star c * c) * (star (ψ i) * (H i j * ψ j)) := by
    simp only [star_mul]
    ring
  have him : (star c * c).im = 0 := by
    simp [Complex.mul_im, Complex.star_def] <;> ring
  unfold finiteHermitianEdgeCurrent
  rw [hfactor]
  simp only [Complex.mul_im, him, zero_mul, add_zero]
  ring


/-- The instantaneous finite Schrödinger density rate is homogeneous
of degree two under a common complex rescaling of the amplitude. The
factor is the squared modulus of the scalar, independently of any
Hermiticity assumption on the coupling matrix.

**Assumptions:** a finite vertex set, an arbitrary complex coupling
matrix and amplitude, and an arbitrary complex scalar. -/
theorem finiteQuantumDensityDerivative_commonScalar_scale
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (c : ℂ) (i : Fin n) :
    finiteQuantumDensityDerivative H (fun k => c * ψ k) i =
      (star c * c).re * finiteQuantumDensityDerivative H ψ i := by
  have hlocal (χ : Fin n → ℂ) :
      finiteQuantumDensityDerivative H χ i =
        -finiteHermitianCurrentDivergence H χ i := by
    have h := finiteQuantumContinuityEquation H χ i
    change finiteQuantumDensityDerivative H χ i +
      finiteHermitianCurrentDivergence H χ i = 0 at h
    linarith
  rw [hlocal (fun k => c * ψ k), hlocal ψ]
  unfold finiteHermitianCurrentDivergence
  simp_rw [finiteHermitianEdgeCurrent_commonScalar_scale]
  rw [← Finset.mul_sum]
  ring


/-- A common complex rescaling of the amplitude scales the net
Hermitian-current flux through every finite region boundary by the
squared modulus of the scalar. This is the control-volume covariance
law corresponding to the edge-current intensity scaling.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, an arbitrary complex scalar, and a finite
vertex region. No Hermiticity assumption is needed for this scaling
identity. -/
theorem finiteHermitianCurrent_cutFlux_commonScalar_scale
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (c : ℂ) (S : Finset (Fin n)) :
    finiteCutFlux
        (finiteHermitianEdgeCurrent H (fun k => c * ψ k)) S =
      (star c * c).re *
        finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S := by
  unfold finiteCutFlux
  simp_rw [finiteHermitianEdgeCurrent_commonScalar_scale]
  simp only [← Finset.mul_sum]


/-- A simultaneous local phase transformation and common amplitude
rescaling act independently on the finite control-volume flux: the
vertexwise phases cancel exactly, while the common scalar contributes
its squared modulus. This is a combined covariance law for arbitrary
finite regions.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, a vertexwise unit-modulus complex factor, an
arbitrary common complex scalar, and a finite vertex region. -/
theorem finiteHermitianCurrent_cutFlux_localPhaseGauge_commonScalar_covariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1)
    (c : ℂ) (S : Finset (Fin n)) :
    finiteCutFlux
        (finiteHermitianEdgeCurrent
          (fun i j => g i * H i j * star (g j))
          (fun i => c * (g i * ψ i))) S =
      (star c * c).re *
        finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S := by
  calc
    finiteCutFlux
        (finiteHermitianEdgeCurrent
          (fun i j => g i * H i j * star (g j))
          (fun i => c * (g i * ψ i))) S =
      (star c * c).re *
        finiteCutFlux
          (finiteHermitianEdgeCurrent
            (fun i j => g i * H i j * star (g j))
            (fun i => g i * ψ i)) S := by
              exact finiteHermitianCurrent_cutFlux_commonScalar_scale
                (fun i j => g i * H i j * star (g j))
                (fun i => g i * ψ i) c S
    _ = (star c * c).re *
        finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S := by
          rw [finiteHermitianCurrent_cutFlux_localPhaseGauge_invariant
            H ψ g hg S]


/-- The instantaneous density rate is covariant under the combined
action of a vertexwise unit phase and a common complex amplitude
rescaling. The local phases cancel from the Hamiltonian action, while
the common scalar contributes its squared modulus.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, vertexwise unit-modulus complex factors, an
arbitrary common complex scalar, and a vertex. -/
theorem finiteQuantumDensityDerivative_localPhaseGauge_commonScalar_covariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1)
    (c : ℂ) (i : Fin n) :
    finiteQuantumDensityDerivative
        (fun i j => g i * H i j * star (g j))
        (fun i => c * (g i * ψ i)) i =
      (star c * c).re * finiteQuantumDensityDerivative H ψ i := by
  calc
    finiteQuantumDensityDerivative
        (fun i j => g i * H i j * star (g j))
        (fun i => c * (g i * ψ i)) i =
      (star c * c).re *
        finiteQuantumDensityDerivative
          (fun i j => g i * H i j * star (g j))
          (fun i => g i * ψ i) i := by
            exact finiteQuantumDensityDerivative_commonScalar_scale
              (fun i j => g i * H i j * star (g j))
              (fun i => g i * ψ i) c i
    _ = (star c * c).re * finiteQuantumDensityDerivative H ψ i := by
          rw [finiteQuantumDensityDerivative_localPhaseGauge_invariant
            H ψ g hg i]


/-- The regional weak pairing of the instantaneous density rate is
covariant under the combined action of a vertexwise unit phase and a
common complex amplitude rescaling. The local phases cancel at each
vertex, and the common scalar multiplies the entire regional
observable by its squared modulus.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, vertexwise unit-modulus complex factors, an
arbitrary common complex scalar, a real vertex test function, and a
finite vertex region. No Hermiticity assumption is required. -/
theorem finiteQuantumDensityRate_weighted_region_localPhaseGauge_commonScalar_covariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1)
    (c : ℂ) (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i *
      finiteQuantumDensityDerivative
        (fun i j => g i * H i j * star (g j))
        (fun i => c * (g i * ψ i)) i) =
      (star c * c).re *
        (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) := by
  calc
    (∑ i ∈ S, φ i *
      finiteQuantumDensityDerivative
        (fun i j => g i * H i j * star (g j))
        (fun i => c * (g i * ψ i)) i) =
      ∑ i ∈ S, (star c * c).re *
        (φ i * finiteQuantumDensityDerivative
          (fun i j => g i * H i j * star (g j))
          (fun i => g i * ψ i) i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [finiteQuantumDensityDerivative_commonScalar_scale]
            ring
    _ = (star c * c).re *
        (∑ i ∈ S, φ i *
          finiteQuantumDensityDerivative
            (fun i j => g i * H i j * star (g j))
            (fun i => g i * ψ i) i) := by
              rw [Finset.mul_sum]
    _ = (star c * c).re *
        (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) := by
          rw [finiteQuantumDensityRate_weighted_region_localPhaseGauge_invariant
            H ψ g hg φ S]


/-- Vanishing of the finite density-rate pairing against every real
test function is equivalent to pointwise vanishing of the density rate.
This is the finite-dimensional separation principle for weak
continuity equations: singleton-supported tests detect every vertex.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix, and an arbitrary complex amplitude. -/
theorem finiteQuantumDensityDerivative_weak_zero_iff_pointwise_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ) :
    (∀ φ : Fin n → ℝ,
      (∑ i, φ i * finiteQuantumDensityDerivative H ψ i) = 0) ↔
      ∀ i, finiteQuantumDensityDerivative H ψ i = 0 := by
  constructor
  · intro h i
    have hi := h (fun j => if j = i then 1 else 0)
    simpa using hi
  · intro h φ
    apply Finset.sum_eq_zero
    intro i hi
    simp [h i]


/-- Vanishing of the density-rate pairing against every real test
function on a finite region is equivalent to pointwise vanishing of
the density rate on that region. Singleton-supported tests inside the
region separate its coordinates, giving a localized weak-to-strong
criterion.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, and an arbitrary finite vertex region. -/
theorem finiteQuantumDensityDerivative_region_weak_zero_iff_pointwise_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (S : Finset (Fin n)) :
    (∀ φ : Fin n → ℝ,
      (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) = 0) ↔
      ∀ i ∈ S, finiteQuantumDensityDerivative H ψ i = 0 := by
  classical
  constructor
  · intro h i hi
    have htest := h (fun j => if j = i then 1 else 0)
    have hsum :
        (∑ j ∈ S,
          (if j = i then (1 : ℝ) else 0) *
            finiteQuantumDensityDerivative H ψ j) =
          finiteQuantumDensityDerivative H ψ i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [hji]
      · intro hnot
        exact (hnot hi).elim
    rw [← hsum]
    exact htest
  · intro h φ
    apply Finset.sum_eq_zero
    intro i hi
    simp [h i hi]



/-- Vanishing of the regional density-rate pairing against every
complex-valued test function is equivalent to pointwise vanishing of
the real density rate on that region. Complex singleton-supported
tests separate each coordinate, so this is the complex weak-to-strong
criterion on an arbitrary finite control volume.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, and an arbitrary finite vertex region. -/
theorem finiteQuantumDensityDerivative_region_complex_weak_zero_iff_pointwise_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (S : Finset (Fin n)) :
    (∀ φ : Fin n → ℂ,
      (∑ i ∈ S, φ i *
        (finiteQuantumDensityDerivative H ψ i : ℂ)) = 0) ↔
      ∀ i ∈ S, finiteQuantumDensityDerivative H ψ i = 0 := by
  classical
  constructor
  · intro h i hi
    have htest := h (fun j => if j = i then 1 else 0)
    have hsum :
        (∑ j ∈ S,
          (if j = i then (1 : ℂ) else 0) *
            (finiteQuantumDensityDerivative H ψ j : ℂ)) =
          (finiteQuantumDensityDerivative H ψ i : ℂ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [hji]
      · intro hnot
        exact (hnot hi).elim
    have hzero : (finiteQuantumDensityDerivative H ψ i : ℂ) = 0 := by
      rw [← hsum]
      exact htest
    exact_mod_cast hzero
  · intro h φ
    apply Finset.sum_eq_zero
    intro i hi
    simp [h i hi]




/-- In a finite Hermitian quantum system, vanishing of the regional
weak density-rate pairing against every complex test function is
equivalent to vanishing of the outward cut flux on every subregion.
This combines complex weak separation with the local control-volume
criterion, giving a boundary characterization of weak stationarity.

**Assumptions:** a finite vertex type, a Hermitian complex coupling
matrix, an arbitrary complex amplitude, and a finite vertex region. -/
theorem finiteQuantumDensityDerivative_region_complex_weak_zero_iff_all_subregion_flux_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (S : Finset (Fin n)) :
    (∀ φ : Fin n → ℂ,
      (∑ i ∈ S, φ i *
        (finiteQuantumDensityDerivative H ψ i : ℂ)) = 0) ↔
      ∀ T : Finset (Fin n), T ⊆ S →
        finiteCutFlux (finiteHermitianEdgeCurrent H ψ) T = 0 := by
  have hweak :=
    finiteQuantumDensityDerivative_region_complex_weak_zero_iff_pointwise_zero
      H ψ S
  have hflux :=
    finiteQuantumDensityDerivative_region_pointwise_zero_iff_all_subregion_flux_zero
      H ψ hH S
  exact hweak.trans hflux.symm

/-- A regional density-rate pairing is invariant under adding an
arbitrary constant to every test-function value if and only if the
total density rate inside that region vanishes. This is the exact
finite local criterion for eliminating the constant test mode; it
does not assume Hermiticity of the coupling matrix.

**Assumptions:** a finite vertex set, an arbitrary complex coupling
matrix and amplitude, and an arbitrary finite vertex region. -/
theorem finiteQuantumDensityDerivative_region_constant_shift_invariant_iff_zero_total
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (S : Finset (Fin n)) :
    (∀ (φ : Fin n → ℝ) (c : ℝ),
      (∑ i ∈ S,
        (φ i + c) * finiteQuantumDensityDerivative H ψ i) =
        ∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) ↔
      ∑ i ∈ S, finiteQuantumDensityDerivative H ψ i = 0 := by
  constructor
  · intro h
    have hzero := h (fun _ => 0) 1
    simpa using hzero
  · intro hzero φ c
    calc
      (∑ i ∈ S,
          (φ i + c) * finiteQuantumDensityDerivative H ψ i) =
        (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) +
          c * (∑ i ∈ S, finiteQuantumDensityDerivative H ψ i) := by
            simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i := by
            rw [hzero]
            simp


/-- In a finite Hermitian system, invariance of every regional weak
density-rate pairing under constant shifts is equivalent to vanishing
of the net outward boundary current. This identifies the removable
constant test mode exactly with the control-volume conservation
condition.

**Assumptions:** a finite vertex type, a Hermitian complex coupling
matrix, an arbitrary complex amplitude, and a finite vertex region. -/
theorem finiteQuantumDensityDerivative_region_constant_shift_invariant_iff_boundary_flux_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (S : Finset (Fin n)) :
    (∀ (φ : Fin n → ℝ) (c : ℝ),
      (∑ i ∈ S,
        (φ i + c) * finiteQuantumDensityDerivative H ψ i) =
        ∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) ↔
      finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S = 0 := by
  rw [finiteQuantumDensityDerivative_region_constant_shift_invariant_iff_zero_total,
    finiteQuantumDensityRate_eq_neg_boundaryFlux H ψ hH S]
  simp


/-- The weighted weak density-rate functional is modular on finite
regions: for overlapping regions, the pairing on their union plus
the pairing on their intersection equals the sum of the two regional
pairings. This gives an exact inclusion-exclusion composition law for
localized weak observables, with no Hermiticity assumption.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, a real test function, and two finite vertex
regions. -/
theorem finiteQuantumDensityRate_weighted_region_union_intersection
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (φ : Fin n → ℝ) (S T : Finset (Fin n)) :
    (∑ i ∈ S ∪ T,
        φ i * finiteQuantumDensityDerivative H ψ i) +
      (∑ i ∈ S ∩ T,
        φ i * finiteQuantumDensityDerivative H ψ i) =
      (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) +
        (∑ i ∈ T, φ i * finiteQuantumDensityDerivative H ψ i) := by
  exact Finset.sum_union_inter

/-- A weighted density-rate pairing splits exactly across a finite
region and its complement. This gives a complementary-domain
decomposition of the weak continuity functional, without requiring
Hermiticity or any sign condition on the density rate.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, a real test function, and a finite vertex region. -/
theorem finiteQuantumDensityRate_weighted_region_complement_decomposition
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) +
      (∑ i ∈ Sᶜ, φ i * finiteQuantumDensityDerivative H ψ i) =
        ∑ i, φ i * finiteQuantumDensityDerivative H ψ i := by
  classical
  simpa using
    (Finset.sum_add_sum_compl
      (s := S) (f := fun i => φ i * finiteQuantumDensityDerivative H ψ i))




/-- The weighted density-rate balance on a finite region separates
into the contribution of edges internal to the region and the
outgoing interaction with its complement. This exact control-volume
decomposition is valid even for a non-Hermitian coupling, so the two
terms need not be related by antisymmetry.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, a real test function, and an arbitrary finite
region. -/
theorem finiteQuantumDensityRate_region_weighted_internal_boundary_decomposition
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
      -(∑ i ∈ S, φ i *
          (∑ j ∈ S, finiteHermitianEdgeCurrent H ψ i j)) -
        (∑ i ∈ S, φ i *
          (∑ j ∈ Sᶜ, finiteHermitianEdgeCurrent H ψ i j)) := by
  classical
  have hsplit (i : Fin n) :
      (∑ j, finiteHermitianEdgeCurrent H ψ i j) =
        (∑ j ∈ S, finiteHermitianEdgeCurrent H ψ i j) +
          (∑ j ∈ Sᶜ, finiteHermitianEdgeCurrent H ψ i j) := by
    simpa using
      (Finset.sum_add_sum_compl
        (s := S) (f := fun j => finiteHermitianEdgeCurrent H ψ i j)).symm
  calc
    (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
        ∑ i ∈ S,
          -(φ i * (∑ j, finiteHermitianEdgeCurrent H ψ i j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            have h := finiteQuantumContinuityEquation H ψ i
            change finiteQuantumDensityDerivative H ψ i +
              ∑ j, finiteHermitianEdgeCurrent H ψ i j = 0 at h
            have hr :
                finiteQuantumDensityDerivative H ψ i =
                  -(∑ j, finiteHermitianEdgeCurrent H ψ i j) := by
              linarith
            rw [hr]
            ring
    _ = ∑ i ∈ S,
          -(φ i *
            ((∑ j ∈ S, finiteHermitianEdgeCurrent H ψ i j) +
              (∑ j ∈ Sᶜ, finiteHermitianEdgeCurrent H ψ i j))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hsplit i]
    _ = -(∑ i ∈ S, φ i *
            (∑ j ∈ S, finiteHermitianEdgeCurrent H ψ i j)) -
          (∑ i ∈ S, φ i *
            (∑ j ∈ Sᶜ, finiteHermitianEdgeCurrent H ψ i j)) := by
            simp only [mul_add, neg_add, Finset.sum_add_distrib,
              Finset.sum_neg_distrib]
            ring


/-- For a Hermitian coupling, the weighted density-rate balance
on a finite region separates into a symmetric internal-edge term and
a one-sided outward boundary term. The internal contribution depends
only on differences of the test function across edges wholly inside
the region, while boundary-crossing edges retain the interior test
value.

**Assumptions:** a finite vertex type, a Hermitian complex coupling
matrix, an arbitrary complex amplitude, a real test function, and a
finite vertex region. -/
theorem finiteQuantumDensityRate_region_weighted_internal_edge_boundary_split
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
      -(1 / 2 : ℝ) *
        (∑ i ∈ S, ∑ j ∈ S,
          (φ i - φ j) * finiteHermitianEdgeCurrent H ψ i j) -
      (∑ i ∈ S, φ i *
        (∑ j ∈ Sᶜ, finiteHermitianEdgeCurrent H ψ i j)) := by
  classical
  let J : Fin n → Fin n → ℝ :=
    finiteHermitianEdgeCurrent H ψ
  have hswap :
      (∑ i ∈ S, ∑ j ∈ S, φ j * J i j) =
        -(∑ i ∈ S, ∑ j ∈ S, φ i * J i j) := by
    calc
      (∑ i ∈ S, ∑ j ∈ S, φ j * J i j) =
          ∑ j ∈ S, ∑ i ∈ S, φ j * J i j := by
            rw [Finset.sum_comm]
      _ = ∑ j ∈ S, ∑ i ∈ S, -(φ j * J j i) := by
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro i hi
            have hanti : J j i = -J i j :=
              finiteHermitianEdgeCurrent_antisymmetric H ψ hH i j
            rw [hanti]
            ring
      _ = -(∑ j ∈ S, ∑ i ∈ S, φ j * J j i) := by
            simp only [Finset.sum_neg_distrib]
      _ = -(∑ i ∈ S, ∑ j ∈ S, φ i * J i j) := by
            rw [Finset.sum_comm]
  have hdiff :
      (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) =
        2 * (∑ i ∈ S, ∑ j ∈ S, φ i * J i j) := by
    calc
      (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) =
          (∑ i ∈ S, ∑ j ∈ S, φ i * J i j) -
            (∑ i ∈ S, ∑ j ∈ S, φ j * J i j) := by
              calc
                (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) =
                    ∑ i ∈ S,
                      ((∑ j ∈ S, φ i * J i j) -
                        (∑ j ∈ S, φ j * J i j)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  calc
                    (∑ j ∈ S, (φ i - φ j) * J i j) =
                        ∑ j ∈ S, (φ i * J i j - φ j * J i j) := by
                          apply Finset.sum_congr rfl
                          intro j hj
                          ring
                    _ = _ := Finset.sum_sub_distrib
                _ = _ := Finset.sum_sub_distrib
      _ = (∑ i ∈ S, ∑ j ∈ S, φ i * J i j) -
            -(∑ i ∈ S, ∑ j ∈ S, φ i * J i j) := by
              rw [hswap]
      _ = 2 * (∑ i ∈ S, ∑ j ∈ S, φ i * J i j) := by ring
  have hinternal :
      (∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) =
        (1 / 2 : ℝ) *
          (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) := by
    have hmul :
        (∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) =
          ∑ i ∈ S, ∑ j ∈ S, φ i * J i j := by
      simp_rw [Finset.mul_sum]
    rw [hmul, hdiff]
    ring
  have hbase :=
    finiteQuantumDensityRate_region_weighted_internal_boundary_decomposition
      H ψ φ S
  rw [hinternal] at hbase
  simpa [J, neg_mul] using hbase

/-- The weak density-rate pairing localized to a finite region is
the edge pairing of the zero-extended test function. Edges internal
to the region see the usual test-function difference, edges crossing
the boundary see the one-sided test value, and edges outside the
region contribute zero. This is the regional finite-graph
integration-by-parts identity.

**Assumptions:** a finite vertex type, a Hermitian complex coupling
matrix, an arbitrary complex amplitude, a real test function, and a
finite vertex region. -/
theorem finiteQuantumDensityRate_region_zeroExtended_test_function_pairing
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
      -(1 / 2 : ℝ) *
        (∑ i, ∑ j,
          ((if i ∈ S then φ i else 0) -
            (if j ∈ S then φ j else 0)) *
              finiteHermitianEdgeCurrent H ψ i j) := by
  classical
  let φS : Fin n → ℝ := fun i => if i ∈ S then φ i else 0
  have hglobal :=
    finiteQuantumDensityRate_weighted_test_function_integration_by_parts
      H ψ hH φS
  have hleft :
      (∑ i, φS i * finiteQuantumDensityDerivative H ψ i) =
        ∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i := by
    calc
      (∑ i, φS i * finiteQuantumDensityDerivative H ψ i) =
          ∑ i ∈ S, φS i * finiteQuantumDensityDerivative H ψ i := by
            symm
            apply Finset.sum_subset (Finset.subset_univ S)
            intro i hi hnot
            simp [φS, hnot]
      _ = ∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [φS, hi]
  rw [hleft] at hglobal
  simpa [φS] using hglobal


/-- For an arbitrary complex coupling, the regional weak density-rate
pairing is expressed by a global edge identity using the test function
extended by zero outside the region. The antisymmetric difference
pairing and the symmetric-current defect are both evaluated over all
vertices, so the identity applies to every finite region without a
Hermiticity assumption.

**Assumptions:** a finite vertex type, arbitrary complex coupling and
amplitude, a real test function, and a finite vertex region. -/
theorem finiteQuantumDensityRate_region_nonHermitian_symmetry_defect
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
      -(1 / 2 : ℝ) *
        (∑ i, ∑ j,
          ((if i ∈ S then φ i else 0) -
            (if j ∈ S then φ j else 0)) *
              finiteHermitianEdgeCurrent H ψ i j +
         ∑ i, ∑ j,
          (if i ∈ S then φ i else 0) *
            (finiteHermitianEdgeCurrent H ψ i j +
              finiteHermitianEdgeCurrent H ψ j i)) := by
  classical
  let φS : Fin n → ℝ := fun i => if i ∈ S then φ i else 0
  have hdiv (i : Fin n) :
      finiteQuantumDensityDerivative H ψ i =
        -(∑ j, finiteHermitianEdgeCurrent H ψ i j) := by
    have h := finiteQuantumContinuityEquation H ψ i
    change finiteQuantumDensityDerivative H ψ i +
      ∑ j, finiteHermitianEdgeCurrent H ψ i j = 0 at h
    linarith
  have hcross :
      (∑ i, ∑ j, φS j * finiteHermitianEdgeCurrent H ψ i j) =
        ∑ i, ∑ j, φS i * finiteHermitianEdgeCurrent H ψ j i := by
    rw [Finset.sum_comm]
  have hleft :
      (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
        -(∑ i, ∑ j, φS i * finiteHermitianEdgeCurrent H ψ i j) := by
    have hregion :
        (∑ i, φS i * finiteQuantumDensityDerivative H ψ i) =
          ∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i := by
      calc
        (∑ i, φS i * finiteQuantumDensityDerivative H ψ i) =
            ∑ i ∈ S, φS i * finiteQuantumDensityDerivative H ψ i := by
              symm
              apply Finset.sum_subset (Finset.subset_univ S)
              intro i hi hnot
              simp [φS, hnot]
        _ = ∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i := by
              apply Finset.sum_congr rfl
              intro i hi
              simp [φS, hi]
    calc
      (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
          ∑ i, φS i * finiteQuantumDensityDerivative H ψ i :=
            hregion.symm
      _ = -(∑ i, ∑ j, φS i * finiteHermitianEdgeCurrent H ψ i j) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            rw [hdiv i]
            simp [Finset.mul_sum]
  rw [hleft]
  have hexpand :
      (∑ i, ∑ j, (φS i - φS j) * finiteHermitianEdgeCurrent H ψ i j) +
          (∑ i, ∑ j, φS i * (finiteHermitianEdgeCurrent H ψ i j +
            finiteHermitianEdgeCurrent H ψ j i)) =
        2 * ∑ i, ∑ j, φS i * finiteHermitianEdgeCurrent H ψ i j := by
    have hfirst :
        (∑ i, ∑ j, (φS i - φS j) *
            finiteHermitianEdgeCurrent H ψ i j) =
          (∑ i, ∑ j, φS i * finiteHermitianEdgeCurrent H ψ i j) -
            ∑ i, ∑ j, φS j * finiteHermitianEdgeCurrent H ψ i j := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    have hsecond :
        (∑ i, ∑ j, φS i * (finiteHermitianEdgeCurrent H ψ i j +
            finiteHermitianEdgeCurrent H ψ j i)) =
          (∑ i, ∑ j, φS i * finiteHermitianEdgeCurrent H ψ i j) +
            ∑ i, ∑ j, φS i * finiteHermitianEdgeCurrent H ψ j i := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hfirst, hsecond, hcross]
    ring
  have hgoal :
      -(∑ i, ∑ j, φS i * finiteHermitianEdgeCurrent H ψ i j) =
        -(1 / 2 : ℝ) *
          ((∑ i, ∑ j, (φS i - φS j) *
              finiteHermitianEdgeCurrent H ψ i j) +
            ∑ i, ∑ j, φS i * (finiteHermitianEdgeCurrent H ψ i j +
              finiteHermitianEdgeCurrent H ψ j i)) := by
    rw [hexpand]
    ring
  simpa [φS] using hgoal


/-- Hermiticity of a finite complex coupling is equivalent to
antisymmetry of its induced edge current for every complex amplitude.
The forward direction is the usual pair-current cancellation; in the
reverse direction, universal current antisymmetry forces zero total
density rate, and the universal density-conservation criterion
recovers the full Hermitian matrix relation, including its diagonal.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix, and universally quantified complex amplitudes and vertex
pairs. -/
theorem finiteHermitianEdgeCurrent_universal_antisymmetric_iff_hermitian
    {n : ℕ} (H : Fin n → Fin n → ℂ) :
    (∀ ψ : Fin n → ℂ, ∀ i j,
      finiteHermitianEdgeCurrent H ψ j i =
        -finiteHermitianEdgeCurrent H ψ i j) ↔
      ∀ i j, H j i = star (H i j) := by
  constructor
  · intro hcurrent
    apply (finiteQuantumTotalDensityDerivative_universal_zero_iff_hermitian
      H).mp
    intro ψ
    have hanti : ∀ i j,
        finiteHermitianEdgeCurrent H ψ j i =
          -finiteHermitianEdgeCurrent H ψ i j := by
      intro i j
      exact hcurrent ψ i j
    have hdiv :
        ∑ i, finiteHermitianCurrentDivergence H ψ i = 0 := by
      exact finiteDivergence_total_zero
        (finiteHermitianEdgeCurrent H ψ) hanti
    have hlocal :
        ∑ i, (finiteQuantumDensityDerivative H ψ i +
          finiteHermitianCurrentDivergence H ψ i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact finiteQuantumContinuityEquation H ψ i
    rw [Finset.sum_add_distrib, hdiv] at hlocal
    simpa using hlocal
  · intro hH ψ i j
    exact finiteHermitianEdgeCurrent_antisymmetric H ψ hH i j



/-- For an arbitrary complex coupling, the total density-rate change
inside a finite region splits into an outward boundary flux and an
internal non-antisymmetric current defect. The latter is the symmetric
part of the directed edge current restricted to pairs entirely inside
the region. Thus non-Hermiticity contributes an explicit internal
source/sink term in addition to transport across the boundary.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, and an arbitrary finite vertex region. -/
theorem finiteQuantumDensityRate_region_nonHermitian_control_volume_balance
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (S : Finset (Fin n)) :
    (∑ i ∈ S, finiteQuantumDensityDerivative H ψ i) =
      -finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S -
        (1 / 2 : ℝ) *
          (∑ i ∈ S, ∑ j ∈ S,
            (finiteHermitianEdgeCurrent H ψ i j +
              finiteHermitianEdgeCurrent H ψ j i)) := by
  classical
  have hregional :=
    finiteQuantumDensityRate_region_weighted_internal_boundary_decomposition
      H ψ (fun _ => 1) S
  have hregional' :
      (∑ i ∈ S, finiteQuantumDensityDerivative H ψ i) =
        -(∑ i ∈ S, ∑ j ∈ S, finiteHermitianEdgeCurrent H ψ i j) -
          finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S := by
    simpa [finiteCutFlux] using hregional
  have hswap :
      (∑ i ∈ S, ∑ j ∈ S,
        finiteHermitianEdgeCurrent H ψ j i) =
      ∑ i ∈ S, ∑ j ∈ S, finiteHermitianEdgeCurrent H ψ i j := by
    rw [Finset.sum_comm]
  have hinternal :
      (∑ i ∈ S, ∑ j ∈ S, finiteHermitianEdgeCurrent H ψ i j) =
        (1 / 2 : ℝ) *
          (∑ i ∈ S, ∑ j ∈ S,
            (finiteHermitianEdgeCurrent H ψ i j +
              finiteHermitianEdgeCurrent H ψ j i)) := by
    calc
      (∑ i ∈ S, ∑ j ∈ S, finiteHermitianEdgeCurrent H ψ i j) =
          (1 / 2 : ℝ) *
            ((∑ i ∈ S, ∑ j ∈ S,
                finiteHermitianEdgeCurrent H ψ i j) +
              ∑ i ∈ S, ∑ j ∈ S,
                finiteHermitianEdgeCurrent H ψ i j) := by ring
      _ = (1 / 2 : ℝ) *
            (∑ i ∈ S, ∑ j ∈ S,
              (finiteHermitianEdgeCurrent H ψ i j +
                finiteHermitianEdgeCurrent H ψ j i)) := by
          congr 1
          simp only [Finset.sum_add_distrib]
          rw [hswap]
  rw [hinternal] at hregional'
  calc
    (∑ i ∈ S, finiteQuantumDensityDerivative H ψ i) =
        -(1 / 2 : ℝ) *
            (∑ i ∈ S, ∑ j ∈ S,
              (finiteHermitianEdgeCurrent H ψ i j +
                finiteHermitianEdgeCurrent H ψ j i)) -
          finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S := by
            rw [hregional']
            ring
    _ = -finiteCutFlux (finiteHermitianEdgeCurrent H ψ) S -
          (1 / 2 : ℝ) *
            (∑ i ∈ S, ∑ j ∈ S,
              (finiteHermitianEdgeCurrent H ψ i j +
                finiteHermitianEdgeCurrent H ψ j i)) := by ring


/-- Complex-valued regional weak density-rate pairing is the
edge-current pairing of the zero-extended complex test function.
This extends the regional finite integration-by-parts identity from
real tests to arbitrary complex tests, retaining both interior and
boundary-crossing contributions in one formula.

**Assumptions:** a finite vertex type, a Hermitian complex coupling
matrix, an arbitrary complex amplitude and test function, and a
finite vertex region. -/
theorem finiteQuantumDensityRate_region_complex_test_function_integration_by_parts
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (φ : Fin n → ℂ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i *
        (finiteQuantumDensityDerivative H ψ i : ℂ)) =
      -((1 / 2 : ℝ) : ℂ) *
        (∑ i, ∑ j,
          ((if i ∈ S then φ i else 0) -
            (if j ∈ S then φ j else 0)) *
              (finiteHermitianEdgeCurrent H ψ i j : ℂ)) := by
  have hre :=
    finiteQuantumDensityRate_region_zeroExtended_test_function_pairing
      H ψ hH (fun i => (φ i).re) S
  have him :=
    finiteQuantumDensityRate_region_zeroExtended_test_function_pairing
      H ψ hH (fun i => (φ i).im) S
  apply Complex.ext
  · simpa [Complex.mul_re, apply_ite Complex.re] using hre
  · simpa [Complex.mul_im, apply_ite Complex.im] using him



/-- The localized weak density-rate identity extends to arbitrary
complex test functions: the region-restricted pairing is represented
by the edge-current pairing of the complex test function extended by
zero outside the region. This combines localization and
complexification in one exact finite control-volume formula.

**Assumptions:** a finite vertex type, a Hermitian complex coupling
matrix, an arbitrary complex amplitude and complex test function,
and an arbitrary finite vertex region. -/
theorem finiteQuantumDensityRate_region_complex_weighted_test_function_integration_by_parts
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (φ : Fin n → ℂ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i *
        (finiteQuantumDensityDerivative H ψ i : ℂ)) =
      -((1 / 2 : ℝ) : ℂ) *
        (∑ i, ∑ j,
          ((if i ∈ S then φ i else 0) -
            (if j ∈ S then φ j else 0)) *
              (finiteHermitianEdgeCurrent H ψ i j : ℂ)) := by
  classical
  let φS : Fin n → ℂ := fun i => if i ∈ S then φ i else 0
  have hglobal :=
    finiteQuantumDensityRate_complex_test_function_integration_by_parts
      H ψ hH φS
  simpa [φS, Finset.sum_ite_mem] using hglobal

/-- For an arbitrary complex coupling, a weighted regional density
balance separates into three distinct contributions: antisymmetric
transport along edges internal to the region, the symmetric internal
current defect generated by non-Hermiticity, and weighted outward
boundary transport. This refines the unweighted control-volume balance
and identifies the internal source/sink term for nonconstant tests.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, a real vertex test function, and a finite region.
No Hermiticity or positivity assumption is imposed. -/
theorem finiteQuantumDensityRate_region_weighted_nonHermitian_internal_defect_split
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteQuantumDensityDerivative H ψ i) =
      -(1 / 2 : ℝ) *
        (∑ i ∈ S, ∑ j ∈ S,
          (φ i - φ j) * finiteHermitianEdgeCurrent H ψ i j) -
      (1 / 2 : ℝ) *
        (∑ i ∈ S, ∑ j ∈ S,
          φ i * (finiteHermitianEdgeCurrent H ψ i j +
            finiteHermitianEdgeCurrent H ψ j i)) -
      (∑ i ∈ S, φ i *
        (∑ j ∈ Sᶜ, finiteHermitianEdgeCurrent H ψ i j)) := by
  classical
  let J : Fin n → Fin n → ℝ := finiteHermitianEdgeCurrent H ψ
  have hcross :
      (∑ i ∈ S, ∑ j ∈ S, φ j * J i j) =
        ∑ i ∈ S, ∑ j ∈ S, φ i * J j i := by
    rw [Finset.sum_comm]
  have hexpand :
      (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) +
        (∑ i ∈ S, ∑ j ∈ S, φ i * (J i j + J j i)) =
      2 * (∑ i ∈ S, ∑ j ∈ S, φ i * J i j) := by
    simp only [sub_mul, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [hcross]
    ring
  have hinternal :
      (∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) =
        (1 / 2 : ℝ) *
          ((∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) +
            ∑ i ∈ S, ∑ j ∈ S, φ i * (J i j + J j i)) := by
    have hmul :
        (∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) =
          ∑ i ∈ S, ∑ j ∈ S, φ i * J i j := by
      simp_rw [Finset.mul_sum]
    rw [hmul, hexpand]
    ring
  have hbase :=
    finiteQuantumDensityRate_region_weighted_internal_boundary_decomposition
      H ψ φ S
  rw [hinternal] at hbase
  rw [hbase]
  ring




/-- Complex-test-function extension of the regional non-Hermitian
control-volume balance. The localized weak density-rate pairing splits
into antisymmetric internal transport, the symmetric internal-current
defect, and weighted outward boundary transport, now for arbitrary
complex test values.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, an arbitrary complex-valued vertex test
function, and a finite region. No Hermiticity, positivity, or
nonvanishing assumption is imposed. -/
theorem finiteQuantumDensityRate_region_complex_weighted_nonHermitian_internal_defect_split
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (φ : Fin n → ℂ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i *
        (finiteQuantumDensityDerivative H ψ i : ℂ)) =
      -((1 / 2 : ℝ) : ℂ) *
        (∑ i ∈ S, ∑ j ∈ S,
          (φ i - φ j) *
            (finiteHermitianEdgeCurrent H ψ i j : ℂ)) -
      ((1 / 2 : ℝ) : ℂ) *
        (∑ i ∈ S, ∑ j ∈ S,
          φ i *
            ((finiteHermitianEdgeCurrent H ψ i j +
              finiteHermitianEdgeCurrent H ψ j i : ℝ) : ℂ)) -
      (∑ i ∈ S, φ i *
        (∑ j ∈ Sᶜ,
          (finiteHermitianEdgeCurrent H ψ i j : ℂ))) := by
  classical
  have hre :=
    finiteQuantumDensityRate_region_weighted_nonHermitian_internal_defect_split
      H ψ (fun i => (φ i).re) S
  have him :=
    finiteQuantumDensityRate_region_weighted_nonHermitian_internal_defect_split
      H ψ (fun i => (φ i).im) S
  apply Complex.ext
  · simpa [Complex.mul_re, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im,
      apply_ite Complex.re] using hre
  · simpa [Complex.mul_im, Complex.add_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im,
      apply_ite Complex.im] using him


/-- The combined local-phase and common-scalar covariance law for
regional weak density-rate pairings extends to arbitrary complex
vertex test functions. The phase factors cancel pointwise, and the
common amplitude scalar contributes its squared modulus to the full
complex pairing.

**Assumptions:** a finite vertex type, an arbitrary complex coupling
matrix and amplitude, vertexwise unit-modulus complex factors, an
arbitrary common complex scalar, an arbitrary complex-valued test
function, and a finite vertex region. No Hermiticity or positivity
assumption is required. -/
theorem finiteQuantumDensityRate_complexWeighted_region_localPhaseGauge_commonScalar_covariant
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ g : Fin n → ℂ)
    (hg : ∀ i, star (g i) * g i = 1)
    (c : ℂ) (φ : Fin n → ℂ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i *
      (finiteQuantumDensityDerivative
        (fun i j => g i * H i j * star (g j))
        (fun i => c * (g i * ψ i)) i : ℂ)) =
      ((star c * c).re : ℂ) *
        (∑ i ∈ S, φ i *
          (finiteQuantumDensityDerivative H ψ i : ℂ)) := by
  have hre :=
    finiteQuantumDensityRate_weighted_region_localPhaseGauge_commonScalar_covariant
      H ψ g hg c (fun i => (φ i).re) S
  have him :=
    finiteQuantumDensityRate_weighted_region_localPhaseGauge_commonScalar_covariant
      H ψ g hg c (fun i => (φ i).im) S
  apply Complex.ext
  · simpa [Complex.mul_re, apply_ite Complex.re] using hre
  · simpa [Complex.mul_im, apply_ite Complex.im] using him

end CRPCRD
