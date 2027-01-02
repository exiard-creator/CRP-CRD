import Mathlib
import CRPCRD.FiniteComplexGramKernel

/-!
# Finite complex relational Dirichlet form

A finite complex-valued specialization of Proposition 9.3 in
"Omnidirectional Complementary Relational Dynamics".

The squared difference of two complex amplitudes is expressed
through the diagonal populations and the real part of their
off-diagonal relational kernel. Nonnegative symmetric weights are
not needed for the identity; nonnegative weights and coupling are
sufficient for positivity of the energy.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

/-- Rank-one complex relation kernel of a finite amplitude field. -/
def finiteComplexRelationalKernel {n : ℕ}
    (ψ : Fin n → ℂ) (i j : Fin n) : ℂ :=
  ψ i * star (ψ j)

/-- The rank-one relational kernel is Hermitian. -/
theorem finiteComplexRelationalKernel_hermitian {n : ℕ}
    (ψ : Fin n → ℂ) (i j : Fin n) :
    finiteComplexRelationalKernel ψ j i =
      star (finiteComplexRelationalKernel ψ i j) := by
  simp [finiteComplexRelationalKernel, star_mul]

/-- The diagonal of the rank-one relational kernel is the
directional population (squared amplitude). -/
theorem finiteComplexRelationalKernel_diagonal {n : ℕ}
    (ψ : Fin n → ℂ) (i : Fin n) :
    finiteComplexRelationalKernel ψ i i =
      (Complex.normSq (ψ i) : ℂ) := by
  simp [finiteComplexRelationalKernel, Complex.mul_conj]


/-- The rank-one relational kernel is a finite complex Gram kernel:
use the conjugated amplitude as the single feature coordinate. -/
theorem finiteComplexRelationalKernel_eq_gram {n : ℕ}
    (ψ : Fin n → ℂ) :
    finiteComplexRelationalKernel ψ =
      finiteComplexGramKernel
        (fun i (_ : Fin 1) => star (ψ i)) := by
  funext i j
  simp [finiteComplexRelationalKernel, finiteComplexGramKernel]

/-- The rank-one complex relational kernel is positive semidefinite. -/
theorem finiteComplexRelationalKernel_positive {n : ℕ}
    (ψ : Fin n → ℂ) (c : Fin n → ℂ) :
    0 ≤
      (finiteComplexKernelQuadratic (finiteComplexRelationalKernel ψ) c).re ∧
      (finiteComplexKernelQuadratic (finiteComplexRelationalKernel ψ) c).im = 0 := by
  rw [finiteComplexRelationalKernel_eq_gram]
  exact finiteComplexGramKernel_positive
    (fun i (_ : Fin 1) => star (ψ i)) c

/-- Package the rank-one relational kernel as a finite Hermitian
positive kernel. -/
def finiteComplexRelationalPositiveKernel {n : ℕ}
    (ψ : Fin n → ℂ) : FiniteComplexPositiveKernel n where
  kernel := finiteComplexRelationalKernel ψ
  hermitian := finiteComplexRelationalKernel_hermitian ψ
  positive := finiteComplexRelationalKernel_positive ψ

/-- Finite complex relational Dirichlet energy. -/
def finiteComplexRelationalDirichlet {n : ℕ}
    (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ) : ℝ :=
  (γ / 2) * ∑ i, ∑ j,
    W i j * Complex.normSq (ψ i - ψ j)

/-- Kernel expansion of the finite complex relational Dirichlet energy. -/
def finiteComplexRelationalKernelEnergy {n : ℕ}
    (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ) : ℝ :=
  (γ / 2) * ∑ i, ∑ j,
    W i j *
      (Complex.normSq (ψ i) + Complex.normSq (ψ j) -
        2 * (finiteComplexRelationalKernel ψ i j).re)

/-- The complex squared-difference energy is exactly its diagonal
population minus off-diagonal coherence expression. -/
theorem finiteComplexRelationalDirichlet_eq_kernelEnergy {n : ℕ}
    (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ W ψ =
      finiteComplexRelationalKernelEnergy γ W ψ := by
  unfold finiteComplexRelationalDirichlet
    finiteComplexRelationalKernelEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp [finiteComplexRelationalKernel, Complex.normSq_sub,
    star_mul] <;> ring

/-- Nonnegative edge weights and coupling give nonnegative
finite complex relational Dirichlet energy. -/
theorem finiteComplexRelationalDirichlet_nonneg {n : ℕ}
    (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ)
    (hγ : 0 ≤ γ) (hW : ∀ i j, 0 ≤ W i j) :
    0 ≤ finiteComplexRelationalDirichlet γ W ψ := by
  unfold finiteComplexRelationalDirichlet
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hW i j) (Complex.normSq_nonneg _)

/-- If a finite complex relational Dirichlet energy vanishes and
every pair has strictly positive weight, then the amplitude field
is constant. -/
theorem finiteComplexRelationalDirichlet_eq_zero_iff_constant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 < W i j) :
    finiteComplexRelationalDirichlet γ W ψ = 0 ↔
      ∀ i j, ψ i = ψ j := by
  have hscale : γ / 2 ≠ 0 := by positivity
  constructor
  · intro h i j
    unfold finiteComplexRelationalDirichlet at h
    have hsum :
        (∑ a, ∑ b, W a b * Complex.normSq (ψ a - ψ b)) = 0 := by
      exact (mul_eq_zero.mp h).resolve_left hscale
    have houter :
        ∀ a, (∑ b, W a b * Complex.normSq (ψ a - ψ b)) = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a ha =>
          Finset.sum_nonneg (fun b hb =>
            mul_nonneg (le_of_lt (hW a b))
              (Complex.normSq_nonneg (ψ a - ψ b))))).mp hsum
      intro a
      exact hzero a (Finset.mem_univ a)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b hb =>
        mul_nonneg (le_of_lt (hW i b))
          (Complex.normSq_nonneg (ψ i - ψ b)))).mp (houter i)
    have hterm := hinner j (Finset.mem_univ j)
    have hnorm : Complex.normSq (ψ i - ψ j) = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hW i j))
    have hdiff : ψ i - ψ j = 0 :=
      Complex.normSq_eq_zero.mp hnorm
    exact sub_eq_zero.mp hdiff
  · intro hconst
    unfold finiteComplexRelationalDirichlet
    have hzero : ∀ i j, Complex.normSq (ψ i - ψ j) = 0 := by
      intro i j
      rw [hconst i j]
      simp
    simp [hzero]


/-- For a finite complex relational Dirichlet form with positive
coupling and nonnegative edge weights, zero energy is equivalent
to equality of amplitudes across every edge of strictly positive
weight. Edges of zero weight impose no constraint. -/
theorem finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j) :
    finiteComplexRelationalDirichlet γ W ψ = 0 ↔
      ∀ i j, 0 < W i j → ψ i = ψ j := by
  have hscale : γ / 2 ≠ 0 := by positivity
  constructor
  · intro h i j hij
    unfold finiteComplexRelationalDirichlet at h
    have hsum :
        (∑ a, ∑ b, W a b * Complex.normSq (ψ a - ψ b)) = 0 := by
      exact (mul_eq_zero.mp h).resolve_left hscale
    have houter :
        ∀ a, (∑ b, W a b * Complex.normSq (ψ a - ψ b)) = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a ha =>
          Finset.sum_nonneg (fun b hb =>
            mul_nonneg (hW a b)
              (Complex.normSq_nonneg (ψ a - ψ b))))).mp hsum
      intro a
      exact hzero a (Finset.mem_univ a)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b hb =>
        mul_nonneg (hW i b)
          (Complex.normSq_nonneg (ψ i - ψ b)))).mp (houter i)
    have hterm := hinner j (Finset.mem_univ j)
    have hnorm : Complex.normSq (ψ i - ψ j) = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hij)
    have hdiff : ψ i - ψ j = 0 :=
      Complex.normSq_eq_zero.mp hnorm
    exact sub_eq_zero.mp hdiff
  · intro hedge
    unfold finiteComplexRelationalDirichlet
    have hterm : ∀ i j,
        W i j * Complex.normSq (ψ i - ψ j) = 0 := by
      intro i j
      by_cases hij : 0 < W i j
      · rw [hedge i j hij]
        simp
      · have hzero : W i j = 0 :=
          le_antisymm (le_of_not_gt hij) (hW i j)
        simp [hzero]
    simp [hterm]



/-- On a strongly connected positive-weight support graph, zero
relational Dirichlet energy is equivalent to global constancy of the
complex amplitude field. Connectivity is expressed by reachability
through directed edges whose weights are strictly positive; symmetry
of the weights is not required.

**Assumptions:** finite vertex type, positive coupling, nonnegative
edge weights, and directed reachability between every ordered pair. -/
theorem finiteComplexRelationalDirichlet_eq_zero_iff_connected_constant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j)
    (hconn : ∀ i j,
      Relation.ReflTransGen (fun a b : Fin n => 0 < W a b) i j) :
    finiteComplexRelationalDirichlet γ W ψ = 0 ↔
      ∀ i j, ψ i = ψ j := by
  constructor
  · intro hzero
    have hedge :
        ∀ i j, 0 < W i j → ψ i = ψ j := by
      intro i j hij
      exact
        (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
          γ W ψ hγ hW).mp hzero i j hij
    intro i j
    have hpath := hconn i j
    induction hpath with
    | refl => rfl
    | tail hab hbc ih =>
        exact ih.trans (hedge _ _ hbc)
  · intro hconstant
    apply
      (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
        γ W ψ hγ hW).2
    intro i j hij
    exact hconstant i j


/-- Zero relational Dirichlet energy is equivalent to the
amplitude being constant along every connected component of the
undirected positive-weight support graph. Unlike the global
connectedness characterization, this statement permits multiple
components and imposes no relation between their amplitudes.

**Assumptions:** finite vertex type, positive coupling, nonnegative
directed edge weights. An undirected support edge is present when
either orientation has strictly positive weight; symmetry of the
weight matrix and global connectedness are not assumed. -/
theorem finiteComplexRelationalDirichlet_eq_zero_iff_componentwise_constant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j) :
    finiteComplexRelationalDirichlet γ W ψ = 0 ↔
      ∀ i j,
        Relation.ReflTransGen
          (fun a b : Fin n => 0 < W a b ∨ 0 < W b a) i j →
          ψ i = ψ j := by
  constructor
  · intro hzero i j hpath
    have hedge :
        ∀ a b, 0 < W a b → ψ a = ψ b := by
      intro a b hab
      exact
        (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
          γ W ψ hγ hW).mp hzero a b hab
    induction hpath with
    | refl => rfl
    | tail hab hbc ih =>
        rcases hbc with hforward | hbackward
        · exact ih.trans (hedge _ _ hforward)
        · exact ih.trans (hedge _ _ hbackward).symm
  · intro hcomponent
    apply
      (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
        γ W ψ hγ hW).2
    intro i j hij
    exact hcomponent i j
      (Relation.ReflTransGen.single (Or.inl hij))


/-- A common unit-modulus phase applied to the entire amplitude
field leaves the finite relational Dirichlet energy unchanged. -/
theorem finiteComplexRelationalDirichlet_globalPhase_invariant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ) (θ : ℂ)
    (hθ : Complex.normSq θ = 1) :
    finiteComplexRelationalDirichlet γ W
      (fun i => θ * ψ i) =
    finiteComplexRelationalDirichlet γ W ψ := by
  unfold finiteComplexRelationalDirichlet
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_sub, Complex.normSq_mul, hθ, one_mul]


/-- Multiplying every amplitude by an arbitrary complex scalar scales
the finite relational Dirichlet energy by the squared modulus of that
scalar. This extends unit-phase invariance to contractions, amplifications,
and the zero scalar.

**Assumptions:** a finite complex amplitude field, arbitrary real
coupling and edge-weight data, and an arbitrary complex scalar. No
positivity, symmetry, or normalization assumption is required. -/
theorem finiteComplexRelationalDirichlet_commonScalar_scale
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ) (θ : ℂ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => θ * ψ i) =
      Complex.normSq θ * finiteComplexRelationalDirichlet γ W ψ := by
  unfold finiteComplexRelationalDirichlet
  calc
    (γ / 2) *
        (∑ i, ∑ j, W i j * Complex.normSq (θ * ψ i - θ * ψ j)) =
      (γ / 2) *
        (∑ i, ∑ j,
          W i j * (Complex.normSq θ * Complex.normSq (ψ i - ψ j))) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            rw [← mul_sub, Complex.normSq_mul]
    _ = Complex.normSq θ *
          ((γ / 2) *
            (∑ i, ∑ j, W i j * Complex.normSq (ψ i - ψ j))) := by
              have hsum :
                  (∑ i, ∑ j,
                      W i j * (Complex.normSq θ *
                        Complex.normSq (ψ i - ψ j))) =
                    Complex.normSq θ *
                      ∑ i, ∑ j, W i j * Complex.normSq (ψ i - ψ j) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j hj
                ring
              rw [hsum]
              ring






/-- Adding the same complex offset to every vertex leaves the
finite relational Dirichlet energy unchanged. This is the translation
symmetry of the finite difference energy and requires no sign,
symmetry, or normalization assumptions on the coupling or weights.

**Assumptions:** a finite complex amplitude field, arbitrary real
coupling and edge-weight data, and one common complex offset. -/
theorem finiteComplexRelationalDirichlet_commonTranslation_invariant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ) (z : ℂ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => ψ i + z) =
      finiteComplexRelationalDirichlet γ W ψ := by
  unfold finiteComplexRelationalDirichlet
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ring



/-- The finite complex relational Dirichlet energy is invariant
under vertex-dependent translations that are constant across every
edge carrying a nonzero weight. Thus each connected component of the
nonzero-weight support may be translated independently, even for
signed or directed weights.

**Assumptions:** a finite vertex type, arbitrary real coupling and
directed edge weights, a complex amplitude field, and a complex
vertex-offset field whose endpoint values agree whenever the
corresponding edge weight is nonzero. -/
theorem finiteComplexRelationalDirichlet_supportTranslation_invariant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ z : Fin n → ℂ)
    (hz : ∀ i j, W i j ≠ 0 → z i = z j) :
    finiteComplexRelationalDirichlet γ W
        (fun i => ψ i + z i) =
      finiteComplexRelationalDirichlet γ W ψ := by
  unfold finiteComplexRelationalDirichlet
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hW : W i j = 0
  · simp [hW]
  · rw [show (ψ i + z i) - (ψ j + z j) = ψ i - ψ j by
      rw [hz i j hW]
      ring]


/-- Under strictly positive coupling and nonnegative directed weights,
invariance of the Dirichlet energy under adding a fixed vertex-offset
field for every amplitude field is equivalent to that offset being
constant across every edge of nonzero weight. The converse is the
support-translation symmetry; the forward direction follows by testing
the zero field and using positivity to rule out cancellation.

**Assumptions:** a finite vertex type, positive real coupling,
nonnegative real directed edge weights, and a complex vertex-offset
field. No symmetry or connectivity assumption is required. -/
theorem finiteComplexRelationalDirichlet_translation_invariant_forall_iff
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (z : Fin n → ℂ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j) :
    (∀ ψ : Fin n → ℂ,
      finiteComplexRelationalDirichlet γ W
        (fun i => ψ i + z i) =
      finiteComplexRelationalDirichlet γ W ψ) ↔
    ∀ i j, W i j ≠ 0 → z i = z j := by
  constructor
  · intro hinv i j hij
    have hzero :
        finiteComplexRelationalDirichlet γ W z = 0 := by
      simpa [finiteComplexRelationalDirichlet] using
        hinv (fun _ => 0)
    exact
      (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
        γ W z hγ hW).mp hzero i j (lt_of_le_of_ne (hW i j) (Ne.symm hij))
  · intro hedge ψ
    exact finiteComplexRelationalDirichlet_supportTranslation_invariant
      γ W ψ z hedge


/-- A common complex affine transformation of the amplitude field
scales its finite relational Dirichlet energy by the squared modulus
of the linear coefficient. The common offset cancels from every edge
difference, while the scalar controls the energy scale.

**Assumptions:** a finite complex amplitude field, arbitrary real
coupling and edge-weight data, and arbitrary complex affine
coefficients. No positivity, symmetry, or normalization condition
is required. -/
theorem finiteComplexRelationalDirichlet_affine_covariant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ) (θ z : ℂ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => θ * ψ i + z) =
      Complex.normSq θ * finiteComplexRelationalDirichlet γ W ψ := by
  calc
    finiteComplexRelationalDirichlet γ W
        (fun i => θ * ψ i + z) =
      finiteComplexRelationalDirichlet γ W
        (fun i => θ * ψ i) :=
      finiteComplexRelationalDirichlet_commonTranslation_invariant
        γ W (fun i => θ * ψ i) z
    _ = Complex.normSq θ * finiteComplexRelationalDirichlet γ W ψ :=
      finiteComplexRelationalDirichlet_commonScalar_scale
        γ W ψ θ


/-- Zero relational Dirichlet energy is characterized by constancy
on each connected component of the undirected support graph, even
when the edge weights are not symmetric. An undirected support edge
exists when either orientation has strictly positive weight.

**Assumptions:** finite vertex type, positive coupling, nonnegative
directed edge weights, and undirected connectivity of the support
graph. No symmetry of the weight matrix is assumed. -/
theorem finiteComplexRelationalDirichlet_eq_zero_iff_undirected_connected_constant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ) (ψ : Fin n → ℂ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j)
    (hconn : ∀ i j,
      Relation.ReflTransGen
        (fun a b : Fin n => 0 < W a b ∨ 0 < W b a) i j) :
    finiteComplexRelationalDirichlet γ W ψ = 0 ↔
      ∀ i j, ψ i = ψ j := by
  constructor
  · intro hzero
    have hedge :
        ∀ i j, 0 < W i j → ψ i = ψ j := by
      intro i j hij
      exact
        (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
          γ W ψ hγ hW).mp hzero i j hij
    intro i j
    have hpath := hconn i j
    induction hpath with
    | refl => rfl
    | tail hab hbc ih =>
        rcases hbc with hforward | hbackward
        · exact ih.trans (hedge _ _ hforward)
        · exact ih.trans (hedge _ _ hbackward).symm
  · intro hconstant
    apply
      (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
        γ W ψ hγ hW).2
    intro i j hij
    exact hconstant i j


/-- Adding an antisymmetric real perturbation to the directed edge
weights leaves the finite complex relational Dirichlet energy unchanged.
Thus the energy depends only on the symmetric part of the weight matrix,
even before replacing the weights by their explicit symmetrization.

**Assumptions:** a finite vertex type, arbitrary complex amplitudes,
arbitrary real coupling and directed weights, and an antisymmetric
real perturbation. No positivity or symmetry of the original weights
is required. -/
theorem finiteComplexRelationalDirichlet_antisymmetricWeight_perturbation_invariant
    {n : ℕ} (γ : ℝ) (W A : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ)
    (hA : ∀ i j, A j i = -A i j) :
    finiteComplexRelationalDirichlet γ
        (fun i j => W i j + A i j) ψ =
      finiteComplexRelationalDirichlet γ W ψ := by
  have hantisym :
      ∑ i, ∑ j, A i j * Complex.normSq (ψ i - ψ j) = 0 := by
    have hswap :
        (∑ i, ∑ j, A i j * Complex.normSq (ψ i - ψ j)) =
          ∑ i, ∑ j, A j i * Complex.normSq (ψ j - ψ i) := by
      rw [Finset.sum_comm]
    have hneg :
        (∑ i, ∑ j, A j i * Complex.normSq (ψ j - ψ i)) =
          - ∑ i, ∑ j, A i j * Complex.normSq (ψ i - ψ j) := by
      calc
        (∑ i, ∑ j, A j i * Complex.normSq (ψ j - ψ i)) =
            ∑ i, ∑ j, -(A i j * Complex.normSq (ψ i - ψ j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              rw [hA j i]
              rw [show ψ j - ψ i = -(ψ i - ψ j) by ring,
                Complex.normSq_neg]
              ring
        _ = - ∑ i, ∑ j, A i j * Complex.normSq (ψ i - ψ j) := by
              simp only [Finset.sum_neg_distrib]
    rw [hswap] at hneg
    linarith
  unfold finiteComplexRelationalDirichlet
  simp only [add_mul, Finset.sum_add_distrib]
  rw [hantisym]
  ring

/-- The finite complex relational Dirichlet energy is exactly the
energy computed from the symmetric part of an arbitrary directed
real weight matrix. This gives an explicit undirected representative
of the energy and shows that no information in the antisymmetric
weight component affects it.

**Assumptions:** a finite vertex type, arbitrary complex amplitudes,
an arbitrary real coupling, and arbitrary directed real edge weights.
No positivity, symmetry, or connectivity assumption is required. -/
theorem finiteComplexRelationalDirichlet_eq_symmetrized_weights
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ
        (fun i j => (W i j + W j i) / 2) ψ =
      finiteComplexRelationalDirichlet γ W ψ := by
  let A : Fin n → Fin n → ℝ :=
    fun i j => (W j i - W i j) / 2
  have hA : ∀ i j, A j i = -A i j := by
    intro i j
    dsimp [A]
    ring
  have h := finiteComplexRelationalDirichlet_antisymmetricWeight_perturbation_invariant
    γ W A ψ hA
  have hweights :
      (fun i j => W i j + A i j) =
        (fun i j => (W i j + W j i) / 2) := by
    funext i j
    dsimp [A]
    ring
  rw [hweights] at h
  exact h

/-- Constant unit amplitude on a two-point direction set. -/
def twoPointUnitAmplitude : Fin 2 → ℂ := fun _ => 1

/-- A phase-alternating unit amplitude on a two-point direction set. -/
def twoPointPhaseAlternatingAmplitude : Fin 2 → ℂ :=
  fun i => if i = 0 then 1 else -1

/-- Complete unit coupling on the two-point direction set. -/
def twoPointCompleteUnitWeight : Fin 2 → Fin 2 → ℝ :=
  fun _ _ => 1

/-- The constant and phase-alternating fields have identical
pointwise directional intensities. -/
theorem twoPoint_phaseFields_same_intensity :
    ∀ i : Fin 2,
      Complex.normSq (twoPointUnitAmplitude i) =
        Complex.normSq (twoPointPhaseAlternatingAmplitude i) := by
  intro i
  fin_cases i <;>
    norm_num [twoPointUnitAmplitude,
      twoPointPhaseAlternatingAmplitude]

/-- The constant unit field has zero relational Dirichlet energy. -/
theorem twoPoint_constantAmplitude_zero_energy :
    finiteComplexRelationalDirichlet 1
      twoPointCompleteUnitWeight twoPointUnitAmplitude = 0 := by
  norm_num [finiteComplexRelationalDirichlet,
    twoPointCompleteUnitWeight, twoPointUnitAmplitude]

/-- Despite identical pointwise intensities, the phase-alternating
field has strictly positive relational Dirichlet energy. -/
theorem twoPoint_phaseAlternating_positive_energy :
    0 < finiteComplexRelationalDirichlet 1
      twoPointCompleteUnitWeight
      twoPointPhaseAlternatingAmplitude := by
  norm_num [finiteComplexRelationalDirichlet,
    twoPointCompleteUnitWeight, twoPointPhaseAlternatingAmplitude]

/-- Finite counterexample to determining relational dissipation
from diagonal intensities alone. -/
theorem equal_intensity_different_relational_dissipation :
    (∀ i : Fin 2,
      Complex.normSq (twoPointUnitAmplitude i) =
        Complex.normSq (twoPointPhaseAlternatingAmplitude i)) ∧
    finiteComplexRelationalDirichlet 1
      twoPointCompleteUnitWeight twoPointUnitAmplitude = 0 ∧
    0 < finiteComplexRelationalDirichlet 1
      twoPointCompleteUnitWeight
      twoPointPhaseAlternatingAmplitude := by
  exact ⟨twoPoint_phaseFields_same_intensity,
    twoPoint_constantAmplitude_zero_energy,
    twoPoint_phaseAlternating_positive_energy⟩

end

/-- The complex finite relational Dirichlet energy satisfies the
parallelogram identity for arbitrary pairs of amplitude fields.
The identity is valid for signed, directed edge weights and any real
coupling coefficient; positivity, symmetry, and connectivity are
not required.

**Assumptions:** a finite vertex type, two complex-valued fields,
arbitrary real directed edge weights, and an arbitrary real coupling. -/
theorem finiteComplexRelationalDirichlet_parallelogram_identity
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ W (fun i => ψ i + φ i) +
      finiteComplexRelationalDirichlet γ W (fun i => ψ i - φ i) =
    2 * finiteComplexRelationalDirichlet γ W ψ +
      2 * finiteComplexRelationalDirichlet γ W φ := by
  have hpoint (z w : ℂ) :
      Complex.normSq (z + w) + Complex.normSq (z - w) =
        2 * Complex.normSq z + 2 * Complex.normSq w := by
    simp [Complex.normSq]
    ring
  unfold finiteComplexRelationalDirichlet
  calc
    (γ / 2) * ∑ i, ∑ j,
        W i j * Complex.normSq ((ψ i + φ i) - (ψ j + φ j)) +
      (γ / 2) * ∑ i, ∑ j,
        W i j * Complex.normSq ((ψ i - φ i) - (ψ j - φ j)) =
      (γ / 2) * ∑ i, ∑ j,
        (W i j * Complex.normSq ((ψ i - ψ j) + (φ i - φ j)) +
          W i j * Complex.normSq ((ψ i - ψ j) - (φ i - φ j))) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        congr 1 <;> congr 1 <;> ring
    _ = (γ / 2) * ∑ i, ∑ j,
          (2 * (W i j * Complex.normSq (ψ i - ψ j)) +
            2 * (W i j * Complex.normSq (φ i - φ j))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          linear_combination
            (W i j) * hpoint (ψ i - ψ j) (φ i - φ j)
    _ = (γ / 2) *
          ((∑ i, ∑ j, 2 * (W i j * Complex.normSq (ψ i - ψ j))) +
            ∑ i, ∑ j, 2 * (W i j * Complex.normSq (φ i - φ j))) := by
          congr 1
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_add_distrib
    _ = 2 * ((γ / 2) * ∑ i, ∑ j,
            W i j * Complex.normSq (ψ i - ψ j)) +
          2 * ((γ / 2) * ∑ i, ∑ j,
            W i j * Complex.normSq (φ i - φ j)) := by
          have h1 :
              (∑ i, ∑ j, 2 * (W i j * Complex.normSq (ψ i - ψ j))) =
                2 * ∑ i, ∑ j, W i j * Complex.normSq (ψ i - ψ j) := by
            simp only [Finset.mul_sum]
          have h2 :
              (∑ i, ∑ j, 2 * (W i j * Complex.normSq (φ i - φ j))) =
                2 * ∑ i, ∑ j, W i j * Complex.normSq (φ i - φ j) := by
            simp only [Finset.mul_sum]
          rw [h1, h2]
          ring


/-- Complex conjugation of every amplitude leaves the finite
relational Dirichlet energy unchanged. This holds for arbitrary real
coupling and directed edge weights, including signed and asymmetric
weights.

**Assumptions:** a finite vertex type, a complex amplitude field,
arbitrary real coupling, and arbitrary real directed edge weights. -/
theorem finiteComplexRelationalDirichlet_conjugation_invariant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => star (ψ i)) =
      finiteComplexRelationalDirichlet γ W ψ := by
  unfold finiteComplexRelationalDirichlet
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [show star (ψ i) - star (ψ j) = star (ψ i - ψ j) by
    simp [star_sub]]
  exact Complex.normSq_conj _


/-- The finite complex relational Dirichlet energy of a sum splits
into the two individual energies and an explicit real interference
cross term. No symmetry, sign, or connectivity assumption on the
directed edge weights is needed.

**Assumptions:** a finite vertex type, two complex amplitude fields,
arbitrary real directed edge weights, and an arbitrary real coupling. -/
theorem finiteComplexRelationalDirichlet_cross_term_expansion
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => ψ i + φ i) =
      (γ / 2) * ∑ i, ∑ j,
        W i j *
          (Complex.normSq (ψ i - ψ j) +
            Complex.normSq (φ i - φ j) +
            2 * ((ψ i - ψ j) * star (φ i - φ j)).re) := by
  unfold finiteComplexRelationalDirichlet
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (ψ i + φ i) - (ψ j + φ j) =
      (ψ i - ψ j) + (φ i - φ j) by ring]
  rw [Complex.normSq_add]
  simp only [Complex.star_def]


/-- Real polarization recovers the weighted interference pairing
from the difference between the energies of a sum and a difference.
This gives an exact bilinear observable even for signed asymmetric
directed weights.

**Assumptions:** a finite vertex type, two complex amplitude fields,
arbitrary real coupling, and arbitrary real directed edge weights. -/
theorem finiteComplexRelationalDirichlet_real_polarization_identity
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ W (fun i => ψ i + φ i) -
      finiteComplexRelationalDirichlet γ W (fun i => ψ i - φ i) =
    2 * γ * ∑ i, ∑ j, W i j *
      ((ψ i - ψ j) * star (φ i - φ j)).re := by
  have hplus :=
    finiteComplexRelationalDirichlet_cross_term_expansion γ W ψ φ
  have hminus :=
    finiteComplexRelationalDirichlet_cross_term_expansion
      γ W ψ (fun i => -φ i)
  have hminus' :
      finiteComplexRelationalDirichlet γ W (fun i => ψ i - φ i) =
        (γ / 2) * ∑ i, ∑ j,
          W i j *
            (Complex.normSq (ψ i - ψ j) +
              Complex.normSq (φ i - φ j) -
              2 * ((ψ i - ψ j) * star (φ i - φ j)).re) := by
    have hfun : (fun i => ψ i - φ i) = (fun i => ψ i + -φ i) :=
      funext fun i => by ring
    rw [hfun, hminus]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hneg : (-φ i - -φ j) = -(φ i - φ j) := by ring
    rw [hneg, Complex.normSq_neg, star_neg]
    simp only [mul_neg, Complex.neg_re]
    ring
  rw [hplus, hminus', ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring


/-- Reversing every directed edge weight leaves the finite complex
relational Dirichlet energy unchanged. Thus the energy depends only
on the symmetric part of an arbitrary signed directed weight matrix;
its antisymmetric part contributes zero.

**Assumptions:** a finite vertex type, an arbitrary complex amplitude
field, arbitrary real coupling, and arbitrary real directed edge
weights. No positivity or symmetry assumption is required. -/
theorem finiteComplexRelationalDirichlet_transpose_invariant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ (fun i j => W j i) ψ =
      finiteComplexRelationalDirichlet γ W ψ := by
  unfold finiteComplexRelationalDirichlet
  congr 1
  calc
    (∑ i, ∑ j,
        W j i * Complex.normSq (ψ i - ψ j)) =
      ∑ j, ∑ i,
        W j i * Complex.normSq (ψ i - ψ j) := by
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ j,
        W i j * Complex.normSq (ψ i - ψ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          congr 1
          have hneg : ψ j - ψ i = -(ψ i - ψ j) := by ring
          rw [hneg, Complex.normSq_neg]


/-- Additivity of the finite complex relational Dirichlet energy
under superposition is equivalent to vanishing of the weighted real
interference cross term. This is an exact orthogonality criterion,
not merely an estimate.

**Assumptions:** a finite vertex type, two complex amplitude fields,
arbitrary real directed edge weights, and a nonzero real coupling.
No positivity, symmetry, or connectivity condition is required. -/
theorem finiteComplexRelationalDirichlet_additive_orthogonality_iff_zero_cross_term
    {n : ℕ} (γ : ℝ) (hγ : γ ≠ 0)
    (W : Fin n → Fin n → ℝ) (ψ φ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => ψ i + φ i) =
      finiteComplexRelationalDirichlet γ W ψ +
        finiteComplexRelationalDirichlet γ W φ ↔
      ∑ i, ∑ j,
        W i j *
          (2 * ((ψ i - ψ j) * star (φ i - φ j)).re) = 0 := by
  have hdecomp :
      finiteComplexRelationalDirichlet γ W
          (fun i => ψ i + φ i) =
        finiteComplexRelationalDirichlet γ W ψ +
          finiteComplexRelationalDirichlet γ W φ +
          (γ / 2) * ∑ i, ∑ j,
            W i j *
              (2 * ((ψ i - ψ j) * star (φ i - φ j)).re) := by
    rw [finiteComplexRelationalDirichlet_cross_term_expansion]
    unfold finiteComplexRelationalDirichlet
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hdecomp]
  constructor
  · intro h
    have hzero :
        (γ / 2) * ∑ i, ∑ j,
          W i j *
            (2 * ((ψ i - ψ j) * star (φ i - φ j)).re) = 0 := by
      linarith
    exact (mul_eq_zero.mp hzero).resolve_left
      (div_ne_zero hγ (by norm_num))
  · intro hzero
    simp only [hzero, mul_zero, add_zero]


/-- Independent unit phases may be applied on distinct connected
components of the nonzero-weight support without changing the
finite complex relational Dirichlet energy. The phase field must
have unit modulus at every vertex and agree across every edge with
nonzero weight; no positivity, symmetry, or connectivity assumption
on the directed weights is needed.

**Assumptions:** a finite vertex type, arbitrary real coupling and
directed edge weights, a complex amplitude field, and a vertexwise
unit-modulus phase field constant across each nonzero-weight edge. -/
theorem finiteComplexRelationalDirichlet_componentwisePhase_invariant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ θ : Fin n → ℂ)
    (hθ : ∀ i, Complex.normSq (θ i) = 1)
    (hedge : ∀ i j, W i j ≠ 0 → θ i = θ j) :
    finiteComplexRelationalDirichlet γ W
        (fun i => θ i * ψ i) =
      finiteComplexRelationalDirichlet γ W ψ := by
  unfold finiteComplexRelationalDirichlet
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hW : W i j = 0
  · simp [hW]
  · rw [show θ i * ψ i - θ j * ψ j =
      θ i * (ψ i - ψ j) by
        rw [hedge i j hW]
        ring]
    rw [Complex.normSq_mul, hθ i, one_mul]


/-- A vertexwise complex multiplier preserves every supported edge
difference norm, for all endpoint amplitudes, exactly when it is a
unit phase that is constant across each supported directed edge.
This is a rigidity criterion for local phase transformations: the
edgewise isometry property itself forces both unit modulus and phase
agreement, rather than merely assuming them as sufficient conditions.

**Assumptions:** a finite vertex type, arbitrary real directed edge
weights, and a complex multiplier at each vertex. The condition is
imposed only on edges with nonzero weight; no positivity, symmetry,
or connectivity assumption is required. -/
theorem finiteComplexRelationalDirichlet_edgewisePhase_isometry_iff
    {n : ℕ} (W : Fin n → Fin n → ℝ) (θ : Fin n → ℂ) :
    (∀ i j, W i j ≠ 0 →
      ∀ z w : ℂ,
        Complex.normSq (θ i * z - θ j * w) =
          Complex.normSq (z - w)) ↔
      ∀ i j, W i j ≠ 0 →
        Complex.normSq (θ i) = 1 ∧ θ i = θ j := by
  constructor
  · intro h i j hij
    have hedge := h i j hij
    have hi : Complex.normSq (θ i) = 1 := by
      simpa using hedge 1 0
    have hj : Complex.normSq (θ j) = 1 := by
      simpa [Complex.normSq_neg] using hedge 0 1
    have hdiff : Complex.normSq (θ i - θ j) = 0 := by
      simpa using hedge 1 1
    have heq : θ i = θ j := by
      have hz : θ i - θ j = 0 :=
        Complex.normSq_eq_zero.mp hdiff
      exact sub_eq_zero.mp hz
    exact ⟨hi, heq⟩
  · intro h i j hij z w
    rcases h i j hij with ⟨hunit, hphase⟩
    rw [← hphase]
    rw [show θ i * z - θ i * w = θ i * (z - w) by ring]
    rw [Complex.normSq_mul, hunit, one_mul]


/-- The imaginary part of the weighted complex interference pairing is
recovered by comparing the Dirichlet energies of the superpositions
with opposite quarter-turns of the second amplitude field. Together
with real polarization, this recovers the full complex edge pairing.

**Assumptions:** a finite vertex type, two complex amplitude fields,
arbitrary real directed edge weights, and arbitrary real coupling.
No positivity, symmetry, or connectivity assumption is required. -/
theorem finiteComplexRelationalDirichlet_imaginary_polarization_identity
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => ψ i + Complex.I * φ i) -
      finiteComplexRelationalDirichlet γ W
        (fun i => ψ i - Complex.I * φ i) =
      2 * γ * ∑ i, ∑ j, W i j *
        ((ψ i - ψ j) * star (φ i - φ j)).im := by
  have hreal :=
    finiteComplexRelationalDirichlet_real_polarization_identity
      γ W ψ (fun i => Complex.I * φ i)
  have hpoint (z w : ℂ) :
      (z * star (Complex.I * w)).re = (z * star w).im := by
    simp [star_mul, Complex.mul_re, Complex.mul_im]
    ring
  calc
    finiteComplexRelationalDirichlet γ W
        (fun i => ψ i + Complex.I * φ i) -
      finiteComplexRelationalDirichlet γ W
        (fun i => ψ i - Complex.I * φ i) =
      2 * γ * ∑ i, ∑ j, W i j *
        ((ψ i - ψ j) * star
          (Complex.I * φ i - Complex.I * φ j)).re := by
            simpa [mul_sub] using hreal
    _ = 2 * γ * ∑ i, ∑ j, W i j *
          ((ψ i - ψ j) * star (φ i - φ j)).im := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            rw [show Complex.I * φ i - Complex.I * φ j =
              Complex.I * (φ i - φ j) by ring]
            rw [hpoint (ψ i - ψ j) (φ i - φ j)]


/-- The complex relational Dirichlet energy of an arbitrary complex
linear combination of two amplitude fields has an exact quadratic
expansion. The diagonal terms are weighted by the squared moduli of
the two coefficients, while the mixed term is the real part of the
corresponding coefficient-weighted interference pairing.

**Assumptions:** a finite vertex type, arbitrary complex amplitude
fields and coefficients, arbitrary real directed edge weights, and
an arbitrary real coupling. No positivity, symmetry, or connectivity
assumption is imposed. -/
theorem finiteComplexRelationalDirichlet_complexTwoProfile_quadratic_expansion
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) (α β : ℂ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => α * ψ i + β * φ i) =
      (γ / 2) * ∑ i, ∑ j,
        W i j *
          (Complex.normSq α * Complex.normSq (ψ i - ψ j) +
            Complex.normSq β * Complex.normSq (φ i - φ j) +
            2 * ((α * (ψ i - ψ j)) *
              star (β * (φ i - φ j))).re) := by
  have hcross :=
    finiteComplexRelationalDirichlet_cross_term_expansion
      γ W (fun i => α * ψ i) (fun i => β * φ i)
  simpa only [← mul_sub, Complex.normSq_mul] using hcross



/-- The finite complex relational Dirichlet energy splits exactly
into the sum of the real-part and imaginary-part Dirichlet energies.
This identifies the complex quadratic energy with two independent
real quadratic energies, even for signed asymmetric directed weights.

**Assumptions:** a finite vertex type, an arbitrary complex amplitude
field, arbitrary real directed edge weights, and arbitrary real
coupling. No positivity, symmetry, connectivity, or normalization
assumption is imposed. -/
theorem finiteComplexRelationalDirichlet_real_imag_decomposition
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin n → ℂ) :
    finiteComplexRelationalDirichlet γ W ψ =
      (γ / 2) *
        ((∑ i, ∑ j, W i j * ((ψ i).re - (ψ j).re) ^ 2) +
          (∑ i, ∑ j, W i j * ((ψ i).im - (ψ j).im) ^ 2)) := by
  have hnorm (z : ℂ) :
      Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq]
    ring
  have hsum :
      (∑ i, ∑ j,
        W i j * Complex.normSq (ψ i - ψ j)) =
      (∑ i, ∑ j,
        W i j * ((ψ i).re - (ψ j).re) ^ 2) +
      (∑ i, ∑ j,
        W i j * ((ψ i).im - (ψ j).im) ^ 2) := by
    calc
      (∑ i, ∑ j,
          W i j * Complex.normSq (ψ i - ψ j)) =
        ∑ i, ∑ j,
          (W i j * ((ψ i).re - (ψ j).re) ^ 2 +
            W i j * ((ψ i).im - (ψ j).im) ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              rw [hnorm]
              simp only [Complex.sub_re, Complex.sub_im]
              ring
      _ = (∑ i, ∑ j,
            W i j * ((ψ i).re - (ψ j).re) ^ 2) +
          (∑ i, ∑ j,
            W i j * ((ψ i).im - (ψ j).im) ^ 2) := by
              simp only [Finset.sum_add_distrib]
  unfold finiteComplexRelationalDirichlet
  rw [hsum]



/-- The two real polarization measurements jointly reconstruct the
full complex weighted interference pairing. The sum/difference
experiments with the original and quarter-turned second profile
recover, respectively, its real and imaginary parts, so no phase
component of the finite edge pairing is lost.

**Assumptions:** a finite vertex type, two arbitrary complex amplitude
fields, arbitrary real directed edge weights, and arbitrary real
coupling. No positivity, symmetry, connectivity, or normalization
assumption is required. -/
theorem finiteComplexRelationalDirichlet_complex_polarization_identity
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) :
    ((finiteComplexRelationalDirichlet γ W
          (fun i => ψ i + φ i) -
        finiteComplexRelationalDirichlet γ W
          (fun i => ψ i - φ i) : ℝ) : ℂ) +
      Complex.I *
        ((finiteComplexRelationalDirichlet γ W
            (fun i => ψ i + Complex.I * φ i) -
          finiteComplexRelationalDirichlet γ W
            (fun i => ψ i - Complex.I * φ i) : ℝ) : ℂ) =
      (2 * γ : ℂ) *
        ∑ i, ∑ j, (W i j : ℂ) *
          ((ψ i - ψ j) * star (φ i - φ j)) := by
  rw [finiteComplexRelationalDirichlet_real_polarization_identity,
    finiteComplexRelationalDirichlet_imaginary_polarization_identity]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Finset.mul_sum] <;>
    ring


/-- Exact energy identity for an affine mixture of two complex
amplitude profiles. The mixed profile's Dirichlet energy equals the
affine average of the two endpoint energies minus the variance term
of their difference. This gives an exact finite interpolation law,
including signed directed edge weights.

**Assumptions:** a finite vertex type, arbitrary real coupling,
arbitrary real directed edge weights, two arbitrary complex amplitude
profiles, and an arbitrary real mixing coefficient. No positivity,
symmetry, connectivity, or normalization assumption is imposed. -/
theorem finiteComplexRelationalDirichlet_affine_mixture_identity
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) (t : ℝ) :
    finiteComplexRelationalDirichlet γ W
        (fun i => (t : ℂ) * ψ i + ((1 - t : ℝ) : ℂ) * φ i) =
      t * finiteComplexRelationalDirichlet γ W ψ +
        (1 - t) * finiteComplexRelationalDirichlet γ W φ -
          (t * (1 - t)) *
            finiteComplexRelationalDirichlet γ W
              (fun i => ψ i - φ i) := by
  have hpoint (a b : ℂ) :
      Complex.normSq ((t : ℂ) * a + ((1 - t : ℝ) : ℂ) * b) =
        t * Complex.normSq a +
          (1 - t) * Complex.normSq b -
            (t * (1 - t)) * Complex.normSq (a - b) := by
    simp [Complex.normSq, Complex.add_re, Complex.add_im]
    ring
  unfold finiteComplexRelationalDirichlet
  dsimp only
  have hterm : ∀ i j : Fin n,
      W i j * Complex.normSq
          ((t : ℂ) * ψ i + ((1 - t : ℝ) : ℂ) * φ i -
            ((t : ℂ) * ψ j + ((1 - t : ℝ) : ℂ) * φ j)) =
        t * (W i j * Complex.normSq (ψ i - ψ j)) +
          (1 - t) * (W i j * Complex.normSq (φ i - φ j)) -
            (t * (1 - t)) *
              (W i j * Complex.normSq ((ψ i - φ i) - (ψ j - φ j))) := by
    intro i j
    rw [show (t : ℂ) * ψ i + ((1 - t : ℝ) : ℂ) * φ i -
          ((t : ℂ) * ψ j + ((1 - t : ℝ) : ℂ) * φ j) =
        (t : ℂ) * (ψ i - ψ j) +
          ((1 - t : ℝ) : ℂ) * (φ i - φ j) by ring]
    rw [hpoint]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]
  simp_rw [← Finset.mul_sum]
  ring


/-- Strict convexity of the finite complex relational Dirichlet
energy along an interior affine mixture is characterized exactly by
a positively weighted edge on which the profile difference changes.
This permits arbitrary sparse directed support; symmetry and
connectivity are not required.

**Assumptions:** a finite complex amplitude space, positive real
coupling, nonnegative directed edge weights, two complex profiles,
and a mixing coefficient strictly between zero and one. -/
theorem finiteComplexRelationalDirichlet_affine_mixture_strict_iff_positive_edge_difference
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) (t : ℝ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    finiteComplexRelationalDirichlet γ W
        (fun i => (t : ℂ) * ψ i + ((1 - t : ℝ) : ℂ) * φ i) <
      t * finiteComplexRelationalDirichlet γ W ψ +
        (1 - t) * finiteComplexRelationalDirichlet γ W φ ↔
      ∃ i j, 0 < W i j ∧
        ψ i - φ i ≠ ψ j - φ j := by
  have hdiff_nonneg :=
    finiteComplexRelationalDirichlet_nonneg γ W
      (fun i => ψ i - φ i) (le_of_lt hγ) hW
  have htpos : 0 < t * (1 - t) :=
    mul_pos ht₀ (by linarith)
  have hidentity :=
    finiteComplexRelationalDirichlet_affine_mixture_identity
      γ W ψ φ t
  constructor
  · intro hstrict
    have hdiff_ne :
        finiteComplexRelationalDirichlet γ W
          (fun i => ψ i - φ i) ≠ 0 := by
      intro hzero
      rw [hzero] at hidentity
      linarith
    by_contra hnone
    push_neg at hnone
    have hedge : ∀ i j, 0 < W i j →
        ψ i - φ i = ψ j - φ j := by
      intro i j hij
      exact hnone i j hij
    have hzero :=
      (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
        γ W (fun i => ψ i - φ i) hγ hW).2 hedge
    exact hdiff_ne hzero
  · rintro ⟨i, j, hwij, hneq⟩
    have hdiff_ne :
        finiteComplexRelationalDirichlet γ W
          (fun k => ψ k - φ k) ≠ 0 := by
      intro hzero
      have hagree :=
        (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
          γ W (fun k => ψ k - φ k) hγ hW).mp hzero
      exact hneq (hagree i j hwij)
    have hdiff_pos :
        0 < finiteComplexRelationalDirichlet γ W
          (fun k => ψ k - φ k) :=
      lt_of_le_of_ne hdiff_nonneg (Ne.symm hdiff_ne)
    nlinarith



/-- Equality in the finite complex Dirichlet affine-mixture
convexity bound holds exactly when the profile difference is constant
along every positively weighted directed edge. This is the equality
counterpart of the strict convexity criterion and allows sparse,
asymmetric directed support.

**Assumptions:** a finite complex amplitude space, strictly positive
real coupling, nonnegative directed edge weights, two complex profiles,
and a mixing coefficient strictly between zero and one. No symmetry
or connectivity assumption is imposed. -/
theorem finiteComplexRelationalDirichlet_affine_mixture_eq_iff_positive_edge_difference_constant
    {n : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ φ : Fin n → ℂ) (t : ℝ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    finiteComplexRelationalDirichlet γ W
        (fun i => (t : ℂ) * ψ i + ((1 - t : ℝ) : ℂ) * φ i) =
      t * finiteComplexRelationalDirichlet γ W ψ +
        (1 - t) * finiteComplexRelationalDirichlet γ W φ ↔
      ∀ i j, 0 < W i j → ψ i - φ i = ψ j - φ j := by
  have hidentity :=
    finiteComplexRelationalDirichlet_affine_mixture_identity
      γ W ψ φ t
  have htpos : 0 < t * (1 - t) :=
    mul_pos ht₀ (by linarith)
  constructor
  · intro heq
    have hzero :
        finiteComplexRelationalDirichlet γ W
          (fun i => ψ i - φ i) = 0 := by
      nlinarith [hidentity]
    exact
      (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
        γ W (fun i => ψ i - φ i) hγ hW).mp hzero
  · intro hedge
    have hzero :
        finiteComplexRelationalDirichlet γ W
          (fun i => ψ i - φ i) = 0 :=
      (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
        γ W (fun i => ψ i - φ i) hγ hW).mpr hedge
    rw [hidentity, hzero]
    ring


/-- The weighted mean energy of a finite ensemble of complex amplitude
fields splits exactly into the energy of its weighted barycenter and
the weighted energy of the centered deviations. This is the
Dirichlet-form variance decomposition: it quantifies the relational
energy carried by ensemble disagreement, not merely the energy of the
mean field.

**Assumptions:** a finite vertex set and finite ensemble, arbitrary
real directed edge weights, arbitrary real coupling, arbitrary real
ensemble coefficients, and nonzero total ensemble mass. No positivity,
symmetry, connectivity, or normalization of the weights is required. -/
theorem finiteComplexRelationalDirichlet_weighted_ensemble_variance_decomposition
    {n k : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin k → Fin n → ℂ) (β : Fin k → ℝ)
    (hmass : (∑ a, β a) ≠ 0) :
    (∑ a, β a * finiteComplexRelationalDirichlet γ W (ψ a)) =
      (∑ a, β a) *
          finiteComplexRelationalDirichlet γ W
            (fun i => (∑ a, β a * ψ a i) / (∑ a, β a)) +
        ∑ a, β a *
          finiteComplexRelationalDirichlet γ W
            (fun i => ψ a i -
              (∑ b, β b * ψ b i) / (∑ b, β b)) := by
  classical
  let mass : ℝ := ∑ a, β a
  let mean : Fin n → ℂ := fun i =>
    (∑ a, β a * ψ a i) / mass
  have hcenter (i : Fin n) :
      (∑ a, β a * (ψ a i - mean i)) = 0 := by
    calc
      (∑ a, β a * (ψ a i - mean i)) =
          (∑ a, β a * ψ a i) - mass * mean i := by
            simp only [mul_sub, Finset.sum_sub_distrib]
            congr 1
            rw [← Finset.sum_mul]
            rw [show (∑ a, (β a : ℂ)) = (mass : ℂ) by
              dsimp [mass]
              push_cast
              rfl]
      _ = 0 := by
        have hmassC : (∑ a, (β a : ℂ)) ≠ 0 := by
          push_cast
          exact_mod_cast hmass
        dsimp [mean, mass]
        field_simp [hmassC]
  have hcenterDiff (i j : Fin n) :
      (∑ a, β a *
        ((ψ a i - ψ a j) - (mean i - mean j))) = 0 := by
    calc
      (∑ a, β a *
          ((ψ a i - ψ a j) - (mean i - mean j))) =
        (∑ a, β a * (ψ a i - mean i)) -
          ∑ a, β a * (ψ a j - mean j) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = 0 := by rw [hcenter i, hcenter j]; ring
  have hedge (i j : Fin n) :
      (∑ a, β a * Complex.normSq (ψ a i - ψ a j)) =
        mass * Complex.normSq (mean i - mean j) +
          ∑ a, β a *
            Complex.normSq
              ((ψ a i - ψ a j) - (mean i - mean j)) := by
    have hcross :
        (∑ a, β a *
          (((ψ a i - ψ a j) - (mean i - mean j)) *
            star (mean i - mean j)).re) = 0 := by
      calc
        (∑ a, β a *
            (((ψ a i - ψ a j) - (mean i - mean j)) *
              star (mean i - mean j)).re) =
          ((∑ a, β a *
            ((ψ a i - ψ a j) - (mean i - mean j))) *
              star (mean i - mean j)).re := by
                have hfactor :
                    ((∑ a, β a *
                      ((ψ a i - ψ a j) - (mean i - mean j))) *
                        star (mean i - mean j)) =
                      ∑ a, β a *
                        (((ψ a i - ψ a j) - (mean i - mean j)) *
                          star (mean i - mean j)) := by
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro a ha
                  push_cast
                  ring
                rw [hfactor]
                simp [map_sum]
        _ = 0 := by rw [hcenterDiff i j]; simp
    calc
      (∑ a, β a * Complex.normSq (ψ a i - ψ a j)) =
          ∑ a, β a *
            (Complex.normSq
                ((ψ a i - ψ a j) - (mean i - mean j)) +
              Complex.normSq (mean i - mean j) +
              2 * (((ψ a i - ψ a j) - (mean i - mean j)) *
                star (mean i - mean j)).re) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  rw [show ψ a i - ψ a j =
                    ((ψ a i - ψ a j) - (mean i - mean j)) +
                      (mean i - mean j) by ring]
                  rw [Complex.normSq_add]
                  congr 1
                  simp [Complex.star_def]
      _ = (∑ a, β a *
            Complex.normSq
              ((ψ a i - ψ a j) - (mean i - mean j))) +
          mass * Complex.normSq (mean i - mean j) := by
            simp only [mul_add, Finset.sum_add_distrib]
            have hcross2 :
                (∑ a, β a *
                  (2 * (((ψ a i - ψ a j) - (mean i - mean j)) *
                    star (mean i - mean j)).re)) = 0 := by
              have hterm :
                  (∑ a, β a *
                    (2 * (((ψ a i - ψ a j) - (mean i - mean j)) *
                      star (mean i - mean j)).re)) =
                    2 * ∑ a, β a *
                      (((ψ a i - ψ a j) - (mean i - mean j)) *
                        star (mean i - mean j)).re := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro a ha
                ring
              rw [hterm, hcross]
              ring
            rw [hcross2]
            simp only [add_zero]
            have hmassTerm :
                (∑ a, β a *
                  Complex.normSq (mean i - mean j)) =
                    mass * Complex.normSq (mean i - mean j) := by
              rw [← Finset.sum_mul]
            rw [hmassTerm]
      _ = mass * Complex.normSq (mean i - mean j) +
          ∑ a, β a *
            Complex.normSq
              ((ψ a i - ψ a j) - (mean i - mean j)) :=
        add_comm _ _
  unfold finiteComplexRelationalDirichlet
  simp only [Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin n)))]
  conv_rhs =>
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin n))), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin n)))]
  conv_rhs =>
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin n))), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hpoint := hedge i j
  have hcent (x : Fin k) :
      ψ x i - (∑ b, β b * ψ b i) / (∑ b, β b) -
          (ψ x j - (∑ b, β b * ψ b j) / (∑ b, β b)) =
        (ψ x i - ψ x j) - (mean i - mean j) := by
    dsimp [mean, mass]
    ring
  simp_rw [hcent]
  show (∑ x, β x * (γ / 2 *
        (W i j * Complex.normSq (ψ x i - ψ x j)))) =
      mass * (γ / 2 *
        (W i j * Complex.normSq (mean i - mean j))) +
        ∑ x, β x * (γ / 2 *
          (W i j * Complex.normSq
            ((ψ x i - ψ x j) - (mean i - mean j))))
  have hleft :
      (∑ x, β x * (γ / 2 *
          (W i j * Complex.normSq (ψ x i - ψ x j)))) =
        (γ / 2 * W i j) *
          ∑ x, β x * Complex.normSq (ψ x i - ψ x j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hright :
      (∑ x, β x * (γ / 2 *
          (W i j * Complex.normSq
            ((ψ x i - ψ x j) - (mean i - mean j))))) =
        (γ / 2 * W i j) *
          ∑ x, β x * Complex.normSq
            ((ψ x i - ψ x j) - (mean i - mean j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hleft, hright, hpoint]
  ring


/-- With nonnegative ensemble coefficients, coupling, and directed
edge weights, the weighted mean Dirichlet energy is bounded below
by the total ensemble mass times the energy of the weighted
barycenter. The gap is exactly the nonnegative centered-deviation
energy supplied by the finite ensemble variance decomposition.

**Assumptions:** finite vertex and ensemble types, nonnegative real
coupling, nonnegative real directed edge weights, nonnegative real
ensemble coefficients, and strictly positive total ensemble mass.
No symmetry or connectivity assumption is required. -/
theorem finiteComplexRelationalDirichlet_weighted_ensemble_barycenter_lower_bound
    {n k : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin k → Fin n → ℂ) (β : Fin k → ℝ)
    (hγ : 0 ≤ γ) (hW : ∀ i j, 0 ≤ W i j)
    (hβ : ∀ a, 0 ≤ β a)
    (hmass : 0 < ∑ a, β a) :
    (∑ a, β a) *
        finiteComplexRelationalDirichlet γ W
          (fun i => (∑ a, β a * ψ a i) / (∑ a, β a)) ≤
      ∑ a, β a * finiteComplexRelationalDirichlet γ W (ψ a) := by
  have hdecomp :=
    finiteComplexRelationalDirichlet_weighted_ensemble_variance_decomposition
      γ W ψ β (ne_of_gt hmass)
  have hvariance :
      0 ≤ ∑ a, β a *
        finiteComplexRelationalDirichlet γ W
          (fun i => ψ a i -
            (∑ b, β b * ψ b i) / (∑ b, β b)) := by
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hβ a)
      (finiteComplexRelationalDirichlet_nonneg γ W
        (fun i => ψ a i -
          (∑ b, β b * ψ b i) / (∑ b, β b) )
        hγ hW)
  rw [hdecomp]
  linarith


/-- Equality in the finite complex ensemble barycenter lower bound
holds exactly when every positively weighted ensemble member differs
from the weighted barycenter by a vertex-independent complex constant.
Thus all relational edge differences agree across the active ensemble.

**Assumptions:** finite vertex and ensemble types, strictly positive
real coupling, strictly positive directed edge weights, strictly
positive ensemble coefficients, and positive total ensemble mass.
No symmetry or normalization assumption is required. -/
theorem finiteComplexRelationalDirichlet_weighted_ensemble_barycenter_equality_iff_centered_profiles_constant
    {n k : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin k → Fin n → ℂ) (β : Fin k → ℝ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 < W i j)
    (hβ : ∀ a, 0 < β a)
    (hmass : 0 < ∑ a, β a) :
    (∑ a, β a) *
        finiteComplexRelationalDirichlet γ W
          (fun i => (∑ a, β a * ψ a i) / (∑ a, β a)) =
      ∑ a, β a * finiteComplexRelationalDirichlet γ W (ψ a) ↔
      ∀ a i j,
        ψ a i - (∑ b, β b * ψ b i) / (∑ b, β b) =
          ψ a j - (∑ b, β b * ψ b j) / (∑ b, β b) := by
  have hdecomp :=
    finiteComplexRelationalDirichlet_weighted_ensemble_variance_decomposition
      γ W ψ β (ne_of_gt hmass)
  have hWnonneg : ∀ i j, 0 ≤ W i j := fun i j =>
    le_of_lt (hW i j)
  constructor
  · intro heq
    have hvariance :
        (∑ a, β a *
          finiteComplexRelationalDirichlet γ W
            (fun i => ψ a i -
              (∑ b, β b * ψ b i) / (∑ b, β b))) = 0 := by
      linarith [hdecomp]
    have hterm_nonneg : ∀ a ∈ Finset.univ,
        0 ≤ β a *
          finiteComplexRelationalDirichlet γ W
            (fun i => ψ a i -
              (∑ b, β b * ψ b i) / (∑ b, β b)) := by
      intro a _
      exact mul_nonneg (le_of_lt (hβ a))
        (finiteComplexRelationalDirichlet_nonneg γ W
          (fun i => ψ a i -
            (∑ b, β b * ψ b i) / (∑ b, β b))
          (le_of_lt hγ) hWnonneg)
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp
      hvariance
    intro a i j
    have henergy :
        finiteComplexRelationalDirichlet γ W
          (fun v => ψ a v -
            (∑ b, β b * ψ b v) / (∑ b, β b)) = 0 := by
      exact (mul_eq_zero.mp (hterms a (Finset.mem_univ a))).resolve_left
        (ne_of_gt (hβ a))
    exact
      (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
        γ W
        (fun v => ψ a v -
          (∑ b, β b * ψ b v) / (∑ b, β b))
        hγ hWnonneg).mp henergy i j (hW i j)
  · intro hconstant
    have hdevzero : ∀ a,
        finiteComplexRelationalDirichlet γ W
          (fun i => ψ a i -
            (∑ b, β b * ψ b i) / (∑ b, β b)) = 0 := by
      intro a
      apply
        (finiteComplexRelationalDirichlet_eq_zero_iff_positive_edge_agreement
          γ W
          (fun i => ψ a i -
            (∑ b, β b * ψ b i) / (∑ b, β b))
          hγ hWnonneg).2
      intro i j hij
      exact hconstant a i j
    have hvariance :
        (∑ a, β a *
          finiteComplexRelationalDirichlet γ W
            (fun i => ψ a i -
              (∑ b, β b * ψ b i) / (∑ b, β b))) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hdevzero a]
      ring
    rw [hdecomp, hvariance]
    ring


/-- Equality in the finite complex ensemble barycenter lower bound
for a nonnegative directed graph holds exactly when every positively
weighted ensemble member differs from the barycenter by a constant
on each connected component of the undirected positive-weight support.
Different support components may carry different offsets.

**Assumptions:** finite vertex and ensemble types, strictly positive
coupling, nonnegative directed edge weights, strictly positive ensemble
coefficients, and positive total ensemble mass. No symmetry or global
connectivity assumption is required. -/
theorem finiteComplexRelationalDirichlet_weighted_ensemble_barycenter_equality_iff_componentwise_centered_profiles_constant
    {n k : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin k → Fin n → ℂ) (β : Fin k → ℝ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j)
    (hβ : ∀ a, 0 < β a)
    (hmass : 0 < ∑ a, β a) :
    (∑ a, β a) *
        finiteComplexRelationalDirichlet γ W
          (fun i => (∑ a, β a * ψ a i) / (∑ a, β a)) =
      ∑ a, β a * finiteComplexRelationalDirichlet γ W (ψ a) ↔
      ∀ a i j,
        Relation.ReflTransGen
          (fun u v : Fin n => 0 < W u v ∨ 0 < W v u) i j →
        ψ a i - (∑ b, β b * ψ b i) / (∑ b, β b) =
          ψ a j - (∑ b, β b * ψ b j) / (∑ b, β b) := by
  have hdecomp :=
    finiteComplexRelationalDirichlet_weighted_ensemble_variance_decomposition
      γ W ψ β (ne_of_gt hmass)
  have hWnonneg : ∀ i j, 0 ≤ W i j := hW
  constructor
  · intro heq
    have hvariance :
        (∑ a, β a *
          finiteComplexRelationalDirichlet γ W
            (fun i => ψ a i -
              (∑ b, β b * ψ b i) / (∑ b, β b))) = 0 := by
      linarith [hdecomp]
    have hterm_nonneg : ∀ a ∈ Finset.univ,
        0 ≤ β a *
          finiteComplexRelationalDirichlet γ W
            (fun i => ψ a i -
              (∑ b, β b * ψ b i) / (∑ b, β b)) := by
      intro a _
      exact mul_nonneg (le_of_lt (hβ a))
        (finiteComplexRelationalDirichlet_nonneg γ W
          (fun i => ψ a i -
            (∑ b, β b * ψ b i) / (∑ b, β b))
          (le_of_lt hγ) hWnonneg)
    have hterms :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hvariance
    intro a i j hpath
    have henergy :
        finiteComplexRelationalDirichlet γ W
          (fun v => ψ a v -
            (∑ b, β b * ψ b v) / (∑ b, β b)) = 0 := by
      exact (mul_eq_zero.mp (hterms a (Finset.mem_univ a))).resolve_left
        (ne_of_gt (hβ a))
    exact
      (finiteComplexRelationalDirichlet_eq_zero_iff_componentwise_constant
        γ W
        (fun v => ψ a v -
          (∑ b, β b * ψ b v) / (∑ b, β b))
        hγ hWnonneg).mp henergy i j hpath
  · intro hconstant
    have hdevzero : ∀ a,
        finiteComplexRelationalDirichlet γ W
          (fun i => ψ a i -
            (∑ b, β b * ψ b i) / (∑ b, β b)) = 0 := by
      intro a
      apply
        (finiteComplexRelationalDirichlet_eq_zero_iff_componentwise_constant
          γ W
          (fun i => ψ a i -
            (∑ b, β b * ψ b i) / (∑ b, β b))
          hγ hWnonneg).2
      intro i j hpath
      exact hconstant a i j hpath
    have hvariance :
        (∑ a, β a *
          finiteComplexRelationalDirichlet γ W
            (fun i => ψ a i -
              (∑ b, β b * ψ b i) / (∑ b, β b))) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hdevzero a]
      ring
    rw [hdecomp, hvariance]
    ring


/-- The finite complex ensemble barycenter inequality is strict exactly
when some ensemble member has a centered deviation that differs at two
vertices connected by a path in the undirected positive-weight support.
This is the strict counterpart of the componentwise equality criterion.

**Assumptions:** finite vertex and ensemble types, strictly positive
real coupling and ensemble coefficients, nonnegative directed edge
weights, and positive total ensemble mass. No symmetry or global
connectivity assumption is required.
-/
theorem finiteComplexRelationalDirichlet_weighted_ensemble_barycenter_strict_iff_componentwise_centered_profiles_nonconstant
    {n k : ℕ} (γ : ℝ) (W : Fin n → Fin n → ℝ)
    (ψ : Fin k → Fin n → ℂ) (β : Fin k → ℝ)
    (hγ : 0 < γ) (hW : ∀ i j, 0 ≤ W i j)
    (hβ : ∀ a, 0 < β a)
    (hmass : 0 < ∑ a, β a) :
    (∑ a, β a) *
        finiteComplexRelationalDirichlet γ W
          (fun i => (∑ a, β a * ψ a i) / (∑ a, β a)) <
      ∑ a, β a * finiteComplexRelationalDirichlet γ W (ψ a) ↔
      ∃ a i j,
        Relation.ReflTransGen
          (fun u v : Fin n => 0 < W u v ∨ 0 < W v u) i j ∧
        ψ a i - (∑ b, β b * ψ b i) / (∑ b, β b) ≠
          ψ a j - (∑ b, β b * ψ b j) / (∑ b, β b) := by
  have hle :=
    finiteComplexRelationalDirichlet_weighted_ensemble_barycenter_lower_bound
      γ W ψ β (le_of_lt hγ) hW (fun a => le_of_lt (hβ a)) hmass
  have heq_iff :=
    finiteComplexRelationalDirichlet_weighted_ensemble_barycenter_equality_iff_componentwise_centered_profiles_constant
      γ W ψ β hγ hW hβ hmass
  constructor
  · intro hstrict
    by_contra hnone
    push_neg at hnone
    have heq :
        (∑ a, β a) *
            finiteComplexRelationalDirichlet γ W
              (fun i => (∑ a, β a * ψ a i) / (∑ a, β a)) =
          ∑ a, β a * finiteComplexRelationalDirichlet γ W (ψ a) :=
      heq_iff.mpr hnone
    linarith
  · rintro ⟨a, i, j, hpath, hneq⟩
    have hne :
        (∑ a, β a) *
            finiteComplexRelationalDirichlet γ W
              (fun i => (∑ b, β b * ψ b i) / (∑ b, β b)) ≠
          ∑ a, β a * finiteComplexRelationalDirichlet γ W (ψ a) := by
      intro heq
      exact hneq (heq_iff.mp heq a i j hpath)
    exact lt_of_le_of_ne hle hne

end CRPCRD.Omnidirectional
