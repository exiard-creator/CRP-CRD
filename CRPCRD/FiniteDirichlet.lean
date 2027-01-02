import Mathlib

/-!
# Finite directional Dirichlet form

A finite weighted-graph specialization of Proposition 9.3 in
"Omnidirectional Complementary Relational Dynamics".

The directional energy is a weighted sum of squared differences.
It is nonnegative for nonnegative edge weights and equals its
expanded off-diagonal kernel expression term by term. For complete
finite graphs with strictly positive weights, its zero-energy
profiles are exactly the constant profiles. This does not formalize
the continuum sphere-indexed Laplacian or its functional-analytic
domain.
-/

namespace CRPCRD.Omnidirectional

/-- Weighted finite directional Dirichlet energy. -/
def finiteDirectionalDirichletForm {n : ℕ}
    (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (f i - f j) ^ 2

/-- Expanded off-diagonal expression for the finite Dirichlet energy. -/
def finiteOffDiagonalKernelForm {n : ℕ}
    (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j,
    w i j * (f i ^ 2 + f j ^ 2 - 2 * f i * f j)

/-- The squared-difference and expanded kernel forms are identical. -/
theorem finiteDirectionalDirichletForm_eq_offDiagonal
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) :
    finiteDirectionalDirichletForm w f =
      finiteOffDiagonalKernelForm w f := by
  unfold finiteDirectionalDirichletForm finiteOffDiagonalKernelForm
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/--
A constant profile has zero finite directional Dirichlet energy,
independently of the edge weights.
-/
theorem finiteDirectionalDirichletForm_eq_zero_of_constant
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hconst : ∀ i j, f i = f j) :
    finiteDirectionalDirichletForm w f = 0 := by
  unfold finiteDirectionalDirichletForm
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simp [hconst i j]

/-- Nonnegative edge weights give a nonnegative finite Dirichlet form. -/
theorem finiteDirectionalDirichletForm_nonneg
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ finiteDirectionalDirichletForm w f := by
  unfold finiteDirectionalDirichletForm
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (hw i j) (sq_nonneg (f i - f j))

/--
For a complete finite graph with strictly positive weights, zero
Dirichlet energy is equivalent to the profile being constant.
-/
theorem finiteDirectionalDirichletForm_eq_zero_iff_constant_of_positive_weights
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hw : ∀ i j, 0 < w i j) :
    finiteDirectionalDirichletForm w f = 0 ↔
      ∀ i j, f i = f j := by
  constructor
  · intro h i j
    unfold finiteDirectionalDirichletForm at h
    have houter :
        ∀ i, (∑ j, w i j * (f i - f j) ^ 2) = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi =>
          Finset.sum_nonneg (fun j hj =>
            mul_nonneg (le_of_lt (hw i j)) (sq_nonneg (f i - f j))))).mp h
      intro i
      exact hzero i (Finset.mem_univ i)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk =>
        mul_nonneg (le_of_lt (hw i k)) (sq_nonneg (f i - f k)))).mp
          (houter i)
    have hterm := hinner j (Finset.mem_univ j)
    have hsq : (f i - f j) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hw i j))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hconst
    exact finiteDirectionalDirichletForm_eq_zero_of_constant w f hconst


/-- For arbitrary nonnegative finite directed edge weights, the
Dirichlet energy vanishes exactly when the profile agrees across every
edge whose weight is strictly positive. Edges of zero weight impose no
constraint, so no completeness, symmetry, or connectivity assumption
is needed.

**Assumptions:** a finite vertex set, a real profile, and pointwise
nonnegative directed edge weights. -/
theorem finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    finiteDirectionalDirichletForm w f = 0 ↔
      ∀ i j, 0 < w i j → f i = f j := by
  constructor
  · intro h i j hij
    unfold finiteDirectionalDirichletForm at h
    have houter :
        ∀ i, (∑ j, w i j * (f i - f j) ^ 2) = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi =>
          Finset.sum_nonneg (fun j hj =>
            mul_nonneg (hw i j) (sq_nonneg (f i - f j))))).mp h
      intro i
      exact hzero i (Finset.mem_univ i)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk =>
        mul_nonneg (hw i k) (sq_nonneg (f i - f k)))).mp
          (houter i)
    have hterm := hinner j (Finset.mem_univ j)
    have hsq : (f i - f j) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hij)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hsupport
    unfold finiteDirectionalDirichletForm
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hzero : w i j = 0
    · simp [hzero]
    · have hpos : 0 < w i j :=
        lt_of_le_of_ne (hw i j) (Ne.symm hzero)
      rw [sub_eq_zero.mpr (hsupport i j hpos)]
      simp



/-- Zero finite Dirichlet energy is equivalent to constancy along every
directed path consisting of strictly positive-weight edges. This
propagates the local edge-agreement criterion through arbitrary finite
chains, without assuming that the support graph is complete, symmetric,
or strongly connected.

**Assumptions:** a finite vertex set, a real profile, and pointwise
nonnegative directed edge weights. -/
theorem finiteDirectionalDirichletForm_eq_zero_iff_positive_reachability_agreement
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    finiteDirectionalDirichletForm w f = 0 ↔
      ∀ i j,
        Relation.ReflTransGen (fun a b : Fin n => 0 < w a b) i j →
          f i = f j := by
  constructor
  · intro h i j hpath
    induction hpath with
    | refl => rfl
    | tail hab hbc ih =>
        have hedge :=
          (finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
            w f hw).mp h _ _ hbc
        exact ih.trans hedge
  · intro h
    apply
      (finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
        w f hw).mpr
    intro i j hij
    exact h i j (Relation.ReflTransGen.single hij)



/-- A profile-dependent translation that is constant across every
positive-weight directed edge leaves the finite Dirichlet energy
unchanged. Thus independent offsets may be chosen on distinct
components of the undirected support graph; no global connectedness
or symmetry assumption is needed.

**Assumptions:** a finite vertex set, nonnegative directed edge
weights, and an offset field agreeing at the endpoints of every
strictly positive-weight edge. -/
theorem finiteDirectionalDirichletForm_supportTranslation_invariant
    {n : ℕ} (w : Fin n → Fin n → ℝ)
    (f z : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hz : ∀ i j, 0 < w i j → z i = z j) :
    finiteDirectionalDirichletForm w (fun i => f i + z i) =
      finiteDirectionalDirichletForm w f := by
  unfold finiteDirectionalDirichletForm
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hzero : w i j = 0
  · simp [hzero]
  · have hpos : 0 < w i j :=
      lt_of_le_of_ne (hw i j) (Ne.symm hzero)
    show w i j * ((f i + z i) - (f j + z j)) ^ 2 =
      w i j * (f i - f j) ^ 2
    rw [hz i j hpos]
    ring


/-- Relabeling the vertices of a finite weighted directed graph by
any permutation leaves its Dirichlet energy unchanged, provided both
the edge weights and the profile are transported by that same
permutation. This is an exact coordinate-independence law and does
not require symmetry, positivity, or connectivity of the weights.

**Assumptions:** a finite vertex set, arbitrary real directed edge
weights and profile, and a bijective relabeling of the vertices. -/
theorem finiteDirectionalDirichletForm_relabel_invariant
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    finiteDirectionalDirichletForm
        (fun i j => w (σ i) (σ j))
        (fun i => f (σ i)) =
      finiteDirectionalDirichletForm w f := by
  unfold finiteDirectionalDirichletForm
  calc
    (∑ i, ∑ j,
        w (σ i) (σ j) * (f (σ i) - f (σ j)) ^ 2) =
      ∑ i, ∑ j,
        w (σ i) j * (f (σ i) - f j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Equiv.sum_comp σ
            (fun j => w (σ i) j * (f (σ i) - f j) ^ 2)
    _ = ∑ i, ∑ j, w i j * (f i - f j) ^ 2 := by
          exact Equiv.sum_comp σ
            (fun i => ∑ j, w i j * (f i - f j) ^ 2)


/-- A common real affine transformation of a finite profile scales its
weighted Dirichlet energy by the square of the linear coefficient.
The translation cancels from every edge difference. This holds for
arbitrary directed real edge weights, without positivity, symmetry,
connectivity, or normalization assumptions.

**Assumptions:** a finite vertex set, an arbitrary real profile, real
directed edge weights, and arbitrary real affine coefficients. -/
theorem finiteDirectionalDirichletForm_affine_covariant
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (a b : ℝ) :
    finiteDirectionalDirichletForm
        (w) (fun i => a * f i + b) =
      a ^ 2 * finiteDirectionalDirichletForm w f := by
  unfold finiteDirectionalDirichletForm
  have hsum :
      (∑ i, ∑ j,
          w i j * (a ^ 2 * (f i - f j) ^ 2)) =
        a ^ 2 * ∑ i, ∑ j, w i j * (f i - f j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    (∑ i, ∑ j,
        w i j * ((a * f i + b) - (a * f j + b)) ^ 2) =
      ∑ i, ∑ j, w i j * (a ^ 2 * (f i - f j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        ring
    _ = a ^ 2 * ∑ i, ∑ j, w i j * (f i - f j) ^ 2 := hsum


/-- The finite directed Dirichlet form depends only on the symmetric
part of its edge weights. Replacing each directed weight by the average
of the two orientations leaves the energy unchanged, even when the
original weights are signed or asymmetric.

**Assumptions:** a finite vertex set, an arbitrary real profile, and
arbitrary real directed edge weights. No positivity, symmetry,
connectivity, or normalization assumption is imposed. -/
theorem finiteDirectionalDirichletForm_eq_symmetrized_weights
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) :
    finiteDirectionalDirichletForm w f =
      (1 / 2 : ℝ) *
        ∑ i, ∑ j,
          (w i j + w j i) * (f i - f j) ^ 2 := by
  unfold finiteDirectionalDirichletForm
  have hswap :
      (∑ i, ∑ j, w j i * (f i - f j) ^ 2) =
        ∑ i, ∑ j, w i j * (f i - f j) ^ 2 := by
    calc
      (∑ i, ∑ j, w j i * (f i - f j) ^ 2) =
          ∑ i, ∑ j, w i j * (f j - f i) ^ 2 := by
            rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, w i j * (f i - f j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            congr 1
            ring
  have hsplit :
      (∑ i, ∑ j,
          (w i j + w j i) * (f i - f j) ^ 2) =
        (∑ i, ∑ j, w i j * (f i - f j) ^ 2) +
          (∑ i, ∑ j, w j i * (f i - f j) ^ 2) := by
    calc
      (∑ i, ∑ j,
          (w i j + w j i) * (f i - f j) ^ 2) =
        ∑ i,
          ((∑ j, w i j * (f i - f j) ^ 2) +
            ∑ j, w j i * (f i - f j) ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ = (∑ i, ∑ j, w i j * (f i - f j) ^ 2) +
          (∑ i, ∑ j, w j i * (f i - f j) ^ 2) :=
            Finset.sum_add_distrib
  rw [hsplit, hswap]
  ring


/-- Reversing every directed edge weight leaves the finite real
Dirichlet energy unchanged. Hence this quadratic energy sees only the
symmetric part of a directed weighting, even for signed weights.

**Assumptions:** a finite vertex set, an arbitrary real profile, and
arbitrary real directed edge weights. No positivity, symmetry, or
connectivity assumption is imposed. -/
theorem finiteDirectionalDirichletForm_transpose_invariant
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) :
    finiteDirectionalDirichletForm (fun i j => w j i) f =
      finiteDirectionalDirichletForm w f := by
  unfold finiteDirectionalDirichletForm
  calc
    (∑ i, ∑ j, w j i * (f i - f j) ^ 2) =
      ∑ j, ∑ i, w j i * (f i - f j) ^ 2 := by
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, w i j * (f i - f j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        ring


/-- Adding an arbitrary antisymmetric component to directed edge weights
does not change the finite Dirichlet energy. Thus the antisymmetric
part of a directed weighting is invisible to this quadratic energy;
no positivity or symmetry assumption on the original weights is needed.

**Assumptions:** a finite vertex set, a real profile, arbitrary real
directed weights, and an antisymmetric real perturbation. -/
theorem finiteDirectionalDirichletForm_antisymmetric_weight_perturbation_invariant
    {n : ℕ} (w d : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hd : ∀ i j, d j i = -d i j) :
    finiteDirectionalDirichletForm (fun i j => w i j + d i j) f =
      finiteDirectionalDirichletForm w f := by
  rw [finiteDirectionalDirichletForm_eq_symmetrized_weights,
    finiteDirectionalDirichletForm_eq_symmetrized_weights]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hd i j]
  ring


/-- The finite directed Dirichlet energy obeys the parallelogram
identity: the sum of the energies of the pointwise sum and difference
of two profiles equals twice the sum of their individual energies.
This is the quadratic-form law underlying polarization and does not
require nonnegative, symmetric, connected, or normalized edge weights.

**Assumptions:** a finite vertex set, two real-valued profiles, and
arbitrary real directed edge weights. -/
theorem finiteDirectionalDirichletForm_parallelogram_identity
    {n : ℕ} (w : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) :
    finiteDirectionalDirichletForm w (fun i => f i + g i) +
      finiteDirectionalDirichletForm w (fun i => f i - g i) =
    2 * finiteDirectionalDirichletForm w f +
      2 * finiteDirectionalDirichletForm w g := by
  unfold finiteDirectionalDirichletForm
  calc
    (∑ i, ∑ j, w i j *
        ((f i + g i) - (f j + g j)) ^ 2) +
      ∑ i, ∑ j, w i j *
        ((f i - g i) - (f j - g j)) ^ 2 =
      ∑ i, ∑ j,
        (w i j * ((f i - f j) + (g i - g j)) ^ 2 +
          w i j * ((f i - f j) - (g i - g j)) ^ 2) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            congr 1 <;> ring
    _ = ∑ i, ∑ j,
          (2 * (w i j * (f i - f j) ^ 2) +
            2 * (w i j * (g i - g j) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = (∑ i, ∑ j, 2 * (w i j * (f i - f j) ^ 2)) +
        ∑ i, ∑ j, 2 * (w i j * (g i - g j) ^ 2) := by
          calc
            (∑ i, ∑ j,
                (2 * (w i j * (f i - f j) ^ 2) +
                  2 * (w i j * (g i - g j) ^ 2))) =
              ∑ i,
                ((∑ j, 2 * (w i j * (f i - f j) ^ 2)) +
                  ∑ j, 2 * (w i j * (g i - g j) ^ 2)) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    exact Finset.sum_add_distrib
            _ = _ := Finset.sum_add_distrib
    _ = 2 * (∑ i, ∑ j, w i j * (f i - f j) ^ 2) +
        2 * (∑ i, ∑ j, w i j * (g i - g j) ^ 2) := by
          simp only [Finset.mul_sum]



/-- Polarization recovers the symmetric bilinear interaction associated
with the finite directed Dirichlet quadratic form. In particular, the
energy of a sum is the sum of the two individual energies plus twice
the weighted cross-difference term. No sign, symmetry, or connectivity
condition on the directed edge weights is required.

**Assumptions:** a finite vertex set, two real profiles, and arbitrary
real directed edge weights. -/
theorem finiteDirectionalDirichletForm_polarization_identity
    {n : ℕ} (w : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) :
    finiteDirectionalDirichletForm w (fun i => f i + g i) =
      finiteDirectionalDirichletForm w f +
        finiteDirectionalDirichletForm w g +
          2 * (∑ i, ∑ j,
            w i j * (f i - f j) * (g i - g j)) := by
  unfold finiteDirectionalDirichletForm
  calc
    (∑ i, ∑ j,
        w i j * ((f i + g i) - (f j + g j)) ^ 2) =
      ∑ i, ∑ j,
        (w i j * (f i - f j) ^ 2 +
          w i j * (g i - g j) ^ 2 +
          2 * (w i j * (f i - f j) * (g i - g j))) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
    _ = (∑ i, ∑ j, w i j * (f i - f j) ^ 2) +
        (∑ i, ∑ j, w i j * (g i - g j) ^ 2) +
        2 * (∑ i, ∑ j,
          w i j * (f i - f j) * (g i - g j)) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]



/-- The finite directed Dirichlet form of an arbitrary real linear
combination of two profiles has an exact quadratic expansion into the
two individual energies and their weighted cross-difference term.
This identifies the full two-dimensional quadratic form, not merely
the special sum/difference identity.

**Assumptions:** a finite vertex set, arbitrary real directed edge
weights, two real profiles, and arbitrary real coefficients. No sign,
symmetry, connectivity, or normalization condition is imposed. -/
theorem finiteDirectionalDirichletForm_two_profile_quadratic_expansion
    {n : ℕ} (w : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (a b : ℝ) :
    finiteDirectionalDirichletForm w
        (fun i => a * f i + b * g i) =
      a ^ 2 * finiteDirectionalDirichletForm w f +
        b ^ 2 * finiteDirectionalDirichletForm w g +
          (2 * a * b) * (∑ i, ∑ j,
            w i j * (f i - f j) * (g i - g j)) := by
  unfold finiteDirectionalDirichletForm
  calc
    (∑ i, ∑ j,
        w i j *
          ((a * f i + b * g i) - (a * f j + b * g j)) ^ 2) =
      ∑ i, ∑ j,
        (a ^ 2 * (w i j * (f i - f j) ^ 2) +
          b ^ 2 * (w i j * (g i - g j) ^ 2) +
          (2 * a * b) *
            (w i j * (f i - f j) * (g i - g j))) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = (a ^ 2 * (∑ i, ∑ j, w i j * (f i - f j) ^ 2)) +
        (b ^ 2 * (∑ i, ∑ j, w i j * (g i - g j) ^ 2)) +
          (2 * a * b) *
            (∑ i, ∑ j,
              w i j * (f i - f j) * (g i - g j)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]


/--
The bilinear cross-difference pairing associated with the finite
Dirichlet form is unchanged by adding an antisymmetric component to
the directed edge weights. Thus the part of the weights invisible to
the quadratic energy is also invisible to every polarized interaction
between two distinct profiles.

**Assumptions:** a finite vertex set, two arbitrary real profiles,
arbitrary directed real weights, and an antisymmetric real
perturbation. No positivity or symmetry assumption is required.
-/
theorem finiteDirectionalDirichletCrossTerm_antisymmetric_weight_perturbation_invariant
    {n : ℕ} (w d : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ)
    (hd : ∀ i j, d j i = -d i j) :
    (∑ i, ∑ j,
      (w i j + d i j) * (f i - f j) * (g i - g j)) =
    ∑ i, ∑ j, w i j * (f i - f j) * (g i - g j) := by
  have hzero :
      (∑ i, ∑ j, d i j * (f i - f j) * (g i - g j)) = 0 := by
    have hneg :
        (∑ i, ∑ j, d i j * (f i - f j) * (g i - g j)) =
          -(∑ i, ∑ j, d i j * (f i - f j) * (g i - g j)) := by
      calc
        (∑ i, ∑ j, d i j * (f i - f j) * (g i - g j)) =
            ∑ j, ∑ i, d i j * (f i - f j) * (g i - g j) := by
              rw [Finset.sum_comm]
        _ = ∑ j, ∑ i,
              -(d j i * (f j - f i) * (g j - g i)) := by
              apply Finset.sum_congr rfl
              intro j hj
              apply Finset.sum_congr rfl
              intro i hi
              rw [hd j i]
              ring
        _ = -(∑ j, ∑ i,
              d j i * (f j - f i) * (g j - g i)) := by
              simp [Finset.sum_neg_distrib]
        _ = -(∑ i, ∑ j,
              d i j * (f i - f j) * (g i - g j)) := by
              rw [Finset.sum_comm]
    linarith
  calc
    (∑ i, ∑ j,
        (w i j + d i j) * (f i - f j) * (g i - g j)) =
      (∑ i, ∑ j,
        (w i j * (f i - f j) * (g i - g j) +
          d i j * (f i - f j) * (g i - g j))) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
    _ = (∑ i, ∑ j, w i j * (f i - f j) * (g i - g j)) +
        (∑ i, ∑ j, d i j * (f i - f j) * (g i - g j)) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, w i j * (f i - f j) * (g i - g j) := by
          rw [hzero]
          ring

/-- The polarized cross-difference pairing of two finite profiles
depends only on the symmetric part of arbitrary directed edge weights.
This is the bilinear counterpart of the symmetric-weight
representation of the quadratic Dirichlet energy, and applies to
signed weights without positivity or graph-connectivity assumptions.

**Assumptions:** a finite vertex set, two real profiles, and arbitrary
real directed edge weights. -/
theorem finiteDirectionalDirichletCrossTerm_eq_symmetrized_weights
    {n : ℕ} (w : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) :
    (∑ i, ∑ j,
      w i j * (f i - f j) * (g i - g j)) =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        (w i j + w j i) * (f i - f j) * (g i - g j) := by
  have hswap :
      (∑ i, ∑ j,
        w j i * (f i - f j) * (g i - g j)) =
      ∑ i, ∑ j,
        w i j * (f i - f j) * (g i - g j) := by
    calc
      (∑ i, ∑ j,
          w j i * (f i - f j) * (g i - g j)) =
        ∑ j, ∑ i,
          w j i * (f i - f j) * (g i - g j) := by
            rw [Finset.sum_comm]
      _ = ∑ i, ∑ j,
          w i j * (f i - f j) * (g i - g j) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
  have hsplit :
      (∑ i, ∑ j,
        (w i j + w j i) * (f i - f j) * (g i - g j)) =
      (∑ i, ∑ j,
        w i j * (f i - f j) * (g i - g j)) +
      (∑ i, ∑ j,
        w j i * (f i - f j) * (g i - g j)) := by
    calc
      (∑ i, ∑ j,
          (w i j + w j i) * (f i - f j) * (g i - g j)) =
        ∑ i, ((∑ j, w i j * (f i - f j) * (g i - g j)) +
          ∑ j, w j i * (f i - f j) * (g i - g j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = _ := Finset.sum_add_distrib
  rw [hsplit, hswap]
  ring



/-- On a strongly connected positive-support directed graph, zero
finite Dirichlet energy is equivalent to global constancy of the
profile. The edgewise zero-energy condition propagates along directed
positive-weight paths, and strong connectivity makes every pair of
vertices mutually reachable.

**Assumptions:** a finite vertex set, nonnegative directed edge
weights, and strong connectivity of the directed graph formed by
strictly positive weights. -/
theorem finiteDirectionalDirichletForm_eq_zero_iff_constant_of_stronglyConnected
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hconn : ∀ i j,
      Relation.ReflTransGen (fun a b : Fin n => 0 < w a b) i j) :
    finiteDirectionalDirichletForm w f = 0 ↔ ∀ i j, f i = f j := by
  have hreach :=
    finiteDirectionalDirichletForm_eq_zero_iff_positive_reachability_agreement
      w f hw
  constructor
  · intro h i j
    exact hreach.mp h i j (hconn i j)
  · intro h
    apply hreach.mpr
    intro i j hpath
    exact h i j



/-- Exact affine-mixture identity for finite directional Dirichlet
energy. The energy of an interpolated profile equals the interpolated
energies minus the variance term of the profile difference. This
identity requires no sign, symmetry, or normalization condition on
the directed edge weights and no restriction on the real parameter.

**Assumptions:** a finite vertex type, arbitrary real directed edge
weights, two real profiles, and a real interpolation parameter. -/
theorem finiteDirectionalDirichletForm_affine_mixture_identity
    {n : ℕ} (w : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (t : ℝ) :
    finiteDirectionalDirichletForm w
        (fun i => t * f i + (1 - t) * g i) =
      t * finiteDirectionalDirichletForm w f +
        (1 - t) * finiteDirectionalDirichletForm w g -
          (t * (1 - t)) *
            finiteDirectionalDirichletForm w (fun i => f i - g i) := by
  unfold finiteDirectionalDirichletForm
  calc
    (∑ i, ∑ j,
        w i j *
          ((t * f i + (1 - t) * g i) -
            (t * f j + (1 - t) * g j)) ^ 2) =
      ∑ i, ∑ j,
        (t * (w i j * (f i - f j) ^ 2) +
          (1 - t) * (w i j * (g i - g j) ^ 2) -
            (t * (1 - t)) *
              (w i j * ((f i - g i) - (f j - g j)) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
    _ =
      t * (∑ i, ∑ j, w i j * (f i - f j) ^ 2) +
        (1 - t) * (∑ i, ∑ j, w i j * (g i - g j) ^ 2) -
          (t * (1 - t)) *
            (∑ i, ∑ j,
              w i j * ((f i - g i) - (f j - g j)) ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]


/-- Strict convexity of the finite directional Dirichlet energy along
a genuine affine interpolation. With strictly positive directed edge
weights on the complete finite graph, two profiles whose difference
is nonconstant have a strictly positive difference energy, so every
interior interpolation parameter gives a strict energy gap.

**Assumptions:** a finite vertex type, strictly positive real directed
edge weights, two real profiles whose difference is nonconstant, and
an interpolation parameter strictly between zero and one. -/
theorem finiteDirectionalDirichletForm_affine_mixture_strict
    {n : ℕ} (w : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (t : ℝ)
    (hw : ∀ i j, 0 < w i j)
    (hnonconst : ∃ i j, f i - g i ≠ f j - g j)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    finiteDirectionalDirichletForm w
        (fun i => t * f i + (1 - t) * g i) <
      t * finiteDirectionalDirichletForm w f +
        (1 - t) * finiteDirectionalDirichletForm w g := by
  have hdiff_nonneg :=
    finiteDirectionalDirichletForm_nonneg w
      (fun i => f i - g i) (fun i j => le_of_lt (hw i j))
  have hdiff_ne :
      finiteDirectionalDirichletForm w (fun i => f i - g i) ≠ 0 := by
    intro hzero
    have hconst :=
      (finiteDirectionalDirichletForm_eq_zero_iff_constant_of_positive_weights
        w (fun i => f i - g i) hw).mp hzero
    rcases hnonconst with ⟨i, j, hnot⟩
    exact hnot (hconst i j)
  have hdiff_pos :
      0 < finiteDirectionalDirichletForm w (fun i => f i - g i) :=
    lt_of_le_of_ne hdiff_nonneg (Ne.symm hdiff_ne)
  have htpos : 0 < t * (1 - t) :=
    mul_pos ht₀ (by linarith)
  have hidentity :=
    finiteDirectionalDirichletForm_affine_mixture_identity w f g t
  nlinarith


/-- The finite directional Dirichlet energy of an interior affine mixture
is strictly below the corresponding weighted mean exactly when the
profile difference changes across at least one positively weighted
directed edge. This criterion applies to arbitrary nonnegative sparse
directed weights; completeness, symmetry, and connectivity are not
required.

**Assumptions:** a finite vertex type, nonnegative directed edge
weights, two real profiles, and a mixing parameter strictly between
zero and one. -/
theorem finiteDirectionalDirichletForm_affine_mixture_strict_iff_positive_edge_difference
    {n : ℕ} (w : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (t : ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    finiteDirectionalDirichletForm w
        (fun i => t * f i + (1 - t) * g i) <
      t * finiteDirectionalDirichletForm w f +
        (1 - t) * finiteDirectionalDirichletForm w g ↔
      ∃ i j, 0 < w i j ∧
        f i - g i ≠ f j - g j := by
  have hdiff_nonneg :=
    finiteDirectionalDirichletForm_nonneg w
      (fun i => f i - g i) hw
  have htpos : 0 < t * (1 - t) :=
    mul_pos ht₀ (by linarith)
  have hidentity :=
    finiteDirectionalDirichletForm_affine_mixture_identity w f g t
  constructor
  · intro hstrict
    have hdiff_ne :
        finiteDirectionalDirichletForm w (fun i => f i - g i) ≠ 0 := by
      intro hzero
      rw [hzero] at hidentity
      linarith
    by_contra hnone
    push_neg at hnone
    have hzero :=
      (finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
        w (fun i => f i - g i) hw).mpr hnone
    exact hdiff_ne hzero
  · rintro ⟨i, j, hwij, hneq⟩
    have hdiff_ne :
        finiteDirectionalDirichletForm w (fun k => f k - g k) ≠ 0 := by
      intro hzero
      have hagree :=
        (finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
          w (fun k => f k - g k) hw).mp hzero
      exact hneq (hagree i j hwij)
    have hdiff_pos :
        0 < finiteDirectionalDirichletForm w (fun k => f k - g k) :=
      lt_of_le_of_ne hdiff_nonneg (Ne.symm hdiff_ne)
    nlinarith



/-- Zero finite directional Dirichlet energy is equivalent to
constancy along the undirected connectivity relation generated by
positive-weight edges in either orientation. This identifies the
kernel of the energy with functions constant on each weakly connected
component, even when the directed weights are asymmetric or sparse.

**Assumptions:** a finite vertex type, a real profile, and
pointwise nonnegative directed edge weights. -/
theorem finiteDirectionalDirichletForm_eq_zero_iff_weakComponentwise_constant
    {n : ℕ} (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    finiteDirectionalDirichletForm w f = 0 ↔
      ∀ i j,
        Relation.ReflTransGen
          (fun a b : Fin n => 0 < w a b ∨ 0 < w b a) i j →
          f i = f j := by
  constructor
  · intro h i j hpath
    have hedge (a b : Fin n)
        (hab : 0 < w a b ∨ 0 < w b a) : f a = f b := by
      rcases hab with hab | hba
      · exact
          (finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
            w f hw).mp h a b hab
      · exact
          ((finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
            w f hw).mp h b a hba).symm
    induction hpath with
    | refl => rfl
    | tail hab hbc ih => exact ih.trans (hedge _ _ hbc)
  · intro h
    apply
      (finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
        w f hw).mpr
    intro i j hij
    exact h i j (Relation.ReflTransGen.single (Or.inl hij))


/-- Exact finite weighted-variance decomposition on every directed
edge. The squared difference of the barycentric profile is the
weighted mean of the individual squared differences minus the
within-ensemble variance, equivalently the weighted mean splits into
the barycentric square plus the centered variance.

**Assumptions:** finite profile and vertex sets, arbitrary real
profiles and real mixture coefficients whose total weight is one.
No symmetry or sign condition on the edge weights is needed; the
nonnegative coefficient condition is included for the variance
interpretation. -/
theorem finiteDirectionalDirichletForm_edgewise_weighted_variance_decomposition
    {n k : ℕ} (α : Fin k → ℝ) (f : Fin k → Fin n → ℝ)
    (hα : ∑ a, α a = 1)
    (hα_nonneg : ∀ a, 0 ≤ α a) (i j : Fin n) :
    (∑ a, α a * (f a i - f a j) ^ 2) =
      ((∑ a, α a * f a i) - (∑ a, α a * f a j)) ^ 2 +
        ∑ a, α a *
          ((f a i - f a j) -
            ((∑ b, α b * f b i) - (∑ b, α b * f b j))) ^ 2 := by
  classical
  let x : Fin k → ℝ := fun a => f a i - f a j
  let m : ℝ := (∑ a, α a * f a i) - (∑ a, α a * f a j)
  have hm : m = ∑ a, α a * x a := by
    dsimp [m, x]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hcenter : ∑ a, α a * (x a - m) = 0 := by
    calc
      (∑ a, α a * (x a - m)) =
          (∑ a, α a * x a) - (∑ a, α a) * m := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by
            rw [hm, hα]
            ring
  have hcross :
      (∑ a, α a * (2 * (x a - m) * m)) =
        2 * m * (∑ a, α a * (x a - m)) := by
    calc
      (∑ a, α a * (2 * (x a - m) * m)) =
          ∑ a, (2 * m) * (α a * (x a - m)) := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = 2 * m * (∑ a, α a * (x a - m)) := by
            rw [Finset.mul_sum]
  have hconstant :
      (∑ a, α a * m ^ 2) = m ^ 2 * (∑ a, α a) := by
    calc
      (∑ a, α a * m ^ 2) =
          ∑ a, m ^ 2 * α a := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = m ^ 2 * (∑ a, α a) := by
            rw [Finset.mul_sum]
  calc
    (∑ a, α a * x a ^ 2) =
        ∑ a, α a * ((x a - m) + m) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a ha
          congr 1
          ring
    _ = ∑ a,
        (α a * (x a - m) ^ 2 +
          α a * (2 * (x a - m) * m) +
          α a * m ^ 2) := by
          apply Finset.sum_congr rfl
          intro a ha
          ring
    _ = (∑ a, α a * (x a - m) ^ 2) +
        2 * m * (∑ a, α a * (x a - m)) +
        m ^ 2 * (∑ a, α a) := by
          simp only [Finset.sum_add_distrib]
          rw [hcross, hconstant]
    _ = m ^ 2 + (∑ a, α a * (x a - m) ^ 2) := by
          rw [hcenter, hα]
          ring


/-- Summing the edgewise weighted-variance identity over a finite
directed graph gives an exact Dirichlet-energy decomposition for a
finite ensemble of profiles. The ensemble-averaged edge dissipation
splits into the dissipation of the barycentric profile and the
weighted sum of the dissipation of each profile's centered deviation.

**Assumptions:** finite vertex and ensemble types, arbitrary real
directed edge weights, real profiles, nonnegative ensemble weights
whose total is one. No symmetry, connectivity, or positivity of edge
weights is required. -/
theorem finiteDirectionalDirichletForm_weighted_ensemble_variance_decomposition
    {n k : ℕ} (w : Fin n → Fin n → ℝ)
    (α : Fin k → ℝ) (f : Fin k → Fin n → ℝ)
    (hα : ∑ a, α a = 1)
    (hα_nonneg : ∀ a, 0 ≤ α a) :
    (∑ a, α a * finiteDirectionalDirichletForm w (f a)) =
      finiteDirectionalDirichletForm w
          (fun i => ∑ a, α a * f a i) +
        ∑ a, α a *
          finiteDirectionalDirichletForm w
            (fun i => f a i - (∑ b, α b * f b i)) := by
  classical
  unfold finiteDirectionalDirichletForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin n)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin n)))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hedge :=
    finiteDirectionalDirichletForm_edgewise_weighted_variance_decomposition
      α f hα hα_nonneg i j
  have hfactor :
      (∑ x, α x * (w i j * (f x i - f x j) ^ 2)) =
        w i j * ∑ a, α a * (f a i - f a j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hfactor, hedge, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  ring


/-- Exact finite Dirichlet-energy variance decomposition for an
unnormalized finite ensemble. The total ensemble mass is allowed to be
any positive real number, and the barycenter is normalized by that
mass. Thus the identity does not require the ensemble coefficients
themselves to sum to one.

**Assumptions:** finite vertex and ensemble types, arbitrary real
directed edge weights, real profiles, and arbitrary real ensemble
coefficients with strictly positive total coefficient mass. No
symmetry, connectivity, or sign condition on the edge weights is
required. -/
theorem finiteDirectionalDirichletForm_unnormalized_weighted_ensemble_variance_decomposition
    {n k : ℕ} (w : Fin n → Fin n → ℝ)
    (α : Fin k → ℝ) (f : Fin k → Fin n → ℝ)
    (hα_mass : 0 < ∑ a, α a) :
    (∑ a, α a * finiteDirectionalDirichletForm w (f a)) =
      (∑ a, α a) *
          finiteDirectionalDirichletForm w
            (fun i => (∑ a, α a * f a i) / (∑ a, α a)) +
        ∑ a, α a *
          finiteDirectionalDirichletForm w
            (fun i =>
              f a i - (∑ b, α b * f b i) / (∑ b, α b)) := by
  classical
  let mass : ℝ := ∑ a, α a
  let mean : Fin n → ℝ := fun i =>
    (∑ a, α a * f a i) / mass
  have hmass : mass = ∑ a, α a := rfl
  have hmass_pos : 0 < mass := by
    simpa [mass] using hα_mass
  have hmean_diff (i j : Fin n) :
      mean i - mean j =
        (∑ a, α a * (f a i - f a j)) / mass := by
    dsimp [mean]
    field_simp [ne_of_gt hmass_pos]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hcenter (i j : Fin n) :
      (∑ a, α a * ((f a i - f a j) - (mean i - mean j))) = 0 := by
    calc
      (∑ a, α a * ((f a i - f a j) - (mean i - mean j))) =
          (∑ a, α a * (f a i - f a j)) -
            (∑ a, α a) * (mean i - mean j) := by
              simp_rw [mul_sub]
              rw [Finset.sum_sub_distrib]
              congr 1
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
                ← Finset.sum_mul]
      _ = 0 := by
            rw [← hmass, hmean_diff]
            field_simp [ne_of_gt hmass_pos]
  have hedge (i j : Fin n) :
      (∑ a, α a * (f a i - f a j) ^ 2) =
        mass * (mean i - mean j) ^ 2 +
          ∑ a, α a *
            ((f a i - f a j) - (mean i - mean j)) ^ 2 := by
    let d : ℝ := mean i - mean j
    have hcross :
        (∑ a, α a * (2 * ((f a i - f a j) - d) * d)) =
          2 * d *
            (∑ a, α a * ((f a i - f a j) - d)) := by
      calc
        (∑ a, α a * (2 * ((f a i - f a j) - d) * d)) =
            ∑ a, (2 * d) * (α a * ((f a i - f a j) - d)) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
        _ = 2 * d *
            (∑ a, α a * ((f a i - f a j) - d)) := by
              rw [Finset.mul_sum]
    have hconstant :
        (∑ a, α a * d ^ 2) = d ^ 2 * mass := by
      calc
        (∑ a, α a * d ^ 2) =
            ∑ a, d ^ 2 * α a := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
        _ = d ^ 2 * mass := by
              rw [hmass, Finset.mul_sum]
    calc
      (∑ a, α a * (f a i - f a j) ^ 2) =
          ∑ a, α a * (((f a i - f a j) - d) + d) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a ha
            congr 1
            ring
      _ = ∑ a,
          (α a * ((f a i - f a j) - d) ^ 2 +
            α a * (2 * ((f a i - f a j) - d) * d) +
            α a * d ^ 2) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
      _ = (∑ a, α a * ((f a i - f a j) - d) ^ 2) +
          2 * d *
            (∑ a, α a * ((f a i - f a j) - d)) +
          d ^ 2 * mass := by
            simp only [Finset.sum_add_distrib]
            rw [hcross, hconstant]
      _ = mass * d ^ 2 +
          ∑ a, α a * ((f a i - f a j) - d) ^ 2 := by
            have hc := hcenter i j
            dsimp [d] at *
            rw [hc]
            ring
  unfold finiteDirectionalDirichletForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm
    (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Fin n)))]
  simp_rw [Finset.sum_comm
    (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Fin n)))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hedge' := hedge i j
  have hfactor :
      (∑ a, α a * (w i j * (f a i - f a j) ^ 2)) =
        w i j * (∑ a, α a * (f a i - f a j) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hfactor, hedge', mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro a ha
    ring


/-- The centered ensemble variance of finite edge differences admits
an equivalent pairwise-dispersion formula. This identifies the
variance term in the unnormalized ensemble decomposition without
requiring nonnegative ensemble coefficients.

**Assumptions:** finite vertex and ensemble types, arbitrary real
directed edge weights, real profiles, and strictly positive total
ensemble coefficient mass. No sign, symmetry, or connectivity
condition is imposed on the edge weights or ensemble coefficients. -/
theorem finiteDirectionalDirichletForm_pairwise_ensemble_variance
    {n k : ℕ} (w : Fin n → Fin n → ℝ)
    (α : Fin k → ℝ) (f : Fin k → Fin n → ℝ)
    (hα_mass : 0 < ∑ a, α a) :
    (∑ a, α a *
      finiteDirectionalDirichletForm w
        (fun i => f a i -
          (∑ b, α b * f b i) / (∑ b, α b))) =
      (1 / (2 * (∑ a, α a))) *
        ∑ a, ∑ b, α a * α b *
          finiteDirectionalDirichletForm w
            (fun i => f a i - f b i) := by
  classical
  let mass : ℝ := ∑ a, α a
  have hmass_pos : 0 < mass := by simpa [mass] using hα_mass
  have hmass_ne : mass ≠ 0 := ne_of_gt hmass_pos
  have hmean (i j : Fin n) :
      (∑ a, α a *
        ((f a i - f a j) -
          ((∑ b, α b * f b i) / mass -
            (∑ b, α b * f b j) / mass))) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hmne : (∑ a, α a) ≠ 0 := hmass_ne
    dsimp only [mass]
    field_simp [hmne]
  have hedge (i j : Fin n) :
      (∑ a, α a *
        ((f a i - f a j) -
          ((∑ b, α b * f b i) / mass -
            (∑ b, α b * f b j) / mass)) ^ 2) =
      (1 / (2 * mass)) *
        ∑ a, ∑ b, α a * α b *
          ((f a i - f a j) - (f b i - f b j)) ^ 2 := by
    have hmean' := hmean i j
    have hpair :
        (∑ a, ∑ b, α a * α b *
          ((f a i - f a j) - (f b i - f b j)) ^ 2) =
        2 * mass *
          (∑ a, α a *
            ((f a i - f a j) -
              ((∑ b, α b * f b i) / mass -
                (∑ b, α b * f b j) / mass)) ^ 2) := by
      let d : ℝ :=
        (∑ b, α b * f b i) / mass -
          (∑ b, α b * f b j) / mass
      have hcenter :
          (∑ a, α a * ((f a i - f a j) - d)) = 0 := hmean'
      calc
        (∑ a, ∑ b, α a * α b *
            ((f a i - f a j) - (f b i - f b j)) ^ 2) =
            ∑ a, ∑ b,
              (α b * (α a * ((f a i - f a j) - d) ^ 2) -
                2 * (α a * ((f a i - f a j) - d)) *
                  (α b * ((f b i - f b j) - d)) +
                α a * (α b * ((f b i - f b j) - d) ^ 2)) := by
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              ring
        _ = (∑ a, ∑ b,
              α b * (α a * ((f a i - f a j) - d) ^ 2)) -
            (∑ a, ∑ b,
              2 * (α a * ((f a i - f a j) - d)) *
                (α b * ((f b i - f b j) - d))) +
            (∑ a, ∑ b,
              α a * (α b * ((f b i - f b j) - d) ^ 2)) := by
              simp only [Finset.sum_add_distrib,
                Finset.sum_sub_distrib]
        _ = mass *
              (∑ a, α a * ((f a i - f a j) - d) ^ 2) -
            2 * (∑ a, α a * ((f a i - f a j) - d)) *
              (∑ b, α b * ((f b i - f b j) - d)) +
            mass *
              (∑ b, α b * ((f b i - f b j) - d) ^ 2) := by
              congr 1
              · congr 1
                · calc
                    (∑ a, ∑ b,
                        α b * (α a * ((f a i - f a j) - d) ^ 2)) =
                        ∑ a, (∑ b, α b) *
                          (α a * ((f a i - f a j) - d) ^ 2) := by
                          apply Finset.sum_congr rfl
                          intro a _
                          rw [← Finset.sum_mul]
                    _ = mass *
                          (∑ a, α a *
                            ((f a i - f a j) - d) ^ 2) := by
                          rw [Finset.mul_sum]
                · calc
                    (∑ a, ∑ b,
                        2 * (α a * ((f a i - f a j) - d)) *
                          (α b * ((f b i - f b j) - d))) =
                        2 * ((∑ a, α a * ((f a i - f a j) - d)) *
                          (∑ b, α b * ((f b i - f b j) - d))) := by
                          rw [Finset.sum_mul_sum, Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro a _
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro b _
                          ring
                    _ = 2 * (∑ a, α a * ((f a i - f a j) - d)) *
                          (∑ b, α b * ((f b i - f b j) - d)) := by
                          ring
              · calc
                  (∑ a, ∑ b,
                      α a * (α b * ((f b i - f b j) - d) ^ 2)) =
                      ∑ a, α a *
                        (∑ b, α b * ((f b i - f b j) - d) ^ 2) := by
                        apply Finset.sum_congr rfl
                        intro a _
                        rw [Finset.mul_sum]
                  _ = mass *
                        (∑ b, α b * ((f b i - f b j) - d) ^ 2) := by
                        rw [← Finset.sum_mul]
        _ = 2 * mass *
              (∑ a, α a *
                ((f a i - f a j) -
                  ((∑ b, α b * f b i) / mass -
                    (∑ b, α b * f b j) / mass)) ^ 2) := by
              rw [hcenter]
              ring
    rw [hpair]
    field_simp [hmass_ne]
  have hleft :
      (∑ a, α a *
        finiteDirectionalDirichletForm w
          (fun i => f a i -
            (∑ b, α b * f b i) / (∑ b, α b))) =
        ∑ i, ∑ j, w i j *
          (∑ a, α a *
            ((f a i - f a j) -
              ((∑ b, α b * f b i) / mass -
                (∑ b, α b * f b j) / mass)) ^ 2) := by
    unfold finiteDirectionalDirichletForm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hright :
      (1 / (2 * (∑ a, α a))) *
          ∑ a, ∑ b, α a * α b *
            finiteDirectionalDirichletForm w
              (fun i => f a i - f b i) =
        ∑ i, ∑ j, w i j *
          ((1 / (2 * mass)) *
            ∑ a, ∑ b, α a * α b *
              ((f a i - f a j) - (f b i - f b j)) ^ 2) := by
    show (1 / (2 * mass)) *
          ∑ a, ∑ b, α a * α b *
            finiteDirectionalDirichletForm w
              (fun i => f a i - f b i) = _
    unfold finiteDirectionalDirichletForm
    simp_rw [Finset.mul_sum]
    have swap :
        ∀ F : Fin k → Fin k → Fin n → Fin n → ℝ,
          (∑ a, ∑ b, ∑ i, ∑ j, F a b i j) =
            ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
      intro F
      calc
        (∑ a, ∑ b, ∑ i, ∑ j, F a b i j) =
            ∑ a, ∑ i, ∑ b, ∑ j, F a b i j := by
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.sum_comm]
        _ = ∑ i, ∑ a, ∑ b, ∑ j, F a b i j :=
              Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.sum_comm]
        _ = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
    rw [swap]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hleft, hright]
  simp_rw [hedge]


/--
Translation invariance of the finite Dirichlet energy for every profile
is equivalent to the added offset being constant across every
strictly-positive directed edge. Thus the supported-edge condition is
not only sufficient: it is exactly the full family of energy-preserving
translations, including on disconnected and asymmetric support graphs.

**Assumptions:** a finite vertex set, pointwise nonnegative directed
edge weights, and a real-valued offset profile. No symmetry,
connectivity, or completeness assumption is required.
-/
theorem finiteDirectionalDirichletForm_translation_invariant_forall_iff_positive_support_agreement
    {n : ℕ} (w : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    (∀ f : Fin n → ℝ,
      finiteDirectionalDirichletForm w (fun i => f i + z i) =
        finiteDirectionalDirichletForm w f) ↔
      ∀ i j, 0 < w i j → z i = z j := by
  constructor
  · intro hinvariant
    have hzero : finiteDirectionalDirichletForm w z = 0 := by
      have h := hinvariant (fun _ => (0 : ℝ))
      simpa [finiteDirectionalDirichletForm] using h
    exact
      (finiteDirectionalDirichletForm_eq_zero_iff_positive_support_agreement
        w z hw).mp hzero
  · intro hsupport f
    exact finiteDirectionalDirichletForm_supportTranslation_invariant
      w f z hw hsupport


/--
A finite ensemble's mean directional Dirichlet energy is bounded below
by the Dirichlet energy of its barycentric profile. The gap is exactly
the nonnegative weighted energy of the centered deviations, so the
estimate applies to sparse and asymmetric directed graphs without
requiring connectivity or symmetry.

**Assumptions:** finite vertex and ensemble types, pointwise
nonnegative directed edge weights, nonnegative ensemble coefficients
whose total is one, and arbitrary real profiles.
-/
theorem finiteDirectionalDirichletForm_weighted_ensemble_barycenter_lower_bound
    {n k : ℕ} (w : Fin n → Fin n → ℝ)
    (α : Fin k → ℝ) (f : Fin k → Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hα : ∑ a, α a = 1)
    (hα_nonneg : ∀ a, 0 ≤ α a) :
    finiteDirectionalDirichletForm w
        (fun i => ∑ a, α a * f a i) ≤
      ∑ a, α a * finiteDirectionalDirichletForm w (f a) := by
  have hdecomp :=
    finiteDirectionalDirichletForm_weighted_ensemble_variance_decomposition
      w α f hα hα_nonneg
  have hvariance :
      0 ≤ ∑ a, α a *
        finiteDirectionalDirichletForm w
          (fun i => f a i - (∑ b, α b * f b i)) := by
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hα_nonneg a)
      (finiteDirectionalDirichletForm_nonneg w
        (fun i => f a i - (∑ b, α b * f b i)) hw)
  rw [hdecomp]
  linarith


/-- Equality in the finite real ensemble barycenter lower bound holds
exactly when every ensemble member differs from the barycentric profile
by a constant on each weakly connected component of the undirected
positive-weight support. Distinct components may carry distinct
offsets, and no global connectivity or edge symmetry is required.

**Assumptions:** finite vertex and ensemble types, nonnegative directed
edge weights, strictly positive ensemble coefficients with total one,
and arbitrary real profiles.
-/
theorem finiteDirectionalDirichletForm_weighted_ensemble_barycenter_equality_iff_componentwise_centered_profiles_constant
    {n k : ℕ} (w : Fin n → Fin n → ℝ)
    (α : Fin k → ℝ) (f : Fin k → Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hα : ∑ a, α a = 1)
    (hα_pos : ∀ a, 0 < α a) :
    finiteDirectionalDirichletForm w
        (fun i => ∑ a, α a * f a i) =
      ∑ a, α a * finiteDirectionalDirichletForm w (f a) ↔
      ∀ a i j,
        Relation.ReflTransGen
          (fun u v : Fin n => 0 < w u v ∨ 0 < w v u) i j →
        f a i - (∑ b, α b * f b i) =
          f a j - (∑ b, α b * f b j) := by
  have hα_nonneg : ∀ a, 0 ≤ α a := fun a => le_of_lt (hα_pos a)
  have hdecomp :=
    finiteDirectionalDirichletForm_weighted_ensemble_variance_decomposition
      w α f hα hα_nonneg
  constructor
  · intro heq
    have hvariance :
        (∑ a, α a *
          finiteDirectionalDirichletForm w
            (fun i => f a i - (∑ b, α b * f b i))) = 0 := by
      linarith [hdecomp]
    have hterm_nonneg : ∀ a ∈ Finset.univ,
        0 ≤ α a *
          finiteDirectionalDirichletForm w
            (fun i => f a i - (∑ b, α b * f b i)) := by
      intro a _
      exact mul_nonneg (le_of_lt (hα_pos a))
        (finiteDirectionalDirichletForm_nonneg w
          (fun i => f a i - (∑ b, α b * f b i)) hw)
    have hterms :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hvariance
    intro a i j hpath
    have henergy :
        finiteDirectionalDirichletForm w
          (fun v => f a v - (∑ b, α b * f b v)) = 0 := by
      exact (mul_eq_zero.mp (hterms a (Finset.mem_univ a))).resolve_left
        (ne_of_gt (hα_pos a))
    exact
      (finiteDirectionalDirichletForm_eq_zero_iff_weakComponentwise_constant
        w (fun v => f a v - (∑ b, α b * f b v) ) hw).mp henergy i j hpath
  · intro hconstant
    have hdevzero : ∀ a,
        finiteDirectionalDirichletForm w
          (fun i => f a i - (∑ b, α b * f b i)) = 0 := by
      intro a
      apply
        (finiteDirectionalDirichletForm_eq_zero_iff_weakComponentwise_constant
          w (fun i => f a i - (∑ b, α b * f b i)) hw).2
      intro i j hpath
      exact hconstant a i j hpath
    have hvariance :
        (∑ a, α a *
          finiteDirectionalDirichletForm w
            (fun i => f a i - (∑ b, α b * f b i))) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hdevzero a]
      ring
    rw [hdecomp, hvariance]
    ring


/-- The finite ensemble barycenter inequality is strict exactly when
at least one ensemble member has a centered deviation that is
nonconstant on a weakly connected component of the undirected
positive-weight support. Equivalently, some two vertices joined by a
positive-support path carry different centered deviations.

**Assumptions:** finite vertex and ensemble types, nonnegative directed
edge weights, strictly positive ensemble coefficients with total one,
and arbitrary real profiles. No symmetry or global connectivity
assumption is required.
-/
theorem finiteDirectionalDirichletForm_weighted_ensemble_barycenter_strict_iff_componentwise_centered_profiles_nonconstant
    {n k : ℕ} (w : Fin n → Fin n → ℝ)
    (α : Fin k → ℝ) (f : Fin k → Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hα : ∑ a, α a = 1)
    (hα_pos : ∀ a, 0 < α a) :
    finiteDirectionalDirichletForm w
        (fun i => ∑ a, α a * f a i) <
      ∑ a, α a * finiteDirectionalDirichletForm w (f a) ↔
      ∃ a i j,
        Relation.ReflTransGen
          (fun u v : Fin n => 0 < w u v ∨ 0 < w v u) i j ∧
        f a i - (∑ b, α b * f b i) ≠
          f a j - (∑ b, α b * f b j) := by
  classical
  have hle :=
    finiteDirectionalDirichletForm_weighted_ensemble_barycenter_lower_bound
      w α f hw hα (fun a => le_of_lt (hα_pos a))
  have heq_iff :=
    finiteDirectionalDirichletForm_weighted_ensemble_barycenter_equality_iff_componentwise_centered_profiles_constant
      w α f hw hα hα_pos
  constructor
  · intro hstrict
    by_contra hnone
    push_neg at hnone
    have heq : finiteDirectionalDirichletForm w
        (fun i => ∑ a, α a * f a i) =
      ∑ a, α a * finiteDirectionalDirichletForm w (f a) :=
      heq_iff.mpr hnone
    linarith
  · rintro ⟨a, i, j, hpath, hneq⟩
    have hne :
        finiteDirectionalDirichletForm w
            (fun i => ∑ b, α b * f b i) ≠
          ∑ a, α a * finiteDirectionalDirichletForm w (f a) := by
      intro heq
      exact hneq (heq_iff.mp heq a i j hpath)
    exact lt_of_le_of_ne hle (Ne.symm hne)

end CRPCRD.Omnidirectional
