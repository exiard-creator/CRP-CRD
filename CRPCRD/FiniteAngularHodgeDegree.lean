import Mathlib
import CRPCRD.FiniteHodgeDegree

/-!
# Angular indexing does not change physical Hodge degree

Finite degree bookkeeping for Proposition 2.2 of
"Omnidirectional Complementary Relational Dynamics".

An angular parameter indexes a family of physical differential forms.
The Hodge degree is determined by the physical dimension and form
degree, pointwise in the angular parameter. The parameter-space
dimension does not enter the degree calculation.
This is degree bookkeeping only; no smooth family of forms or
geometric bundle over the parameter space is constructed.
-/

namespace CRPCRD.Omnidirectional

/-- The three angular parameter-space dimensions used in the paper. -/
inductive AngularDomain
  | circle
  | sphere
  | orientedFrames
  deriving DecidableEq, Repr

/-- Dimension of the angular parameter space, not physical space. -/
def angularParameterDimension : AngularDomain → ℕ
  | .circle => 1
  | .sphere => 2
  | .orientedFrames => 3

/-- The physical Hodge output degree for a k-form in dimension n. -/
def physicalHodgeDegree (physicalDimension formDegree : ℕ) : ℕ :=
  physicalDimension - formDegree

/-- An angularly indexed family of physical form degrees. -/
def indexedHodgeDegree
    (physicalDimension formDegree : ℕ) (_q : AngularDomain) : ℕ :=
  physicalHodgeDegree physicalDimension formDegree

/-- The angular parameter dimension is not an input to the
physical Hodge-degree calculation. -/
theorem indexedHodgeDegree_independent_of_angular_domain
    (n k : ℕ) (q r : AngularDomain) :
    indexedHodgeDegree n k q = indexedHodgeDegree n k r := rfl

/-- For a two-form family, requiring one-form output at every
angular parameter forces physical dimension three. -/
theorem indexed_two_form_same_type_iff_three
    (n : ℕ) (hn : 2 ≤ n) :
    (∀ q : AngularDomain, indexedHodgeDegree n 2 q = 1) ↔ n = 3 := by
  constructor
  · intro h
    exact (CRPCRD.SpatialClosure.hodge_two_form_same_type_iff_three_dimensional
      n hn).mp (h .sphere)
  · intro h q
    subst n
    rfl

/-- General same-type Hodge-degree criterion for finite angularly
indexed families: a k-form has Hodge output of the same degree at
every angular parameter exactly in physical dimension 2k.

**Assumptions:** natural physical dimension and form degree, with
the form degree bounded by the physical dimension. The angular domain
is finite and nonempty; no smoothness or geometric structure on the
parameter family is assumed. -/
theorem indexed_general_form_same_type_iff_dimension_eq_twice_degree
    (n k : ℕ) (hk : k ≤ n) :
    (∀ q : AngularDomain, indexedHodgeDegree n k q = k) ↔
      n = 2 * k := by
  constructor
  · intro h
    have hdegree := h .circle
    simp [indexedHodgeDegree, physicalHodgeDegree] at hdegree
    omega
  · intro hn q
    simp [indexedHodgeDegree, physicalHodgeDegree, hn]
    omega

/-- Exact finite dimension criterion for a prescribed Hodge output degree:
an angularly indexed family of k-forms has output degree ℓ at every
angular parameter exactly when the physical dimension is k + ℓ.

**Assumptions:** natural input and output degrees, with input degree
bounded by the physical dimension. No smoothness or geometric
structure on the finite angular family is required. -/
theorem indexedHodgeDegree_eq_target_iff_dimension_eq_degree_sum
    (n k ℓ : ℕ) (hk : k ≤ n) :
    (∀ q : AngularDomain, indexedHodgeDegree n k q = ℓ) ↔
      n = k + ℓ := by
  constructor
  · intro h
    have hdegree := h .circle
    simp [indexedHodgeDegree, physicalHodgeDegree] at hdegree
    omega
  · intro hn q
    simp [indexedHodgeDegree, physicalHodgeDegree, hn]

/-- The same-type return criterion is unchanged if the angular
domain is the circle. -/
theorem circle_indexed_two_form_same_type_iff_three
    (n : ℕ) (hn : 2 ≤ n) :
    indexedHodgeDegree n 2 .circle = 1 ↔ n = 3 := by
  exact CRPCRD.SpatialClosure.hodge_two_form_same_type_iff_three_dimensional
    n hn

/-- The same-type return criterion is unchanged if the angular
domain is the sphere. -/
theorem sphere_indexed_two_form_same_type_iff_three
    (n : ℕ) (hn : 2 ≤ n) :
    indexedHodgeDegree n 2 .sphere = 1 ↔ n = 3 := by
  exact CRPCRD.SpatialClosure.hodge_two_form_same_type_iff_three_dimensional
    n hn

/-- The same-type return criterion is unchanged if the angular
domain is the oriented-frame space. -/
theorem frame_indexed_two_form_same_type_iff_three
    (n : ℕ) (hn : 2 ≤ n) :
    indexedHodgeDegree n 2 .orientedFrames = 1 ↔ n = 3 := by
  exact CRPCRD.SpatialClosure.hodge_two_form_same_type_iff_three_dimensional
    n hn

/-- The angular parameter-space dimension can vary while the
physical Hodge output degree remains fixed. -/
theorem physical_hodge_degree_constant_across_angular_domains
    (n k : ℕ) :
    indexedHodgeDegree n k .circle =
      indexedHodgeDegree n k .sphere ∧
    indexedHodgeDegree n k .sphere =
      indexedHodgeDegree n k .orientedFrames := by
  constructor <;> rfl

/-- The dimensions of the angular parameter spaces are distinct,
but none is used as the physical dimension in the Hodge operation. -/
theorem angular_dimensions_are_distinct :
    angularParameterDimension .circle ≠
      angularParameterDimension .sphere ∧
    angularParameterDimension .sphere ≠
      angularParameterDimension .orientedFrames := by
  norm_num [angularParameterDimension]

/-- In physical dimension seven, every angularly indexed two-form
still has five-form Hodge degree. -/
theorem indexed_seven_dimensional_two_form_degree
    (q : AngularDomain) :
    indexedHodgeDegree 7 2 q = 5 := rfl



/-- Applying the finite Hodge degree-complement operation twice
recovers the original form degree. This is the degree-level involution
law corresponding to the square of the Hodge star; it is valid for
every angular label and every form degree not exceeding the physical
dimension.

**Assumptions:** natural physical dimension and form degree, with
form degree bounded by physical dimension. No geometric Hodge
operator or orientation is asserted by this degree calculation. -/
theorem indexedHodgeDegree_double_complement
    (n k : ℕ) (hk : k ≤ n) (q : AngularDomain) :
    indexedHodgeDegree n
        (indexedHodgeDegree n k q) q = k := by
  simp [indexedHodgeDegree, physicalHodgeDegree]
  omega


/-- The finite Hodge-degree complement reverses the order of form
degrees: among degrees bounded by the physical dimension, the output
degree for k is no larger than the output degree for ℓ exactly when
ℓ is no larger than k.

**Assumptions:** natural physical dimension and input degrees k and ℓ,
both bounded by that dimension, and an arbitrary angular label. This
is an order statement about finite degree bookkeeping only; it does
not assert an order relation between differential forms. -/
theorem indexedHodgeDegree_order_anti_monotone_iff_degree_reverse
    (n k ℓ : ℕ) (hk : k ≤ n) (hℓ : ℓ ≤ n)
    (q : AngularDomain) :
    indexedHodgeDegree n k q ≤ indexedHodgeDegree n ℓ q ↔
      ℓ ≤ k := by
  simp [indexedHodgeDegree, physicalHodgeDegree]
  omega


/-- On the finite interval of form degrees from zero through the
physical dimension, the Hodge-degree complement is a bijection.
Its inverse is the same complement map, so it is an order-reversing
involution of the bounded degree set for each angular label.

**Assumptions:** a natural physical dimension and an arbitrary
angular label. The input and output degrees range over the subtype
of natural numbers bounded by the physical dimension; no geometric
Hodge operator or orientation is asserted. -/
theorem indexedHodgeDegree_bounded_involution_bijective
    (n : ℕ) (q : AngularDomain) :
    Function.Bijective
      (fun k : {d : ℕ // d ≤ n} =>
        (⟨indexedHodgeDegree n k.1 q, by
          simp [indexedHodgeDegree, physicalHodgeDegree]
        ⟩ : {d : ℕ // d ≤ n})) := by
  constructor
  · intro k l h
    apply Subtype.ext
    have hvalue := congrArg Subtype.val h
    simp only [] at hvalue
    calc
      k.1 = indexedHodgeDegree n
          (indexedHodgeDegree n k.1 q) q := by
            symm
            exact indexedHodgeDegree_double_complement n k.1 k.2 q
      _ = indexedHodgeDegree n
          (indexedHodgeDegree n l.1 q) q := by rw [hvalue]
      _ = l.1 := indexedHodgeDegree_double_complement n l.1 l.2 q
  · intro l
    refine ⟨⟨indexedHodgeDegree n l.1 q, by
      simp [indexedHodgeDegree, physicalHodgeDegree]
    ⟩, ?_⟩
    apply Subtype.ext
    exact indexedHodgeDegree_double_complement n l.1 l.2 q


noncomputable local instance (n : ℕ) : Fintype {d : ℕ // d ≤ n} :=
  Set.Finite.fintype (Set.finite_le_nat n)

/-- The finite Hodge-degree complement merely reindexes the complete
bounded degree spectrum: summing any real- or complex-valued observable
over all admissible input degrees gives the same result when evaluated
at the complementary output degrees. This is a finite trace/counting
invariance, not just the pointwise involution law.

**Assumptions:** a natural physical dimension, an angular label, and
an arbitrary function on the subtype of degrees bounded by that
dimension. No geometric Hodge operator, positivity, or regularity
assumption is used.
-/
theorem indexedHodgeDegree_bounded_finite_sum_invariant
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ) :
    (∑ k : {d : ℕ // d ≤ n},
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩) =
      ∑ k : {d : ℕ // d ≤ n}, F k := by
  classical
  let e : {d : ℕ // d ≤ n} ≃ {d : ℕ // d ≤ n} :=
    Equiv.ofBijective
      (fun k : {d : ℕ // d ≤ n} =>
        (⟨indexedHodgeDegree n k.1 q, by
          simp [indexedHodgeDegree, physicalHodgeDegree]⟩ :
          {d : ℕ // d ≤ n}))
      (indexedHodgeDegree_bounded_involution_bijective n q)
  simpa [e] using
    (Equiv.sum_comp e (fun k : {d : ℕ // d ≤ n} => F k))


/-- The finite Hodge-degree complement also preserves the product of
an arbitrary complex-valued observable over the complete bounded
degree spectrum. This is the multiplicative counterpart of the finite
sum invariance and gives a determinant-like aggregate invariant under
the degree-reversing involution.

**Assumptions:** a natural physical dimension, an angular label, and
an arbitrary complex-valued function on the bounded degree subtype.
No nonvanishing, positivity, or geometric Hodge-operator assumption
is required. -/
theorem indexedHodgeDegree_bounded_finite_product_invariant
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ) :
    (∏ k : {d : ℕ // d ≤ n},
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩) =
      ∏ k : {d : ℕ // d ≤ n}, F k := by
  classical
  let e : {d : ℕ // d ≤ n} ≃ {d : ℕ // d ≤ n} :=
    Equiv.ofBijective
      (fun k : {d : ℕ // d ≤ n} =>
        (⟨indexedHodgeDegree n k.1 q, by
          simp [indexedHodgeDegree, physicalHodgeDegree]⟩ :
          {d : ℕ // d ≤ n}))
      (indexedHodgeDegree_bounded_involution_bijective n q)
  simpa [e] using
    (Equiv.prod_comp e (fun k : {d : ℕ // d ≤ n} => F k))


/-- The degree-reversing Hodge complement has exactly one fixed degree
if and only if the physical dimension is even. The unique fixed degree
is the middle degree n / 2; this is a finite degree-level
self-complementarity criterion, not a claim about existence of
self-dual differential forms.

**Assumptions:** a natural physical dimension and any angular label.
The degree ranges over the finite subtype of natural numbers bounded
by the physical dimension; no geometric Hodge operator or orientation
is assumed. -/
theorem indexedHodgeDegree_bounded_fixed_point_existsUnique_iff_even
    (n : ℕ) (q : AngularDomain) :
    (∃! k : {d : ℕ // d ≤ n},
      indexedHodgeDegree n k.1 q = k.1) ↔ Even n := by
  constructor
  · rintro ⟨k, hk, huniq⟩
    change n - k.1 = k.1 at hk
    refine ⟨k.1, ?_⟩
    omega
  · rintro ⟨m, hm⟩
    refine ⟨⟨m, ?_⟩, ?_, ?_⟩
    · omega
    · change n - m = m
      omega
    · intro k hk
      apply Subtype.ext
      change n - k.1 = k.1 at hk
      show k.1 = m
      omega

/-- A bounded degree is fixed by the finite Hodge complement
exactly when the physical dimension is twice that degree. This
identifies the fixed degree itself, rather than merely asserting that
some unique fixed degree exists.

**Assumptions:** a natural physical dimension, an angular label, and
a degree bounded by the physical dimension. No geometric Hodge
operator or orientation is assumed. -/
theorem indexedHodgeDegree_bounded_fixed_degree_iff_dimension_twice_degree
    (n : ℕ) (q : AngularDomain) (k : {d : ℕ // d ≤ n}) :
    indexedHodgeDegree n k.1 q = k.1 ↔ n = 2 * k.1 := by
  change n - k.1 = k.1 ↔ n = 2 * k.1
  omega



/-- The number of self-complementary degrees in the finite Hodge
degree interval is exactly one in even physical dimension and zero
in odd physical dimension. In the even case the sole fixed degree is
the middle degree; in the odd case there is no fixed degree.

**Assumptions:** a natural physical dimension and any angular label.
This counts fixed points of the degree-complement involution on the
finite subtype of degrees bounded by the physical dimension; it does
not assert the existence of self-dual differential forms. -/
theorem indexedHodgeDegree_bounded_fixed_point_card_eq_one_iff_even
    (n : ℕ) (q : AngularDomain) :
    Fintype.card
      {k : {d : ℕ // d ≤ n} //
        indexedHodgeDegree n k.1 q = k.1} =
      if Even n then 1 else 0 := by
  classical
  by_cases hn : Even n
  · have hex :=
      (indexedHodgeDegree_bounded_fixed_point_existsUnique_iff_even
        n q).2 hn
    rcases hex with ⟨k, hk, huniq⟩
    have hcard :
        Fintype.card
          {k : {d : ℕ // d ≤ n} //
            indexedHodgeDegree n k.1 q = k.1} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨k, hk⟩, ?_⟩
      intro x
      apply Subtype.ext
      exact huniq x.1 x.2
    simp [hn, hcard]
  · have hno :
        IsEmpty
          {k : {d : ℕ // d ≤ n} //
            indexedHodgeDegree n k.1 q = k.1} := by
      refine ⟨fun x => ?_⟩
      have hEven : Even n := by
        refine ⟨x.1.1, ?_⟩
        have hx := x.2
        change n - x.1.1 = x.1.1 at hx
        omega
      exact hn hEven
    have hcard :
        Fintype.card
          {k : {d : ℕ // d ≤ n} //
            indexedHodgeDegree n k.1 q = k.1} = 0 :=
      Fintype.card_eq_zero_iff.mpr hno
    simp [hn, hcard]


/--
Any complex observable that changes sign under finite Hodge-degree
complementation has zero aggregate over the complete bounded degree
spectrum. Complementary degrees cancel in pairs, while a possible
middle-degree fixed point is forced to contribute zero by the same
antisymmetry.

**Assumptions:** a natural physical dimension, an angular label, and
an arbitrary complex-valued observable on degrees bounded by that
dimension, satisfying pointwise sign reversal under degree
complementation. No geometric Hodge operator or positivity condition
is assumed.
-/
theorem indexedHodgeDegree_bounded_antisymmetric_observable_sum_eq_zero
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ)
    (hanti : ∀ k,
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = -F k) :
    (∑ k : {d : ℕ // d ≤ n}, F k) = 0 := by
  classical
  have hsum :=
    indexedHodgeDegree_bounded_finite_sum_invariant n q F
  have hneg :
      (∑ k : {d : ℕ // d ≤ n}, F k) =
        -(∑ k : {d : ℕ // d ≤ n}, F k) := by
    calc
      (∑ k : {d : ℕ // d ≤ n}, F k) =
          ∑ k : {d : ℕ // d ≤ n},
            F ⟨indexedHodgeDegree n k.1 q, by
              simp [indexedHodgeDegree, physicalHodgeDegree]⟩ := hsum.symm
      _ = ∑ k : {d : ℕ // d ≤ n}, -F k := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hanti k
      _ = -(∑ k : {d : ℕ // d ≤ n}, F k) := by simp
  have hdouble :
      (2 : ℂ) * (∑ k : {d : ℕ // d ≤ n}, F k) = 0 := by
    calc
      (2 : ℂ) * (∑ k : {d : ℕ // d ≤ n}, F k) =
          (∑ k : {d : ℕ // d ≤ n}, F k) +
            (∑ k : {d : ℕ // d ≤ n}, F k) := by ring
      _ = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp hdouble).resolve_left (by norm_num)


/--
A finite Hodge-degree observable transforming by a nontrivial scalar
under degree complementation has zero aggregate over the complete
bounded degree spectrum. This is a character-selection rule: the
complementation-invariant finite sum can support only the trivial
scalar character.

**Assumptions:** a natural physical dimension, an angular label, a
complex-valued observable on the bounded degree subtype, and a fixed
complex scalar distinct from one such that complementation multiplies
the observable by that scalar at every degree. No nonvanishing,
positivity, or geometric Hodge-operator assumption is required.
-/
theorem indexedHodgeDegree_bounded_eigen_observable_sum_eq_zero
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ) (c : ℂ) (hc : c ≠ 1)
    (hcharacter : ∀ k,
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = c * F k) :
    (∑ k : {d : ℕ // d ≤ n}, F k) = 0 := by
  classical
  have hsum :=
    indexedHodgeDegree_bounded_finite_sum_invariant n q F
  have hscale :
      (∑ k : {d : ℕ // d ≤ n}, F k) =
        c * (∑ k : {d : ℕ // d ≤ n}, F k) := by
    calc
      (∑ k : {d : ℕ // d ≤ n}, F k) =
          ∑ k : {d : ℕ // d ≤ n},
            F ⟨indexedHodgeDegree n k.1 q, by
              simp [indexedHodgeDegree, physicalHodgeDegree]⟩ := hsum.symm
      _ = ∑ k : {d : ℕ // d ≤ n}, c * F k := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hcharacter k
      _ = c * (∑ k : {d : ℕ // d ≤ n}, F k) := by
        rw [← Finset.mul_sum]
  have hzero :
      (1 - c) * (∑ k : {d : ℕ // d ≤ n}, F k) = 0 := by
    linear_combination hscale
  have hnonzero : 1 - c ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hc)
  exact (mul_eq_zero.mp hzero).resolve_left hnonzero


/--
The involutive Hodge-degree complement permits only the two scalar
characters whose square is one. More precisely, if an observable is
multiplied by a fixed complex scalar under complementation, then
either that scalar is an involutive character (its square is one),
or the observable vanishes at every admissible degree.

**Assumptions:** a natural physical dimension, an angular label, a
complex-valued observable on the bounded degree subtype, and a fixed
complex scalar describing its transformation under degree
complementation. No nonvanishing, positivity, or geometric
Hodge-operator assumption is required.
-/
theorem indexedHodgeDegree_bounded_eigen_observable_character_forces_zero_or_involution
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ) (c : ℂ)
    (hcharacter : ∀ k,
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = c * F k) :
    c ^ 2 = 1 ∨ ∀ k : {d : ℕ // d ≤ n}, F k = 0 := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  have hcomp (k : {d : ℕ // d ≤ n}) : comp (comp k) = k := by
    apply Subtype.ext
    change indexedHodgeDegree n
      (indexedHodgeDegree n k.1 q) q = k.1
    exact indexedHodgeDegree_double_complement n k.1 k.2 q
  by_cases hc : c ^ 2 = 1
  · exact Or.inl hc
  · right
    intro k
    have hfirst : F (comp k) = c * F k := by
      simpa [comp] using hcharacter k
    have hsecond : F k = c * F (comp k) := by
      have h := hcharacter (comp k)
      change F (comp (comp k)) = c * F (comp k) at h
      rw [hcomp k] at h
      exact h
    have hmul : (1 - c ^ 2) * F k = 0 := by
      calc
        (1 - c ^ 2) * F k = F k - c * (c * F k) := by ring
        _ = 0 := by rw [← hfirst, ← hsecond]; ring
    have hcoef : 1 - c ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm hc)
    exact (mul_eq_zero.mp hmul).resolve_left hcoef


/--
The degree-complement involution transports the first degree moment
of any complex observable to the complementary degree moment. In
particular, this is the exact finite reflection identity relating
the observable sampled at complementary degrees to the original
observable weighted by the complementary degree.

**Assumptions:** a natural physical dimension, an angular label, and
an arbitrary complex-valued observable on the bounded degree subtype.
No positivity, normalization, or geometric Hodge-operator assumption
is required.
-/
theorem indexedHodgeDegree_bounded_complement_first_moment_transport
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ) :
    (∑ k : {d : ℕ // d ≤ n},
      (↑(n - k.1) : ℂ) * F k) =
    ∑ k : {d : ℕ // d ≤ n},
      (↑k.1 : ℂ) *
        F ⟨indexedHodgeDegree n k.1 q, by
          simp [indexedHodgeDegree, physicalHodgeDegree]⟩ := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  have hcomp (k : {d : ℕ // d ≤ n}) : comp (comp k) = k := by
    apply Subtype.ext
    change indexedHodgeDegree n
      (indexedHodgeDegree n k.1 q) q = k.1
    exact indexedHodgeDegree_double_complement n k.1 k.2 q
  let G : {d : ℕ // d ≤ n} → ℂ :=
    fun k => (↑k.1 : ℂ) * F (comp k)
  have hsum := indexedHodgeDegree_bounded_finite_sum_invariant n q G
  calc
    (∑ k : {d : ℕ // d ≤ n},
      (↑(n - k.1) : ℂ) * F k) =
        ∑ k : {d : ℕ // d ≤ n}, G (comp k) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [G, comp, indexedHodgeDegree, physicalHodgeDegree,
            hcomp, Nat.sub_sub_self k.2]
    _ = ∑ k : {d : ℕ // d ≤ n}, G k := hsum
    _ = ∑ k : {d : ℕ // d ≤ n},
          (↑k.1 : ℂ) *
            F ⟨indexedHodgeDegree n k.1 q, by
              simp [indexedHodgeDegree, physicalHodgeDegree]⟩ := by
          apply Finset.sum_congr rfl
          intro k hk
          rfl


/--
The finite Hodge-degree complement preserves the bilinear pairing
obtained by evaluating two arbitrary complex observables at opposite
complementary degrees and summing over the full bounded spectrum.
Equivalently, exchanging which observable is evaluated at the
complementary degree leaves this finite cross-pairing unchanged.

**Assumptions:** a natural physical dimension, an angular label, and
two arbitrary complex-valued observables on the bounded degree
subtype. No positivity, normalization, symmetry of the observables,
or geometric Hodge-operator assumption is required.
-/
theorem indexedHodgeDegree_bounded_bilinear_pairing_complement_symmetry
    (n : ℕ) (q : AngularDomain)
    (F G : {d : ℕ // d ≤ n} → ℂ) :
    (∑ k : {d : ℕ // d ≤ n},
      G ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ * F k) =
    ∑ k : {d : ℕ // d ≤ n},
      G k *
        F ⟨indexedHodgeDegree n k.1 q, by
          simp [indexedHodgeDegree, physicalHodgeDegree]⟩ := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  have hcomp (k : {d : ℕ // d ≤ n}) : comp (comp k) = k := by
    apply Subtype.ext
    change indexedHodgeDegree n
      (indexedHodgeDegree n k.1 q) q = k.1
    exact indexedHodgeDegree_double_complement n k.1 k.2 q
  let H : {d : ℕ // d ≤ n} → ℂ :=
    fun k => G k * F (comp k)
  have hsum := indexedHodgeDegree_bounded_finite_sum_invariant n q H
  calc
    (∑ k : {d : ℕ // d ≤ n}, G (comp k) * F k) =
        ∑ k : {d : ℕ // d ≤ n}, H (comp k) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [H, hcomp]
    _ = ∑ k : {d : ℕ // d ≤ n}, H k := hsum
    _ = ∑ k : {d : ℕ // d ≤ n}, G k * F (comp k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rfl



/--
The degree-complement involution transports the second degree moment
of any complex observable to the corresponding complementary-degree
moment. Thus the finite quadratic degree-weighted aggregate is exactly
preserved when the observable is reindexed by Hodge complementation.

**Assumptions:** a natural physical dimension, an angular label, and
an arbitrary complex-valued observable on the bounded degree subtype.
No positivity, normalization, or geometric Hodge-operator assumption
is required.
-/
theorem indexedHodgeDegree_bounded_complement_second_moment_transport
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ) :
    (∑ k : {d : ℕ // d ≤ n},
      (↑(n - k.1) : ℂ) ^ 2 * F k) =
    ∑ k : {d : ℕ // d ≤ n},
      (↑k.1 : ℂ) ^ 2 *
        F ⟨indexedHodgeDegree n k.1 q, by
          simp [indexedHodgeDegree, physicalHodgeDegree]⟩ := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  have hcomp (k : {d : ℕ // d ≤ n}) : comp (comp k) = k := by
    apply Subtype.ext
    change indexedHodgeDegree n
      (indexedHodgeDegree n k.1 q) q = k.1
    exact indexedHodgeDegree_double_complement n k.1 k.2 q
  let G : {d : ℕ // d ≤ n} → ℂ :=
    fun k => (↑k.1 : ℂ) ^ 2 * F (comp k)
  have hsum := indexedHodgeDegree_bounded_finite_sum_invariant n q G
  calc
    (∑ k : {d : ℕ // d ≤ n},
      (↑(n - k.1) : ℂ) ^ 2 * F k) =
        ∑ k : {d : ℕ // d ≤ n}, G (comp k) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [G, comp, indexedHodgeDegree, physicalHodgeDegree,
            hcomp, Nat.sub_sub_self k.2]
    _ = ∑ k : {d : ℕ // d ≤ n}, G k := hsum
    _ = ∑ k : {d : ℕ // d ≤ n},
          (↑k.1 : ℂ) ^ 2 *
            F ⟨indexedHodgeDegree n k.1 q, by
              simp [indexedHodgeDegree, physicalHodgeDegree]⟩ := by
          apply Finset.sum_congr rfl
          intro k hk
          rfl



/--
A complement-invariant observable has zero first moment about the
middle degree of the finite Hodge spectrum. The degree-complement
involution reverses the centered degree coordinate while leaving
such an observable unchanged, so its signed centered aggregate
cancels exactly.

**Assumptions:** a natural physical dimension, an angular label, and
an arbitrary complex-valued observable on the bounded degree subtype
that is invariant under degree complementation. No positivity,
normalization, or geometric Hodge-operator assumption is required.
-/
theorem indexedHodgeDegree_bounded_complement_even_observable_centered_first_moment_eq_zero
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ)
    (hinvariant : ∀ k,
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = F k) :
    (∑ k : {d : ℕ // d ≤ n},
      ((2 : ℂ) * (↑k.1 : ℂ) - ↑n) * F k) = 0 := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  have hcomp (k : {d : ℕ // d ≤ n}) : comp (comp k) = k := by
    apply Subtype.ext
    change indexedHodgeDegree n
      (indexedHodgeDegree n k.1 q) q = k.1
    exact indexedHodgeDegree_double_complement n k.1 k.2 q
  let H : {d : ℕ // d ≤ n} → ℂ :=
    fun k => ((2 : ℂ) * (↑k.1 : ℂ) - ↑n) * F k
  have hsum := indexedHodgeDegree_bounded_finite_sum_invariant n q H
  have hneg :
      (∑ k : {d : ℕ // d ≤ n}, H k) =
        -(∑ k : {d : ℕ // d ≤ n}, H k) := by
    calc
      (∑ k : {d : ℕ // d ≤ n}, H k) =
          ∑ k : {d : ℕ // d ≤ n}, H (comp k) := hsum.symm
      _ = ∑ k : {d : ℕ // d ≤ n}, -H k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hinv : F (comp k) = F k := by
          simpa [comp] using hinvariant k
        calc
          H (comp k) =
              ((2 : ℂ) * (↑(n - k.1) : ℂ) - ↑n) * F k := by
                have hdeg : (comp k).1 = n - k.1 := by
                  simp [comp, indexedHodgeDegree, physicalHodgeDegree]
                simp only [H]
                rw [hdeg, hinv]
          _ = -H k := by
                simp only [H]
                rw [Nat.cast_sub k.2]
                push_cast
                ring
      _ = -(∑ k : {d : ℕ // d ≤ n}, H k) := by simp
  have hdouble :
      (2 : ℂ) * (∑ k : {d : ℕ // d ≤ n}, H k) = 0 := by
    calc
      (2 : ℂ) * (∑ k : {d : ℕ // d ≤ n}, H k) =
          (∑ k : {d : ℕ // d ≤ n}, H k) +
            (∑ k : {d : ℕ // d ≤ n}, H k) := by ring
      _ = 0 := by linear_combination hneg
  have hzero : (∑ k : {d : ℕ // d ≤ n}, H k) = 0 :=
    (mul_eq_zero.mp hdouble).resolve_left (by norm_num)
  simpa [H] using hzero


/--
The complete finite two-point aggregate of an arbitrary complex
observable on pairs of Hodge degrees is unchanged when the degree
complement is applied independently in both arguments. This gives a
simultaneous reindexing law for finite pair-correlation or interaction
kernels, without requiring symmetry or factorization of the kernel.

**Assumptions:** a natural physical dimension, an angular label, and
an arbitrary complex-valued function on pairs of degrees bounded by
that dimension. No symmetry, positivity, normalization, or geometric
Hodge-operator assumption is required.
-/
theorem indexedHodgeDegree_bounded_double_sum_simultaneous_complement_invariant
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} → ℂ) :
    (∑ k : {d : ℕ // d ≤ n},
      ∑ l : {d : ℕ // d ≤ n},
        F
          ⟨indexedHodgeDegree n k.1 q, by
            simp [indexedHodgeDegree, physicalHodgeDegree]⟩
          ⟨indexedHodgeDegree n l.1 q, by
            simp [indexedHodgeDegree, physicalHodgeDegree]⟩) =
    ∑ k : {d : ℕ // d ≤ n},
      ∑ l : {d : ℕ // d ≤ n}, F k l := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  let G : {d : ℕ // d ≤ n} → ℂ :=
    fun k => ∑ l : {d : ℕ // d ≤ n}, F k l
  have hinner (k : {d : ℕ // d ≤ n}) :
      (∑ l : {d : ℕ // d ≤ n}, F (comp k) (comp l)) =
        ∑ l : {d : ℕ // d ≤ n}, F (comp k) l := by
    simpa [comp] using
      (indexedHodgeDegree_bounded_finite_sum_invariant n q
        (fun l : {d : ℕ // d ≤ n} => F (comp k) l))
  calc
    (∑ k : {d : ℕ // d ≤ n},
      ∑ l : {d : ℕ // d ≤ n}, F (comp k) (comp l)) =
        ∑ k : {d : ℕ // d ≤ n}, G (comp k) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hinner k
    _ = ∑ k : {d : ℕ // d ≤ n}, G k :=
      indexedHodgeDegree_bounded_finite_sum_invariant n q G
    _ = ∑ k : {d : ℕ // d ≤ n},
          ∑ l : {d : ℕ // d ≤ n}, F k l := by
          apply Finset.sum_congr rfl
          intro k hk
          rfl


/--
Any finite observable that is invariant under degree complementation,
when paired with an observable that changes sign under the same
involution, has zero total pairing. This cancellation principle
covers all antisymmetric degree statistics, not only the centered
first moment, and allows arbitrary complex-valued observables.

**Assumptions:** a natural physical dimension, an angular label,
a complex-valued complement-invariant observable, and a complex-valued
complement-antisymmetric observable on the bounded finite degree
subtype. No positivity, normalization, or geometric Hodge-operator
assumption is required.
-/
theorem indexedHodgeDegree_bounded_antisymmetric_observable_weighted_sum_eq_zero
    (n : ℕ) (q : AngularDomain)
    (F g : {d : ℕ // d ≤ n} → ℂ)
    (hF : ∀ k,
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = F k)
    (hg : ∀ k,
      g ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = -g k) :
    (∑ k : {d : ℕ // d ≤ n}, g k * F k) = 0 := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  have hcomp (k : {d : ℕ // d ≤ n}) : comp (comp k) = k := by
    apply Subtype.ext
    change indexedHodgeDegree n
      (indexedHodgeDegree n k.1 q) q = k.1
    exact indexedHodgeDegree_double_complement n k.1 k.2 q
  let H : {d : ℕ // d ≤ n} → ℂ := fun k => g k * F k
  have hsum := indexedHodgeDegree_bounded_finite_sum_invariant n q H
  have hneg :
      (∑ k : {d : ℕ // d ≤ n}, H k) =
        -(∑ k : {d : ℕ // d ≤ n}, H k) := by
    calc
      (∑ k : {d : ℕ // d ≤ n}, H k) =
          ∑ k : {d : ℕ // d ≤ n}, H (comp k) := hsum.symm
      _ = ∑ k : {d : ℕ // d ≤ n}, -H k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hga : g (comp k) = -g k := by
          simpa [comp] using hg k
        have hfa : F (comp k) = F k := by
          simpa [comp] using hF k
        simp only [H, hga, hfa]
        ring
      _ = -(∑ k : {d : ℕ // d ≤ n}, H k) := by simp
  have hdouble :
      (2 : ℂ) * (∑ k : {d : ℕ // d ≤ n}, H k) = 0 := by
    calc
      (2 : ℂ) * (∑ k : {d : ℕ // d ≤ n}, H k) =
          (∑ k : {d : ℕ // d ≤ n}, H k) +
            (∑ k : {d : ℕ // d ≤ n}, H k) := by ring
      _ = 0 := by linear_combination hneg
  have hzero : (∑ k : {d : ℕ // d ≤ n}, H k) = 0 :=
    (mul_eq_zero.mp hdouble).resolve_left (by norm_num)
  simpa [H] using hzero


/--
Two finite observables transforming by scalar characters under
Hodge-degree complementation have zero total bilinear pairing whenever
the product of their characters is not one. This extends the
invariant/antisymmetric cancellation rule to arbitrary complex
characters and to two independently transforming observables.

**Assumptions:** a natural physical dimension, an angular label,
two complex-valued observables on the bounded finite degree subtype,
two fixed complex character scalars, and pointwise character laws
under degree complementation. The product of the character scalars
must differ from one. No positivity, normalization, or geometric
Hodge-operator assumption is required.
-/
theorem indexedHodgeDegree_bounded_two_character_pairing_zero_of_product_ne_one
    (n : ℕ) (q : AngularDomain)
    (F G : {d : ℕ // d ≤ n} → ℂ) (c d : ℂ)
    (hF : ∀ k,
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = c * F k)
    (hG : ∀ k,
      G ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = d * G k)
    (hcd : c * d ≠ 1) :
    (∑ k : {d : ℕ // d ≤ n}, F k * G k) = 0 := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  let H : {d : ℕ // d ≤ n} → ℂ := fun k => F k * G k
  have hsum := indexedHodgeDegree_bounded_finite_sum_invariant n q H
  have hscale :
      (∑ k : {d : ℕ // d ≤ n}, H k) =
        (c * d) * (∑ k : {d : ℕ // d ≤ n}, H k) := by
    calc
      (∑ k : {d : ℕ // d ≤ n}, H k) =
          ∑ k : {d : ℕ // d ≤ n}, H (comp k) := hsum.symm
      _ = ∑ k : {d : ℕ // d ≤ n}, (c * d) * H k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hfk : F (comp k) = c * F k := by
          simpa [comp] using hF k
        have hgk : G (comp k) = d * G k := by
          simpa [comp] using hG k
        simp only [H, hfk, hgk]
        ring
      _ = (c * d) * (∑ k : {d : ℕ // d ≤ n}, H k) := by
        rw [← Finset.mul_sum]
  have hzero :
      (1 - c * d) * (∑ k : {d : ℕ // d ≤ n}, H k) = 0 := by
    linear_combination hscale
  have hcoef : 1 - c * d ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hcd)
  have hsumzero :
      (∑ k : {d : ℕ // d ≤ n}, H k) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hcoef
  simpa [H] using hsumzero


end CRPCRD.Omnidirectional

namespace CRPCRD.Omnidirectional

/-- For a complement-invariant complex observable on the finite
Hodge-degree spectrum, the centered cubic degree moment vanishes.
The degree-complement involution reverses the centered degree
coordinate, so its odd cubic contribution cancels in the finite sum.

**Assumptions:** a natural physical dimension, an angular label, and
an arbitrary complex-valued observable on the bounded degree subtype
that is invariant under degree complementation. No positivity,
normalization, or geometric Hodge-operator assumption is required. -/
theorem indexedHodgeDegree_bounded_complement_even_observable_centered_cubic_moment_eq_zero
    (n : ℕ) (q : AngularDomain)
    (F : {d : ℕ // d ≤ n} → ℂ)
    (hinvariant : ∀ k,
      F ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩ = F k) :
    (∑ k : {d : ℕ // d ≤ n},
      ((2 : ℂ) * (↑k.1 : ℂ) - ↑n) ^ 3 * F k) = 0 := by
  classical
  let comp : {d : ℕ // d ≤ n} → {d : ℕ // d ≤ n} :=
    fun k =>
      ⟨indexedHodgeDegree n k.1 q, by
        simp [indexedHodgeDegree, physicalHodgeDegree]⟩
  have hcomp (k : {d : ℕ // d ≤ n}) : comp (comp k) = k := by
    apply Subtype.ext
    change indexedHodgeDegree n
      (indexedHodgeDegree n k.1 q) q = k.1
    exact indexedHodgeDegree_double_complement n k.1 k.2 q
  let H : {d : ℕ // d ≤ n} → ℂ :=
    fun k => ((2 : ℂ) * (↑k.1 : ℂ) - ↑n) ^ 3 * F k
  have hsum := indexedHodgeDegree_bounded_finite_sum_invariant n q H
  have hneg :
      (∑ k : {d : ℕ // d ≤ n}, H k) =
        -(∑ k : {d : ℕ // d ≤ n}, H k) := by
    calc
      (∑ k : {d : ℕ // d ≤ n}, H k) =
          ∑ k : {d : ℕ // d ≤ n}, H (comp k) := hsum.symm
      _ = ∑ k : {d : ℕ // d ≤ n}, -H k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hinv : F (comp k) = F k := by
          simpa [comp] using hinvariant k
        calc
          H (comp k) =
              ((2 : ℂ) * (↑(n - k.1) : ℂ) - ↑n) ^ 3 * F k := by
                have hdeg : (comp k).1 = n - k.1 := by
                  simp [comp, indexedHodgeDegree, physicalHodgeDegree]
                simp only [H]
                rw [hdeg, hinv]
          _ = -H k := by
                simp only [H]
                rw [Nat.cast_sub k.2]
                push_cast
                ring
      _ = -(∑ k : {d : ℕ // d ≤ n}, H k) := by simp
  have hdouble :
      (2 : ℂ) * (∑ k : {d : ℕ // d ≤ n}, H k) = 0 := by
    calc
      (2 : ℂ) * (∑ k : {d : ℕ // d ≤ n}, H k) =
          (∑ k : {d : ℕ // d ≤ n}, H k) +
            (∑ k : {d : ℕ // d ≤ n}, H k) := by ring
      _ = 0 := by linear_combination hneg
  have hzero : (∑ k : {d : ℕ // d ≤ n}, H k) = 0 :=
    (mul_eq_zero.mp hdouble).resolve_left (by norm_num)
  simpa [H] using hzero

end CRPCRD.Omnidirectional
