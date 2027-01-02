import Mathlib

/-!
# Finite overlap gluing from a normalized cocycle

A finite algebraic model of the local-to-global compatibility
 described in Proposition 4.4 of the omnidirectional CRD paper.

For a finite family of local frames, a normalized unitary transition
cocycle determines one reference-relative frame factor at every
patch. The cocycle identity reconstructs every transition from those
factors, exhibiting the finite system as a coboundary. This is an
algebraic finite-index result; it does not construct a topological
open cover, continuous line bundle, or sheaf-theoretic gluing theorem.
-/

namespace CRPCRD.Omnidirectional

/-- A finite family of complex transition factors between patches. -/
abbrev FiniteTransitionSystem (N : ℕ) := Fin N → Fin N → ℂ

/-- The reference-relative frame factor obtained by transporting
each patch to the distinguished patch `0`. -/
def finiteReferenceFrameFactor {N : ℕ} [NeZero N]
    (g : FiniteTransitionSystem N) (i : Fin N) : ℂ :=
  g i 0

/-- A unitary transition system whose transitions compose exactly
along every triple of patches is a coboundary relative to patch `0`. -/
theorem finiteTransitionCocycle_is_coboundary
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1) :
    ∀ i j,
      g i j =
        finiteReferenceFrameFactor g i *
          star (finiteReferenceFrameFactor g j) := by
  intro i j
  unfold finiteReferenceFrameFactor
  calc
    g i j = g i j * 1 := by ring
    _ = g i j * (g j 0 * star (g j 0)) := by
      rw [hunit j]
    _ = (g i j * g j 0) * star (g j 0) := by ring
    _ = g i 0 * star (g j 0) := by
      rw [hcompose i j 0]

/-- Under unitary normalization at the reference patch, the full
triple-composition law is equivalent to reconstruction of every
transition from the two reference-relative frame factors. This gives
an exact finite algebraic characterization of when the transition
system is a reference-based coboundary.

**Assumptions:** a finite nonempty patch index, a complex transition
system, and unitary normalization of each transition to the reference
patch. -/
theorem finiteTransitionCocycle_composition_iff_reference_factorization
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1) :
    (∀ i j k, g i j * g j k = g i k) ↔
      ∀ i j, g i j = g i 0 * star (g j 0) := by
  constructor
  · intro hcompose
    exact finiteTransitionCocycle_is_coboundary g hcompose hunit
  · intro hfactor i j k
    rw [hfactor i j, hfactor j k]
    have hunit' : star (g j 0) * g j 0 = 1 := by
      simpa [mul_comm] using hunit j
    calc
      (g i 0 * star (g j 0)) *
          (g j 0 * star (g k 0)) =
        g i 0 * (star (g j 0) * g j 0) *
          star (g k 0) := by ring
      _ = g i 0 * star (g k 0) := by rw [hunit']; ring
      _ = g i k := by rw [← hfactor i k]


/-- The finite complex transition cocycle law is equivalent to
factorization by reference transitions even without unitary
normalization. Nonvanishing of each reference transition is enough
to use its multiplicative inverse; the factors need not have unit
modulus.

**Assumptions:** a finite nonempty patch index, an arbitrary complex
transition system, and nonzero transitions from every patch to the
reference patch 0. -/
theorem finiteTransitionCocycle_composition_iff_nonzero_reference_factorization
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hnonzero : ∀ j, g j 0 ≠ 0) :
    (∀ i j k, g i j * g j k = g i k) ↔
      ∀ i j, g i j = g i 0 * (g j 0)⁻¹ := by
  constructor
  · intro hcompose i j
    calc
      g i j = g i j * (g j 0 * (g j 0)⁻¹) := by
        rw [mul_inv_cancel₀ (hnonzero j)]
        ring
      _ = (g i j * g j 0) * (g j 0)⁻¹ := by ring
      _ = g i 0 * (g j 0)⁻¹ := by rw [hcompose i j 0]
  · intro hfactor i j k
    rw [hfactor i j, hfactor j k]
    calc
      (g i 0 * (g j 0)⁻¹) *
          (g j 0 * (g k 0)⁻¹) =
        g i 0 * ((g j 0)⁻¹ * g j 0) *
          (g k 0)⁻¹ := by ring
      _ = g i 0 * (g k 0)⁻¹ := by
        rw [inv_mul_cancel₀ (hnonzero j)]
        ring
      _ = g i k := by rw [← hfactor i k]


/-- In the reference frame, all transition factors become the
identity after removing the recovered local frame factors. -/
theorem finiteTransitionCocycle_trivialized
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1) :
    ∀ i j,
      star (finiteReferenceFrameFactor g i) *
        g i j * finiteReferenceFrameFactor g j = 1 := by
  intro i j
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i j]
  unfold finiteReferenceFrameFactor
  have hi : star (g i 0) * g i 0 = 1 := by
    simpa [mul_comm] using hunit i
  have hj : star (g j 0) * g j 0 = 1 := by
    simpa [mul_comm] using hunit j
  calc
    star (g i 0) *
        (g i 0 * star (g j 0)) * g j 0 =
      (star (g i 0) * g i 0) *
        (star (g j 0) * g j 0) := by ring
    _ = 1 := by rw [hi, hj]; norm_num

/-- Every diagonal transition is the identity, as follows from the
reference-frame factorization and unitary normalization. -/
theorem finiteTransitionCocycle_diagonal
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1)
    (i : Fin N) :
    g i i = 1 := by
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i i]
  exact hunit i

/-- Oppositely oriented transitions are mutual inverses. -/
theorem finiteTransitionCocycle_reverse
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hunit : ∀ j, g j 0 * star (g j 0) = 1)
    (i j : Fin N) :
    g i j * g j i = 1 := by
  rw [finiteTransitionCocycle_is_coboundary g hcompose hunit i j,
    finiteTransitionCocycle_is_coboundary g hcompose hunit j i]
  calc
    (g i 0 * star (g j 0)) *
        (g j 0 * star (g i 0)) =
      (g i 0 * star (g i 0)) *
        (g j 0 * star (g j 0)) := by ring
    _ = 1 := by rw [hunit i, hunit j]; norm_num


/-- Uniqueness of normalized finite cocycle trivializations up to a
single global phase. If two unitary families both factor the same
transition system, their patchwise factors differ by one common
unit-modulus scalar, rather than by patch-dependent phases.

**Assumptions:** a finite nonempty patch index, a transition system,
and two pointwise unitary factor families that both reconstruct every
transition as a factor times the conjugate of the target factor. -/
theorem finiteTransitionCocycle_reference_factorization_unique_up_to_global_phase
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (f h : Fin N → ℂ)
    (hf : ∀ i j, g i j = f i * star (f j))
    (hh : ∀ i j, g i j = h i * star (h j))
    (hunit : ∀ i, f i * star (f i) = 1)
    (hhunit : ∀ i, h i * star (h i) = 1) :
    ∃ c : ℂ, c * star c = 1 ∧ ∀ i, h i = f i * c := by
  refine ⟨star (f 0) * h 0, ?_, ?_⟩
  · have hf0' : star (f 0) * f 0 = 1 := by
      simpa [mul_comm] using hunit 0
    have hh0 := hhunit 0
    calc
      (star (f 0) * h 0) * star (star (f 0) * h 0) =
          (star (f 0) * f 0) * (h 0 * star (h 0)) := by
            simp only [star_mul, star_star]
            ring
      _ = 1 := by rw [hf0', hh0]; norm_num
  · intro i
    have hh0' : star (h 0) * h 0 = 1 := by
      simpa [mul_comm] using hhunit 0
    have heq : f i * star (f 0) = h i * star (h 0) := by
      rw [← hf i 0, ← hh i 0]
    calc
      h i = h i * (star (h 0) * h 0) := by rw [hh0']; ring
      _ = (h i * star (h 0)) * h 0 := by ring
      _ = (f i * star (f 0)) * h 0 := by rw [← heq]
      _ = f i * (star (f 0) * h 0) := by ring


/-- Two unitary finite frame factorizations describe the same
transition system exactly when their local frame factors differ by
one common unit phase. This is the complete gauge-uniqueness criterion:
the forward implication is rigidity of normalized trivializations,
and the reverse implication shows that a global phase is invisible
to every transition.

**Assumptions:** a finite nonempty patch index, a complex transition
system, two unit-modulus frame families, and exact factorization of
the transitions by each family. -/
theorem finiteTransitionCocycle_same_factorization_iff_global_phase
    {N : ℕ} [NeZero N] (f h : Fin N → ℂ)
    (hunit : ∀ i, f i * star (f i) = 1)
    (hhunit : ∀ i, h i * star (h i) = 1) :
    (∀ i j, f i * star (f j) = h i * star (h j)) ↔
      ∃ c : ℂ, c * star c = 1 ∧ ∀ i, h i = f i * c := by
  constructor
  · intro hsame
    exact finiteTransitionCocycle_reference_factorization_unique_up_to_global_phase
      (fun i j => f i * star (f j)) f h
      (fun i j => rfl) hsame hunit hhunit
  · rintro ⟨c, hc, hrel⟩ i j
    calc
      f i * star (f j) =
          f i * (c * star c) * star (f j) := by rw [hc]; ring
      _ = (f i * c) * star (f j * c) := by
            simp only [star_mul]
            ring
      _ = h i * star (h j) := by rw [← hrel i, ← hrel j]

/-- Two finite complex reference-frame factorizations with nonzero
local factors describe the same transition system exactly when they
differ by one common nonzero complex scalar. Unlike the unitary
uniqueness criterion above, this result does not normalize the factors
to unit modulus.

**Assumptions:** a finite nonempty patch index, a complex transition
system, two everywhere-nonzero complex frame families, and exact
inverse-factorization of every transition by each family. -/
theorem finiteTransitionCocycle_same_factorization_iff_nonzero_global_scalar
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (f h : Fin N → ℂ)
    (hf : ∀ i j, g i j = f i * (f j)⁻¹)
    (hh : ∀ i j, g i j = h i * (h j)⁻¹)
    (hf0 : ∀ i, f i ≠ 0) (hh0 : ∀ i, h i ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, h i = f i * c := by
  let c : ℂ := h 0 * (f 0)⁻¹
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (hh0 0) (inv_ne_zero (hf0 0))
  refine ⟨c, hc, ?_⟩
  intro i
  have hratio : f i * (f 0)⁻¹ = h i * (h 0)⁻¹ := by
    rw [← hf i 0, ← hh i 0]
  have hcross : f i * h 0 = h i * f 0 := by
    field_simp [hf0 0, hh0 0] at hratio
    exact hratio
  dsimp [c]
  calc
    h i = h i * (f 0 * (f 0)⁻¹) := by
      rw [mul_inv_cancel₀ (hf0 0)]
      ring
    _ = (h i * f 0) * (f 0)⁻¹ := by ring
    _ = (f i * h 0) * (f 0)⁻¹ := by rw [← hcross]
    _ = f i * (h 0 * (f 0)⁻¹) := by ring


/-- Pointwise products of two finite nonvanishing transition
factorizations are again a finite transition factorization, with the
local frame factors multiplied pointwise. This is the closure law
under tensor-product composition of rank-one transition data.

**Assumptions:** a finite nonempty patch index, two complex transition
systems, two everywhere-nonzero complex frame families, and exact
inverse-factorizations for both systems. -/
theorem finiteTransitionCocycle_pointwise_product_factorization
    {N : ℕ} [NeZero N]
    (g h : FiniteTransitionSystem N)
    (f k : Fin N → ℂ)
    (hf : ∀ i j, g i j = f i * (f j)⁻¹)
    (hh : ∀ i j, h i j = k i * (k j)⁻¹)
    (hf0 : ∀ i, f i ≠ 0) (hk0 : ∀ i, k i ≠ 0) :
    ∀ i j,
      g i j * h i j =
        (f i * k i) * ((f j * k j)⁻¹) := by
  intro i j
  rw [hf i j, hh i j]
  calc
    (f i * (f j)⁻¹) * (k i * (k j)⁻¹) =
        (f i * k i) * ((f j)⁻¹ * (k j)⁻¹) := by ring
    _ = (f i * k i) * ((f j * k j)⁻¹) := by
      field_simp [hf0 j, hk0 j]


/-- Without unitary normalization, the multiplicative cocycle law and
nonzero reference transitions still force identity diagonal
transitions and mutual inversion of oppositely oriented transitions.
These are the finite groupoid normalization laws for a complex
nonvanishing transition system.

**Assumptions:** a finite nonempty patch index, a complex transition
system satisfying triple composition, and nonzero transitions to the
reference patch 0. -/
theorem finiteTransitionCocycle_nonzero_groupoid_normalization
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (hnonzero : ∀ j, g j 0 ≠ 0) :
    (∀ i, g i i = 1) ∧
      (∀ i j, g i j * g j i = 1) := by
  have hfactor :=
    (finiteTransitionCocycle_composition_iff_nonzero_reference_factorization
      g hnonzero).mp hcompose
  constructor
  · intro i
    rw [hfactor i i]
    exact mul_inv_cancel₀ (hnonzero i)
  · intro i j
    rw [hfactor i j, hfactor j i]
    calc
      (g i 0 * (g j 0)⁻¹) *
          (g j 0 * (g i 0)⁻¹) =
        g i 0 * ((g j 0)⁻¹ * g j 0) *
          (g i 0)⁻¹ := by ring
      _ = 1 := by
        rw [inv_mul_cancel₀ (hnonzero j)]
        simpa using mul_inv_cancel₀ (hnonzero i)


/-- The finite multiplicative cocycle law is equivalent to
factorization through any chosen reference patch, not only the
distinguished patch `0`. The reference patch may be arbitrary,
provided every transition into it is nonzero. This makes the
reference-frame reconstruction independent of the choice of anchor.

**Assumptions:** a finite nonempty patch index, a complex transition
system, an arbitrary reference patch, and nonzero transitions from
every patch to that reference. -/
theorem finiteTransitionCocycle_composition_iff_arbitrary_reference_factorization
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (r : Fin N) (hnonzero : ∀ j, g j r ≠ 0) :
    (∀ i j k, g i j * g j k = g i k) ↔
      ∀ i j, g i j = g i r * (g j r)⁻¹ := by
  constructor
  · intro hcompose i j
    calc
      g i j = g i j * (g j r * (g j r)⁻¹) := by
        rw [mul_inv_cancel₀ (hnonzero j)]
        ring
      _ = (g i j * g j r) * (g j r)⁻¹ := by ring
      _ = g i r * (g j r)⁻¹ := by rw [hcompose i j r]
  · intro hfactor i j k
    rw [hfactor i j, hfactor j k]
    calc
      (g i r * (g j r)⁻¹) *
          (g j r * (g k r)⁻¹) =
        g i r * ((g j r)⁻¹ * g j r) *
          (g k r)⁻¹ := by ring
      _ = g i r * (g k r)⁻¹ := by
        rw [inv_mul_cancel₀ (hnonzero j)]
        ring
      _ = g i k := by rw [← hfactor i k]


/-- Changing the reference patch in a finite multiplicative cocycle
rescales the entire reference column by one common nonzero scalar.
Thus the local factors reconstructed from two anchors represent the
same transition system and differ only by a global frame rescaling.

**Assumptions:** a finite nonempty patch index, a complex transition
system satisfying triple composition, and a nonzero transition from
the new reference patch `s` to the old reference patch `r`. -/
theorem finiteTransitionCocycle_reference_anchor_change_global_scalar
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (r s : Fin N) (hrs : g s r ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, g i r = g i s * c := by
  refine ⟨g s r, hrs, ?_⟩
  intro i
  exact (hcompose i s r).symm



/-- Changing the reference patch determines not only a common
nonzero rescaling of all reference-column factors, but determines that
rescaling uniquely: it must equal the transition from the new anchor
to the old anchor. This is the finite gauge-parameter uniqueness law
for a change of cocycle trivialization.

**Assumptions:** a finite nonempty patch index, a complex transition
system satisfying triple composition, and a nonzero transition from
the new reference patch `s` to the old reference patch `r`. No
unitary normalization or nonvanishing assumption on unrelated
transitions is required. -/
theorem finiteTransitionCocycle_reference_anchor_change_unique_scalar
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (r s : Fin N) (hrs : g s r ≠ 0) :
    ∃! c : ℂ, c ≠ 0 ∧ ∀ i, g i r = g i s * c := by
  refine ⟨g s r, ⟨hrs, ?_⟩, ?_⟩
  · intro i
    exact (hcompose i s r).symm
  · intro c hc
    have hss : g s s = 1 := by
      have h := hcompose s s r
      have h' : g s s * g s r = 1 * g s r := by simpa using h
      exact mul_right_cancel₀ hrs h'
    have hvalue := hc.2 s
    rw [hss] at hvalue
    simpa using hvalue.symm

/-- Successive changes of reference patch compose by multiplication
of their nonzero transition factors. The resulting direct reference
rescaling is still the unique global scalar relating the two endpoint
reference columns. This is the finite transitivity law for changes of
cocycle trivialization.

**Assumptions:** a finite nonempty patch index, a complex transition
system satisfying triple composition, and nonzero transitions along
the two successive anchor changes. No unitary normalization or
nonvanishing of unrelated transitions is required. -/
theorem finiteTransitionCocycle_reference_anchor_change_composition
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hcompose : ∀ i j k, g i j * g j k = g i k)
    (p q r : Fin N) (hqp : g q p ≠ 0) (hrq : g r q ≠ 0) :
    (g r q * g q p ≠ 0) ∧
      (∀ i, g i p = g i r * (g r q * g q p)) ∧
      (∃! c : ℂ, c ≠ 0 ∧ ∀ i, g i p = g i r * c) := by
  have hrp : g r p = g r q * g q p := (hcompose r q p).symm
  have hrp0 : g r p ≠ 0 := by
    rw [hrp]
    exact mul_ne_zero hrq hqp
  refine ⟨mul_ne_zero hrq hqp, ?_, ?_⟩
  · intro i
    calc
      g i p = g i q * g q p := (hcompose i q p).symm
      _ = (g i r * g r q) * g q p := by rw [← hcompose i r q]
      _ = g i r * (g r q * g q p) := by ring
  · exact finiteTransitionCocycle_reference_anchor_change_unique_scalar
      g hcompose p r hrp0


/-- The multiplicative cocycle law is equivalent to reference-factor
reconstruction simultaneously at every patch. Requiring every
transition to be nonzero makes every patch an admissible anchor, so
the criterion is independent of any distinguished reference choice.

**Assumptions:** a finite nonempty patch index and a complex
transition system whose every ordered transition is nonzero. -/
theorem finiteTransitionCocycle_composition_iff_every_reference_factorization
    {N : ℕ} [NeZero N] (g : FiniteTransitionSystem N)
    (hnonzero : ∀ i j, g i j ≠ 0) :
    (∀ i j k, g i j * g j k = g i k) ↔
      ∀ r i j, g i j = g i r * (g j r)⁻¹ := by
  constructor
  · intro hcompose r i j
    exact
      (finiteTransitionCocycle_composition_iff_arbitrary_reference_factorization
        g r (fun j => hnonzero j r)).mp hcompose i j
  · intro hfactor i j k
    calc
      g i j * g j k =
          (g i j * (g j j)⁻¹) *
            (g j j * (g k j)⁻¹) := by
              rw [hfactor j i j, hfactor j j k]
      _ = g i j * (g k j)⁻¹ := by
        calc
          (g i j * (g j j)⁻¹) *
              (g j j * (g k j)⁻¹) =
            g i j * ((g j j)⁻¹ * g j j) *
              (g k j)⁻¹ := by ring
          _ = g i j * (g k j)⁻¹ := by
            rw [inv_mul_cancel₀ (hnonzero j j)]
            ring
      _ = g i k := (hfactor j i k).symm

end CRPCRD.Omnidirectional
