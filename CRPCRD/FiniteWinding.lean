import Mathlib

/-!
# Finite phase-increment conservation

A discrete endpoint-increment analogue of the nodal winding
conservation claim in Theorem 24.1 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

The sum of consecutive phase increments telescopes to the endpoint
difference. Adding a perturbation with equal values at the two
endpoints therefore leaves the total increment unchanged. This is a
finite real phase-lift identity; it does not define the topological
degree of a continuous circle-valued field or prove the full nodal
winding theorem.
-/

namespace CRPCRD

noncomputable section

/-- Sum of consecutive phase increments along a finite sampled path. -/
def finitePhaseIncrementSum (θ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (θ (i + 1) - θ i)

/-- The total finite phase increment telescopes to the endpoint difference. -/
theorem finitePhaseIncrementSum_eq_endpoint_difference
    (θ : ℕ → ℝ) (n : ℕ) :
    finitePhaseIncrementSum θ n = θ n - θ 0 := by
  induction n with
  | zero =>
      simp [finitePhaseIncrementSum]
  | succ n ih =>
      change (∑ i ∈ Finset.range (n + 1),
        (θ (i + 1) - θ i)) = θ (n + 1) - θ 0
      rw [Finset.sum_range_succ]
      change finitePhaseIncrementSum θ n +
        (θ (n + 1) - θ n) = θ (n + 1) - θ 0
      rw [ih]
      ring

/--
A perturbation with equal endpoint values leaves the total finite
phase increment unchanged.
-/
theorem finitePhaseIncrementSum_invariant_of_periodic_perturbation
    (θ δ : ℕ → ℝ) (n : ℕ) (hperiodic : δ n = δ 0) :
    finitePhaseIncrementSum (fun i => θ i + δ i) n =
      finitePhaseIncrementSum θ n := by
  calc
    finitePhaseIncrementSum (fun i => θ i + δ i) n =
        (θ n + δ n) - (θ 0 + δ 0) := by
          rw [finitePhaseIncrementSum_eq_endpoint_difference]
    _ = θ n - θ 0 := by
          rw [hperiodic]
          ring
    _ = finitePhaseIncrementSum θ n := by
          rw [finitePhaseIncrementSum_eq_endpoint_difference]

/-- A finite lifted phase path has winding label m when its total
increment is exactly 2πm. -/
def HasFinitePhaseWinding
    (θ : ℕ → ℝ) (n : ℕ) (m : ℤ) : Prop :=
  finitePhaseIncrementSum θ n = 2 * Real.pi * (m : ℝ)

/-- Endpoint-preserving perturbations preserve the finite winding label. -/
theorem finitePhaseWinding_preserved
    (θ δ : ℕ → ℝ) (n : ℕ) (m : ℤ)
    (hperiodic : δ n = δ 0)
    (hwinding : HasFinitePhaseWinding θ n m) :
    HasFinitePhaseWinding (fun i => θ i + δ i) n m := by
  unfold HasFinitePhaseWinding at *
  rw [finitePhaseIncrementSum_invariant_of_periodic_perturbation
    θ δ n hperiodic]
  exact hwinding


/-- Finite sampled connection transport along the same n-edge path. -/
def finiteConnectionIncrementSum (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, A i

/-- Circulation of a lifted phase gradient coupled to a sampled
connection along a finite path. -/
def finiteCovariantCirculation
    (hbar mass : ℝ) (θ A : ℕ → ℝ) (n : ℕ) : ℝ :=
  (hbar / mass) * finitePhaseIncrementSum θ n -
    finiteConnectionIncrementSum A n

/-- The finite covariant circulation separates into the lifted phase
increment and the connection transport. -/
theorem finiteCovariantCirculation_eq_phase_minus_connection
    (hbar mass : ℝ) (θ A : ℕ → ℝ) (n : ℕ) :
    finiteCovariantCirculation hbar mass θ A n =
      (hbar / mass) * (θ n - θ 0) -
        finiteConnectionIncrementSum A n := by
  rw [finiteCovariantCirculation,
    finitePhaseIncrementSum_eq_endpoint_difference]

/-- Finite analogue of the circulation formula (251): if the lifted
phase increment has winding label N, its contribution is
(ℏ/m)·2πN, minus the sampled connection transport. -/
theorem finiteCovariantCirculation_eq_winding_minus_connection
    (hbar mass : ℝ) (θ A : ℕ → ℝ) (n : ℕ) (N : ℤ)
    (hwinding : HasFinitePhaseWinding θ n N) :
    finiteCovariantCirculation hbar mass θ A n =
      (hbar / mass) * (2 * Real.pi * (N : ℝ)) -
        finiteConnectionIncrementSum A n := by
  unfold finiteCovariantCirculation HasFinitePhaseWinding at *
  rw [hwinding]


/-- A finite winding label is equivalent to the corresponding
endpoint difference of the lifted phase. -/
theorem finitePhaseWinding_iff_endpoint_difference
    (θ : ℕ → ℝ) (n : ℕ) (m : ℤ) :
    HasFinitePhaseWinding θ n m ↔
      θ n - θ 0 = 2 * Real.pi * (m : ℝ) := by
  unfold HasFinitePhaseWinding
  rw [finitePhaseIncrementSum_eq_endpoint_difference]




/-- Endpoint-preserving phase perturbations leave the finite
covariant circulation unchanged when the sampled connection is
held fixed. -/
theorem finiteCovariantCirculation_invariant_of_periodic_perturbation
    (hbar mass : ℝ) (θ δ A : ℕ → ℝ) (n : ℕ)
    (hperiodic : δ n = δ 0) :
    finiteCovariantCirculation hbar mass
      (fun i => θ i + δ i) A n =
    finiteCovariantCirculation hbar mass θ A n := by
  unfold finiteCovariantCirculation
  rw [finitePhaseIncrementSum_invariant_of_periodic_perturbation
    θ δ n hperiodic]

/-- Under an endpoint-preserving perturbation, the finite winding
label is equivalent before and after perturbation. -/
theorem finitePhaseWinding_iff_after_periodic_perturbation
    (θ δ : ℕ → ℝ) (n : ℕ) (m : ℤ)
    (hperiodic : δ n = δ 0) :
    HasFinitePhaseWinding (fun i => θ i + δ i) n m ↔
      HasFinitePhaseWinding θ n m := by
  constructor
  · intro h
    have h' := finitePhaseWinding_preserved
      (fun i => θ i + δ i) (fun i => -δ i) n m
      (by simp [hperiodic]) h
    simpa [add_assoc] using h'
  · exact finitePhaseWinding_preserved θ δ n m hperiodic


/-- Finite phase increments are additive under pointwise addition
of two lifted phase paths. -/
theorem finitePhaseIncrementSum_add
    (θ φ : ℕ → ℝ) (n : ℕ) :
    finitePhaseIncrementSum (fun i => θ i + φ i) n =
      finitePhaseIncrementSum θ n +
        finitePhaseIncrementSum φ n := by
  unfold finitePhaseIncrementSum
  calc
    (∑ i ∈ Finset.range n,
      ((θ (i + 1) + φ (i + 1)) - (θ i + φ i))) =
      ∑ i ∈ Finset.range n,
        ((θ (i + 1) - θ i) + (φ (i + 1) - φ i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i ∈ Finset.range n, (θ (i + 1) - θ i)) +
        (∑ i ∈ Finset.range n, (φ (i + 1) - φ i)) := by
          rw [Finset.sum_add_distrib]

/-- Winding labels add when two lifted phase paths are combined. -/
theorem finitePhaseWinding_add
    (θ φ : ℕ → ℝ) (n : ℕ) (m k : ℤ)
    (hθ : HasFinitePhaseWinding θ n m)
    (hφ : HasFinitePhaseWinding φ n k) :
    HasFinitePhaseWinding (fun i => θ i + φ i) n (m + k) := by
  unfold HasFinitePhaseWinding at *
  rw [finitePhaseIncrementSum_add, hθ, hφ]
  push_cast
  ring

/-- Reversing a lifted phase path negates its finite winding label. -/
theorem finitePhaseWinding_neg
    (θ : ℕ → ℝ) (n : ℕ) (m : ℤ)
    (hθ : HasFinitePhaseWinding θ n m) :
    HasFinitePhaseWinding (fun i => -θ i) n (-m) := by
  unfold HasFinitePhaseWinding at *
  rw [finitePhaseIncrementSum_eq_endpoint_difference] at hθ ⊢
  calc
    -θ n - -θ 0 = -(θ n - θ 0) := by ring
    _ = -(2 * Real.pi * (m : ℝ)) := by rw [hθ]
    _ = 2 * Real.pi * ((-m : ℤ) : ℝ) := by push_cast; ring



/-- A sampled phase path cannot carry two distinct integer winding
labels: the finite winding label is unique. -/
theorem finitePhaseWinding_unique
    (θ : ℕ → ℝ) (n : ℕ) (m k : ℤ)
    (hm : HasFinitePhaseWinding θ n m)
    (hk : HasFinitePhaseWinding θ n k) :
    m = k := by
  have hreal : (m : ℝ) = (k : ℝ) := by
    unfold HasFinitePhaseWinding at hm hk
    rw [hm] at hk
    have hpi : (2 * Real.pi) ≠ 0 := by
      positivity
    exact (mul_left_cancel₀ hpi hk)
  exact_mod_cast hreal

/-- Adding a constant phase offset changes no finite phase
increment and therefore preserves every existing winding label. -/
theorem finitePhaseWinding_preserved_of_constant_shift
    (θ : ℕ → ℝ) (c : ℝ) (n : ℕ) (m : ℤ)
    (hwinding : HasFinitePhaseWinding θ n m) :
    HasFinitePhaseWinding (fun i => θ i + c) n m := by
  unfold HasFinitePhaseWinding at *
  rw [finitePhaseIncrementSum_eq_endpoint_difference] at hwinding ⊢
  linarith


/-- Sum of consecutive phase increments on a finite interval
starting at an arbitrary sample index. -/
def finitePhaseIncrementSumFrom
    (θ : ℕ → ℝ) (start length : ℕ) : ℝ :=
  ∑ i ∈ Finset.range length,
    (θ (start + i + 1) - θ (start + i))

/-- The phase increments on an arbitrary finite interval telescope
to the difference of its endpoint values. -/
theorem finitePhaseIncrementSumFrom_eq_endpoint_difference
    (θ : ℕ → ℝ) (start length : ℕ) :
    finitePhaseIncrementSumFrom θ start length =
      θ (start + length) - θ start := by
  induction length with
  | zero =>
      simp [finitePhaseIncrementSumFrom]
  | succ n ih =>
      unfold finitePhaseIncrementSumFrom at ih ⊢
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_assoc]
      ring

/-- Splitting a sampled phase path at an intermediate index
decomposes its total increment into the two segment increments. -/
theorem finitePhaseIncrementSumFrom_split
    (θ : ℕ → ℝ) (start firstLength secondLength : ℕ) :
    finitePhaseIncrementSumFrom θ start
        (firstLength + secondLength) =
      finitePhaseIncrementSumFrom θ start firstLength +
        finitePhaseIncrementSumFrom θ (start + firstLength)
          secondLength := by
  rw [finitePhaseIncrementSumFrom_eq_endpoint_difference,
    finitePhaseIncrementSumFrom_eq_endpoint_difference,
    finitePhaseIncrementSumFrom_eq_endpoint_difference]
  simp only [Nat.add_assoc]
  ring

/-- A winding label assigned to a phase increment on an arbitrary
finite interval. -/
def HasFinitePhaseWindingFrom
    (θ : ℕ → ℝ) (start length : ℕ) (m : ℤ) : Prop :=
  finitePhaseIncrementSumFrom θ start length =
    2 * Real.pi * (m : ℝ)

/-- Winding labels add when a finite lifted phase path is split
into consecutive segments. -/
theorem finitePhaseWindingFrom_split
    (θ : ℕ → ℝ) (start firstLength secondLength : ℕ)
    (m k : ℤ)
    (hfirst : HasFinitePhaseWindingFrom θ start firstLength m)
    (hsecond : HasFinitePhaseWindingFrom θ
      (start + firstLength) secondLength k) :
    HasFinitePhaseWindingFrom θ start
      (firstLength + secondLength) (m + k) := by
  unfold HasFinitePhaseWindingFrom at *
  rw [finitePhaseIncrementSumFrom_split,
    hfirst, hsecond]
  push_cast
  ring

/-- If a complete finite phase path has a winding label, the sum
of the labels of any two consecutive segments is that label,
provided the segment labels are defined. -/
theorem finitePhaseWindingFrom_total_unique
    (θ : ℕ → ℝ) (start firstLength secondLength : ℕ)
    (m k total : ℤ)
    (hfirst : HasFinitePhaseWindingFrom θ start firstLength m)
    (hsecond : HasFinitePhaseWindingFrom θ
      (start + firstLength) secondLength k)
    (htotal : HasFinitePhaseWindingFrom θ start
      (firstLength + secondLength) total) :
    total = m + k := by
  have hsum := finitePhaseWindingFrom_split
    θ start firstLength secondLength m k hfirst hsecond
  have hreal : (2 * Real.pi) * (total : ℝ) =
      (2 * Real.pi) * ((m + k : ℤ) : ℝ) := by
    unfold HasFinitePhaseWindingFrom at hsum htotal
    rw [htotal] at hsum
    exact hsum
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hcast : (total : ℝ) = ((m + k : ℤ) : ℝ) :=
    mul_left_cancel₀ hpi hreal
  exact_mod_cast hcast


/--
For a fixed winding label on the first segment, the winding label
on the second segment is forced by the total winding label, and
this subtraction rule is also sufficient to recover the total.
This is an exact converse to finite winding-label concatenation.

**Assumptions:** an arbitrary real-valued phase path, two consecutive
finite intervals, and a specified integer winding label on the
first interval. No nonzero-length assumption is required.
-/
theorem finitePhaseWindingFrom_split_iff_second_segment_label_subtract
    (θ : ℕ → ℝ) (start firstLength secondLength : ℕ)
    (first total : ℤ)
    (hfirst : HasFinitePhaseWindingFrom θ start firstLength first) :
    HasFinitePhaseWindingFrom θ start
        (firstLength + secondLength) total ↔
      HasFinitePhaseWindingFrom θ (start + firstLength)
        secondLength (total - first) := by
  constructor
  · intro htotal
    unfold HasFinitePhaseWindingFrom at hfirst htotal ⊢
    rw [finitePhaseIncrementSumFrom_split, hfirst] at htotal
    push_cast at htotal ⊢
    linarith
  · intro hsecond
    unfold HasFinitePhaseWindingFrom at hfirst hsecond ⊢
    rw [finitePhaseIncrementSumFrom_split, hfirst, hsecond]
    push_cast
    ring



/--
A three-segment finite phase path has a prescribed total winding
label exactly when the final segment carries the residual label after
the first two segment labels have been accumulated.

**Assumptions:** an arbitrary real phase path, three consecutive
finite intervals, and fixed integer winding labels on the first and
second intervals. No nonzero-length, sign, or periodicity assumption
is required.
-/
theorem finitePhaseWindingFrom_three_segment_iff_third_segment_residual_label
    (θ : ℕ → ℝ) (start firstLength secondLength thirdLength : ℕ)
    (first second total : ℤ)
    (hfirst : HasFinitePhaseWindingFrom θ start firstLength first)
    (hsecond : HasFinitePhaseWindingFrom θ
      (start + firstLength) secondLength second) :
    HasFinitePhaseWindingFrom θ start
        (firstLength + secondLength + thirdLength) total ↔
      HasFinitePhaseWindingFrom θ
        (start + (firstLength + secondLength)) thirdLength
        (total - (first + second)) := by
  have hprefix :
      HasFinitePhaseWindingFrom θ start
        (firstLength + secondLength) (first + second) :=
    finitePhaseWindingFrom_split θ start firstLength secondLength
      first second hfirst hsecond
  exact finitePhaseWindingFrom_split_iff_second_segment_label_subtract
    θ start (firstLength + secondLength) thirdLength
    (first + second) total hprefix


/-- Sum of sampled connection increments on a finite interval
with an arbitrary starting index. -/
def finiteConnectionIncrementSumFrom
    (A : ℕ → ℝ) (start length : ℕ) : ℝ :=
  ∑ i ∈ Finset.range length, A (start + i)

/-- Connection increments split additively at an intermediate
sample index. -/
theorem finiteConnectionIncrementSumFrom_split
    (A : ℕ → ℝ) (start firstLength secondLength : ℕ) :
    finiteConnectionIncrementSumFrom A start
        (firstLength + secondLength) =
      finiteConnectionIncrementSumFrom A start firstLength +
        finiteConnectionIncrementSumFrom A
          (start + firstLength) secondLength := by
  unfold finiteConnectionIncrementSumFrom
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [Nat.add_assoc]

/-- Finite covariant circulation on an interval beginning at an
arbitrary sample index. -/
def finiteCovariantCirculationFrom
    (hbar mass : ℝ) (θ A : ℕ → ℝ)
    (start length : ℕ) : ℝ :=
  (hbar / mass) * finitePhaseIncrementSumFrom θ start length -
    finiteConnectionIncrementSumFrom A start length

/-- Covariant circulation is additive when a sampled path is split
at an intermediate point; the second segment starts at the first
segment's endpoint. -/
theorem finiteCovariantCirculationFrom_split
    (hbar mass : ℝ) (θ A : ℕ → ℝ)
    (start firstLength secondLength : ℕ) :
    finiteCovariantCirculationFrom hbar mass θ A start
        (firstLength + secondLength) =
      finiteCovariantCirculationFrom hbar mass θ A
        (start + firstLength) secondLength +
      finiteCovariantCirculationFrom hbar mass θ A
        start firstLength := by
  unfold finiteCovariantCirculationFrom
  rw [finitePhaseIncrementSumFrom_split,
    finiteConnectionIncrementSumFrom_split]
  ring

/-- When two consecutive phase segments carry winding labels m and k,
the phase contribution to the combined covariant circulation is
the contribution of the summed integer label m + k. -/
theorem finiteCovariantCirculationFrom_split_winding
    (hbar mass : ℝ) (θ A : ℕ → ℝ)
    (start firstLength secondLength : ℕ)
    (m k : ℤ)
    (hfirst : HasFinitePhaseWindingFrom θ start firstLength m)
    (hsecond : HasFinitePhaseWindingFrom θ
      (start + firstLength) secondLength k) :
    finiteCovariantCirculationFrom hbar mass θ A start
        (firstLength + secondLength) =
      (hbar / mass) * (2 * Real.pi * ((m + k : ℤ) : ℝ)) -
        (finiteConnectionIncrementSumFrom A start firstLength +
          finiteConnectionIncrementSumFrom A
            (start + firstLength) secondLength) := by
  unfold finiteCovariantCirculationFrom HasFinitePhaseWindingFrom at *
  rw [finitePhaseIncrementSumFrom_split,
    finiteConnectionIncrementSumFrom_split,
    hfirst, hsecond]
  push_cast
  ring


/-- Finite covariant circulation is invariant under a simultaneous
phase/connection gauge shift on an arbitrary sampled interval.
The phase is shifted by an arbitrary vertex potential, while the
sampled connection is shifted by the corresponding scaled forward
difference. No nonzero-mass or sign assumption is needed. -/
theorem finiteCovariantCirculationFrom_gauge_invariant
    (hbar mass : ℝ) (θ A δ : ℕ → ℝ)
    (start length : ℕ) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + (hbar / mass) * (δ (i + 1) - δ i))
        start length =
      finiteCovariantCirculationFrom hbar mass θ A start length := by
  have hphase :
      finitePhaseIncrementSumFrom
          (fun i => θ i + δ i) start length =
        finitePhaseIncrementSumFrom θ start length +
          finitePhaseIncrementSumFrom δ start length := by
    rw [finitePhaseIncrementSumFrom_eq_endpoint_difference,
      finitePhaseIncrementSumFrom_eq_endpoint_difference,
      finitePhaseIncrementSumFrom_eq_endpoint_difference]
    ring
  have hconnection :
      finiteConnectionIncrementSumFrom
          (fun i => A i + (hbar / mass) *
            (δ (i + 1) - δ i)) start length =
        finiteConnectionIncrementSumFrom A start length +
          (hbar / mass) *
            finitePhaseIncrementSumFrom δ start length := by
    unfold finiteConnectionIncrementSumFrom
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  unfold finiteCovariantCirculationFrom
  rw [hphase, hconnection]
  ring


/-- Exact response of finite covariant circulation to independent
phase and connection perturbations on an arbitrary finite interval.
The phase perturbation contributes only its endpoint difference,
while an arbitrary connection perturbation contributes its finite
path sum. -/
theorem finiteCovariantCirculationFrom_perturbation_response
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length =
      finiteCovariantCirculationFrom hbar mass θ A start length +
        (hbar / mass) * (δ (start + length) - δ start) -
          finiteConnectionIncrementSumFrom B start length := by
  have hphase :
      finitePhaseIncrementSumFrom
          (fun i => θ i + δ i) start length =
        finitePhaseIncrementSumFrom θ start length +
          (δ (start + length) - δ start) := by
    rw [finitePhaseIncrementSumFrom_eq_endpoint_difference,
      finitePhaseIncrementSumFrom_eq_endpoint_difference]
    ring
  have hconnection :
      finiteConnectionIncrementSumFrom
          (fun i => A i + B i) start length =
        finiteConnectionIncrementSumFrom A start length +
          finiteConnectionIncrementSumFrom B start length := by
    unfold finiteConnectionIncrementSumFrom
    rw [Finset.sum_add_distrib]
  unfold finiteCovariantCirculationFrom
  rw [hphase, hconnection]
  ring


/-- Independent phase and connection perturbations leave the finite
covariant circulation unchanged exactly when their endpoint and path
contributions balance. This criterion allows arbitrary real
perturbations and requires no nonzero-mass or sign assumption. -/
theorem finiteCovariantCirculationFrom_perturbation_invariant_iff_balance
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length =
      finiteCovariantCirculationFrom hbar mass θ A start length ↔
      (hbar / mass) * (δ (start + length) - δ start) =
        finiteConnectionIncrementSumFrom B start length := by
  rw [finiteCovariantCirculationFrom_perturbation_response]
  constructor <;> intro h <;> linarith


/-- The exact response of covariant circulation to independent
phase and connection perturbations is additive across adjacent
finite intervals. The phase endpoint contribution at the shared
intermediate sample cancels, while the connection perturbation sums
split into the two subinterval sums.

**Assumptions:** arbitrary real constants and phase/connection
profiles, and arbitrary natural-number interval lengths. No
nonzero-mass, sign, periodicity, or endpoint-balance assumption
is required. -/
theorem finiteCovariantCirculationFrom_perturbation_response_split
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start firstLength secondLength : ℕ) :
    (hbar / mass) *
        (δ (start + (firstLength + secondLength)) - δ start) -
      finiteConnectionIncrementSumFrom B start
        (firstLength + secondLength) =
    ((hbar / mass) *
        (δ (start + firstLength) - δ start) -
      finiteConnectionIncrementSumFrom B start firstLength) +
    ((hbar / mass) *
        (δ (start + firstLength + secondLength) -
          δ (start + firstLength)) -
      finiteConnectionIncrementSumFrom B
        (start + firstLength) secondLength) := by
  rw [finiteConnectionIncrementSumFrom_split]
  simp only [Nat.add_assoc]
  ring


/-- The actual change in finite covariant circulation under independent
phase and connection perturbations is additive when an interval is
split at an arbitrary intermediate vertex. This combines the exact
perturbation response with the finite path concatenation law.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles on the natural-number path, with arbitrary
finite interval lengths. No nonzero-mass, sign, periodicity, or
endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_response_interval_additive
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start firstLength secondLength : ℕ) :
    (finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start (firstLength + secondLength) -
      finiteCovariantCirculationFrom hbar mass θ A start
        (firstLength + secondLength)) =
    (finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start firstLength -
      finiteCovariantCirculationFrom hbar mass θ A start firstLength) +
    (finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) (start + firstLength) secondLength -
      finiteCovariantCirculationFrom hbar mass θ A
        (start + firstLength) secondLength) := by
  calc
    (finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start (firstLength + secondLength) -
      finiteCovariantCirculationFrom hbar mass θ A start
        (firstLength + secondLength)) =
      (hbar / mass) *
          (δ (start + (firstLength + secondLength)) - δ start) -
        finiteConnectionIncrementSumFrom B start
          (firstLength + secondLength) := by
            rw [finiteCovariantCirculationFrom_perturbation_response]
            ring
    _ =
      ((hbar / mass) * (δ (start + firstLength) - δ start) -
        finiteConnectionIncrementSumFrom B start firstLength) +
      ((hbar / mass) *
          (δ (start + firstLength + secondLength) -
            δ (start + firstLength)) -
        finiteConnectionIncrementSumFrom B
          (start + firstLength) secondLength) :=
      finiteCovariantCirculationFrom_perturbation_response_split
        hbar mass θ A δ B start firstLength secondLength
    _ =
      (finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) start firstLength -
        finiteCovariantCirculationFrom hbar mass θ A start firstLength) +
      (finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) (start + firstLength) secondLength -
        finiteCovariantCirculationFrom hbar mass θ A
          (start + firstLength) secondLength) := by
            have hfirst :=
              finiteCovariantCirculationFrom_perturbation_response
                hbar mass θ A δ B start firstLength
            have hsecond :=
              finiteCovariantCirculationFrom_perturbation_response
                hbar mass θ A δ B (start + firstLength) secondLength
            linarith [hfirst, hsecond]


/-- Independent phase and connection perturbations preserve covariant
circulation on every finite interval if and only if their local
increments balance at every edge. Thus the interval response identity
has a pointwise converse: invariance on all intervals is equivalent
to cancellation of the phase-gradient perturbation by the connection
perturbation edge by edge.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles on the natural-number path. No nonzero-mass,
sign, periodicity, or endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_invariant_all_intervals_iff_pointwise_balance
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ) :
    (∀ start length,
      finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) start length =
        finiteCovariantCirculationFrom hbar mass θ A start length) ↔
      (∀ i, B i =
        (hbar / mass) * (δ (i + 1) - δ i)) := by
  constructor
  · intro hinvariant i
    have hresponse :=
      finiteCovariantCirculationFrom_perturbation_response
        hbar mass θ A δ B i 1
    have hlocal := hinvariant i 1
    rw [hlocal] at hresponse
    simp [finiteConnectionIncrementSumFrom] at hresponse
    linarith
  · intro hpoint start length
    have hsum :
        finiteConnectionIncrementSumFrom B start length =
          (hbar / mass) *
            (δ (start + length) - δ start) := by
      calc
        finiteConnectionIncrementSumFrom B start length =
            ∑ i ∈ Finset.range length,
              ((hbar / mass) *
                (δ (start + i + 1) - δ (start + i))) := by
          unfold finiteConnectionIncrementSumFrom
          apply Finset.sum_congr rfl
          intro i hi
          simpa [Nat.add_assoc] using hpoint (start + i)
        _ = (hbar / mass) *
              finitePhaseIncrementSumFrom δ start length := by
          simp only [finitePhaseIncrementSumFrom]
          rw [← Finset.mul_sum]
        _ = (hbar / mass) *
              (δ (start + length) - δ start) := by
          rw [finitePhaseIncrementSumFrom_eq_endpoint_difference]
    calc
      finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) start length =
        finiteCovariantCirculationFrom hbar mass θ A start length +
          (hbar / mass) * (δ (start + length) - δ start) -
            finiteConnectionIncrementSumFrom B start length := by
          exact finiteCovariantCirculationFrom_perturbation_response
            hbar mass θ A δ B start length
      _ = finiteCovariantCirculationFrom hbar mass θ A start length := by
          rw [hsum]
          ring


/-- The perturbation response of finite covariant circulation is the
sum of its local edgewise imbalance contributions. This refines the
endpoint-minus-path formula into a discrete local balance ledger,
without requiring the perturbations to balance on individual edges.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles, and an arbitrary finite interval. No
nonzero-mass, sign, periodicity, or balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length -
      finiteCovariantCirculationFrom hbar mass θ A start length =
    ∑ i ∈ Finset.range length,
      ((hbar / mass) *
          (δ (start + i + 1) - δ (start + i)) - B (start + i)) := by
  rw [finiteCovariantCirculationFrom_perturbation_response]
  unfold finiteConnectionIncrementSumFrom
  rw [← finitePhaseIncrementSumFrom_eq_endpoint_difference δ start length]
  unfold finitePhaseIncrementSumFrom
  rw [Finset.mul_sum, Finset.sum_sub_distrib]
  ring


/-- The response of finite covariant circulation to an arbitrary
finite family of independent phase and connection perturbations is
the sum, over edges and perturbation channels, of their local
phase-gradient/connection imbalances. Individual channels may have
nonzero defects that cancel across channels or edges.

**Assumptions:** a finite perturbation index type, arbitrary real
phase and connection profiles, arbitrary real constants, and an
arbitrary finite interval. No sign, nonzero-mass, periodicity, or
channelwise balance assumption is required. -/
theorem finiteCovariantCirculationFrom_finite_superposition_response_eq_sum_local_defect
    {α : Type*} [Fintype α]
    (hbar mass : ℝ) (θ A : ℕ → ℝ)
    (δ B : α → ℕ → ℝ) (start length : ℕ) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + ∑ a : α, δ a i)
        (fun i => A i + ∑ a : α, B a i) start length -
      finiteCovariantCirculationFrom hbar mass θ A start length =
    ∑ i ∈ Finset.range length,
      ∑ a : α,
        ((hbar / mass) *
            (δ a (start + i + 1) - δ a (start + i)) -
          B a (start + i)) := by
  rw [finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (hbar / mass) *
        ((∑ a : α, δ a (start + i + 1)) -
          ∑ a : α, δ a (start + i)) -
      ∑ a : α, B a (start + i) =
      (hbar / mass) *
          (∑ a : α,
            (δ a (start + i + 1) - δ a (start + i))) -
        ∑ a : α, B a (start + i) := by
          rw [← Finset.sum_sub_distrib]
    _ =
      (∑ a : α,
          (hbar / mass) *
            (δ a (start + i + 1) - δ a (start + i))) -
        ∑ a : α, B a (start + i) := by
          rw [← Finset.mul_sum]
    _ = ∑ a : α,
          ((hbar / mass) *
              (δ a (start + i + 1) - δ a (start + i)) -
            B a (start + i)) := by
          rw [← Finset.sum_sub_distrib]



end


/-- If every edgewise perturbation defect is nonpositive on a finite
interval, the perturbed covariant circulation cannot exceed its
unperturbed value. The local sign condition therefore gives a
finite-interval monotonicity criterion, rather than only a global
endpoint cancellation criterion.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles, with a nonpositive local defect on each edge
of the selected finite interval. No nonzero-mass or periodicity
assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_response_nonincreasing_of_local_nonpositive_defect
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ)
    (hlocal : ∀ i ∈ Finset.range length,
      (hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i) ≤ 0) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length ≤
      finiteCovariantCirculationFrom hbar mass θ A start length := by
  have hresponse :=
    finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect
      hbar mass θ A δ B start length
  have hsum := Finset.sum_nonpos hlocal
  linarith



/-- Under a nonpositive local-defect condition, the perturbed
covariant circulation is strictly smaller on a finite interval
exactly when at least one edge has a strictly negative local defect.
This gives a sharp strict-monotonicity criterion, strengthening the
nonincrease estimate by identifying precisely when equality fails.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles, together with a nonpositive local defect on
every edge of the selected finite interval. No nonzero-mass,
periodicity, or endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_strict_iff_exists_negative_local_defect
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ)
    (hlocal : ∀ i ∈ Finset.range length,
      (hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i) ≤ 0) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length <
      finiteCovariantCirculationFrom hbar mass θ A start length ↔
    ∃ i ∈ Finset.range length,
      (hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i) < 0 := by
  have hresponse :=
    finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect
      hbar mass θ A δ B start length
  constructor
  · intro hstrict
    by_contra hnone
    push_neg at hnone
    have hnonneg :
        0 ≤ ∑ i ∈ Finset.range length,
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)) - B (start + i)) := by
      apply Finset.sum_nonneg
      intro i hi
      exact hnone i hi
    linarith
  · rintro ⟨j, hj, hjneg⟩
    have hsumlt :
        (∑ i ∈ Finset.range length,
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)) - B (start + i))) < 0 := by
      have hlt := Finset.sum_lt_sum
        (s := Finset.range length)
        (f := fun i => (hbar / mass) *
          (δ (start + i + 1) - δ (start + i)) - B (start + i))
        (g := fun _ => (0 : ℝ))
        (fun i hi => hlocal i hi) ⟨j, hj, hjneg⟩
      simpa using hlt
    linarith


/-- Global monotonicity of the perturbed finite covariant circulation
on every sampled interval is equivalent to nonpositivity of each
edgewise phase/connection imbalance. The forward implication uses
one-edge intervals; the reverse implication sums the local defects
over an arbitrary interval.

**Assumptions:** arbitrary real constants and phase, connection,
and perturbation profiles on the natural-number path. No nonzero-mass,
sign, periodicity, or endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_nonincreasing_all_intervals_iff_pointwise_nonpositive
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ) :
    (∀ start length,
      finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) start length ≤
        finiteCovariantCirculationFrom hbar mass θ A start length) ↔
      (∀ i, (hbar / mass) *
        (δ (i + 1) - δ i) - B i ≤ 0) := by
  constructor
  · intro hglobal i
    have hstep := hglobal i 1
    have hdiff :
        finiteCovariantCirculationFrom hbar mass
            (fun j => θ j + δ j)
            (fun j => A j + B j) i 1 -
          finiteCovariantCirculationFrom hbar mass θ A i 1 ≤ 0 :=
      sub_nonpos.mpr hstep
    rw [finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
      at hdiff
    simpa using hdiff
  · intro hpoint start length
    have hdiff :
        finiteCovariantCirculationFrom hbar mass
            (fun i => θ i + δ i)
            (fun i => A i + B i) start length -
          finiteCovariantCirculationFrom hbar mass θ A start length ≤ 0 := by
      rw [finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
      apply Finset.sum_nonpos
      intro i hi
      exact hpoint (start + i)
    exact sub_nonpos.mp hdiff



/-- Under a nonnegative local-defect condition, the perturbed
covariant circulation is strictly larger on a finite interval exactly
when at least one edge has a strictly positive local defect. This is
the sharp finite criterion dual to strict decrease: it identifies
when nonnegative local contributions produce a genuine net increase.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles, together with a nonnegative local defect on
every edge of the selected finite interval. No nonzero-mass,
periodicity, or endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_strict_increase_iff_exists_positive_local_defect
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ)
    (hlocal : ∀ i ∈ Finset.range length,
      0 ≤ (hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i)) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length >
      finiteCovariantCirculationFrom hbar mass θ A start length ↔
    ∃ i ∈ Finset.range length,
      (hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i) > 0 := by
  have hresponse :=
    finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect
      hbar mass θ A δ B start length
  constructor
  · intro hstrict
    by_contra hnone
    push_neg at hnone
    have hnonpos :
        (∑ i ∈ Finset.range length,
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)) - B (start + i))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      exact hnone i hi
    linarith
  · rintro ⟨j, hj, hjpos⟩
    have hsumgt :
        0 < ∑ i ∈ Finset.range length,
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)) - B (start + i)) := by
      have hlt := Finset.sum_lt_sum
        (s := Finset.range length)
        (f := fun _ => (0 : ℝ))
        (g := fun i => (hbar / mass) *
          (δ (start + i + 1) - δ (start + i)) - B (start + i))
        (fun i hi => hlocal i hi) ⟨j, hj, hjpos⟩
      simpa using hlt
    linarith



/-- Strict increase of the perturbed covariant circulation on every
nonempty finite interval is equivalent to strict positivity of every
local phase/connection imbalance. The forward implication tests
single-edge intervals; the converse uses positivity of a finite sum.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles on the natural-number path. The interval length
is required to be positive. No nonzero-mass, sign, periodicity, or
endpoint-balance assumption is imposed. -/
theorem finiteCovariantCirculationFrom_strictly_increasing_all_nonempty_intervals_iff_pointwise_positive
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ) :
    (∀ start length, 0 < length →
      finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) start length >
        finiteCovariantCirculationFrom hbar mass θ A start length) ↔
      (∀ i, 0 <
        (hbar / mass) * (δ (i + 1) - δ i) - B i) := by
  constructor
  · intro hglobal i
    have hstep := hglobal i 1 (by omega)
    have hsum :
        0 < ∑ j ∈ Finset.range 1,
          ((hbar / mass) *
            (δ (i + j + 1) - δ (i + j)) - B (i + j)) := by
      rw [← finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
      exact sub_pos.mpr hstep
    simpa using hsum
  · intro hpoint start length hlength
    have hsum :
        0 < ∑ i ∈ Finset.range length,
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)) - B (start + i)) := by
      apply Finset.sum_pos
      · intro i hi
        exact hpoint (start + i)
      · exact ⟨0, Finset.mem_range.mpr hlength⟩
    have hresponse :=
      finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect
        hbar mass θ A δ B start length
    linarith



/-- The perturbed finite covariant circulation is nondecreasing on
every sampled interval if and only if each local phase/connection
imbalance is nonnegative. The forward implication tests one-edge
intervals, while the reverse implication sums the local defects over
any finite interval.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles on the natural-number path. No nonzero-mass,
sign, periodicity, or endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_nondecreasing_all_intervals_iff_pointwise_nonnegative
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ) :
    (∀ start length,
      finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) start length ≥
        finiteCovariantCirculationFrom hbar mass θ A start length) ↔
      (∀ i, 0 ≤
        (hbar / mass) * (δ (i + 1) - δ i) - B i) := by
  constructor
  · intro hglobal i
    have hstep := hglobal i 1
    have hdiff :
        0 ≤
          finiteCovariantCirculationFrom hbar mass
              (fun j => θ j + δ j)
              (fun j => A j + B j) i 1 -
            finiteCovariantCirculationFrom hbar mass θ A i 1 :=
      sub_nonneg.mpr hstep
    rw [finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
      at hdiff
    simpa using hdiff
  · intro hpoint start length
    have hdiff :
        0 ≤
          finiteCovariantCirculationFrom hbar mass
              (fun i => θ i + δ i)
              (fun i => A i + B i) start length -
            finiteCovariantCirculationFrom hbar mass θ A start length := by
      rw [finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
      apply Finset.sum_nonneg
      intro i hi
      exact hpoint (start + i)
    exact sub_nonneg.mp hdiff


/-- Strict decrease of the perturbed finite covariant circulation on
every nonempty finite interval is equivalent to strict negativity of
each local phase/connection imbalance. The forward implication tests
single-edge intervals; the converse sums the strictly negative local
defects over an arbitrary nonempty finite interval.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles on the natural-number path. The interval length
is required to be positive. No nonzero-mass, sign, periodicity, or
endpoint-balance assumption is imposed. -/
theorem finiteCovariantCirculationFrom_strictly_decreasing_all_nonempty_intervals_iff_pointwise_negative
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ) :
    (∀ start length, 0 < length →
      finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) start length <
        finiteCovariantCirculationFrom hbar mass θ A start length) ↔
      (∀ i,
        (hbar / mass) * (δ (i + 1) - δ i) - B i < 0) := by
  constructor
  · intro hglobal i
    have hstep := hglobal i 1 (by omega)
    have hsum :
        (∑ j ∈ Finset.range 1,
          ((hbar / mass) *
            (δ (i + j + 1) - δ (i + j)) - B (i + j))) < 0 := by
      rw [← finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
      exact sub_neg.mpr hstep
    simpa using hsum
  · intro hpoint start length hlength
    have hsumneg :
        (∑ i ∈ Finset.range length,
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)) - B (start + i))) < 0 := by
      have hpositive :
          0 < ∑ i ∈ Finset.range length,
            -((hbar / mass) *
              (δ (start + i + 1) - δ (start + i)) - B (start + i)) := by
        apply Finset.sum_pos
        · intro i hi
          exact neg_pos.mpr (hpoint (start + i))
        · exact ⟨0, Finset.mem_range.mpr hlength⟩
      have hneg :
          (∑ i ∈ Finset.range length,
            -((hbar / mass) *
              (δ (start + i + 1) - δ (start + i)) - B (start + i))) =
          -(∑ i ∈ Finset.range length,
            ((hbar / mass) *
              (δ (start + i + 1) - δ (start + i)) - B (start + i))) := by
        exact Finset.sum_neg_distrib
      rw [hneg] at hpositive
      linarith
    have hresponse :=
      finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect
        hbar mass θ A δ B start length
    have hdiff :
        finiteCovariantCirculationFrom hbar mass
            (fun i => θ i + δ i)
            (fun i => A i + B i) start length -
          finiteCovariantCirculationFrom hbar mass θ A start length < 0 := by
      rw [hresponse]
      exact hsumneg
    exact sub_neg.mp hdiff



/--
Under a nonpositive local-defect condition, the perturbed finite
covariant circulation equals the unperturbed value exactly when every
edgewise defect on the interval vanishes. This is the sharp equality
case of the finite monotonicity estimate.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles, with every local defect on the selected
finite interval nonpositive. No nonzero-mass or periodicity
assumption is required.
-/
theorem finiteCovariantCirculationFrom_perturbation_response_eq_iff_all_local_defects_zero_of_nonpositive
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ)
    (hlocal : ∀ i ∈ Finset.range length,
      (hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i) ≤ 0) :
    finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length =
      finiteCovariantCirculationFrom hbar mass θ A start length ↔
    (∀ i ∈ Finset.range length,
      (hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i) = 0) := by
  have hstrict :=
    finiteCovariantCirculationFrom_perturbation_strict_iff_exists_negative_local_defect
      hbar mass θ A δ B start length hlocal
  constructor
  · intro heq i hi
    by_contra hne
    have hneg :
        (hbar / mass) *
          (δ (start + i + 1) - δ (start + i)) - B (start + i) < 0 := by
      exact lt_of_le_of_ne (hlocal i hi) hne
    have hlt := hstrict.mpr ⟨i, hi, hneg⟩
    linarith
  · intro hzero
    have hresponse :=
      finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect
        hbar mass θ A δ B start length
    rw [← sub_eq_zero, hresponse]
    apply Finset.sum_eq_zero
    intro i hi
    exact hzero i hi


/-- The absolute change in finite covariant circulation is bounded by
the sum of the absolute local phase/connection defects. This gives a
quantitative stability estimate even when local defects have mixed
signs and partially cancel.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles on an arbitrary finite interval. No sign,
nonzero-mass, periodicity, or endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_response_abs_bound_by_local_defects
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ) :
    |finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length -
      finiteCovariantCirculationFrom hbar mass θ A start length| ≤
    ∑ i ∈ Finset.range length,
      |(hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i)| := by
  rw [finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
  exact Finset.abs_sum_le_sum_abs _ _


/-- The absolute circulation response is bounded directly by the
separate magnitudes of the phase-gradient perturbation and the
connection perturbation on each edge. Unlike the local-defect bound,
this estimate does not rely on cancellation between those two
channels.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles on an arbitrary finite interval. No sign,
nonzero-mass, periodicity, or endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_response_componentwise_abs_bound
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ) :
    |finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length -
      finiteCovariantCirculationFrom hbar mass θ A start length| ≤
    ∑ i ∈ Finset.range length,
      (|hbar / mass| *
          |δ (start + i + 1) - δ (start + i)| +
        |B (start + i)|) := by
  calc
    |finiteCovariantCirculationFrom hbar mass
          (fun i => θ i + δ i)
          (fun i => A i + B i) start length -
        finiteCovariantCirculationFrom hbar mass θ A start length| ≤
      ∑ i ∈ Finset.range length,
        |(hbar / mass) *
          (δ (start + i + 1) - δ (start + i)) - B (start + i)| :=
      finiteCovariantCirculationFrom_perturbation_response_abs_bound_by_local_defects
        hbar mass θ A δ B start length
    _ ≤
      ∑ i ∈ Finset.range length,
        (|hbar / mass| *
            |δ (start + i + 1) - δ (start + i)| +
          |B (start + i)|) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [abs_mul] using
        (abs_sub
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)))
          (B (start + i)))


/-- The local-defect absolute-response estimate is attained exactly
as an equality whenever all edgewise defects have one coherent sign.
Thus cancellation is the only possible source of slack in the
triangle-inequality bound under this sign-coherence condition.

**Assumptions:** arbitrary real constants and phase, connection, and
perturbation profiles on a finite interval; every local defect on
that interval is nonnegative, or every local defect is nonpositive.
No nonzero-mass or periodicity assumption is required. -/
theorem finiteCovariantCirculationFrom_perturbation_response_abs_bound_sharp_of_uniform_local_sign
    (hbar mass : ℝ) (θ A δ B : ℕ → ℝ)
    (start length : ℕ)
    (hcoherent :
      (∀ i ∈ Finset.range length,
        0 ≤ (hbar / mass) *
          (δ (start + i + 1) - δ (start + i)) - B (start + i)) ∨
      (∀ i ∈ Finset.range length,
        (hbar / mass) *
          (δ (start + i + 1) - δ (start + i)) - B (start + i) ≤ 0)) :
    |finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + δ i)
        (fun i => A i + B i) start length -
      finiteCovariantCirculationFrom hbar mass θ A start length| =
    ∑ i ∈ Finset.range length,
      |(hbar / mass) *
        (δ (start + i + 1) - δ (start + i)) - B (start + i)| := by
  rw [finiteCovariantCirculationFrom_perturbation_response_eq_sum_local_defect]
  rcases hcoherent with hnonneg | hnonpos
  · have hsum :
        0 ≤ ∑ i ∈ Finset.range length,
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)) - B (start + i)) :=
      Finset.sum_nonneg hnonneg
    rw [abs_of_nonneg hsum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (abs_of_nonneg (hnonneg i hi)).symm
  · have hsum :
        (∑ i ∈ Finset.range length,
          ((hbar / mass) *
            (δ (start + i + 1) - δ (start + i)) - B (start + i))) ≤ 0 :=
      Finset.sum_nonpos hnonpos
    rw [abs_of_nonpos hsum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact (abs_of_nonpos (hnonpos i hi)).symm



/--
Reversing the order of the samples on an arbitrary finite interval
negates its finite winding label. The reversed path is re-anchored
at zero and traverses the original interval from its final sample
back to its initial sample.

**Assumptions:** an arbitrary real-valued phase path, starting index,
finite interval length, and integer winding label. No nonzero-length
or periodicity assumption is required.
-/
theorem finitePhaseWindingFrom_reverse_interval_negates_label
    (θ : ℕ → ℝ) (start length : ℕ) (m : ℤ) :
    HasFinitePhaseWindingFrom θ start length m ↔
      HasFinitePhaseWindingFrom
        (fun i => θ (start + length - i)) 0 length (-m) := by
  unfold HasFinitePhaseWindingFrom
  rw [finitePhaseIncrementSumFrom_eq_endpoint_difference,
    finitePhaseIncrementSumFrom_eq_endpoint_difference]
  simp only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel_right]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith

/--
For a phase path already carrying a fixed finite winding label,
an arbitrary additive phase perturbation preserves that same label
if and only if its endpoint values agree. This is the exact converse
to endpoint-balanced perturbation invariance.

**Assumptions:** an arbitrary real phase path and perturbation,
finite interval, and integer winding label already realized by the
unperturbed phase path. No sign, periodicity on intermediate
vertices, or nonzero interval-length assumption is required.
-/
theorem finitePhaseWindingFrom_preserved_iff_endpoint_balanced_perturbation
    (θ δ : ℕ → ℝ) (start length : ℕ) (m : ℤ)
    (hwinding : HasFinitePhaseWindingFrom θ start length m) :
    HasFinitePhaseWindingFrom
        (fun i => θ i + δ i) start length m ↔
      δ (start + length) = δ start := by
  unfold HasFinitePhaseWindingFrom at *
  rw [finitePhaseIncrementSumFrom_eq_endpoint_difference] at hwinding ⊢
  constructor
  · intro h
    have hcancel :
        θ (start + length) - θ start +
            (δ (start + length) - δ start) =
          θ (start + length) - θ start := by
      linarith
    linarith
  · intro h
    rw [h]
    linarith


/--
Two independent additive phase perturbations preserve a prescribed
finite winding label exactly when their endpoint increments cancel.
Neither perturbation must be endpoint-balanced on its own: a nonzero
endpoint defect in one channel may be compensated by the other.

**Assumptions:** an arbitrary real phase path, two arbitrary real
perturbation profiles, a finite interval, and an integer winding
label realized by the unperturbed path. No sign, intermediate
periodicity, or nonzero interval-length assumption is required.
-/
theorem finitePhaseWindingFrom_two_perturbations_preserved_iff_endpoint_defects_cancel
    (θ δ ε : ℕ → ℝ) (start length : ℕ) (m : ℤ)
    (hwinding : HasFinitePhaseWindingFrom θ start length m) :
    HasFinitePhaseWindingFrom
        (fun i => θ i + (δ i + ε i)) start length m ↔
      (δ (start + length) - δ start) +
        (ε (start + length) - ε start) = 0 := by
  rw [finitePhaseWindingFrom_preserved_iff_endpoint_balanced_perturbation
    θ (fun i => δ i + ε i) start length m hwinding]
  constructor <;> intro h <;> dsimp at h ⊢ <;> linarith


/--
Two finite phase paths realize exactly the same set of integer winding
labels on a fixed interval if and only if their endpoint increments
agree. The realizability assumption rules out vacuous agreement when
neither path has any integer winding label.

**Assumptions:** arbitrary real phase paths, a finite interval, and
existence of at least one winding label for the first path. No
restriction is imposed on intermediate samples or on interval length.
-/
theorem finitePhaseWindingFrom_all_labels_equiv_iff_endpoint_increment_eq
    (θ φ : ℕ → ℝ) (start length : ℕ)
    (hreal : ∃ m : ℤ, HasFinitePhaseWindingFrom θ start length m) :
    (∀ m : ℤ,
      HasFinitePhaseWindingFrom θ start length m ↔
        HasFinitePhaseWindingFrom φ start length m) ↔
      φ (start + length) - φ start =
        θ (start + length) - θ start := by
  constructor
  · intro hall
    obtain ⟨m, hm⟩ := hreal
    have hφ := (hall m).mp hm
    unfold HasFinitePhaseWindingFrom at hm hφ
    rw [finitePhaseIncrementSumFrom_eq_endpoint_difference] at hm hφ
    linarith
  · intro hend m
    unfold HasFinitePhaseWindingFrom
    rw [finitePhaseIncrementSumFrom_eq_endpoint_difference,
      finitePhaseIncrementSumFrom_eq_endpoint_difference, hend]


/--
A finite lifted phase path carries exactly one integer winding label
if and only if its endpoint increment is an integer multiple of
(2\pi). The theorem includes uniqueness, not merely existence:
the nonzero period (2\pi) makes the integer label identifiable.

**Assumptions:** an arbitrary real phase path and finite interval.
No restrictions on intermediate samples or interval length.
-/
theorem finitePhaseWindingFrom_existsUnique_iff_endpoint_increment_integer_multiple
    (θ : ℕ → ℝ) (start length : ℕ) :
    (∃! m : ℤ, HasFinitePhaseWindingFrom θ start length m) ↔
      ∃ m : ℤ,
        θ (start + length) - θ start = 2 * Real.pi * (m : ℝ) := by
  constructor
  · rintro ⟨m, hm, _hunique⟩
    unfold HasFinitePhaseWindingFrom at hm
    rw [finitePhaseIncrementSumFrom_eq_endpoint_difference] at hm
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_, ?_⟩
    · unfold HasFinitePhaseWindingFrom
      rw [finitePhaseIncrementSumFrom_eq_endpoint_difference]
      exact hm
    · intro k hk
      unfold HasFinitePhaseWindingFrom at hk
      rw [finitePhaseIncrementSumFrom_eq_endpoint_difference] at hk
      have hcast : (m : ℝ) = (k : ℝ) :=
        mul_left_cancel₀
          (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos))
          (by linarith [hm, hk])
      exact_mod_cast hcast.symm


/--
A finite family of independent additive phase perturbations preserves
a prescribed winding label exactly when the sum of their endpoint
defects is zero. Individual perturbations need not be endpoint-balanced:
nonzero defects may cancel across the finite family.

**Assumptions:** an arbitrary finite index type, real phase and
perturbation profiles, a finite interval, and a winding label already
realized by the unperturbed path. No sign or periodicity assumption
is imposed on individual perturbations.
-/
theorem finitePhaseWindingFrom_finite_superposition_preserved_iff_total_endpoint_defect_zero
    {α : Type*} [Fintype α]
    (θ : ℕ → ℝ) (δ : α → ℕ → ℝ)
    (start length : ℕ) (m : ℤ)
    (hwinding : HasFinitePhaseWindingFrom θ start length m) :
    HasFinitePhaseWindingFrom
        (fun i => θ i + ∑ a : α, δ a i) start length m ↔
      ∑ a : α,
        (δ a (start + length) - δ a start) = 0 := by
  classical
  rw [finitePhaseWindingFrom_preserved_iff_endpoint_balanced_perturbation
    θ (fun i => ∑ a : α, δ a i) start length m hwinding]
  constructor
  · intro h
    rw [Finset.sum_sub_distrib]
    linarith
  · intro h
    rw [Finset.sum_sub_distrib] at h
    linarith


/--
A finite superposition of independently winding phase perturbations
adds their integer winding labels to the label of the base path.
Unlike the endpoint-cancellation criterion, this theorem permits
each perturbation to carry a nonzero winding label.

**Assumptions:** an arbitrary finite index type, a real base phase
path, a finite interval, an integer label realized by the base path,
and an integer winding label realized by each perturbation. No sign,
periodicity, or nonzero-length assumption is required.
-/
theorem finitePhaseWindingFrom_finite_superposition_label_add
    {α : Type*} [Fintype α]
    (θ : ℕ → ℝ) (δ : α → ℕ → ℝ)
    (start length : ℕ) (m : ℤ) (k : α → ℤ)
    (hbase : HasFinitePhaseWindingFrom θ start length m)
    (hperturbations : ∀ a,
      HasFinitePhaseWindingFrom (δ a) start length (k a)) :
    HasFinitePhaseWindingFrom
      (fun i => θ i + ∑ a : α, δ a i)
      start length (m + ∑ a : α, k a) := by
  classical
  unfold HasFinitePhaseWindingFrom at hbase hperturbations ⊢
  rw [finitePhaseIncrementSumFrom_eq_endpoint_difference] at hbase
  simp only [finitePhaseIncrementSumFrom_eq_endpoint_difference] at hperturbations
  rw [finitePhaseIncrementSumFrom_eq_endpoint_difference]
  have hsum :
      (∑ a : α, δ a (start + length)) -
          (∑ a : α, δ a start) =
        2 * Real.pi * ((∑ a : α, k a : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ a : α, (δ a (start + length) - δ a start)) =
          ∑ a : α, (2 * Real.pi * (k a : ℝ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            exact hperturbations a
      _ = 2 * Real.pi * (∑ a : α, (k a : ℝ)) := by
            rw [← Finset.mul_sum]
      _ = 2 * Real.pi * ((∑ a : α, k a : ℤ) : ℝ) := by
            congr 1
            simp
  calc
    (θ (start + length) + ∑ a : α, δ a (start + length)) -
        (θ start + ∑ a : α, δ a start) =
      (θ (start + length) - θ start) +
        ((∑ a : α, δ a (start + length)) -
          (∑ a : α, δ a start)) := by ring
    _ = 2 * Real.pi * (m : ℝ) +
        2 * Real.pi * ((∑ a : α, k a : ℤ) : ℝ) := by rw [hbase, hsum]
    _ = 2 * Real.pi * ((m + ∑ a : α, k a : ℤ) : ℝ) := by
          push_cast
          ring


/--
For an arbitrary finite family of additive phase perturbations, the
superposed path has the base winding label shifted by a prescribed
integer exactly when the sum of the perturbations' endpoint defects
is that integer multiple of the phase period. Unlike the finite
label-addition theorem, no individual perturbation is required to
carry an integer winding label.

**Assumptions:** a finite index type, arbitrary real base and
perturbation paths, a finite interval, a base winding label, and a
prescribed integer label shift. No sign, periodicity, or
nonzero-length assumption is imposed.
-/
theorem finitePhaseWindingFrom_finite_superposition_label_iff_total_endpoint_defect
    {α : Type*} [Fintype α]
    (θ : ℕ → ℝ) (δ : α → ℕ → ℝ)
    (start length : ℕ) (m q : ℤ)
    (hbase : HasFinitePhaseWindingFrom θ start length m) :
    HasFinitePhaseWindingFrom
        (fun i => θ i + ∑ a : α, δ a i)
        start length (m + q) ↔
      (∑ a : α,
        (δ a (start + length) - δ a start)) =
          2 * Real.pi * (q : ℝ) := by
  classical
  unfold HasFinitePhaseWindingFrom at hbase ⊢
  rw [finitePhaseIncrementSumFrom_eq_endpoint_difference] at hbase ⊢
  have hsum :
      (∑ a : α, (δ a (start + length) - δ a start)) =
        (∑ a : α, δ a (start + length)) -
          ∑ a : α, δ a start := by
    rw [Finset.sum_sub_distrib]
  constructor
  · intro h
    push_cast at hbase h ⊢
    linarith
  · intro h
    rw [hsum] at h
    push_cast at hbase h ⊢
    linarith


/-- The absolute response of a finite covariant circulation under a
finite superposition of phase and connection perturbations is bounded
by the sum of the absolute local defects of every channel on every
edge. This estimate discards all cancellation, both between channels
and between edges, and therefore gives a channel-resolved robust
upper bound.

**Assumptions:** an arbitrary finite perturbation index type,
arbitrary real phase and connection profiles, arbitrary real
constants, and an arbitrary finite interval. No sign, nonzero-mass,
periodicity, or endpoint-balance assumption is required. -/
theorem finiteCovariantCirculationFrom_finite_superposition_response_abs_bound_by_channel_defects
    {α : Type*} [Fintype α]
    (hbar mass : ℝ) (θ A : ℕ → ℝ)
    (δ B : α → ℕ → ℝ) (start length : ℕ) :
    |finiteCovariantCirculationFrom hbar mass
        (fun i => θ i + ∑ a : α, δ a i)
        (fun i => A i + ∑ a : α, B a i) start length -
      finiteCovariantCirculationFrom hbar mass θ A start length| ≤
    ∑ i ∈ Finset.range length,
      ∑ a : α,
        |(hbar / mass) *
            (δ a (start + i + 1) - δ a (start + i)) -
          B a (start + i)| := by
  rw [finiteCovariantCirculationFrom_finite_superposition_response_eq_sum_local_defect]
  calc
    |∑ i ∈ Finset.range length,
        ∑ a : α,
          ((hbar / mass) *
              (δ a (start + i + 1) - δ a (start + i)) -
            B a (start + i))| ≤
      ∑ i ∈ Finset.range length,
        |∑ a : α,
          ((hbar / mass) *
              (δ a (start + i + 1) - δ a (start + i)) -
            B a (start + i))| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤
      ∑ i ∈ Finset.range length,
        ∑ a : α,
          |(hbar / mass) *
              (δ a (start + i + 1) - δ a (start + i)) -
            B a (start + i)| := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.abs_sum_le_sum_abs _ _


end CRPCRD
