import Mathlib
import CRPCRD.FiniteHermitianCurrent
import CRPCRD.FiniteContinuity

/-! UNVERIFIED: pending Muse build of the latest finite-graph conservation additions. -/

noncomputable section

/-!
# Section 12, Propositions 12.2–12.4: finite-graph Schrödinger propagation

Source correspondence: Section 12, Propositions 12.2–12.4 and
equations (128)–(139) of *Complementary Relational Dynamics and
Three-Dimensional Closure*.

The graph-specific model is a finite undirected weighted graph with
symmetric nonnegative couplings supported on adjacent vertices and a
real on-site potential. Its Hamiltonian has diagonal
Vᵢ + ∑ₖ κᵢₖ and off-diagonal −κᵢⱼ, matching the weighted graph
Laplacian in (133). The factor 1/ℏ is included in the generator.

Proposition 12.2 is represented as the algebraic instantaneous
density-derivative identity for an arbitrary finite Hermitian
generator. The weighted-graph specialization is supplied separately
by the Hamiltonian and generator declarations below. This is not a
theorem about existence, uniqueness, or differentiability of
solutions of the time-dependent ODE; it proves the derivative formula
at each state. Proposition 12.3 gives the graph-specific antisymmetric
edge current and regional balance, reusing the existing current and
continuity definitions.

For Proposition 12.4, the matrix-power argument uses a natural-valued
distance-like function satisfying zero diagonal and the triangle
inequality, together with one-edge support of nonzero generator
entries. The structure does not itself enforce symmetry or separation
of points, so it is not by itself a complete graph-metric structure.
When instantiated with the ordinary graph distance of the undirected
graph, it gives the paper's graph-distance statement. The matrix
exponential estimate is generic in the matrix argument; Hermiticity
is needed for the physical Schrödinger interpretation, but not for
the algebraic entrywise tail estimate.

The finite matrix exponential is `NormedSpace.exp` and equation
(138) is obtained by extracting matrix entries and splitting the
factorial series. The chosen norm is Mathlib's L-infinity induced
operator norm (maximum absolute row-sum norm). Proposition 12.4
states an operator-norm bound but does not specify the norm convention;
this module makes that choice explicit. Matrix-power estimates use
the explicit submultiplicativity of this norm and an induction, not
a generic `norm_pow` theorem. Proposition 12.5's regular-lattice
continuum limit, finite propagation speed, and relativistic causal
cone are not formalized. The code has not been build-verified.



-/


/-- A finite natural-valued distance-like function. The matrix-power
argument uses only zero diagonal and the triangle inequality; symmetry
and separation are not required here. To instantiate the paper's
undirected graph distance, supply its usual metric properties as well. -/
structure FiniteGraphP124Distance (n : ℕ) where
  dist : Fin n → Fin n → ℕ
  dist_self : ∀ i, dist i i = 0
  dist_triangle : ∀ i k j, dist i j ≤ dist i k + dist k j

/-- Proposition 12.4, algebraic core: if a matrix generator has no
nonzero entry beyond one graph edge, then its mth power has no
nonzero entry between vertices whose graph distance exceeds m. -/
theorem finiteGraphP124_matrixPower_eq_zero_below_distance
    {n : ℕ} (G : FiniteGraphP124Distance n)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (hlocal : ∀ i j, H i j ≠ 0 → G.dist i j ≤ 1)
    (m : ℕ) (i j : Fin n) (hfar : m < G.dist i j) :
    (H ^ m) i j = 0 := by
  classical
  induction m generalizing i j with
  | zero =>
      have hij : i ≠ j := by
        intro h
        subst j
        have : 0 < G.dist i i := by simpa using hfar
        rw [G.dist_self] at this
        omega
      simp [Matrix.one_apply, hij]
  | succ m ih =>
      rw [pow_succ]
      simp only [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hleft : (H ^ m) i k = 0
      · simp [hleft]
      · by_cases hright : H k j = 0
        · simp [hright]
        · have hik : G.dist i k ≤ m := by
            by_contra hnot
            have hgt : m < G.dist i k := by omega
            exact hleft (ih i k hgt)
          have hkj : G.dist k j ≤ 1 := hlocal k j hright
          have htri := G.dist_triangle i k j
          omega

/-- The finite matrix exponential used for Proposition 12.4. Its norm
is Mathlib's L-infinity induced operator norm (the maximum absolute
row-sum norm). The local normed-algebra choice is explicit because
Mathlib deliberately does not choose a canonical matrix norm. -/
noncomputable local instance instFiniteGraphP124MatrixNormedRing {n : ℕ} :
    NormedRing (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.linftyOpNormedRing

noncomputable local instance instFiniteGraphP124MatrixNormedAlgebra {n : ℕ} :
    NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.linftyOpNormedAlgebra

noncomputable def finiteGraphP124MatrixExp {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ℂ H

/-- Proposition 12.4, equation (138), finite-matrix form. If the
matrix is supported on the diagonal and one-edge transitions, then
the (i,j) coefficient of its exponential has no contributions below
the graph distance. The remaining series is indexed from zero, with
the factorial and matrix-power indices shifted by the distance. -/
theorem finiteGraphP124_matrixExp_entry_eq_tail
    {n : ℕ} (G : FiniteGraphP124Distance n)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (hlocal : ∀ i j, H i j ≠ 0 → G.dist i j ≤ 1)
    (r : ℕ) (i j : Fin n) (hr : r ≤ G.dist i j) :
    finiteGraphP124MatrixExp H i j =
      ∑' m : ℕ, ((Nat.factorial (m + r) : ℝ)⁻¹) • (H ^ (m + r)) i j := by
  change (NormedSpace.exp ℂ H) i j = _
  let f : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun m => ((Nat.factorial m : ℂ)⁻¹) • H ^ m
  have hs : HasSum f (NormedSpace.exp ℂ H) := by
    simpa [f] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) H)
  have hshift : Summable (fun m : ℕ => f (m + r)) :=
    (summable_nat_add_iff r).mpr hs.summable
  have hsplit := hs.summable.sum_add_tsum_nat_add r
  have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) hsplit
  simp only [Matrix.add_apply] at hentry
  let ev₁ : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.proj i
  let ev₂ : (Fin n → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj j
  let ev : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    ev₂.comp ev₁
  have hev := ev.map_tsum hshift
  have hev' :
      (∑' m : ℕ, f (m + r)) i j =
        ∑' m : ℕ, f (m + r) i j := by
    simpa [ev] using hev
  rw [hs.tsum_eq] at hentry
  rw [hev'] at hentry
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, f] at hentry
  have hlow :
      (∑ m ∈ Finset.range r,
        ((Nat.factorial m : ℂ)⁻¹) • (H ^ m) i j) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm' : m < r := Finset.mem_range.mp hm
    have hfar : m < G.dist i j := lt_of_lt_of_le hm' hr
    rw [finiteGraphP124_matrixPower_eq_zero_below_distance
      G H hlocal m i j hfar]
    simp
  rw [hlow, zero_add] at hentry
  simpa [Nat.add_comm, Complex.real_smul] using hentry.symm

/-- Each matrix-power entry is bounded by the corresponding power of
the L-infinity induced operator norm. This is the norm choice used
for M in the finite-graph exponential estimate; it is the maximum
absolute row-sum norm, not the Hilbert-space L2 operator norm. -/
theorem finiteGraphP124_matrixPower_entry_norm_le
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (m : ℕ) (i j : Fin n) :
    ‖(H ^ m) i j‖ ≤ ‖H‖ ^ m := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    letI : Nonempty (Fin (n + 1)) := ⟨0⟩
    have hentry : ‖(H ^ m) i j‖ ≤ ‖H ^ m‖ := by
      rw [Matrix.linfty_opNorm_def]
      have hrow :
          ‖(H ^ m) i j‖₊ ≤
            ∑ k : Fin (n + 1), ‖(H ^ m) i k‖₊ :=
        Finset.single_le_sum
          (s := Finset.univ)
          (f := fun k : Fin (n + 1) => ‖(H ^ m) i k‖₊)
          (fun k hk => zero_le (‖(H ^ m) i k‖₊))
          (Finset.mem_univ j)
      have hsup := Finset.le_sup (s := (Finset.univ : Finset (Fin (n + 1))))
        (f := fun i : Fin (n + 1) => ∑ k : Fin (n + 1), ‖(H ^ m) i k‖₊)
        (Finset.mem_univ i)
      exact_mod_cast le_trans hrow hsup
    have hpow (m : ℕ) : ‖H ^ m‖ ≤ ‖H‖ ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, pow_succ]
          exact (Matrix.linfty_opNorm_mul (H ^ m) H).trans
            (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    calc
      ‖(H ^ m) i j‖ ≤ ‖H ^ m‖ := hentry
      _ ≤ ‖H‖ ^ m := hpow m

/-- The factorial product divides the factorial of the sum, hence is
no larger than it. This is the natural-number comparison underlying
the scalar exponential-tail estimate. -/
theorem finiteGraphP124_factorial_mul_le_factorial_add
    (r k : ℕ) :
    r.factorial * k.factorial ≤ (r + k).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add r k)

/-- Scalar factorial-tail estimate used in equation (139). The proof
reindexes n = r + k, compares factorials using
Nat.factorial_mul_factorial_dvd_factorial_add, sums with
Summable.tsum_le_tsum, factors the constant with
Summable.tsum_mul_left, and identifies the real exponential series
using Real.exp_eq_exp_ℝ and NormedSpace.exp_eq_tsum_div. -/
theorem finiteGraphP124_real_factorial_tail_le_exp
    (x : ℝ) (hx : 0 ≤ x) (r : ℕ) :
    (∑' k : ℕ, x ^ (k + r) / (Nat.factorial (k + r) : ℝ)) ≤
      Real.exp x * (x ^ r / (Nat.factorial r : ℝ)) := by
  have hfac (k : ℕ) :
      (Nat.factorial r : ℝ) * (Nat.factorial k : ℝ) ≤
        (Nat.factorial (r + k) : ℝ) := by
    exact_mod_cast finiteGraphP124_factorial_mul_le_factorial_add r k
  have hterm (k : ℕ) :
      x ^ (k + r) / (Nat.factorial (k + r) : ℝ) ≤
        (x ^ r / (Nat.factorial r : ℝ)) *
          (x ^ k / (Nat.factorial k : ℝ)) := by
    have hpow : x ^ (k + r) = x ^ r * x ^ k := by
      rw [pow_add]
      ring
    rw [hpow, Nat.add_comm]
    calc
      x ^ r * x ^ k / (Nat.factorial (r + k) : ℝ) ≤
          x ^ r * x ^ k /
            ((Nat.factorial r : ℝ) * (Nat.factorial k : ℝ)) := by
        apply div_le_div_of_nonneg_left
        · positivity
        · positivity
        · exact hfac k
      _ = (x ^ r / (Nat.factorial r : ℝ)) *
          (x ^ k / (Nat.factorial k : ℝ)) := by
        field_simp
        <;> ring
  have hbase : Summable (fun k : ℕ =>
      x ^ k / (Nat.factorial k : ℝ)) :=
    Real.summable_pow_div_factorial x
  have htail : Summable (fun k : ℕ =>
      x ^ (k + r) / (Nat.factorial (k + r) : ℝ)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff r).2 hbase
  have hscaled : Summable (fun k : ℕ =>
      (x ^ r / (Nat.factorial r : ℝ)) *
        (x ^ k / (Nat.factorial k : ℝ))) :=
    hbase.mul_left (x ^ r / (Nat.factorial r : ℝ))
  calc
    (∑' k : ℕ, x ^ (k + r) / (Nat.factorial (k + r) : ℝ))
        ≤ ∑' k : ℕ,
          (x ^ r / (Nat.factorial r : ℝ)) *
            (x ^ k / (Nat.factorial k : ℝ)) :=
      htail.tsum_le_tsum hterm hscaled
    _ = (x ^ r / (Nat.factorial r : ℝ)) *
          (∑' k : ℕ, x ^ k / (Nat.factorial k : ℝ)) :=
      hbase.tsum_mul_left _
    _ = Real.exp x * (x ^ r / (Nat.factorial r : ℝ)) := by
      have hexp := congrFun (NormedSpace.exp_eq_tsum_div (𝕂 := ℝ)) x
      rw [Real.exp_eq_exp_ℝ, hexp]
      ring

/-- Schrödinger propagator for the finite graph Hamiltonian. The
exponent is exactly A = −i(t/ℏ)H; ℏ positivity is imposed in the
estimate theorem below, where division by ℏ is used. -/
noncomputable def finiteGraphP124SchrodingerPropagator
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (t hbar : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  finiteGraphP124MatrixExp
    (((Complex.I : ℂ) * (-(t / hbar : ℝ))) • H)

/-- Proposition 12.4, equation (139), for the finite weighted-graph
Schrödinger propagator. Here M bounds the L-infinity induced matrix
operator norm (the maximum absolute row-sum norm), and ℏ is strictly
positive. The exponent is A = −i(t/ℏ)H, so
‖A‖ ≤ |t|M/ℏ. The distance parameter r is exactly d_G(i,j). -/
theorem finiteGraphP124_schrodingerPropagator_norm_le
    {n : ℕ} (G : FiniteGraphP124Distance n)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (hlocal : ∀ i j, H i j ≠ 0 → G.dist i j ≤ 1)
    (t hbar M : ℝ) (hhbar : 0 < hbar) (hM : ‖H‖ ≤ M)
    (i j : Fin n) :
    ‖finiteGraphP124SchrodingerPropagator H t hbar i j‖ ≤
      Real.exp (|t| * M / hbar) *
        ((|t| * M / hbar) ^ (G.dist i j) /
          (Nat.factorial (G.dist i j) : ℝ)) := by
  let A : Matrix (Fin n) (Fin n) ℂ :=
    (((Complex.I : ℂ) * (-(t / hbar : ℝ))) • H)
  let x : ℝ := |t| * M / hbar
  have hM0 : 0 ≤ M := le_trans (norm_nonneg H) hM
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hAnorm : ‖A‖ ≤ x := by
    dsimp [A, x]
    rw [norm_smul, Complex.norm_mul, Complex.norm_I,
      one_mul, norm_neg, Complex.norm_real]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hhbar]
    calc
      (|t| / hbar) * ‖H‖ ≤ (|t| / hbar) * M :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = |t| * M / hbar := by ring
  have hAlocal : ∀ a b, A a b ≠ 0 → G.dist a b ≤ 1 := by
    intro a b hab
    apply hlocal a b
    intro hzero
    apply hab
    simp [A, hzero]
  have htail := finiteGraphP124_matrixExp_entry_eq_tail
    G A hAlocal (G.dist i j) i j (le_rfl)
  let f : ℕ → ℂ := fun m =>
    ((Nat.factorial (m + G.dist i j) : ℝ)⁻¹) •
      (A ^ (m + G.dist i j)) i j
  have hscalar : Summable (fun m : ℕ =>
      x ^ (m + G.dist i j) /
        (Nat.factorial (m + G.dist i j) : ℝ)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff (G.dist i j)).2
        (Real.summable_pow_div_factorial x)
  have hterm (m : ℕ) : ‖f m‖ ≤
      x ^ (m + G.dist i j) /
        (Nat.factorial (m + G.dist i j) : ℝ) := by
    dsimp [f]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      (Nat.factorial (m + G.dist i j) : ℝ)⁻¹ *
          ‖(A ^ (m + G.dist i j)) i j‖
          ≤ (Nat.factorial (m + G.dist i j) : ℝ)⁻¹ *
              ‖A‖ ^ (m + G.dist i j) :=
        mul_le_mul_of_nonneg_left
          (finiteGraphP124_matrixPower_entry_norm_le A
            (m + G.dist i j) i j) (by positivity)
      _ ≤ (Nat.factorial (m + G.dist i j) : ℝ)⁻¹ *
            x ^ (m + G.dist i j) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg A) hAnorm _) (by positivity)
      _ = x ^ (m + G.dist i j) /
            (Nat.factorial (m + G.dist i j) : ℝ) := by
        rw [div_eq_mul_inv]
        ring
  have hnorm : Summable (fun m : ℕ => ‖f m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hscalar
  have htailBound := finiteGraphP124_real_factorial_tail_le_exp
    x hx (G.dist i j)
  calc
    ‖finiteGraphP124SchrodingerPropagator H t hbar i j‖ =
        ‖∑' m : ℕ, f m‖ := by
          change ‖finiteGraphP124MatrixExp A i j‖ = _
          rw [htail]
    _ ≤ ∑' m : ℕ, ‖f m‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ,
        x ^ (m + G.dist i j) /
          (Nat.factorial (m + G.dist i j) : ℝ) :=
      hnorm.tsum_le_tsum hterm hscalar
    _ ≤ Real.exp x *
        (x ^ (G.dist i j) /
          (Nat.factorial (G.dist i j) : ℝ)) := htailBound

namespace CRPCRD


/-- Proposition 12.2: for a finite Hermitian generator (with 1/ℏ
absorbed into the generator), the instantaneous derivative of total
pair weight is zero. -/
theorem finiteGraphP122_totalPairWeightDerivative_zero
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j)) :
    ∑ i, finiteQuantumDensityDerivative H ψ i = 0 := by
  exact finiteQuantumTotalDensityDerivative_zero H ψ hH

/-- Proposition 12.3: the oriented edge flux induced by a Hermitian
finite generator is antisymmetric. The generator includes the paper's
factor 1/ℏ; for off-diagonal entries H i j = -κᵢⱼ/ℏ, this is the
paper's 2κᵢⱼ/ℏ · Im(conj(ψᵢ) ψⱼ) convention. -/
theorem finiteGraphP123_edgeFlux_antisymmetric
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j)) (i j : Fin n) :
    finiteHermitianEdgeCurrent H ψ j i =
      -finiteHermitianEdgeCurrent H ψ i j := by
  exact finiteHermitianEdgeCurrent_antisymmetric H ψ hH i j

/-- Proposition 12.3: the density-rate sum in any finite vertex region
is exactly the negative outward edge flux through its cut. -/
theorem finiteGraphP123_regionBalance
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (R : Finset (Fin n)) :
    (∑ i ∈ R, finiteQuantumDensityDerivative H ψ i) =
      -finiteCutFlux (finiteHermitianEdgeCurrent H ψ) R := by
  exact finiteQuantumDensityRate_eq_neg_boundaryFlux H ψ hH R

/-- Proposition 12.3: internal edge contributions cancel, so the
regional balance is exactly a boundary-flux law. -/
theorem finiteGraphP123_regionComplementBalance
    {n : ℕ} (H : Fin n → Fin n → ℂ) (ψ : Fin n → ℂ)
    (hH : ∀ i j, H j i = star (H i j))
    (R : Finset (Fin n)) :
    (∑ i ∈ R, finiteQuantumDensityDerivative H ψ i) +
      (∑ i ∈ Rᶜ, finiteQuantumDensityDerivative H ψ i) = 0 := by
  exact finiteQuantumDensityRate_region_complement H ψ hH R

/-- Every matrix-power coefficient of order strictly below the graph
distance is zero: the first-possible-transfer-order assertion of
Proposition 12.4. -/
theorem finiteGraphP124_firstPossibleTransferOrder
    {n : ℕ} (G : FiniteGraphP124Distance n)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (hlocal : ∀ i j, H i j ≠ 0 → G.dist i j ≤ 1)
    (i j : Fin n) (m : ℕ) (hm : m < G.dist i j) :
    (H ^ m) i j = 0 :=
  finiteGraphP124_matrixPower_eq_zero_below_distance G H hlocal m i j hm

/-- Finite undirected weighted graph data for the Hamiltonian in
Section 12, equation (133). The coupling is symmetric, nonnegative,
and zero away from adjacent pairs. The on-site potential is real.
Irreflexivity excludes self-edges; the diagonal Laplacian contribution
is therefore the sum of all incident couplings. -/
structure FiniteWeightedGraphP123 (n : ℕ) where
  adjacent : Fin n → Fin n → Prop
  adjacent_symm : ∀ i j, adjacent i j → adjacent j i
  adjacent_irrefl : ∀ i, ¬ adjacent i i
  kappa : Fin n → Fin n → ℝ
  kappa_symm : ∀ i j, kappa i j = kappa j i
  kappa_nonneg : ∀ i j, 0 ≤ kappa i j
  kappa_zero_of_not_adj : ∀ i j, ¬ adjacent i j → kappa i j = 0
  potential : Fin n → ℝ

/-- The real weighted-graph Hamiltonian from equations (129) and
(133). Its diagonal is Vᵢ + ∑ₖ κᵢₖ, including the diagonal part of
the graph Laplacian; its off-diagonal entry is −κᵢⱼ. -/
def finiteWeightedGraphP123Hamiltonian {n : ℕ}
    (G : FiniteWeightedGraphP123 n) (i j : Fin n) : ℂ :=
  if h : i = j then
    (((G.potential i + ∑ k, G.kappa i k) : ℝ) : ℂ)
  else
    ((-G.kappa i j : ℝ) : ℂ)

/-- On distinct vertices, the finite weighted-graph Hamiltonian
entry is exactly the negative real edge coupling. This identifies
the off-diagonal Hamiltonian data with the graph coupling; it is a
finite algebraic identity. -/
theorem finiteWeightedGraphP123Hamiltonian_offDiagonal_eq_neg_kappa
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (i j : Fin n)
    (hij : i ≠ j) :
    finiteWeightedGraphP123Hamiltonian G i j =
      ((-G.kappa i j : ℝ) : ℂ) := by
  simp [finiteWeightedGraphP123Hamiltonian, hij]


/-- On the diagonal, the finite weighted-graph Hamiltonian is the
real on-site potential plus the total incident coupling. This is the
diagonal weighted-Laplacian coefficient, stated as an explicit
finite algebraic identity. -/
theorem finiteWeightedGraphP123Hamiltonian_diagonal_eq_potential_add_couplings
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (i : Fin n) :
    finiteWeightedGraphP123Hamiltonian G i i =
      (((G.potential i + ∑ k, G.kappa i k) : ℝ) : ℂ) := by
  simp [finiteWeightedGraphP123Hamiltonian]


/-- Irreflexivity and support of the coupling imply that there are no
self-edge weights. -/
theorem finiteWeightedGraphP123_kappa_self_zero
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (i : Fin n) :
    G.kappa i i = 0 :=
  G.kappa_zero_of_not_adj i i (G.adjacent_irrefl i)

/-- A non-adjacent off-diagonal Hamiltonian entry vanishes. -/
theorem finiteWeightedGraphP123Hamiltonian_zero_of_not_adj
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (i j : Fin n)
    (hij : i ≠ j) (hnadj : ¬ G.adjacent i j) :
    finiteWeightedGraphP123Hamiltonian G i j = 0 := by
  simp [finiteWeightedGraphP123Hamiltonian, hij,
    G.kappa_zero_of_not_adj i j hnadj]

/-- Off-diagonal support of the finite weighted-graph Hamiltonian:
a nonzero coupling entry can occur only on an adjacent pair. This is
the one-edge locality premise used by the finite propagation-order
argument; it is a finite graph statement. -/
theorem finiteWeightedGraphP123Hamiltonian_nonzero_implies_adjacent
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (i j : Fin n)
    (hij : i ≠ j)
    (hH : finiteWeightedGraphP123Hamiltonian G i j ≠ 0) :
    G.adjacent i j := by
  by_contra hnadj
  exact hH (finiteWeightedGraphP123Hamiltonian_zero_of_not_adj
    G i j hij hnadj)

/-- The weighted-graph Hamiltonian is Hermitian. The real potential
and the real weighted-Laplacian diagonal are retained on the diagonal. -/
theorem finiteWeightedGraphP123Hamiltonian_hermitian
    {n : ℕ} (G : FiniteWeightedGraphP123 n) :
    ∀ i j, finiteWeightedGraphP123Hamiltonian G j i =
      star (finiteWeightedGraphP123Hamiltonian G i j) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp [finiteWeightedGraphP123Hamiltonian]
  · simp [finiteWeightedGraphP123Hamiltonian, hij, Ne.symm hij,
      G.kappa_symm]

/-- For the finite weighted-graph Hamiltonian, the quadratic form
`∑ⱼ conj(ψⱼ) (Hψ)ⱼ` is real. This is the algebraic reality
statement used in the total pair-weight conservation argument. -/
theorem finiteWeightedGraphP123Hamiltonian_quadraticForm_im_zero
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (ψ : Fin n → ℂ) :
    (∑ i, star (ψ i) *
      finiteHamiltonianAction (finiteWeightedGraphP123Hamiltonian G) ψ i).im = 0 := by
  let q : ℂ := ∑ i, star (ψ i) *
    finiteHamiltonianAction (finiteWeightedGraphP123Hamiltonian G) ψ i
  have hq : star q = q := by
    dsimp [q]
    unfold finiteHamiltonianAction
    simp only [map_sum, map_mul, Finset.mul_sum, star_star]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp [finiteWeightedGraphP123Hamiltonian_hermitian G j i]
    ring
  have him := congrArg Complex.im hq
  have hstar : (star q).im = -q.im := Complex.conj_im q
  have him' : -q.im = q.im := hstar.symm.trans him
  change q.im = 0
  linarith
/-- Dividing the Hamiltonian by the positive action scale gives the
generator in ψ̇ = −iHψ/ℏ, matching the existing finite Schrödinger
vector-field convention. -/
noncomputable def finiteWeightedGraphP123Generator {n : ℕ}
    (G : FiniteWeightedGraphP123 n) (hbar : ℝ) (_hhbar : 0 < hbar)
    (i j : Fin n) : ℂ :=
  (1 / (hbar : ℝ) : ℝ) • finiteWeightedGraphP123Hamiltonian G i j

/-- The action-scaled weighted-graph generator remains Hermitian. -/
theorem finiteWeightedGraphP123Generator_hermitian
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (hbar : ℝ) (hhbar : 0 < hbar) :
    ∀ i j, finiteWeightedGraphP123Generator G hbar hhbar j i =
      star (finiteWeightedGraphP123Generator G hbar hhbar i j) := by
  intro i j
  simp [finiteWeightedGraphP123Generator,
    finiteWeightedGraphP123Hamiltonian_hermitian G i j]

/-- On an off-diagonal adjacent pair, the current of the scaled
weighted-graph generator is exactly equation (134). -/
theorem finiteWeightedGraphP123Generator_edgeCurrent
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (hbar : ℝ) (hhbar : 0 < hbar)
    (ψ : Fin n → ℂ) (i j : Fin n) (hij : i ≠ j) :
    finiteHermitianEdgeCurrent
      (finiteWeightedGraphP123Generator G hbar hhbar) ψ i j =
      (2 * G.kappa i j / hbar) *
        (star (ψ i) * ψ j).im := by
  simp [finiteHermitianEdgeCurrent, finiteWeightedGraphP123Generator,
    finiteWeightedGraphP123Hamiltonian, hij, Complex.mul_im]
  ring

/-- The generator of a finite weighted graph inherits total pair
weight conservation from the existing general-Hermitian theorem. -/
theorem finiteWeightedGraphP123_totalPairWeightDerivative_zero
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (hbar : ℝ) (hhbar : 0 < hbar)
    (ψ : Fin n → ℂ) :
    ∑ i, finiteQuantumDensityDerivative
      (finiteWeightedGraphP123Generator G hbar hhbar) ψ i = 0 :=
  finiteQuantumTotalDensityDerivative_zero
    (finiteWeightedGraphP123Generator G hbar hhbar) ψ
    (finiteWeightedGraphP123Generator_hermitian G hbar hhbar)

/-- The graph-distance locality hypothesis for Proposition 12.4
follows from adjacency being one-step and couplings vanishing away
from adjacent vertices. The diagonal Hamiltonian term is allowed:
the graph distance from a vertex to itself is zero. -/
theorem finiteWeightedGraphP123Generator_local
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (D : FiniteGraphP124Distance n)
    (hadj : ∀ i j, G.adjacent i j → D.dist i j ≤ 1)
    (hbar : ℝ) (hhbar : 0 < hbar) :
    ∀ i j, finiteWeightedGraphP123Generator G hbar hhbar i j ≠ 0 →
      D.dist i j ≤ 1 := by
  intro i j hnonzero
  by_cases hij : i = j
  · subst j
    rw [D.dist_self]
    omega
  · by_cases hadj' : G.adjacent i j
    · exact hadj i j hadj'
    · have hk : G.kappa i j = 0 :=
        G.kappa_zero_of_not_adj i j hadj'
      simp [finiteWeightedGraphP123Generator,
        finiteWeightedGraphP123Hamiltonian, hij, hk] at hnonzero


/-- The real weighted graph Laplacian associated with the coupling
matrix. The sign convention is positive semidefinite:
(Lx)_i = ∑ⱼ κᵢⱼ (xᵢ - xⱼ). -/
def finiteWeightedGraphP123LaplacianAction {n : ℕ}
    (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => ∑ j, G.kappa i j * (x i - x j)

/-- Exact discrete Leibniz rule for the finite weighted-graph
Laplacian. The product rule contains an edge correction formed from
the product of the two endpoint differences:
L(fg)_i = f_i L(g)_i + g_i L(f)_i
          - ∑ⱼ κᵢⱼ (f_i - f_j)(g_i - g_j).
This is a pointwise finite-graph identity; it requires no
connectedness, positivity, or symmetry assumption on the weights. -/
theorem finiteWeightedGraphP123Laplacian_product_rule
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (f g : Fin n → ℝ) (i : Fin n) :
    finiteWeightedGraphP123LaplacianAction G (fun j => f j * g j) i =
      f i * finiteWeightedGraphP123LaplacianAction G g i +
        g i * finiteWeightedGraphP123LaplacianAction G f i -
          ∑ j, G.kappa i j * (f i - f j) * (g i - g j) := by
  classical
  simp only [finiteWeightedGraphP123LaplacianAction]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Exact finite Dirichlet-energy identity for the weighted graph
Laplacian. Symmetry of the couplings is essential for pairing the
(i,j) and (j,i) contributions. -/
theorem finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ) :
    (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) =
      (1 / 2 : ℝ) *
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
  classical
  let q : ℝ := ∑ i, x i *
    finiteWeightedGraphP123LaplacianAction G x i
  let t₁ : ℝ := ∑ i, ∑ j,
    G.kappa i j * (x i - x j) * x i
  let t₂ : ℝ := ∑ i, ∑ j,
    G.kappa i j * (x i - x j) * x j
  have hq : q = t₁ := by
    dsimp [q, t₁, finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hswap : t₂ = -t₁ := by
    dsimp [t₁, t₂]
    calc
      (∑ i, ∑ j, G.kappa i j * (x i - x j) * x j)
          = ∑ j, ∑ i, G.kappa i j * (x i - x j) * x j :=
            Finset.sum_comm
      _ = ∑ i, ∑ j, G.kappa i j * (x j - x i) * x i := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            rw [G.kappa_symm]
      _ = - ∑ i, ∑ j, G.kappa i j * (x i - x j) * x i := by
            simp_rw [show ∀ i j,
              G.kappa i j * (x j - x i) * x i =
                -(G.kappa i j * (x i - x j) * x i) from
              fun i j => by ring]
            simp
  have henergy : (∑ i, ∑ j,
      G.kappa i j * (x i - x j) ^ 2) = t₁ - t₂ := by
    dsimp [t₁, t₂]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  change q = (1 / 2 : ℝ) *
    (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2)
  rw [hq, henergy, hswap]
  ring


/-- Bilinear Dirichlet-form identity for the finite weighted graph
Laplacian. It expresses the pairing of an arbitrary real field x with
the Laplacian of another field y as a symmetric edge-difference form.
In particular, it gives the finite-dimensional self-adjointness
identity without requiring connectedness or strictly positive edges. -/
theorem finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (x y : Fin n → ℝ) :
    (∑ i, x i * finiteWeightedGraphP123LaplacianAction G y i) =
      (1 / 2 : ℝ) *
        ∑ i, ∑ j,
          G.kappa i j * (x i - x j) * (y i - y j) := by
  classical
  let t₁ : ℝ := ∑ i, ∑ j,
    G.kappa i j * (y i - y j) * x i
  let t₂ : ℝ := ∑ i, ∑ j,
    G.kappa i j * (y i - y j) * x j
  have hleft :
      (∑ i, x i * finiteWeightedGraphP123LaplacianAction G y i) = t₁ := by
    dsimp [t₁, finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hswap : t₂ = -t₁ := by
    dsimp [t₁, t₂]
    calc
      (∑ i, ∑ j, G.kappa i j * (y i - y j) * x j)
          = ∑ j, ∑ i, G.kappa i j * (y i - y j) * x j :=
            Finset.sum_comm
      _ = ∑ i, ∑ j, G.kappa i j * (y j - y i) * x i := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            rw [G.kappa_symm]
      _ = - ∑ i, ∑ j, G.kappa i j * (y i - y j) * x i := by
            simp_rw [show ∀ i j,
              G.kappa i j * (y j - y i) * x i =
                -(G.kappa i j * (y i - y j) * x i) from
              fun i j => by ring]
            simp
  have hedge :
      (∑ i, ∑ j,
        G.kappa i j * (x i - x j) * (y i - y j)) = t₁ - t₂ := by
    dsimp [t₁, t₂]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hleft, hedge, hswap]
  ring

/-- Nonnegativity of the finite weighted graph Dirichlet energy.
Only symmetric, nonnegative edge weights are required; no connectedness
or positive lower bound on individual edges is assumed. -/
theorem finiteWeightedGraphP123Laplacian_energy_nonneg
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ) :
    0 ≤ ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i := by
  rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))



/-- Lower spectral-form bound for the finite weighted-graph
Schrödinger operator. A pointwise lower bound on the on-site potential
is inherited by the full quadratic form because the symmetric
nonnegative graph Laplacian contributes a nonnegative Dirichlet energy.
No connectedness, completeness, or positive lower edge-weight bound is
needed. -/
theorem finiteWeightedGraphP123Schrodinger_quadratic_lower_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (v₀ : ℝ) (hV : ∀ i : Fin n, v₀ ≤ G.potential i)
    (x : Fin n → ℝ) :
    v₀ * (∑ i, (x i) ^ 2) ≤
      ∑ i, x i *
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) := by
  have hpotential :
      v₀ * (∑ i, (x i) ^ 2) ≤
        ∑ i, x i * (G.potential i * x i) := by
    calc
      v₀ * (∑ i, (x i) ^ 2) =
          ∑ i, v₀ * (x i) ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i, G.potential i * (x i) ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_right (hV i) (sq_nonneg (x i))
      _ = ∑ i, x i * (G.potential i * x i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
  have henergy :=
    finiteWeightedGraphP123Laplacian_energy_nonneg G x
  have hcombine :
      (∑ i, x i * (G.potential i * x i)) +
          (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) =
        ∑ i, x i *
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    v₀ * (∑ i, (x i) ^ 2) ≤
        ∑ i, x i * (G.potential i * x i) := hpotential
    _ ≤ (∑ i, x i * (G.potential i * x i)) +
          (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) :=
      le_add_of_nonneg_right henergy
    _ = ∑ i, x i *
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i) := hcombine


/-- On a complete positively weighted finite graph, the kernel of the
positive-sign weighted Laplacian consists exactly of constant functions.
The strict positivity assumption is imposed only off the diagonal; it
rules out disconnected zero-weight pairs and is stronger than mere
nonnegativity of the graph weights. -/
theorem finiteWeightedGraphP123Laplacian_eq_zero_iff_constant
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (hpos : ∀ i j : Fin n, i ≠ j → 0 < G.kappa i j)
    (x : Fin n → ℝ) :
    (∀ i, finiteWeightedGraphP123LaplacianAction G x i = 0) ↔
      ∀ i j, x i = x j := by
  constructor
  · intro hL
    have henergy :
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) = 0 := by
      have hq :
          (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) = 0 := by
        simp [hL]
      rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy] at hq
      nlinarith
    have hinner_nonneg (i : Fin n) :
        0 ≤ ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
    have hterm (i j : Fin n) :
        G.kappa i j * (x i - x j) ^ 2 = 0 := by
      have hjle :
          G.kappa i j * (x i - x j) ^ 2 ≤
            ∑ k, G.kappa i k * (x i - x k) ^ 2 :=
        Finset.single_le_sum
          (fun k hk => mul_nonneg (G.kappa_nonneg i k)
            (sq_nonneg (x i - x k))) (Finset.mem_univ j)
      have hile :
          (∑ k, G.kappa i k * (x i - x k) ^ 2) ≤
            ∑ k, ∑ l, G.kappa k l * (x k - x l) ^ 2 :=
        Finset.single_le_sum (fun k hk => hinner_nonneg k)
          (Finset.mem_univ i)
      have hnonneg :
          0 ≤ G.kappa i j * (x i - x j) ^ 2 :=
        mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
      linarith
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · have hsq : (x i - x j) ^ 2 = 0 := by
        by_contra hne
        have hsquare : 0 < (x i - x j) ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have hpositive :
            0 < G.kappa i j * (x i - x j) ^ 2 :=
          mul_pos (hpos i j hij) hsquare
        linarith [hterm i j]
      nlinarith
  · intro hconst i
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hconst i j]
    ring



/-- For an arbitrary finite symmetric nonnegative weighted graph, the
kernel of the weighted Laplacian consists exactly of functions that
agree across every strictly positive-weight pair. No connectedness or
completeness assumption is imposed. -/
theorem finiteWeightedGraphP123Laplacian_eq_zero_iff_edgewise_constant
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ) :
    (∀ i, finiteWeightedGraphP123LaplacianAction G x i = 0) ↔
      ∀ i j, 0 < G.kappa i j → x i = x j := by
  constructor
  · intro hL i j hij
    have henergy :
        (∑ k, ∑ l, G.kappa k l * (x k - x l) ^ 2) = 0 := by
      have hq :
          (∑ k, x k * finiteWeightedGraphP123LaplacianAction G x k) = 0 := by
        simp [hL]
      rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy] at hq
      nlinarith
    have hrow_nonneg (k : Fin n) :
        0 ≤ ∑ l, G.kappa k l * (x k - x l) ^ 2 := by
      apply Finset.sum_nonneg
      intro l hl
      exact mul_nonneg (G.kappa_nonneg k l) (sq_nonneg (x k - x l))
    have hterm : G.kappa i j * (x i - x j) ^ 2 = 0 := by
      have hfirst :
          G.kappa i j * (x i - x j) ^ 2 ≤
            ∑ l, G.kappa i l * (x i - x l) ^ 2 :=
        Finset.single_le_sum
          (fun l hl => mul_nonneg (G.kappa_nonneg i l)
            (sq_nonneg (x i - x l))) (Finset.mem_univ j)
      have hsecond :
          (∑ l, G.kappa i l * (x i - x l) ^ 2) ≤
            ∑ k, ∑ l, G.kappa k l * (x k - x l) ^ 2 :=
        Finset.single_le_sum (fun k hk => hrow_nonneg k)
          (Finset.mem_univ i)
      have hnonneg :
          0 ≤ G.kappa i j * (x i - x j) ^ 2 :=
        mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
      linarith
    have hsq : (x i - x j) ^ 2 = 0 := by
      have hnonneg : 0 ≤ (x i - x j) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  · intro hedge i
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hpos : 0 < G.kappa i j
    · rw [hedge i j hpos]
      simp
    · have hzero : G.kappa i j = 0 := by
        have hnonneg := G.kappa_nonneg i j
        linarith
      simp [hzero]




/-- Connectivity generated by pairs with strictly positive coupling.
The relation is deliberately defined by finite chains, so it applies
to sparse graphs without assuming completeness or global connectedness. -/
inductive FiniteWeightedGraphP123PositiveConnected
    {n : ℕ} (G : FiniteWeightedGraphP123 n) :
    Fin n → Fin n → Prop
  | refl (i : Fin n) :
      FiniteWeightedGraphP123PositiveConnected G i i
  | edge {i j : Fin n} (h : 0 < G.kappa i j) :
      FiniteWeightedGraphP123PositiveConnected G i j
  | trans {i j k : Fin n}
      (hij : FiniteWeightedGraphP123PositiveConnected G i j)
      (hjk : FiniteWeightedGraphP123PositiveConnected G j k) :
      FiniteWeightedGraphP123PositiveConnected G i k

/-- The kernel of a finite weighted-graph Laplacian is precisely the
functions constant on each component generated by positive-weight
edges. This is the componentwise form of the Dirichlet-energy kernel
criterion and requires only the graph's existing symmetry and
nonnegative-weight assumptions. -/
theorem finiteWeightedGraphP123Laplacian_eq_zero_iff_constant_on_components
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ) :
    (∀ i, finiteWeightedGraphP123LaplacianAction G x i = 0) ↔
      ∀ i j, FiniteWeightedGraphP123PositiveConnected G i j →
        x i = x j := by
  constructor
  · intro hL i j hconn
    induction hconn with
    | refl => rfl
    | edge hedge =>
        exact
          (finiteWeightedGraphP123Laplacian_eq_zero_iff_edgewise_constant
            G x).mp hL _ _ hedge
    | trans hij hjk ihij ihjk =>
        exact ihij.trans ihjk
  · intro hconst
    apply
      (finiteWeightedGraphP123Laplacian_eq_zero_iff_edgewise_constant
        G x).mpr
    intro i j hedge
    exact hconst i j
      (FiniteWeightedGraphP123PositiveConnected.edge hedge)


/-- Local discrete maximum principle at a single harmonic maximum.
If a vertex is a global maximum of a real-valued function and its
weighted graph Laplacian vanishes there, then every vertex joined to it
by a strictly positive coupling has the same value. This is an
adjacency-level conclusion only; it does not assert constancy on the
whole positive-weight connected component. -/
theorem finiteWeightedGraphP123Laplacian_maximum_principle
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ)
    (i : Fin n)
    (hmax : ∀ j, x j ≤ x i)
    (hharmonic : finiteWeightedGraphP123LaplacianAction G x i = 0) :
    ∀ j, 0 < G.kappa i j → x j = x i := by
  have hrow :
      (∑ j, G.kappa i j * (x i - x j)) = 0 := by
    simpa [finiteWeightedGraphP123LaplacianAction] using hharmonic
  have hedge (j : Fin n) (hpos : 0 < G.kappa i j) :
      x j = x i := by
    have hnonneg (l : Fin n) :
        0 ≤ G.kappa i l * (x i - x l) :=
      mul_nonneg (G.kappa_nonneg i l) (sub_nonneg.mpr (hmax l))
    have hle :
        G.kappa i j * (x i - x j) ≤
          ∑ l, G.kappa i l * (x i - x l) :=
      Finset.single_le_sum
        (fun l hl => hnonneg l) (Finset.mem_univ j)
    have hterm : G.kappa i j * (x i - x j) = 0 := by
      have hnonneg' :
          0 ≤ G.kappa i j * (x i - x j) := hnonneg j
      linarith
    have hdiff : x i - x j = 0 := by
      by_contra hne
      have hpos' : 0 < x i - x j :=
        lt_of_le_of_ne (sub_nonneg.mpr (hmax j)) (Ne.symm hne)
      have hmul : 0 < G.kappa i j * (x i - x j) :=
        mul_pos hpos hpos'
      linarith
    linarith
  intro j hpos
  exact hedge j hpos


/-- Strong discrete maximum principle on positive-weight components.
If a real field is harmonic at every vertex and attains a global
maximum at a chosen vertex, then it is constant on the entire
positive-coupling component of that vertex. This applies to sparse
finite graphs with nonuniform nonnegative edge weights; no completeness
or uniform lower bound on positive weights is assumed. -/
theorem finiteWeightedGraphP123Laplacian_strong_maximum_principle
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ)
    (i : Fin n)
    (hmax : ∀ j, x j ≤ x i)
    (hharmonic : ∀ v,
      finiteWeightedGraphP123LaplacianAction G x v = 0) :
    ∀ j, FiniteWeightedGraphP123PositiveConnected G i j →
      x j = x i := by
  have hprop : ∀ (a b : Fin n),
      FiniteWeightedGraphP123PositiveConnected G a b →
        (∀ k, x k ≤ x a) → x b = x a := by
    intro a b hab
    induction hab with
    | refl a =>
        intro _
        rfl
    | @edge a b hedge =>
        intro hmaxa
        exact (finiteWeightedGraphP123Laplacian_maximum_principle
          G x a hmaxa (hharmonic a)) _ hedge
    | @trans a b c hab hbc ihab ihbc =>
        intro hmaxa
        have hba : x b = x a := ihab hmaxa
        have hmaxb : ∀ k, x k ≤ x b := by
          intro k
          rw [hba]
          exact hmaxa k
        have hcb : x c = x b := ihbc hmaxb
        exact hcb.trans hba
  intro j hconn
  exact hprop i j hconn hmax


/-- Strong discrete maximum principle for superharmonic fields.
If the graph Laplacian is nonpositive at every vertex and a real
field attains a global maximum at one vertex, then the field is
constant on that vertex's positive-weight connected component.
Unlike the harmonic version, the hypothesis is an inequality and
does not require the Laplacian to vanish identically. -/
theorem finiteWeightedGraphP123Laplacian_superharmonic_strong_maximum_principle
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ)
    (i : Fin n)
    (hmax : ∀ j, x j ≤ x i)
    (hsuper : ∀ v,
      finiteWeightedGraphP123LaplacianAction G x v ≤ 0) :
    ∀ j, FiniteWeightedGraphP123PositiveConnected G i j →
      x j = x i := by
  have hprop : ∀ (a b : Fin n),
      FiniteWeightedGraphP123PositiveConnected G a b →
        (∀ k, x k ≤ x a) → x b = x a := by
    intro a b hab
    induction hab with
    | refl a =>
        intro _
        rfl
    | @edge a b hedge =>
        intro hmaxa
        have hrow :
            (∑ j, G.kappa a j * (x a - x j)) ≤ 0 := by
          simpa [finiteWeightedGraphP123LaplacianAction] using hsuper a
        have hnonneg (j : Fin n) :
            0 ≤ G.kappa a j * (x a - x j) :=
          mul_nonneg (G.kappa_nonneg a j) (sub_nonneg.mpr (hmaxa j))
        have hle :
            G.kappa a b * (x a - x b) ≤
              ∑ j, G.kappa a j * (x a - x j) :=
          Finset.single_le_sum
            (fun j hj => hnonneg j) (Finset.mem_univ b)
        have hterm : G.kappa a b * (x a - x b) = 0 := by
          linarith [hnonneg b]
        have hdiff : x a - x b = 0 :=
          (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hedge)
        linarith
    | @trans a b c hab hbc ihab ihbc =>
        intro hmaxa
        have hba : x b = x a := ihab hmaxa
        have hmaxb : ∀ k, x k ≤ x b := by
          intro k
          rw [hba]
          exact hmaxa k
        have hcb : x c = x b := ihbc hmaxb
        exact hcb.trans hba
  intro j hconn
  exact hprop i j hconn hmax


/-- Positivity preservation for the shifted finite weighted-graph
Laplacian resolvent. If c is strictly positive and
(c I + L)x = f coordinatewise with f nonnegative, then x is
nonnegative. The proof uses a negative global minimum as a
contradiction. No connectedness or uniform positive lower bound on
the edge weights is required. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_nonneg
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c) (x f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hsolve : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i) :
    ∀ i, 0 ≤ x i := by
  classical
  by_contra hnot
  push_neg at hnot
  have hnegative :
      (Finset.univ.filter fun j : Fin n => x j < 0).Nonempty := by
    obtain ⟨j, hj⟩ := hnot
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i, hi, hmin⟩ :=
    (Finset.univ.filter fun j : Fin n => x j < 0).exists_min_image
      (fun j => x j) hnegative
  have hxi : x i < 0 := (Finset.mem_filter.mp hi).2
  have hminAll : ∀ j, x i ≤ x j := by
    intro j
    by_cases hj : x j < 0
    · exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · exact le_trans (le_of_lt hxi) (le_of_not_gt hj)
  have hrow :
      finiteWeightedGraphP123LaplacianAction G x i ≤ 0 := by
    unfold finiteWeightedGraphP123LaplacianAction
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos
      (G.kappa_nonneg i j) (sub_nonpos.mpr (hminAll j))
  have hcx : c * x i < 0 := mul_neg_of_pos_of_neg hc hxi
  have := hsolve i
  linarith [hf i]



/-- Strict positivity for a connected finite weighted-graph resolvent.
If the source is nonnegative and is strictly positive at at least one
vertex, then every solution of (c I + L)x = f is strictly positive
throughout a graph connected by positive-weight edges.

**Assumptions:** finite vertex type, the existing nonnegative edge
weights, c > 0, a coordinatewise nonnegative source with one strictly
positive coordinate, a solution of the displayed resolvent equation,
and positive-edge connectivity between every pair of vertices.
No uniform positive lower bound on edge weights is required. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_pos_of_connected
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c) (x f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hsource : ∃ j, 0 < f j)
    (hconnected : ∀ i j,
      FiniteWeightedGraphP123PositiveConnected G i j)
    (hsolve : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i) :
    ∀ i, 0 < x i := by
  classical
  have hxnonneg :=
    finiteWeightedGraphP123Laplacian_resolvent_nonneg
      G c hc x f hf hsolve
  have hzero_vertex (v : Fin n) (hv : x v = 0) :
      f v = 0 ∧ ∀ j, 0 < G.kappa v j → x j = 0 := by
    have hsum_nonneg :
        0 ≤ ∑ j : Fin n, G.kappa v j * x j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (G.kappa_nonneg v j) (hxnonneg j)
    have hsum_zero :
        (∑ j : Fin n, G.kappa v j * x j) = 0 := by
      have heq := hsolve v
      simp [finiteWeightedGraphP123LaplacianAction, hv] at heq
      linarith [hf v]
    have hfv : f v = 0 := by
      have heq := hsolve v
      simp [finiteWeightedGraphP123LaplacianAction, hv] at heq
      linarith [hf v]
    refine ⟨hfv, ?_⟩
    intro j hedge
    have hterm :
        G.kappa v j * x j ≤
          ∑ l : Fin n, G.kappa v l * x l :=
      Finset.single_le_sum
        (fun l hl => mul_nonneg (G.kappa_nonneg v l) (hxnonneg l))
        (Finset.mem_univ j)
    have htermzero : G.kappa v j * x j = 0 := by
      rw [hsum_zero] at hterm
      have hnonneg := mul_nonneg (G.kappa_nonneg v j) (hxnonneg j)
      linarith
    rcases mul_eq_zero.mp htermzero with hκzero | hxzero
    · exact absurd hκzero (ne_of_gt hedge)
    · exact hxzero
  have hprop : ∀ a b : Fin n,
      FiniteWeightedGraphP123PositiveConnected G a b →
      x a = 0 → x b = 0 := by
    intro a b hab
    induction hab with
    | refl => intro ha; exact ha
    | @edge a b hedge =>
        intro ha
        exact (hzero_vertex a ha).2 b hedge
    | @trans a b d hab hbd ihab ihbd =>
        intro ha
        exact ihbd (ihab ha)
  intro i
  by_contra hnot
  have hxi : x i = 0 := by
    have hnonneg := hxnonneg i
    exact le_antisymm (le_of_not_gt hnot) hnonneg
  obtain ⟨j, hj⟩ := hsource
  have hzeroj : x j = 0 :=
    hprop i j (hconnected i j) hxi
  have hfj := (hzero_vertex j hzeroj).1
  linarith

/-- Positivity preservation for a finite weighted-graph Schrödinger
resolvent with a nonconstant on-site potential. If the total diagonal
coefficient c + Vᵢ is strictly positive at every vertex and
(c I + V + L)x = f coordinatewise with f nonnegative, then x is
nonnegative. The proof uses a negative global minimum and the
nonpositive Laplacian row there. No connectedness or positive lower
edge-weight bound is required. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_nonneg
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    ∀ i, 0 ≤ x i := by
  classical
  by_contra hnot
  push_neg at hnot
  have hnegative :
      (Finset.univ.filter fun j : Fin n => x j < 0).Nonempty := by
    obtain ⟨j, hj⟩ := hnot
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i, hi, hmin⟩ :=
    (Finset.univ.filter fun j : Fin n => x j < 0).exists_min_image
      (fun j => x j) hnegative
  have hxi : x i < 0 := (Finset.mem_filter.mp hi).2
  have hminAll : ∀ j, x i ≤ x j := by
    intro j
    by_cases hj : x j < 0
    · exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · exact le_trans (le_of_lt hxi) (le_of_not_gt hj)
  have hrow :
      finiteWeightedGraphP123LaplacianAction G x i ≤ 0 := by
    unfold finiteWeightedGraphP123LaplacianAction
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos
      (G.kappa_nonneg i j) (sub_nonpos.mpr (hminAll j))
  have hdiagTerm : (c + G.potential i) * x i < 0 :=
    mul_neg_of_pos_of_neg (hdiag i) hxi
  have hsolve' :
      (c + G.potential i) * x i +
        finiteWeightedGraphP123LaplacianAction G x i = f i := by
    calc
      (c + G.potential i) * x i +
          finiteWeightedGraphP123LaplacianAction G x i =
        c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i) := by ring
      _ = f i := hsolve i
  linarith [hf i]


/-- Order comparison for the finite Schrödinger resolvent with a
possibly nonconstant on-site potential. If two fields solve the same
operator equation and their sources are pointwise ordered, then the
solutions have the same pointwise order.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and fixed real potential; strictly positive
total diagonal coefficient `c + G.potential i) at every vertex;
two real candidate solutions with explicit coordinatewise equations;
and pointwise source order. No connectedness or uniform lower bound
on edge weights is required. The result asserts comparison conditional
on the two solutions; it does not assert existence. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_order_monotone
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x y f g : Fin n → ℝ)
    (hfg : ∀ i, f i ≤ g i)
    (hxsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hysolve : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    ∀ i, x i ≤ y i := by
  classical
  let z : Fin n → ℝ := fun i => y i - x i
  have hL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G z i =
        finiteWeightedGraphP123LaplacianAction G y i -
          finiteWeightedGraphP123LaplacianAction G x i := by
    simp only [finiteWeightedGraphP123LaplacianAction, z]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hzsolve : ∀ i,
      c * z i +
        (G.potential i * z i +
          finiteWeightedGraphP123LaplacianAction G z i) =
        g i - f i := by
    intro i
    rw [hL]
    dsimp [z]
    linear_combination hysolve i - hxsolve i
  have hnonneg : ∀ i, 0 ≤ g i - f i := by
    intro i
    exact sub_nonneg.mpr (hfg i)
  have hz := finiteWeightedGraphP123Schrodinger_resolvent_nonneg
    G c hdiag z (fun i => g i - f i) hnonneg hzsolve
  intro i
  have hi := hz i
  dsimp [z] at hi
  linarith


/-- Strict positivity for a connected finite weighted-graph
Schrödinger resolvent. If the total diagonal coefficient c + Vᵢ is
strictly positive at every vertex, the source is nonnegative and
strictly positive somewhere, and the graph is connected by
positive-weight edges, then every solution of
(c I + V + L)x = f is strictly positive.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative edge weights and real on-site potential; pointwise
0 < c + G.potential i; a pointwise nonnegative source with at least
one strictly positive coordinate; positive-edge connectivity between
every pair of vertices; and the displayed coordinatewise solution
equation. No uniform positive lower bound on edge weights is required.
-/
theorem finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hsource : ∃ j, 0 < f j)
    (hconnected : ∀ i j,
      FiniteWeightedGraphP123PositiveConnected G i j)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    ∀ i, 0 < x i := by
  classical
  have hxnonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag x f hf hsolve
  have hzero_vertex (v : Fin n) (hv : x v = 0) :
      f v = 0 ∧ ∀ j, 0 < G.kappa v j → x j = 0 := by
    have hsum_nonneg :
        0 ≤ ∑ j : Fin n, G.kappa v j * x j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (G.kappa_nonneg v j) (hxnonneg j)
    have heq := hsolve v
    have hsum_zero :
        (∑ j : Fin n, G.kappa v j * x j) = 0 := by
      simp [finiteWeightedGraphP123LaplacianAction, hv] at heq
      linarith [hf v]
    have hfv : f v = 0 := by
      simp [finiteWeightedGraphP123LaplacianAction, hv] at heq
      linarith [hsum_zero]
    refine ⟨hfv, ?_⟩
    intro j hedge
    have hterm :
        G.kappa v j * x j ≤
          ∑ l : Fin n, G.kappa v l * x l :=
      Finset.single_le_sum
        (fun l hl => mul_nonneg (G.kappa_nonneg v l) (hxnonneg l))
        (Finset.mem_univ j)
    have htermzero : G.kappa v j * x j = 0 := by
      rw [hsum_zero] at hterm
      have hnonneg := mul_nonneg (G.kappa_nonneg v j) (hxnonneg j)
      linarith
    rcases mul_eq_zero.mp htermzero with hκzero | hxzero
    · exact absurd hκzero (ne_of_gt hedge)
    · exact hxzero
  have hprop : ∀ a b : Fin n,
      FiniteWeightedGraphP123PositiveConnected G a b →
      x a = 0 → x b = 0 := by
    intro a b hab
    induction hab with
    | refl => intro ha; exact ha
    | @edge a b hedge =>
        intro ha
        exact (hzero_vertex a ha).2 b hedge
    | @trans a b d hab hbd ihab ihbd =>
        intro ha
        exact ihbd (ihab ha)
  intro i
  by_contra hnot
  have hxi : x i = 0 := by
    have hnonneg := hxnonneg i
    exact le_antisymm (le_of_not_gt hnot) hnonneg
  obtain ⟨j, hj⟩ := hsource
  have hzeroj : x j = 0 :=
    hprop i j (hconnected i j) hxi
  have hfj := (hzero_vertex j hzeroj).1
  linarith



/-- Strict positivity on the positive-edge component of a source.
For a nonnegative source, every vertex in the positive-coupling
component of any strictly positive source coordinate has a strictly
positive resolvent value. The graph need not be connected globally.

**Assumptions:** finite vertex type; nonnegative symmetric edge
weights and the existing real on-site potential; pointwise positive
total diagonal coefficient; a nonnegative source; a candidate solution
of the coordinatewise Schrödinger resolvent equation; and a
positive-edge path from the target vertex to a source vertex where
the source is strictly positive. No global connectedness or uniform
positive lower bound on edge weights is assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_pos_on_positive_component
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    ∀ i, (∃ j, 0 < f j ∧
      FiniteWeightedGraphP123PositiveConnected G i j) → 0 < x i := by
  classical
  have hxnonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag x f hf hsolve
  have hzero_vertex (v : Fin n) (hv : x v = 0) :
      f v = 0 ∧ ∀ j, 0 < G.kappa v j → x j = 0 := by
    have hsum_nonneg :
        0 ≤ ∑ j : Fin n, G.kappa v j * x j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (G.kappa_nonneg v j) (hxnonneg j)
    have heq := hsolve v
    have hsum_zero :
        (∑ j : Fin n, G.kappa v j * x j) = 0 := by
      simp [finiteWeightedGraphP123LaplacianAction, hv] at heq
      linarith [hf v]
    have hfv : f v = 0 := by
      simp [finiteWeightedGraphP123LaplacianAction, hv] at heq
      linarith [hsum_zero]
    refine ⟨hfv, ?_⟩
    intro j hedge
    have hterm :
        G.kappa v j * x j ≤
          ∑ l : Fin n, G.kappa v l * x l :=
      Finset.single_le_sum
        (fun l hl => mul_nonneg (G.kappa_nonneg v l) (hxnonneg l))
        (Finset.mem_univ j)
    have htermzero : G.kappa v j * x j = 0 := by
      rw [hsum_zero] at hterm
      have hnonneg := mul_nonneg (G.kappa_nonneg v j) (hxnonneg j)
      linarith
    rcases mul_eq_zero.mp htermzero with hκzero | hxzero
    · exact absurd hκzero (ne_of_gt hedge)
    · exact hxzero
  have hprop : ∀ a b : Fin n,
      FiniteWeightedGraphP123PositiveConnected G a b →
      x a = 0 → x b = 0 := by
    intro a b hab
    induction hab with
    | refl => intro ha; exact ha
    | @edge a b hedge =>
        intro ha
        exact (hzero_vertex a ha).2 b hedge
    | @trans a b d hab hbd ihab ihbd =>
        intro ha
        exact ihbd (ihab ha)
  intro i hi
  by_contra hnot
  have hxi : x i = 0 := by
    have hnonneg := hxnonneg i
    exact le_antisymm (le_of_not_gt hnot) hnonneg
  obtain ⟨j, hjpos, hij⟩ := hi
  have hzeroj : x j = 0 := hprop i j hij hxi
  have hfj := (hzero_vertex j hzeroj).1
  linarith



/-- Strict source comparison localized to a positive-edge component.
If two nonnegative-order sources satisfy f ≤ g and are strictly
ordered at some vertex in the same positive-edge component as a
target, then the corresponding resolvent solutions are strictly
ordered at that target. The graph need not be connected globally.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative edge weights and real on-site potential; pointwise
0 < c + G.potential i; pointwise source order f ≤ g; two candidate
solutions of the displayed coordinatewise resolvent equations; and,
for each target, a positive-edge path to a vertex where f < g.
No global connectedness or uniform positive lower bound on edge
weights is required. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_strict_monotone_on_positive_component
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x y f g : Fin n → ℝ)
    (hfg : ∀ i, f i ≤ g i)
    (hxsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hysolve : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    ∀ i, (∃ j, f j < g j ∧
      FiniteWeightedGraphP123PositiveConnected G i j) → x i < y i := by
  classical
  let z : Fin n → ℝ := fun i => y i - x i
  have hL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G z i =
        finiteWeightedGraphP123LaplacianAction G y i -
          finiteWeightedGraphP123LaplacianAction G x i := by
    simp only [finiteWeightedGraphP123LaplacianAction, z]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hzsolve : ∀ i,
      c * z i +
        (G.potential i * z i +
          finiteWeightedGraphP123LaplacianAction G z i) =
        g i - f i := by
    intro i
    rw [hL]
    dsimp [z]
    linear_combination hysolve i - hxsolve i
  have hnonneg : ∀ i, 0 ≤ g i - f i := by
    intro i
    exact sub_nonneg.mpr (hfg i)
  intro i hi
  obtain ⟨j, hjstrict, hij⟩ := hi
  have hsource : 0 < g j - f j := by linarith
  have hz :=
    finiteWeightedGraphP123Schrodinger_resolvent_pos_on_positive_component
      G c hdiag z (fun k => g k - f k) hnonneg hzsolve
  have hzi : 0 < z i := hz i ⟨j, hsource, hij⟩
  dsimp [z] at hzi
  linarith


theorem finiteWeightedGraphP123Schrodinger_resolvent_strict_monotone_of_connected
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x y f g : Fin n → ℝ)
    (hfg : ∀ i, f i ≤ g i)
    (hstrict : ∃ j, f j < g j)
    (hconnected : ∀ i j,
      FiniteWeightedGraphP123PositiveConnected G i j)
    (hxsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hysolve : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    ∀ i, x i < y i := by
  classical
  let z : Fin n → ℝ := fun i => y i - x i
  have hL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G z i =
        finiteWeightedGraphP123LaplacianAction G y i -
          finiteWeightedGraphP123LaplacianAction G x i := by
    simp only [finiteWeightedGraphP123LaplacianAction, z]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hzsolve : ∀ i,
      c * z i +
        (G.potential i * z i +
          finiteWeightedGraphP123LaplacianAction G z i) =
        g i - f i := by
    intro i
    rw [hL]
    dsimp [z]
    linear_combination hysolve i - hxsolve i
  have hnonneg : ∀ i, 0 ≤ g i - f i := by
    intro i
    exact sub_nonneg.mpr (hfg i)
  obtain ⟨j, hj⟩ := hstrict
  have hsource : 0 < g j - f j := by linarith
  have hz :=
    finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected
      G c hdiag z (fun i => g i - f i) hnonneg
      ⟨j, hsource⟩ hconnected hzsolve
  intro i
  have hi := hz i
  dsimp [z] at hi
  linarith


/-- Quantitative propagation of a positive resolvent source along
positive-weight paths. A uniform lower bound ε on every positive edge
and a uniform upper bound M on the total diagonal-plus-degree
coefficient imply that each edge transmits at least the factor ε/M
of the value at its far endpoint. Consequently, from a source vertex
j with f j > 0, every vertex i in the positive-edge connected graph
admits a finite path length m for which
(ε/M)^m * (f j/M) ≤ x i.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative edge weights and fixed real on-site potential;
0 < c + Vᵢ at every vertex; 0 < ε ≤ κᵢⱼ on every positive edge;
0 < M and c + Vᵢ + Σⱼ κᵢⱼ ≤ M at every vertex; a nonnegative
source with f j > 0 at the specified source vertex; a positive-edge
path from each target to j; and a candidate solution of the coordinatewise
Schrödinger equation. No regularity, uniform graph geometry, or
continuum estimate is asserted. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_path_lower_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c ε M : ℝ)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (hε : 0 < ε) (hM : 0 < M)
    (hedgeLower : ∀ i j, 0 < G.kappa i j → ε ≤ G.kappa i j)
    (hdiagUpper : ∀ i : Fin n,
      c + G.potential i + ∑ j, G.kappa i j ≤ M)
    (x f : Fin n → ℝ) (j : Fin n)
    (hf : ∀ i, 0 ≤ f i) (hsource : 0 < f j)
    (hconnected : ∀ i k,
      FiniteWeightedGraphP123PositiveConnected G i k)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    ∀ i, ∃ m : ℕ,
      (ε / M) ^ m * (f j / M) ≤ x i := by
  classical
  have hxnonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag x f hf hsolve
  have hsum_expand (i : Fin n) :
      (∑ k : Fin n, G.kappa i k *
        (x i - x k)) =
        x i * (∑ k : Fin n, G.kappa i k) -
          ∑ k : Fin n, G.kappa i k * x k := by
    calc
      (∑ k : Fin n, G.kappa i k * (x i - x k)) =
          ∑ k : Fin n,
            (G.kappa i k * x i - G.kappa i k * x k) := by
              apply Finset.sum_congr rfl
              intro k hk
              ring
      _ = (∑ k : Fin n, G.kappa i k * x i) -
            ∑ k : Fin n, G.kappa i k * x k := by
              rw [Finset.sum_sub_distrib]
      _ = x i * (∑ k : Fin n, G.kappa i k) -
            ∑ k : Fin n, G.kappa i k * x k := by
              congr 1
              calc
                (∑ k : Fin n, G.kappa i k * x i) =
                    ∑ k : Fin n, x i * G.kappa i k := by
                      apply Finset.sum_congr rfl
                      intro k hk
                      ring
                _ = x i * (∑ k : Fin n, G.kappa i k) := by
                      rw [Finset.mul_sum]
  have hbalance (i : Fin n) :
      (c + G.potential i + ∑ k : Fin n, G.kappa i k) * x i =
        f i + ∑ k : Fin n, G.kappa i k * x k := by
    have heq := hsolve i
    change c * x i +
        (G.potential i * x i +
          ∑ k : Fin n, G.kappa i k * (x i - x k)) = f i at heq
    rw [hsum_expand i] at heq
    linear_combination heq
  have hsourceBase : f j / M ≤ x j := by
    have hsumNonneg :
        0 ≤ ∑ k : Fin n, G.kappa j k * x k :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (G.kappa_nonneg j k) (hxnonneg k)
    have hfirst :
        f j ≤
          (c + G.potential j + ∑ k : Fin n, G.kappa j k) * x j := by
      rw [hbalance j]
      linarith
    have hsecond :
        (c + G.potential j + ∑ k : Fin n, G.kappa j k) * x j ≤
          M * x j :=
      mul_le_mul_of_nonneg_right (hdiagUpper j) (hxnonneg j)
    exact (div_le_iff₀ hM).2 (by have h := le_trans hfirst hsecond; nlinarith [h])
  have hedgeRatio (a b : Fin n) (hab : 0 < G.kappa a b) :
      (ε / M) * x b ≤ x a := by
    have hsumNonneg :
        0 ≤ ∑ k : Fin n, G.kappa a k * x k :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (G.kappa_nonneg a k) (hxnonneg k)
    have hterm :
        G.kappa a b * x b ≤
          ∑ k : Fin n, G.kappa a k * x k :=
      Finset.single_le_sum
        (fun k hk => mul_nonneg (G.kappa_nonneg a k) (hxnonneg k))
        (Finset.mem_univ b)
    have hbalanceBound :
        G.kappa a b * x b ≤
          (c + G.potential a + ∑ k : Fin n, G.kappa a k) * x a := by
      rw [hbalance a]
      linarith [hf a]
    have hleft :
        ε * x b ≤ G.kappa a b * x b :=
      mul_le_mul_of_nonneg_right (hedgeLower a b hab) (hxnonneg b)
    have hright :
        (c + G.potential a + ∑ k : Fin n, G.kappa a k) * x a ≤
          M * x a :=
      mul_le_mul_of_nonneg_right (hdiagUpper a) (hxnonneg a)
    have hmul : ε * x b ≤ M * x a :=
      le_trans hleft (le_trans hbalanceBound hright)
    calc
      (ε / M) * x b = (ε * x b) / M := by ring
      _ ≤ x a := (div_le_iff₀ hM).2 (by nlinarith [hmul])
  have hα : 0 ≤ ε / M := div_nonneg (le_of_lt hε) (le_of_lt hM)
  have hpath :
      ∀ a b : Fin n,
        FiniteWeightedGraphP123PositiveConnected G a b →
        ∃ m : ℕ, (ε / M) ^ m * x b ≤ x a := by
    intro a b hab
    induction hab with
    | refl a =>
        exact ⟨0, by simp⟩
    | @edge a b hedge =>
        exact ⟨1, by simpa using hedgeRatio a b hedge⟩
    | @trans a b d hab hbd ihab ihbd =>
        obtain ⟨m, hm⟩ := ihab
        obtain ⟨k, hk⟩ := ihbd
        have hscaled :=
          mul_le_mul_of_nonneg_left hk (pow_nonneg hα m)
        have hcombine :
            (ε / M) ^ m * ((ε / M) ^ k * x d) ≤
              (ε / M) ^ m * x b := hscaled
        have hpow :
            (ε / M) ^ m * ((ε / M) ^ k * x d) =
              (ε / M) ^ (m + k) * x d := by
          rw [← mul_assoc, ← pow_add]
        refine ⟨m + k, ?_⟩
        calc
          (ε / M) ^ (m + k) * x d =
              (ε / M) ^ m * ((ε / M) ^ k * x d) := hpow.symm
          _ ≤ (ε / M) ^ m * x b := hcombine
          _ ≤ x a := hm
  intro i
  obtain ⟨m, hm⟩ := hpath i j (hconnected i j)
  have hscaled :=
    mul_le_mul_of_nonneg_left hsourceBase (pow_nonneg hα m)
  refine ⟨m, ?_⟩
  exact le_trans hscaled hm


/-- Component-local quantitative propagation of a positive resolvent
source. A uniform lower bound ε on every positive edge and a uniform
upper bound M on the total diagonal-plus-degree coefficient imply
that each edge transmits at least the factor ε/M of the value at its
far endpoint. Thus every target in the positive-edge component of a
source vertex j with f j > 0 has a finite path length m for which
(ε/M)^m * (f j/M) ≤ x i. The graph may be globally disconnected.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative edge weights and fixed real on-site potential;
0 < c + Vᵢ at every vertex; 0 < ε ≤ κᵢⱼ on every positive edge;
0 < M and c + Vᵢ + Σⱼ κᵢⱼ ≤ M at every vertex; a nonnegative
source with f j > 0 at the specified source vertex; positive-edge
connectivity; and a candidate solution of the coordinatewise
Schrödinger equation. No regularity, uniform graph geometry, or
continuum estimate is asserted. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_path_lower_bound_on_positive_component
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c ε M : ℝ)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (hε : 0 < ε) (hM : 0 < M)
    (hedgeLower : ∀ i j, 0 < G.kappa i j → ε ≤ G.kappa i j)
    (hdiagUpper : ∀ i : Fin n,
      c + G.potential i + ∑ j, G.kappa i j ≤ M)
    (x f : Fin n → ℝ) (j : Fin n)
    (hf : ∀ i, 0 ≤ f i) (hsource : 0 < f j)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    ∀ i, FiniteWeightedGraphP123PositiveConnected G i j →
      ∃ m : ℕ, (ε / M) ^ m * (f j / M) ≤ x i := by
  classical
  have hxnonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag x f hf hsolve
  have hsum_expand (i : Fin n) :
      (∑ k : Fin n, G.kappa i k *
        (x i - x k)) =
        x i * (∑ k : Fin n, G.kappa i k) -
          ∑ k : Fin n, G.kappa i k * x k := by
    calc
      (∑ k : Fin n, G.kappa i k * (x i - x k)) =
          ∑ k : Fin n,
            (G.kappa i k * x i - G.kappa i k * x k) := by
              apply Finset.sum_congr rfl
              intro k hk
              ring
      _ = (∑ k : Fin n, G.kappa i k * x i) -
            ∑ k : Fin n, G.kappa i k * x k := by
              rw [Finset.sum_sub_distrib]
      _ = x i * (∑ k : Fin n, G.kappa i k) -
            ∑ k : Fin n, G.kappa i k * x k := by
              congr 1
              calc
                (∑ k : Fin n, G.kappa i k * x i) =
                    ∑ k : Fin n, x i * G.kappa i k := by
                      apply Finset.sum_congr rfl
                      intro k hk
                      ring
                _ = x i * (∑ k : Fin n, G.kappa i k) := by
                      rw [Finset.mul_sum]
  have hbalance (i : Fin n) :
      (c + G.potential i + ∑ k : Fin n, G.kappa i k) * x i =
        f i + ∑ k : Fin n, G.kappa i k * x k := by
    have heq := hsolve i
    change c * x i +
        (G.potential i * x i +
          ∑ k : Fin n, G.kappa i k * (x i - x k)) = f i at heq
    rw [hsum_expand i] at heq
    linear_combination heq
  have hsourceBase : f j / M ≤ x j := by
    have hsumNonneg :
        0 ≤ ∑ k : Fin n, G.kappa j k * x k :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (G.kappa_nonneg j k) (hxnonneg k)
    have hfirst :
        f j ≤
          (c + G.potential j + ∑ k : Fin n, G.kappa j k) * x j := by
      rw [hbalance j]
      linarith
    have hsecond :
        (c + G.potential j + ∑ k : Fin n, G.kappa j k) * x j ≤
          M * x j :=
      mul_le_mul_of_nonneg_right (hdiagUpper j) (hxnonneg j)
    exact (div_le_iff₀ hM).2 (by have h := le_trans hfirst hsecond; nlinarith [h])
  have hedgeRatio (a b : Fin n) (hab : 0 < G.kappa a b) :
      (ε / M) * x b ≤ x a := by
    have hsumNonneg :
        0 ≤ ∑ k : Fin n, G.kappa a k * x k :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (G.kappa_nonneg a k) (hxnonneg k)
    have hterm :
        G.kappa a b * x b ≤
          ∑ k : Fin n, G.kappa a k * x k :=
      Finset.single_le_sum
        (fun k hk => mul_nonneg (G.kappa_nonneg a k) (hxnonneg k))
        (Finset.mem_univ b)
    have hbalanceBound :
        G.kappa a b * x b ≤
          (c + G.potential a + ∑ k : Fin n, G.kappa a k) * x a := by
      rw [hbalance a]
      linarith [hf a]
    have hleft :
        ε * x b ≤ G.kappa a b * x b :=
      mul_le_mul_of_nonneg_right (hedgeLower a b hab) (hxnonneg b)
    have hright :
        (c + G.potential a + ∑ k : Fin n, G.kappa a k) * x a ≤
          M * x a :=
      mul_le_mul_of_nonneg_right (hdiagUpper a) (hxnonneg a)
    have hmul : ε * x b ≤ M * x a :=
      le_trans hleft (le_trans hbalanceBound hright)
    calc
      (ε / M) * x b = (ε * x b) / M := by ring
      _ ≤ x a := (div_le_iff₀ hM).2 (by nlinarith [hmul])
  have hα : 0 ≤ ε / M := div_nonneg (le_of_lt hε) (le_of_lt hM)
  have hpath :
      ∀ a b : Fin n,
        FiniteWeightedGraphP123PositiveConnected G a b →
        ∃ m : ℕ, (ε / M) ^ m * x b ≤ x a := by
    intro a b hab
    induction hab with
    | refl a =>
        exact ⟨0, by simp⟩
    | @edge a b hedge =>
        exact ⟨1, by simpa using hedgeRatio a b hedge⟩
    | @trans a b d hab hbd ihab ihbd =>
        obtain ⟨m, hm⟩ := ihab
        obtain ⟨k, hk⟩ := ihbd
        have hscaled :=
          mul_le_mul_of_nonneg_left hk (pow_nonneg hα m)
        have hcombine :
            (ε / M) ^ m * ((ε / M) ^ k * x d) ≤
              (ε / M) ^ m * x b := hscaled
        have hpow :
            (ε / M) ^ m * ((ε / M) ^ k * x d) =
              (ε / M) ^ (m + k) * x d := by
          rw [← mul_assoc, ← pow_add]
        refine ⟨m + k, ?_⟩
        calc
          (ε / M) ^ (m + k) * x d =
              (ε / M) ^ m * ((ε / M) ^ k * x d) := hpow.symm
          _ ≤ (ε / M) ^ m * x b := hcombine
          _ ≤ x a := hm
  intro i hij
  obtain ⟨m, hm⟩ := hpath i j hij
  have hscaled :=
    mul_le_mul_of_nonneg_left hsourceBase (pow_nonneg hα m)
  refine ⟨m, ?_⟩
  exact le_trans hscaled hm


/-- Order preservation of the shifted finite weighted-graph resolvent.
If two sources are ordered coordinatewise, then any corresponding
solutions of (c I + L)x = f are ordered in the same way. This follows
by applying positivity preservation to the difference of the two
solutions; it does not require uniqueness or existence of solutions. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_monotone
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c)
    (x y f g : Fin n → ℝ)
    (hfg : ∀ i, f i ≤ g i)
    (hx : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i)
    (hy : ∀ i,
      c * y i + finiteWeightedGraphP123LaplacianAction G y i = g i) :
    ∀ i, x i ≤ y i := by
  have hsource : ∀ i, 0 ≤ g i - f i := by
    intro i
    exact sub_nonneg.mpr (hfg i)
  have haction (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G (fun j => y j - x j) i =
        finiteWeightedGraphP123LaplacianAction G y i -
          finiteWeightedGraphP123LaplacianAction G x i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsolve : ∀ i,
      c * (y i - x i) +
        finiteWeightedGraphP123LaplacianAction G (fun j => y j - x j) i =
          g i - f i := by
    intro i
    rw [haction i]
    rw [← hy i, ← hx i]
    ring
  have hnonneg :=
    finiteWeightedGraphP123Laplacian_resolvent_nonneg
      G c hc (fun i => y i - x i) (fun i => g i - f i)
      hsource hsolve
  intro i
  exact sub_nonneg.mp (hnonneg i)


/-- Monotonicity of the finite weighted-graph resolvent with respect
to its positive shift. For a nonnegative source, increasing the
coefficient of the identity from c to d (with 0 < c ≤ d) decreases
the corresponding solution coordinatewise.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure; 0 < c ≤ d; a pointwise
nonnegative source f; and candidate solutions x and y of
(c I + L)x = f and (d I + L)y = f, respectively. No connectedness
or uniform positive lower bound on edge weights is required. The
theorem is conditional on both solutions and makes no existence claim. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_shift_monotone
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c d : ℝ) (hc : 0 < c) (hcd : c ≤ d)
    (x y f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hx : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i)
    (hy : ∀ i,
      d * y i + finiteWeightedGraphP123LaplacianAction G y i = f i) :
    ∀ i, y i ≤ x i := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hy_nonneg :=
    finiteWeightedGraphP123Laplacian_resolvent_nonneg
      G d hd y f hf hy
  have hshift : 0 ≤ d - c := sub_nonneg.mpr hcd
  have haction (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsolve (i : Fin n) :
      c * (x i - y i) +
        finiteWeightedGraphP123LaplacianAction G (fun j => x j - y j) i =
          (d - c) * y i := by
    rw [haction i]
    linarith [hx i, hy i]
  have hsource : ∀ i, 0 ≤ (d - c) * y i := by
    intro i
    exact mul_nonneg hshift (hy_nonneg i)
  have hnonneg :=
    finiteWeightedGraphP123Laplacian_resolvent_nonneg
      G c hc (fun i => x i - y i) (fun i => (d - c) * y i)
      hsource hsolve
  intro i
  exact sub_nonneg.mp (hnonneg i)


/-- Uniqueness of solutions to the shifted finite weighted-graph
resolvent equation. For a fixed source and a strictly positive shift,
there is at most one real field solving (c I + L)x = f.

**Assumptions:** finite vertex type, the existing symmetric
nonnegative graph weights, c > 0, and two candidate fields satisfying
the same coordinatewise resolvent equation. No connectedness or
strict lower bound on edge weights is required. This is uniqueness
conditional on solutions; it does not assert existence. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_unique
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c) (f x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i)
    (hy : ∀ i,
      c * y i + finiteWeightedGraphP123LaplacianAction G y i = f i) :
    x = y := by
  classical
  have hlin (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hzero (i : Fin n) :
      c * (x i - y i) +
        finiteWeightedGraphP123LaplacianAction G (fun j => x j - y j) i = 0 := by
    rw [hlin i]
    linarith [hx i, hy i]
  have hxy := finiteWeightedGraphP123Laplacian_resolvent_monotone
    G c hc x y f f (by intro i; rfl) hx hy
  have hyx := finiteWeightedGraphP123Laplacian_resolvent_monotone
    G c hc y x f f (by intro i; rfl) hy hx
  funext i
  linarith [hxy i, hyx i]

/-- Uniqueness for a finite weighted-graph Schrödinger
resolvent with a possibly nonconstant on-site potential. If every
total diagonal coefficient c + Vᵢ is strictly positive, two real
fields satisfying the same equation (c I + V + L)x = f must agree.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure; real c and on-site potential;
pointwise 0 < c + G.potential i; and two candidate real fields
satisfying the same coordinatewise equation. No connectedness or
uniform positive lower bound on edge weights is required. The result
is conditional on solutions and does not assert existence. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_unique
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (f x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = f i) :
    x = y := by
  classical
  let d : Fin n → ℝ := fun i => x i - y i
  have hlin (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G (fun j => d j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    simp only [finiteWeightedGraphP123LaplacianAction, d]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hzero (i : Fin n) :
      c * d i +
        (G.potential i * d i +
          finiteWeightedGraphP123LaplacianAction G d i) = 0 := by
    rw [hlin i]
    dsimp [d]
    linarith [hx i, hy i]
  have hpos :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag d (fun _ => 0)
      (by intro i; norm_num) hzero
  have hnegAction (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G (fun j => -d j) i =
        -finiteWeightedGraphP123LaplacianAction G d i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hnegSolve (i : Fin n) :
      c * (-d i) +
        (G.potential i * (-d i) +
          finiteWeightedGraphP123LaplacianAction G (fun j => -d j) i) = 0 := by
    rw [hnegAction i]
    linarith [hzero i]
  have hneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag (fun i => -d i) (fun _ => 0)
      (by intro i; norm_num) hnegSolve
  funext i
  have hle : d i ≤ 0 := by
    have h := hneg i
    simp only [] at h
    linarith
  have hge : 0 ≤ d i := hpos i
  show x i = y i
  dsimp [d] at hle hge
  linarith

/-- Exact energy balance for a solution of the shifted finite
weighted-graph resolvent equation. Pairing the equation
(c I + L)x = f with x gives the mass term c‖x‖² plus the
nonnegative Dirichlet edge energy, exactly equal to the source pairing.
No sign assumption on c or f is needed for this identity. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_energy_identity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i) :
    c * (∑ i, (x i) ^ 2) +
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          G.kappa i j * (x i - x j) ^ 2 =
      ∑ i, x i * f i := by
  have hmass :
      (∑ i, x i * (c * x i)) =
        c * (∑ i, (x i) ^ 2) := by
    calc
      (∑ i, x i * (c * x i)) =
          ∑ i, c * (x i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = c * (∑ i, (x i) ^ 2) := by
            rw [← Finset.mul_sum]
  have hsplit :
      (∑ i, x i *
          (c * x i + finiteWeightedGraphP123LaplacianAction G x i)) =
        (∑ i, x i * (c * x i)) +
          (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsource :
      (∑ i, x i *
          (c * x i + finiteWeightedGraphP123LaplacianAction G x i)) =
        ∑ i, x i * f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsolve i]
  calc
    c * (∑ i, (x i) ^ 2) +
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          G.kappa i j * (x i - x j) ^ 2
        =
      (∑ i, x i * (c * x i)) +
        (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) := by
          rw [hmass,
            finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
    _ = ∑ i, x i * f i := by
          rw [← hsplit, hsource]

/-- Maximum-norm bound for the shifted finite weighted-graph
resolvent. If the source is bounded in absolute value by M and
(c I + L)x = f with c > 0, then every coordinate of x is bounded
in absolute value by M / c. This is a finite discrete L-infinity
resolvent estimate and requires no connectedness or strict edge
lower bound. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_abs_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c M : ℝ) (hc : 0 < c) (x f : Fin n → ℝ)
    (hf : ∀ i, |f i| ≤ M)
    (hsolve : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i) :
    ∀ i, |x i| ≤ M / c := by
  have hratio : c * (M / c) = M := by
    field_simp [ne_of_gt hc]
  have hconst (b : ℝ) (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G (fun _ => b) i = 0 := by
    simp [finiteWeightedGraphP123LaplacianAction]
  have hupperSolve (i : Fin n) :
      c * (M / c) +
        finiteWeightedGraphP123LaplacianAction G (fun _ => M / c) i = M := by
    rw [hconst]
    simpa using hratio
  have hlowerSolve (i : Fin n) :
      c * (-(M / c)) +
        finiteWeightedGraphP123LaplacianAction G (fun _ => -(M / c)) i = -M := by
    rw [hconst]
    linarith [hratio]
  have hupper := finiteWeightedGraphP123Laplacian_resolvent_monotone
    G c hc x (fun _ => M / c) f (fun _ => M)
    (by
      intro i
      exact (abs_le.mp (hf i)).2)
    hsolve hupperSolve
  have hlower := finiteWeightedGraphP123Laplacian_resolvent_monotone
    G c hc (fun _ => -(M / c)) x (fun _ => -M) f
    (by
      intro i
      exact (abs_le.mp (hf i)).1)
    hlowerSolve hsolve
  intro i
  exact abs_le.mpr ⟨hlower i, hupper i⟩

/-- Total-mass balance for the shifted finite weighted-graph
resolvent. Summing the coordinate equations cancels the graph
Laplacian by symmetry of the edge weights, leaving the shift times
the total solution mass equal to the total source mass. This identity
does not require positivity of the source or connectedness. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_total_mass
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i) :
    c * (∑ i, x i) = ∑ i, f i := by
  have hL :
      (∑ i, finiteWeightedGraphP123LaplacianAction G x i) = 0 := by
    have hbilin :=
      finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy
        G (fun _ => (1 : ℝ)) x
    simpa using hbilin
  have hsum :
      (∑ i, (c * x i +
        finiteWeightedGraphP123LaplacianAction G x i)) =
          ∑ i, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hsolve i
  rw [Finset.sum_add_distrib, hL, add_zero] at hsum
  calc
    c * (∑ i, x i) = ∑ i, c * x i := by
      rw [Finset.mul_sum]
    _ = ∑ i, f i := hsum


/-- Total weighted-mass balance for the finite Schrödinger resolvent.
Summing the coordinate equations cancels the symmetric graph
Laplacian. With a nonconstant on-site potential, the conserved
balance is the sum of (c + Vᵢ)xᵢ, rather than c times the unweighted
total mass. No sign or connectedness assumption is needed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_total_mass
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, (c + G.potential i) * x i) = ∑ i, f i := by
  have hL :
      (∑ i, finiteWeightedGraphP123LaplacianAction G x i) = 0 := by
    have hbilin :=
      finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy
        G (fun _ => (1 : ℝ)) x
    simpa using hbilin
  have hsum :
      (∑ i,
        ((c + G.potential i) * x i +
          finiteWeightedGraphP123LaplacianAction G x i)) =
        ∑ i, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      (c + G.potential i) * x i +
          finiteWeightedGraphP123LaplacianAction G x i =
        c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i) := by ring
      _ = f i := hsolve i
  rw [Finset.sum_add_distrib, hL, add_zero] at hsum
  exact hsum


/-- A quantitative pinned Poincare estimate for a complete finite
weighted graph. If every off-diagonal coupling is bounded below by
a common positive constant, then the Dirichlet energy controls the
squared deviation from the value at any chosen anchor vertex.
The estimate is finite and discrete; it assumes a uniform complete-
graph lower bound and does not assert a spectral-gap estimate for
arbitrary sparse graphs. -/
theorem finiteWeightedGraphP123Laplacian_pinned_coercivity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hmin : ∀ i j : Fin n, i ≠ j → κ₀ ≤ G.kappa i j)
    (x : Fin n → ℝ) (a : Fin n) :
    (κ₀ / 2) * (∑ i, (x i - x a) ^ 2) ≤
      ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i := by
  rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
  have hpoint (i j : Fin n) :
      κ₀ * (x i - x j) ^ 2 ≤
        G.kappa i j * (x i - x j) ^ 2 := by
    by_cases hij : i = j
    · subst j
      simp
    · exact mul_le_mul_of_nonneg_right
        (hmin i j hij) (sq_nonneg (x i - x j))
  have hanchor :
      (∑ i, κ₀ * (x i - x a) ^ 2) ≤
        ∑ i, ∑ j, κ₀ * (x i - x j) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    calc
      κ₀ * (x i - x a) ^ 2 =
          (fun j : Fin n => κ₀ * (x i - x j) ^ 2) a := rfl
      _ ≤ ∑ j, κ₀ * (x i - x j) ^ 2 :=
        Finset.single_le_sum
          (fun j hj => mul_nonneg (le_of_lt hκ₀) (sq_nonneg (x i - x j)))
          (Finset.mem_univ a)
  have hweights :
      (∑ i, ∑ j, κ₀ * (x i - x j) ^ 2) ≤
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hpoint i j
  have hbound := le_trans hanchor hweights
  calc
    (κ₀ / 2) * (∑ i, (x i - x a) ^ 2) =
        (1 / 2 : ℝ) * (∑ i, κ₀ * (x i - x a) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ ≤ (1 / 2 : ℝ) *
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)


/-- A pinned coercivity estimate on a finite weighted graph from a
single positive-weight star centered at the anchor. It is enough that
every other vertex is joined directly to the anchor with coupling at
least κ₀; no lower bound is required on edges between non-anchor
vertices, and the graph need not be complete. -/
theorem finiteWeightedGraphP123Laplacian_star_pinned_coercivity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (a : Fin n)
    (hstar : ∀ i : Fin n, i ≠ a → κ₀ ≤ G.kappa i a)
    (x : Fin n → ℝ) :
    (κ₀ / 2) * (∑ i, (x i - x a) ^ 2) ≤
      ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i := by
  rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
  have hpoint (i : Fin n) :
      κ₀ * (x i - x a) ^ 2 ≤
        G.kappa i a * (x i - x a) ^ 2 := by
    by_cases hia : i = a
    · subst i
      simp
    · exact mul_le_mul_of_nonneg_right
        (hstar i hia) (sq_nonneg (x i - x a))
  have hstar_sum :
      (∑ i, κ₀ * (x i - x a) ^ 2) ≤
        ∑ i, G.kappa i a * (x i - x a) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact hpoint i
  have hrow_sum :
      (∑ i, G.kappa i a * (x i - x a) ^ 2) ≤
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    calc
      G.kappa i a * (x i - x a) ^ 2 =
          (fun j : Fin n => G.kappa i j * (x i - x j) ^ 2) a := rfl
      _ ≤ ∑ j, G.kappa i j * (x i - x j) ^ 2 :=
        Finset.single_le_sum
          (fun j hj => mul_nonneg (G.kappa_nonneg i j)
            (sq_nonneg (x i - x j)))
          (Finset.mem_univ a)
  have hbound := le_trans hstar_sum hrow_sum
  calc
    (κ₀ / 2) * (∑ i, (x i - x a) ^ 2) =
        (1 / 2 : ℝ) * (∑ i, κ₀ * (x i - x a) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ ≤ (1 / 2 : ℝ) *
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)



/-- A finite mean-zero coercivity estimate on a sparse weighted graph
from a single uniformly positive anchor star. The star condition
controls deviations from the anchor; the mean-zero condition then
controls the Euclidean norm. No lower bound on non-star edges or
completeness assumption is needed. -/
theorem finiteWeightedGraphP123Laplacian_star_meanZero_coercivity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (a : Fin n)
    (hstar : ∀ i : Fin n, i ≠ a → κ₀ ≤ G.kappa i a)
    (x : Fin n → ℝ) (hsum : ∑ i, x i = 0) :
    (κ₀ / 2) * (∑ i, (x i) ^ 2) ≤
      ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i := by
  have hcross : ∑ i, x i * x a = 0 := by
    rw [← Finset.sum_mul, hsum]
    simp
  have hconstant :
      (∑ i : Fin n, (x a) ^ 2) =
        (Fintype.card (Fin n) : ℝ) * (x a) ^ 2 := by
    simp
  have hvariance :
      (∑ i, (x i - x a) ^ 2) =
        (∑ i, (x i) ^ 2) +
          (Fintype.card (Fin n) : ℝ) * (x a) ^ 2 := by
    have hexp : (∑ i, (x i - x a) ^ 2) =
        ∑ i, ((x i) ^ 2 - 2 * (x i * x a) + (x a) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hcross, hconstant]
    ring
  have hnorm_le :
      (∑ i, (x i) ^ 2) ≤ ∑ i, (x i - x a) ^ 2 := by
    rw [hvariance]
    nlinarith [sq_nonneg (x a)]
  have hpinned :=
    finiteWeightedGraphP123Laplacian_star_pinned_coercivity
      G κ₀ hκ₀ a hstar x
  exact le_trans
    (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
    hpinned



/-- A finite Poincare-type spectral-gap estimate for a complete
weighted graph. Under a uniform positive lower bound on every
off-diagonal coupling, every mean-zero real field has Dirichlet
energy at least (κ₀ / 2) times its squared Euclidean norm.

The mean-zero condition removes the constant mode. The estimate is
finite-dimensional and does not assert a continuum spectral-gap
limit; the constant is a valid, not necessarily optimal, lower bound. -/
theorem finiteWeightedGraphP123Laplacian_meanZero_coercivity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hmin : ∀ i j : Fin n, i ≠ j → κ₀ ≤ G.kappa i j)
    (x : Fin n → ℝ) (hsum : ∑ i, x i = 0)
    (a : Fin n) :
    (κ₀ / 2) * (∑ i, (x i) ^ 2) ≤
      ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i := by
  have hcross : ∑ i, x i * x a = 0 := by
    rw [← Finset.sum_mul, hsum]
    simp
  have hconstant :
      (∑ i : Fin n, (x a) ^ 2) =
        (Fintype.card (Fin n) : ℝ) * (x a) ^ 2 := by
    simp
  have hvariance :
      (∑ i, (x i - x a) ^ 2) =
        (∑ i, (x i) ^ 2) +
          (Fintype.card (Fin n) : ℝ) * (x a) ^ 2 := by
    have hexp : (∑ i, (x i - x a) ^ 2) =
        ∑ i, ((x i) ^ 2 - 2 * (x i * x a) + (x a) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hcross, hconstant]
    ring
  have hnorm_le :
      (∑ i, (x i) ^ 2) ≤ ∑ i, (x i - x a) ^ 2 := by
    rw [hvariance]
    nlinarith [sq_nonneg (x a)]
  have hpinned :=
    finiteWeightedGraphP123Laplacian_pinned_coercivity
      G κ₀ hκ₀ hmin x a
  exact le_trans
    (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
    hpinned


/-- Uniform upper bound for the Dirichlet energy of a finite weighted
graph. If every coupling is at most K, then the graph Laplacian
quadratic form is bounded above by 2 K n times the Euclidean squared
norm. This is a finite-dimensional operator-size estimate, complementary
to the lower coercivity estimates above. -/
theorem finiteWeightedGraphP123Laplacian_energy_upper_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (K : ℝ) (hK : 0 ≤ K)
    (hupper : ∀ i j : Fin n, G.kappa i j ≤ K)
    (x : Fin n → ℝ) :
    (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) ≤
      2 * K * (n : ℝ) * (∑ i, (x i) ^ 2) := by
  have hdiff (i j : Fin n) :
      (x i - x j) ^ 2 ≤ 2 * (x i) ^ 2 + 2 * (x j) ^ 2 := by
    nlinarith [sq_nonneg (x i + x j)]
  have hterm (i j : Fin n) :
      G.kappa i j * (x i - x j) ^ 2 ≤
        2 * K * ((x i) ^ 2 + (x j) ^ 2) := by
    calc
      G.kappa i j * (x i - x j) ^ 2 ≤
          K * (x i - x j) ^ 2 :=
        mul_le_mul_of_nonneg_right (hupper i j)
          (sq_nonneg (x i - x j))
      _ ≤ K * (2 * (x i) ^ 2 + 2 * (x j) ^ 2) :=
        mul_le_mul_of_nonneg_left (hdiff i j) hK
      _ = 2 * K * ((x i) ^ 2 + (x j) ^ 2) := by ring
  have hdouble :
      (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) ≤
        ∑ i, ∑ j, 2 * K * ((x i) ^ 2 + (x j) ^ 2) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hterm i j
  have hfactor :
      (∑ i, ∑ j, 2 * K * ((x i) ^ 2 + (x j) ^ 2)) =
        2 * K * (∑ i, ∑ j, ((x i) ^ 2 + (x j) ^ 2)) := by
    calc
      (∑ i, ∑ j, 2 * K * ((x i) ^ 2 + (x j) ^ 2)) =
          ∑ i, (2 * K) * (∑ j, ((x i) ^ 2 + (x j) ^ 2)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.mul_sum]
      _ = 2 * K * (∑ i, ∑ j, ((x i) ^ 2 + (x j) ^ 2)) := by
            rw [← Finset.mul_sum]
  have hpair :
      (∑ i : Fin n, ∑ j : Fin n, ((x i) ^ 2 + (x j) ^ 2)) =
        2 * (n : ℝ) * (∑ i, (x i) ^ 2) := by
    simp [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_comm,
      Fintype.card_fin]
    rw [← Finset.mul_sum]
    ring
  rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
  calc
    (1 / 2 : ℝ) *
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) ≤
      (1 / 2 : ℝ) *
        (∑ i, ∑ j, 2 * K * ((x i) ^ 2 + (x j) ^ 2)) :=
      mul_le_mul_of_nonneg_left hdouble (by norm_num)
    _ = K * (∑ i, ∑ j, ((x i) ^ 2 + (x j) ^ 2)) := by
      rw [hfactor]
      ring
    _ = 2 * K * (n : ℝ) * (∑ i, (x i) ^ 2) := by
      rw [hpair]
      ring



/-- A weighted-degree upper bound for the Dirichlet energy on an
arbitrary finite symmetric nonnegative weighted graph. Unlike a
uniform edge-weight bound, this estimate depends only on the maximum
weighted degree and therefore does not require a complete graph or a
uniform bound on every individual coupling. -/
theorem finiteWeightedGraphP123Laplacian_degree_upper_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (D : ℝ) (hD : 0 ≤ D)
    (hdegree : ∀ i : Fin n, (∑ j, G.kappa i j) ≤ D)
    (x : Fin n → ℝ) :
    (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) ≤
      2 * D * (∑ i, (x i) ^ 2) := by
  have hrow :
      (∑ i, (x i) ^ 2 * (∑ j, G.kappa i j)) ≤
        D * (∑ i, (x i) ^ 2) := by
    calc
      (∑ i, (x i) ^ 2 * (∑ j, G.kappa i j)) ≤
          ∑ i, (x i) ^ 2 * D := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (hdegree i) (sq_nonneg (x i))
      _ = D * (∑ i, (x i) ^ 2) := by
            rw [← Finset.sum_mul]
            ring
  have hfirst :
      (∑ i, ∑ j, G.kappa i j * (x i) ^ 2) ≤
        D * (∑ i, (x i) ^ 2) := by
    calc
      (∑ i, ∑ j, G.kappa i j * (x i) ^ 2) =
          ∑ i, (x i) ^ 2 * (∑ j, G.kappa i j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ ≤ D * (∑ i, (x i) ^ 2) := hrow
  have hsecond_eq :
      (∑ i, ∑ j, G.kappa i j * (x j) ^ 2) =
        ∑ j, (x j) ^ 2 * (∑ i, G.kappa j i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    calc
      (∑ i, G.kappa i j * (x j) ^ 2) =
          ∑ i, G.kappa j i * (x j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [G.kappa_symm]
      _ = (x j) ^ 2 * (∑ i, G.kappa j i) := by
            rw [← Finset.sum_mul]
            ring
  have hsecond :
      (∑ i, ∑ j, G.kappa i j * (x j) ^ 2) ≤
        D * (∑ i, (x i) ^ 2) := by
    rw [hsecond_eq]
    exact hrow
  have hpoint (i j : Fin n) :
      G.kappa i j * (x i - x j) ^ 2 ≤
        2 * G.kappa i j * (x i) ^ 2 +
          2 * G.kappa i j * (x j) ^ 2 := by
    have hsq := sq_nonneg (x i + x j)
    have hdiff : (x i - x j) ^ 2 ≤
        2 * (x i) ^ 2 + 2 * (x j) ^ 2 := by nlinarith
    calc
      G.kappa i j * (x i - x j) ^ 2 ≤
          G.kappa i j *
            (2 * (x i) ^ 2 + 2 * (x j) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff (G.kappa_nonneg i j)
      _ = 2 * G.kappa i j * (x i) ^ 2 +
          2 * G.kappa i j * (x j) ^ 2 := by ring
  have hedge :
      (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) ≤
        2 * (∑ i, ∑ j, G.kappa i j * (x i) ^ 2) +
          2 * (∑ i, ∑ j, G.kappa i j * (x j) ^ 2) := by
    calc
      (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) ≤
          ∑ i, ∑ j,
            (2 * G.kappa i j * (x i) ^ 2 +
              2 * G.kappa i j * (x j) ^ 2) := by
                apply Finset.sum_le_sum
                intro i hi
                apply Finset.sum_le_sum
                intro j hj
                exact hpoint i j
      _ = 2 * (∑ i, ∑ j, G.kappa i j * (x i) ^ 2) +
          2 * (∑ i, ∑ j, G.kappa i j * (x j) ^ 2) := by
            rw [Finset.sum_congr rfl
              (g := fun i => (∑ j, 2 * G.kappa i j * (x i) ^ 2) +
                ∑ j, 2 * G.kappa i j * (x j) ^ 2)
              (fun i _ => Finset.sum_add_distrib)]
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              ring
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              ring
  rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
  have htotal :
      (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) ≤
        4 * D * (∑ i, (x i) ^ 2) := by
    calc
      (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) ≤
          2 * (∑ i, ∑ j, G.kappa i j * (x i) ^ 2) +
            2 * (∑ i, ∑ j, G.kappa i j * (x j) ^ 2) := hedge
      _ ≤ 2 * (D * (∑ i, (x i) ^ 2)) +
            2 * (D * (∑ i, (x i) ^ 2)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hfirst (by norm_num))
          (mul_le_mul_of_nonneg_left hsecond (by norm_num))
      _ = 4 * D * (∑ i, (x i) ^ 2) := by ring
  calc
    (1 / 2 : ℝ) *
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) ≤
        (1 / 2 : ℝ) * (4 * D * (∑ i, (x i) ^ 2)) :=
      mul_le_mul_of_nonneg_left htotal (by norm_num)
    _ = 2 * D * (∑ i, (x i) ^ 2) := by ring


/-- Upper spectral-form bound for the finite weighted-graph
Schrödinger operator. A pointwise upper bound on the on-site potential,
together with an explicit upper bound on every weighted vertex degree,
bounds the full quadratic form from above. This applies to sparse
finite graphs with nonuniform edge weights; it does not require
connectedness or a positive lower edge-weight bound. -/
theorem finiteWeightedGraphP123Schrodinger_quadratic_upper_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (v₁ D : ℝ) (hV : ∀ i : Fin n, G.potential i ≤ v₁)
    (hD : 0 ≤ D)
    (hdegree : ∀ i : Fin n, (∑ j, G.kappa i j) ≤ D)
    (x : Fin n → ℝ) :
    (∑ i, x i *
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i)) ≤
      (v₁ + 2 * D) * (∑ i, (x i) ^ 2) := by
  have hpotential :
      (∑ i, x i * (G.potential i * x i)) ≤
        v₁ * (∑ i, (x i) ^ 2) := by
    calc
      (∑ i, x i * (G.potential i * x i)) =
          ∑ i, G.potential i * (x i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ ≤ ∑ i, v₁ * (x i) ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_right (hV i) (sq_nonneg (x i))
      _ = v₁ * (∑ i, (x i) ^ 2) := by
            rw [Finset.mul_sum]
  have hlaplacian :=
    finiteWeightedGraphP123Laplacian_degree_upper_bound
      G D hD hdegree x
  have hcombine :
      (∑ i, x i * (G.potential i * x i)) +
          (∑ i, x i *
            finiteWeightedGraphP123LaplacianAction G x i) =
        ∑ i, x i *
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    (∑ i, x i *
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i))
        =
        (∑ i, x i * (G.potential i * x i)) +
          (∑ i, x i *
            finiteWeightedGraphP123LaplacianAction G x i) :=
      hcombine.symm
    _ ≤ v₁ * (∑ i, (x i) ^ 2) +
          2 * D * (∑ i, (x i) ^ 2) :=
      add_le_add hpotential hlaplacian
    _ = (v₁ + 2 * D) * (∑ i, (x i) ^ 2) := by ring


/-- Exact quadratic-form decomposition for the finite weighted-graph
Schrödinger operator: the on-site potential energy plus one half of
the weighted edge-difference energy. This identifies the full
quadratic form, rather than only bounding it, and makes its positivity
mechanism explicit. -/
theorem finiteWeightedGraphP123Schrodinger_quadratic_eq_potential_add_edge_energy
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ) :
    (∑ i, x i *
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i)) =
      (∑ i, G.potential i * (x i) ^ 2) +
        (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
  calc
    (∑ i, x i *
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i)) =
      (∑ i, x i * (G.potential i * x i)) +
        (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, G.potential i * (x i) ^ 2) +
        (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, G.potential i * (x i) ^ 2) +
        (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
          rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]


/-- Exact energy balance for a candidate solution of the finite
weighted-graph Schrödinger resolvent. The source pairing with the
solution equals the on-site-plus-shift quadratic energy together with
one half of the weighted edge-difference energy.

**Assumptions:** finite vertex type Fin n; the existing symmetric
weighted-graph structure; real shift c and real fields x,f; and the
displayed coordinatewise Schrödinger equation. No sign condition on
the potential, shift, source, or solution, no connectedness, and no
positive lower bound on edge weights are required. The identity is
conditional on a candidate solution. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_energy_identity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, f i * x i) =
      (∑ i, (c + G.potential i) * (x i) ^ 2) +
        (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
  calc
    (∑ i, f i * x i) =
        ∑ i, x i *
          (c * x i +
            (G.potential i * x i +
              finiteWeightedGraphP123LaplacianAction G x i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsolve i]
      ring
    _ =
        (∑ i, c * (x i) ^ 2) +
          ∑ i, x i *
            (G.potential i * x i +
              finiteWeightedGraphP123LaplacianAction G x i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ =
        c * (∑ i, (x i) ^ 2) +
          ((∑ i, G.potential i * (x i) ^ 2) +
            (1 / 2 : ℝ) *
              ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) := by
      rw [← Finset.mul_sum]
      rw [finiteWeightedGraphP123Schrodinger_quadratic_eq_potential_add_edge_energy]
    _ =
        (∑ i, (c + G.potential i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
      have h1 : c * (∑ i, (x i) ^ 2) = ∑ i, c * (x i) ^ 2 := by
        rw [Finset.mul_sum]
      rw [h1, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring


/-- Strict positivity of the source-solution pairing for the finite
weighted-graph Schrödinger resolvent. Under a strictly positive
shifted on-site coefficient, every nonzero source has a strictly
positive quadratic pairing with its resolvent solution. Equivalently,
the inverse finite Schrödinger operator is strictly positive definite
in this source pairing.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph; a real shift c with
`0 < c + G.potential i` at every vertex; a source f that is not
identically zero; and a candidate solution x satisfying the
coordinatewise resolvent equation. No connectedness or positive
lower bound on individual edge weights is needed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_strict_positive_pairing_of_nonzero_source
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x f : Fin n → ℝ) (hf : f ≠ 0)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    0 < ∑ i, f i * x i := by
  have hxne : x ≠ 0 := by
    intro hx0
    apply hf
    funext i
    have hi := hsolve i
    rw [hx0] at hi
    simp only [Pi.zero_apply, mul_zero, zero_add,
      finiteWeightedGraphP123LaplacianAction] at hi
    simpa using hi.symm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxne
  have hterm :
      0 < (c + G.potential i) * (x i) ^ 2 :=
    mul_pos (hdiag i) (sq_pos_of_ne_zero hi)
  have hfirst :
      0 < ∑ j, (c + G.potential j) * (x j) ^ 2 := by
    apply lt_of_lt_of_le hterm
    exact Finset.single_le_sum
      (fun j hj => mul_nonneg (le_of_lt (hdiag j)) (sq_nonneg (x j)))
      (Finset.mem_univ i)
  have hedge :
      0 ≤ (1 / 2 : ℝ) *
        ∑ j, ∑ k, G.kappa j k * (x j - x k) ^ 2 := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (G.kappa_nonneg j k) (sq_nonneg (x j - x k))
  have henergy :=
    finiteWeightedGraphP123Schrodinger_resolvent_energy_identity
      G c x f hsolve
  rw [henergy]
  linarith



attribute [local instance] _root_.instFiniteGraphP124MatrixNormedRing
  _root_.instFiniteGraphP124MatrixNormedAlgebra

/-- Quantitative propagation bound for the Schrödinger propagator of
a finite weighted graph. The graph's adjacency support supplies the
one-step locality hypothesis, while an explicit operator-norm bound
controls the prefactor. Thus an amplitude between vertices at graph
distance d is bounded by the factorially suppressed dth-order tail.
The result is finite and discrete; no continuum limit is asserted. -/
theorem finiteWeightedGraphP123SchrodingerPropagator_entry_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (D : _root_.FiniteGraphP124Distance n)
    (hadj : ∀ i j, G.adjacent i j → D.dist i j ≤ 1)
    (t hbar M : ℝ) (hhbar : 0 < hbar)
    (hM : @Norm.norm (Matrix (Fin n) (Fin n) ℂ)
      (@NormedRing.toNorm (Matrix (Fin n) (Fin n) ℂ)
        _root_.instFiniteGraphP124MatrixNormedRing)
      (fun i j => finiteWeightedGraphP123Generator G hbar hhbar i j) ≤ M)
    (i j : Fin n) :
    ‖_root_.finiteGraphP124SchrodingerPropagator
      (fun a b => finiteWeightedGraphP123Generator G hbar hhbar a b)
      t hbar i j‖ ≤
      Real.exp (|t| * M / hbar) *
        ((|t| * M / hbar) ^ (D.dist i j) /
          (Nat.factorial (D.dist i j) : ℝ)) := by
  let H : Matrix (Fin n) (Fin n) ℂ :=
    fun a b => finiteWeightedGraphP123Generator G hbar hhbar a b
  have hlocal : ∀ a b, H a b ≠ 0 → D.dist a b ≤ 1 := by
    intro a b hab
    exact finiteWeightedGraphP123Generator_local
      G D hadj hbar hhbar a b (by simpa [H] using hab)
  have hbound := _root_.finiteGraphP124_schrodingerPropagator_norm_le
    D H hlocal t hbar M hhbar (by simpa [H] using hM) i j
  simpa [H] using hbound





/-- L² resolvent estimate for a finite weighted-graph Schrödinger
operator with a pointwise lower bound on the total diagonal term.
If c + Vᵢ ≥ μ > 0 at every vertex and
(c I + V + L)x = f, then μ² ‖x‖₂² ≤ ‖f‖₂².

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure; real c and μ with μ > 0;
the explicit pointwise coercivity bound μ ≤ c + G.potential i;
real fields x and f; and the coordinatewise equation
c xᵢ + Vᵢ xᵢ + (Lx)ᵢ = fᵢ. No connectedness or positive lower
edge-weight bound is required. The statement is conditional on x
satisfying the equation and does not assert existence. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_l2_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    μ ^ 2 * (∑ i, (x i) ^ 2) ≤ ∑ i, (f i) ^ 2 := by
  classical
  let S : ℝ := ∑ i, (x i) ^ 2
  let P : ℝ := ∑ i, x i * f i
  let F : ℝ := ∑ i, (f i) ^ 2
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (x i)
  have hF : 0 ≤ F := by
    dsimp [F]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (f i)
  have hV : ∀ i : Fin n, μ - c ≤ G.potential i := by
    intro i
    linarith [hcoercive i]
  have hquadratic :=
    finiteWeightedGraphP123Schrodinger_quadratic_lower_bound
      G (μ - c) hV x
  have hinner (i : Fin n) :
      G.potential i * x i +
        finiteWeightedGraphP123LaplacianAction G x i =
          f i - c * x i := by
    linarith [hsolve i]
  have hpair : μ * S ≤ P := by
    have hrewrite :
        (∑ i, x i *
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i)) =
          (∑ i, x i * f i) -
            c * (∑ i, (x i) ^ 2) := by
      calc
        (∑ i, x i *
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i)) =
            ∑ i, x i * (f i - c * x i) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hinner i]
        _ = (∑ i, x i * f i) - (∑ i, c * (x i) ^ 2) := by
              calc
                (∑ i, x i * (f i - c * x i)) =
                    ∑ i, (x i * f i - c * (x i) ^ 2) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      ring
                _ = (∑ i, x i * f i) -
                    (∑ i, c * (x i) ^ 2) := by
                      rw [Finset.sum_sub_distrib]
        _ = (∑ i, x i * f i) -
              c * (∑ i, (x i) ^ 2) := by
              rw [Finset.mul_sum]
    rw [hrewrite] at hquadratic
    change μ * (∑ i, (x i) ^ 2) ≤ ∑ i, x i * f i
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x f
  have hsquare : (μ * S) ^ 2 ≤ P ^ 2 := by
    nlinarith [sq_nonneg (P - μ * S), sq_nonneg (P + μ * S),
      mul_nonneg (le_of_lt hμ) hS, hpair]
  have hquad : (μ * S) ^ 2 ≤ S * F := by
    dsimp [S, P, F] at hsquare ⊢
    nlinarith [hcs]
  by_cases hSz : S = 0
  · have hSzero : S = 0 := hSz
    dsimp [S] at hSzero
    have hleft : μ ^ 2 * (∑ i, (x i) ^ 2) = 0 := by
      rw [hSzero]
      ring
    dsimp [F] at hF ⊢
    linarith
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hSz)
    by_contra hnot
    have hbad : 0 < μ ^ 2 * S - F := by
      dsimp [S, F] at hnot ⊢
      linarith
    have hprod := mul_pos hSpos hbad
    nlinarith [hquad]




/-- Dirichlet-energy estimate for the finite Schrödinger resolvent.
If the total diagonal coefficient c + Vᵢ is bounded below by μ > 0,
then μ times the weighted edge-difference energy of a solution is
bounded by the squared Euclidean norm of its source.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure and fixed real on-site
potential; μ > 0 and μ ≤ c + G.potential i at every vertex; real
fields x and f; and the explicit coordinatewise Schrödinger
resolvent equation. No connectedness or positive lower edge-weight
bound is required. The result is conditional on a candidate solution. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_dirichlet_energy_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    μ * ((1 / 2 : ℝ) * ∑ i, ∑ j,
      G.kappa i j * (x i - x j) ^ 2) ≤ ∑ i, (f i) ^ 2 := by
  classical
  let S : ℝ := ∑ i, (x i) ^ 2
  let P : ℝ := ∑ i, x i * f i
  let F : ℝ := ∑ i, (f i) ^ 2
  let E : ℝ := (1 / 2 : ℝ) * ∑ i, ∑ j,
    G.kappa i j * (x i - x j) ^ 2
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (x i)
  have hF : 0 ≤ F := by
    dsimp [F]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (f i)
  have hE : 0 ≤ E := by
    dsimp [E]
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (G.kappa_nonneg i j) (sq_nonneg _)
  have hV : ∀ i : Fin n, μ - c ≤ G.potential i := by
    intro i
    linarith [hcoercive i]
  have hpotential :
      (μ - c) * S ≤ ∑ i, G.potential i * (x i) ^ 2 := by
    dsimp [S]
    calc
      (μ - c) * (∑ i, (x i) ^ 2) =
          ∑ i, (μ - c) * (x i) ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i, G.potential i * (x i) ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_right (hV i) (sq_nonneg (x i))
  have hform :=
    finiteWeightedGraphP123Schrodinger_quadratic_eq_potential_add_edge_energy
      G x
  have hformLower :
      (μ - c) * S + E ≤
        ∑ i, x i *
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i) := by
    rw [hform]
    dsimp [E]
    exact add_le_add hpotential le_rfl
  have hinner (i : Fin n) :
      G.potential i * x i +
        finiteWeightedGraphP123LaplacianAction G x i =
          f i - c * x i := by
    linarith [hsolve i]
  have hrewrite :
      (∑ i, x i *
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i)) =
        P - c * S := by
    calc
      (∑ i, x i *
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i)) =
          ∑ i, x i * (f i - c * x i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hinner i]
      _ = (∑ i, x i * f i) - (∑ i, c * (x i) ^ 2) := by
            calc
              (∑ i, x i * (f i - c * x i)) =
                  ∑ i, (x i * f i - c * (x i) ^ 2) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
              _ = (∑ i, x i * f i) -
                  (∑ i, c * (x i) ^ 2) := by
                    rw [Finset.sum_sub_distrib]
      _ = P - c * S := by
            simp only [P, S]
            rw [Finset.mul_sum]
  have hpairEnergy : μ * S + E ≤ P := by
    rw [hrewrite] at hformLower
    dsimp [S, P] at hformLower ⊢
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x f
  have hL2 :=
    finiteWeightedGraphP123Schrodinger_resolvent_l2_bound
      G c μ hμ hcoercive x f hsolve
  have hcsScaled : μ ^ 2 * P ^ 2 ≤ μ ^ 2 * S * F := by
    have h := mul_le_mul_of_nonneg_left hcs (sq_nonneg μ)
    dsimp [S, P, F] at h ⊢
    nlinarith
  have hL2Scaled : μ ^ 2 * S * F ≤ F ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hL2 hF
    dsimp [S, F] at h ⊢
    nlinarith
  have hmuP : μ * P ≤ F := by
    have hP : 0 ≤ P := by
      have hmass : 0 ≤ μ * S := mul_nonneg (le_of_lt hμ) hS
      linarith [hpairEnergy, hE, hmass]
    have hmuPnonneg : 0 ≤ μ * P :=
      mul_nonneg (le_of_lt hμ) hP
    nlinarith [hcsScaled, hL2Scaled, hmuPnonneg, hF]
  have hE_le_P : E ≤ P := by
    have hmass : 0 ≤ μ * S := mul_nonneg (le_of_lt hμ) hS
    linarith [hpairEnergy]
  have hfinal := mul_le_mul_of_nonneg_left hE_le_P (le_of_lt hμ)
  calc
    μ * ((1 / 2 : ℝ) * ∑ i, ∑ j,
        G.kappa i j * (x i - x j) ^ 2) = μ * E := by rfl
    _ ≤ μ * P := hfinal
    _ ≤ F := hmuP
    _ = ∑ i, (f i) ^ 2 := by rfl


/-- Maximum-norm estimate for the finite Schrödinger resolvent with
a possibly nonconstant on-site potential. If the total diagonal
coefficient is bounded below by μ > 0 and |fᵢ| ≤ M, then every
coordinate of a candidate solution satisfies |xᵢ| ≤ M / μ.
The comparison barriers are the constant fields ±M/μ.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure and fixed real on-site
potential; μ > 0 and μ ≤ c + G.potential i at every vertex;
M is a real uniform bound with |f i| ≤ M; and the explicit
coordinatewise Schrödinger equation. No connectedness or positive
lower edge-weight bound is required. The result is conditional on
the candidate solution and asserts no existence or invertibility. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_abs_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ M : ℝ) (hμ : 0 < μ)
    (hdiag : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x f : Fin n → ℝ)
    (hf : ∀ i, |f i| ≤ M)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    ∀ i, |x i| ≤ M / μ := by
    have hpositive : ∀ i : Fin n, 0 < c + G.potential i := by
      intro i
      exact lt_of_lt_of_le hμ (hdiag i)
    by_cases hn : n = 0
    · subst n
      intro i
      exact Fin.elim0 i
    · have hM : 0 ≤ M := by
        have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        exact le_trans (abs_nonneg (f i)) (hf i)
      have hratio : μ * (M / μ) = M := by
        field_simp [ne_of_gt hμ]
      have hB : 0 ≤ M / μ := div_nonneg hM (le_of_lt hμ)
      have hconst (b : ℝ) (i : Fin n) :
          finiteWeightedGraphP123LaplacianAction G (fun _ => b) i = 0 := by
        simp [finiteWeightedGraphP123LaplacianAction]
      have hbarrier (i : Fin n) :
          c * (M / μ) +
            (G.potential i * (M / μ) +
              finiteWeightedGraphP123LaplacianAction G (fun _ => M / μ) i) =
            (c + G.potential i) * (M / μ) := by
        rw [hconst]
        ring
      have hbarrierLower (i : Fin n) :
          M ≤ (c + G.potential i) * (M / μ) := by
        calc
          M = μ * (M / μ) := hratio.symm
          _ ≤ (c + G.potential i) * (M / μ) :=
            mul_le_mul_of_nonneg_right (hdiag i) hB
      have hcompare (u v p q : Fin n → ℝ)
          (hu : ∀ i,
            c * u i +
              (G.potential i * u i +
                finiteWeightedGraphP123LaplacianAction G u i) = p i)
          (hv : ∀ i,
            c * v i +
              (G.potential i * v i +
                finiteWeightedGraphP123LaplacianAction G v i) = q i)
          (hpq : ∀ i, p i ≤ q i) :
          ∀ i, u i ≤ v i := by
        have haction (i : Fin n) :
            finiteWeightedGraphP123LaplacianAction G
                (fun j => v j - u j) i =
              finiteWeightedGraphP123LaplacianAction G v i -
                finiteWeightedGraphP123LaplacianAction G u i := by
          simp only [finiteWeightedGraphP123LaplacianAction]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        have hdiff (i : Fin n) :
            c * (v i - u i) +
              (G.potential i * (v i - u i) +
                finiteWeightedGraphP123LaplacianAction G
                  (fun j => v j - u j) i) = q i - p i := by
          rw [haction i]
          linarith [hu i, hv i]
        have hsource : ∀ i, 0 ≤ q i - p i := by
          intro i
          exact sub_nonneg.mpr (hpq i)
        have hnonneg :=
          finiteWeightedGraphP123Schrodinger_resolvent_nonneg
            G c hpositive (fun i => v i - u i)
            (fun i => q i - p i) hsource hdiff
        intro i
        exact sub_nonneg.mp (hnonneg i)
      have hupper := hcompare x (fun _ => M / μ) f
          (fun i => (c + G.potential i) * (M / μ))
          hsolve hbarrier
          (by
            intro i
            exact le_trans (abs_le.mp (hf i)).2 (hbarrierLower i))
      have hnegSolve : ∀ i,
          c * (-x i) +
            (G.potential i * (-x i) +
              finiteWeightedGraphP123LaplacianAction G (fun j => -x j) i) =
            -f i := by
        intro i
        have hsum :
            finiteWeightedGraphP123LaplacianAction G (fun j => -x j) i =
              -finiteWeightedGraphP123LaplacianAction G x i := by
          simp only [finiteWeightedGraphP123LaplacianAction]
          rw [show (fun j => G.kappa i j * ((-x i) - (-x j))) =
              (fun j => -(G.kappa i j * (x i - x j))) from by
                funext j
                ring]
          rw [Finset.sum_neg_distrib]
        rw [hsum]
        linarith [hsolve i]
      have hlower := hcompare (fun i => -x i) (fun _ => M / μ)
          (fun i => -f i)
          (fun i => (c + G.potential i) * (M / μ))
          hnegSolve hbarrier
          (by
            intro i
            show -f i ≤ (c + G.potential i) * (M / μ)
            exact le_trans (neg_le_neg_iff.mpr (abs_le.mp (hf i)).1)
              (by linarith [hbarrierLower i, hdiag i, hratio, hB]))
      intro i
      have h := hlower i
      simp only [] at h
      exact abs_le.mpr ⟨by linarith, hupper i⟩
    
    
/-- Quantitative L² stability for two solutions of the finite
Schrödinger resolvent with the same nonconstant on-site potential.
If the total diagonal coefficient is bounded below by μ > 0, then
the squared Euclidean distance between the solutions, multiplied by
μ², is bounded by the squared distance between their sources.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure and its fixed real potential;
μ > 0 and μ ≤ c + G.potential i at every vertex; real fields
x, y, f, and g; and both explicit coordinatewise Schrödinger
equations. No connectedness or positive lower edge-weight bound is
required. The result is conditional on the two candidate solutions
and asserts neither existence nor invertibility. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_l2_difference_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x y f g : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    μ ^ 2 * (∑ i, (x i - y i) ^ 2) ≤
      ∑ i, (f i - g i) ^ 2 := by
  have hlinear (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    change
      (∑ j, G.kappa i j * ((x i - y i) - (x j - y j))) =
        (∑ j, G.kappa i j * (x i - x j)) -
          (∑ j, G.kappa i j * (y i - y j))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiff : ∀ i,
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) = f i - g i := by
    intro i
    rw [hlinear i]
    calc
      c * (x i - y i) +
          (G.potential i * (x i - y i) +
            (finiteWeightedGraphP123LaplacianAction G x i -
              finiteWeightedGraphP123LaplacianAction G y i)) =
          (c * x i +
            (G.potential i * x i +
              finiteWeightedGraphP123LaplacianAction G x i)) -
          (c * y i +
            (G.potential i * y i +
              finiteWeightedGraphP123LaplacianAction G y i)) := by
                ring
      _ = f i - g i := by rw [hx i, hy i]
  exact finiteWeightedGraphP123Schrodinger_resolvent_l2_bound
    G c μ hμ hcoercive
    (fun i => x i - y i) (fun i => f i - g i) hdiff


/-- Quantitative L² stability under a change of the real shift in
the finite weighted-graph Schrödinger resolvent. The estimate controls
the difference of solutions by the combined source mismatch and the
explicit shift-perturbation term (d-c)y.

**Assumptions:** a finite symmetric nonnegative weighted graph with
its fixed real potential; a coercivity margin μ > 0 for the reference
shift c, meaning μ ≤ c + Vᵢ at every vertex; arbitrary real shifts
c and d; and two real solutions satisfying the corresponding
coordinatewise resolvent equations with sources f and g. No
connectedness or positive lower bound on edge weights is required.
This is a finite-dimensional conditional stability estimate. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_shift_stability_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c d μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x y f g : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      d * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    μ ^ 2 * (∑ i, (x i - y i) ^ 2) ≤
      ∑ i, (f i - g i + (d - c) * y i) ^ 2 := by
  have hlinear (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    change
      (∑ j, G.kappa i j * ((x i - y i) - (x j - y j))) =
        (∑ j, G.kappa i j * (x i - x j)) -
          (∑ j, G.kappa i j * (y i - y j))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiff : ∀ i,
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) =
        f i - g i + (d - c) * y i := by
    intro i
    rw [hlinear i]
    rw [show c * (x i - y i) +
        (G.potential i * (x i - y i) +
          (finiteWeightedGraphP123LaplacianAction G x i -
            finiteWeightedGraphP123LaplacianAction G y i)) =
        (c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i)) -
        (d * y i +
          (G.potential i * y i +
            finiteWeightedGraphP123LaplacianAction G y i)) +
          (d - c) * y i by ring]
    rw [hx i, hy i]
  exact finiteWeightedGraphP123Schrodinger_resolvent_l2_bound
    G c μ hμ hcoercive
    (fun i => x i - y i)
    (fun i => f i - g i + (d - c) * y i) hdiff


/-- L² stability of the shifted finite weighted-graph resolvent.
For c > 0, the Euclidean squared norm of a solution is bounded by
the squared norm of its source divided by c². The proof combines the
exact resolvent energy identity, nonnegativity of the Dirichlet edge
energy, and finite Cauchy–Schwarz.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure; c > 0; real fields x and f;
and the coordinatewise equation (c I + L)x = f. No connectedness
or uniform positive lower bound on edge weights is needed. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_l2_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c) (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i) :
    c ^ 2 * (∑ i, (x i) ^ 2) ≤ ∑ i, (f i) ^ 2 := by
  classical
  let S : ℝ := ∑ i, (x i) ^ 2
  let P : ℝ := ∑ i, x i * f i
  let F : ℝ := ∑ i, (f i) ^ 2
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (x i)
  have hF : 0 ≤ F := by
    dsimp [F]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (f i)
  have hDir :
      0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j,
        G.kappa i j * (x i - x j) ^ 2 := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  have henergy :=
    finiteWeightedGraphP123Laplacian_resolvent_energy_identity
      G c x f hsolve
  have hpair : c * S ≤ P := by
    dsimp [S, P]
    linarith [henergy, hDir]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x f
  have hsquare : (c * S) ^ 2 ≤ P ^ 2 := by
    nlinarith [sq_nonneg (P - c * S), sq_nonneg (P + c * S),
      mul_nonneg (le_of_lt hc) hS, hpair]
  have hquad : (c * S) ^ 2 ≤ S * F := by
    dsimp [S, P, F] at hsquare ⊢
    nlinarith [hcs]
  by_cases hSz : S = 0
  · have hSzero : S = 0 := hSz
    dsimp [S] at hSzero
    have hleft : c ^ 2 * (∑ i, (x i) ^ 2) = 0 := by
      rw [hSzero]
      ring
    dsimp [F] at hF ⊢
    linarith
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hSz)
    classical
    by_contra hnot
    have hbad : 0 < c ^ 2 * S - F := by
      dsimp [S, F] at hnot ⊢
      linarith
    have hprod := mul_pos hSpos hbad
    nlinarith [hquad]


/-- L² perturbation stability for the shifted finite weighted-graph
resolvent. If x and y solve the same shifted graph equation with
sources f and g, respectively, then the squared Euclidean distance
between the solutions is bounded by the squared distance between the
sources divided by c².

**Assumptions:** a finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure; one common shift c > 0; real
fields x, y, f, and g; and the two coordinatewise resolvent equations.
No connectedness, lower edge-weight bound, or existence assumption
is added: the theorem is conditional on the two displayed solutions. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_l2_difference_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c)
    (x y f g : Fin n → ℝ)
    (hx : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i)
    (hy : ∀ i,
      c * y i + finiteWeightedGraphP123LaplacianAction G y i = g i) :
    c ^ 2 * (∑ i, (x i - y i) ^ 2) ≤
      ∑ i, (f i - g i) ^ 2 := by
  have hlinear (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    change
      (∑ j, G.kappa i j * ((x i - y i) - (x j - y j))) =
        (∑ j, G.kappa i j * (x i - x j)) -
          (∑ j, G.kappa i j * (y i - y j))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiff : ∀ i,
      c * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i = f i - g i := by
    intro i
    rw [hlinear i]
    calc
      c * (x i - y i) +
          (finiteWeightedGraphP123LaplacianAction G x i -
            finiteWeightedGraphP123LaplacianAction G y i) =
          (c * x i + finiteWeightedGraphP123LaplacianAction G x i) -
            (c * y i + finiteWeightedGraphP123LaplacianAction G y i) := by
              ring
      _ = f i - g i := by rw [hx i, hy i]
  exact finiteWeightedGraphP123Laplacian_resolvent_l2_bound
    G c hc (fun i => x i - y i) (fun i => f i - g i) hdiff


/-- Resolvent Dirichlet-energy estimate for a finite symmetric
nonnegative weighted graph. For a positive shift, the weighted edge
energy of a solution is controlled by the squared source norm:
c times the Dirichlet energy is at most ‖f‖₂². This gives a
quantitative regularity bound in addition to the L² stability bound.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure; c > 0; real fields x and f;
and the coordinatewise equation (c I + L)x = f. No connectedness
or uniform positive lower bound on edge weights is required. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_dirichlet_energy_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c) (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i) :
    c * ((1 / 2 : ℝ) * ∑ i, ∑ j,
      G.kappa i j * (x i - x j) ^ 2) ≤ ∑ i, (f i) ^ 2 := by
  classical
  let S : ℝ := ∑ i, (x i) ^ 2
  let P : ℝ := ∑ i, x i * f i
  let F : ℝ := ∑ i, (f i) ^ 2
  have hF : 0 ≤ F := by
    dsimp [F]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (f i)
  have hL2 : c ^ 2 * S ≤ F := by
    simpa [S, F] using
      finiteWeightedGraphP123Laplacian_resolvent_l2_bound
        G c hc x f hsolve
  have hcs : P ^ 2 ≤ S * F := by
    simpa [S, P, F] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x f)
  have hcp : c * P ≤ F := by
    by_contra hnot
    have hbad : F < c * P := lt_of_not_ge hnot
    have hscaled : c ^ 2 * P ^ 2 ≤ c ^ 2 * (S * F) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
    have hprod : c ^ 2 * (S * F) ≤ F ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hL2 hF
      nlinarith [hmul]
    have hsum : 0 < c * P + F := by linarith
    have hdiff : 0 < c * P - F := by linarith
    have hbadSq := mul_pos hsum hdiff
    nlinarith [hscaled, hprod]
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (x i)
  have henergy :=
    finiteWeightedGraphP123Laplacian_resolvent_energy_identity
      G c x f hsolve
  have hdir : (1 / 2 : ℝ) * ∑ i, ∑ j,
      G.kappa i j * (x i - x j) ^ 2 ≤ P := by
    dsimp [S, P] at henergy ⊢
    have hmass : 0 ≤ c * (∑ i, (x i) ^ 2) :=
      mul_nonneg (le_of_lt hc)
        (Finset.sum_nonneg fun i hi => sq_nonneg (x i))
    linarith
  calc
    c * ((1 / 2 : ℝ) * ∑ i, ∑ j,
        G.kappa i j * (x i - x j) ^ 2) ≤ c * P :=
      mul_le_mul_of_nonneg_left hdir (le_of_lt hc)
    _ ≤ F := hcp
    _ = ∑ i, (f i) ^ 2 := by rfl




/-- L¹ resolvent domination by a candidate solution with absolute source.
If z solves the shifted graph resolvent with source |f|, then every
candidate solution x with source f satisfies
c * Σᵢ |xᵢ| ≤ Σᵢ |fᵢ|. The proof compares x and -x with z using
the discrete resolvent comparison principle, then uses the exact
total-mass balance for z.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure; c > 0; real fields x, z, f;
the coordinatewise equations (c I + L)x = f and
(c I + L)z = |f|. The theorem is conditional on both candidate
solutions and does not assert existence or invertibility separately.
No connectedness or positive lower bound on edge weights is needed. -/
theorem finiteWeightedGraphP123Laplacian_resolvent_l1_absolute_source_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c) (x z f : Fin n → ℝ)
    (hx : ∀ i,
      c * x i + finiteWeightedGraphP123LaplacianAction G x i = f i)
    (hz : ∀ i,
      c * z i + finiteWeightedGraphP123LaplacianAction G z i = |f i|) :
    c * (∑ i, |x i|) ≤ ∑ i, |f i| := by
  have hzn := finiteWeightedGraphP123Laplacian_resolvent_nonneg
    G c hc z (fun i => |f i|) (by intro i; exact abs_nonneg _) hz
  have hupper := finiteWeightedGraphP123Laplacian_resolvent_monotone
    G c hc x z f (fun i => |f i|)
    (by intro i; exact le_abs_self (f i)) hx hz
  have hnegSolve : ∀ i,
      c * (-x i) +
        finiteWeightedGraphP123LaplacianAction G (fun j => -x j) i =
          -f i := by
    intro i
    change c * (-x i) +
      (∑ j, G.kappa i j * ((-x i) - (-x j))) = -f i
    have hsum :
        (∑ j, G.kappa i j * ((-x i) - (-x j))) =
          -(∑ j, G.kappa i j * (x i - x j)) := by
      rw [show (fun j => G.kappa i j * ((-x i) - (-x j))) =
          (fun j => -(G.kappa i j * (x i - x j))) from by
            funext j
            ring]
      rw [Finset.sum_neg_distrib]
    rw [hsum]
    simp only [finiteWeightedGraphP123LaplacianAction] at hx
    linarith [hx i]
  have hlower := finiteWeightedGraphP123Laplacian_resolvent_monotone
    G c hc (fun i => -x i) z (fun i => -f i) (fun i => |f i|)
    (by intro i; exact neg_le_abs (f i)) hnegSolve hz
  have habs : ∀ i, |x i| ≤ z i := by
    intro i
    simp only [] at hlower
    have h := hlower i
    simp only [] at h
    have hleft : -z i ≤ x i := by linarith
    exact abs_le.mpr ⟨hleft, hupper i⟩
  have hsum : (∑ i, |x i|) ≤ ∑ i, z i := by
    apply Finset.sum_le_sum
    intro i hi
    exact habs i
  have hmass :=
    finiteWeightedGraphP123Laplacian_resolvent_total_mass
      G c z (fun i => |f i|) hz
  calc
    c * (∑ i, |x i|) ≤ c * (∑ i, z i) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt hc)
    _ = ∑ i, |f i| := hmass


/-- Increasing the scalar shift of a finite Schrödinger resolvent
decreases its solution pointwise, even in the presence of a
nonconstant on-site potential. The proof first establishes
nonnegativity of the solution at the larger shift, then applies
positivity preservation to the difference.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure and its fixed real potential;
two shifts c ≤ d such that c + G.potential i > 0 at every vertex;
a pointwise nonnegative common source; and candidate solutions of
both coordinatewise equations. No connectedness or uniform positive
lower bound on edge weights is required. The result is conditional
on both solutions and asserts no existence theorem. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_shift_monotone
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c d : ℝ) (hcd : c ≤ d)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x y f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      d * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = f i) :
    ∀ i, y i ≤ x i := by
  have hddiag : ∀ i : Fin n, 0 < d + G.potential i := by
    intro i
    linarith [hdiag i]
  have hy_nonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G d hddiag y f hf hy
  have hshift : 0 ≤ d - c := sub_nonneg.mpr hcd
  have haction (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsolve (i : Fin n) :
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) =
        (d - c) * y i := by
    rw [haction i]
    linarith [hx i, hy i]
  have hsource : ∀ i, 0 ≤ (d - c) * y i := by
    intro i
    exact mul_nonneg hshift (hy_nonneg i)
  have hnonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag (fun i => x i - y i)
      (fun i => (d - c) * y i) hsource hsolve
  intro i
  exact sub_nonneg.mp (hnonneg i)



/-- L¹ absolute-source domination for a finite Schrödinger resolvent
with a nonconstant on-site potential. If z solves the same operator
equation with source |f|, then |xᵢ| ≤ zᵢ pointwise. A uniform positive
lower bound μ on c + Vᵢ consequently gives
μ * Σᵢ |xᵢ| ≤ Σᵢ |fᵢ|.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure and its real on-site potential;
μ > 0 and μ ≤ c + G.potential i at every vertex; real fields x,z,f;
and the explicit coordinatewise equations for x with source f and
z with source |f|. The result is conditional on both candidate
solutions; it asserts neither existence nor invertibility. No
connectedness or positive lower bound on edge weights is required. -/

theorem finiteWeightedGraphP123Schrodinger_resolvent_l1_absolute_source_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hdiag : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x z f : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hz : ∀ i,
      c * z i +
        (G.potential i * z i +
          finiteWeightedGraphP123LaplacianAction G z i) = |f i|) :
    μ * (∑ i, |x i|) ≤ ∑ i, |f i| := by
  have hpositive : ∀ i : Fin n, 0 < c + G.potential i := by
    intro i
    exact lt_of_lt_of_le hμ (hdiag i)
  have hzn :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hpositive z (fun i => |f i|)
      (by intro i; exact abs_nonneg _) hz
  have hcompare (u v p q : Fin n → ℝ)
      (hu : ∀ i,
        c * u i +
          (G.potential i * u i +
            finiteWeightedGraphP123LaplacianAction G u i) = p i)
      (hv : ∀ i,
        c * v i +
          (G.potential i * v i +
            finiteWeightedGraphP123LaplacianAction G v i) = q i)
      (hpq : ∀ i, p i ≤ q i) :
      ∀ i, u i ≤ v i := by
    have haction (i : Fin n) :
        finiteWeightedGraphP123LaplacianAction G
            (fun j => v j - u j) i =
          finiteWeightedGraphP123LaplacianAction G v i -
            finiteWeightedGraphP123LaplacianAction G u i := by
      simp only [finiteWeightedGraphP123LaplacianAction]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hsolve (i : Fin n) :
        c * (v i - u i) +
          (G.potential i * (v i - u i) +
            finiteWeightedGraphP123LaplacianAction G
              (fun j => v j - u j) i) = q i - p i := by
      rw [haction i]
      linarith [hu i, hv i]
    have hsource : ∀ i, 0 ≤ q i - p i := by
      intro i
      exact sub_nonneg.mpr (hpq i)
    have hnonneg :=
      finiteWeightedGraphP123Schrodinger_resolvent_nonneg
        G c hpositive (fun i => v i - u i)
        (fun i => q i - p i) hsource hsolve
    intro i
    exact sub_nonneg.mp (hnonneg i)
  have hupper := hcompare x z f (fun i => |f i|)
    hx hz (by intro i; exact le_abs_self (f i))
  have hnegSolve : ∀ i,
      c * (-x i) +
        (G.potential i * (-x i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => -x j) i) = -f i := by
    intro i
    have hsum :
        finiteWeightedGraphP123LaplacianAction G
            (fun j => -x j) i =
          -finiteWeightedGraphP123LaplacianAction G x i := by
      simp only [finiteWeightedGraphP123LaplacianAction]
      rw [show (fun j => G.kappa i j * ((-x i) - (-x j))) =
          (fun j => -(G.kappa i j * (x i - x j))) from by
            funext j
            ring]
      rw [Finset.sum_neg_distrib]
    rw [hsum]
    linarith [hx i]
  have hlower := hcompare (fun i => -x i) z
    (fun i => -f i) (fun i => |f i|)
    hnegSolve hz (by intro i; exact neg_le_abs (f i))
  have habs : ∀ i, |x i| ≤ z i := by
    intro i
    have h := hlower i
    simp only [] at h
    have hleft : -z i ≤ x i := by linarith
    exact abs_le.mpr ⟨hleft, hupper i⟩
  have hsumabs : (∑ i, |x i|) ≤ ∑ i, z i := by
    apply Finset.sum_le_sum
    intro i hi
    exact habs i
  have hL :
      (∑ i, finiteWeightedGraphP123LaplacianAction G z i) = 0 := by
    have hbilin :=
      finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy
        G (fun _ => (1 : ℝ)) z
    simpa using hbilin
  have hmassEq :
      (∑ i, |f i|) =
        ∑ i, (c + G.potential i) * z i := by
    have hsumSource :
        (∑ i, (c * z i +
          (G.potential i * z i +
            finiteWeightedGraphP123LaplacianAction G z i))) =
          ∑ i, |f i| := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hz i
    have hsum :
        (∑ i, |f i|) =
          ∑ i, (c * z i + G.potential i * z i) := by
      calc
        ∑ i, |f i| =
            ∑ i, (c * z i +
              (G.potential i * z i +
                finiteWeightedGraphP123LaplacianAction G z i)) :=
          hsumSource.symm
        _ = ∑ i, (c * z i + G.potential i * z i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hL]
          simp only [add_zero]
          rw [← Finset.sum_add_distrib]
    calc
      ∑ i, |f i| = ∑ i, (c * z i + G.potential i * z i) := hsum
      _ = ∑ i, (c + G.potential i) * z i := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hmassLower :
      μ * (∑ i, z i) ≤ ∑ i, |f i| := by
    rw [hmassEq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hdiag i) (hzn i)
  calc
    μ * (∑ i, |x i|) ≤ μ * (∑ i, z i) :=
      mul_le_mul_of_nonneg_left hsumabs (le_of_lt hμ)
    _ ≤ ∑ i, |f i| := hmassLower




/-- Potential comparison for the finite weighted-graph Schrödinger
resolvent. If the on-site potential is increased pointwise while the
total diagonal remains strictly positive, a nonnegative common source
produces a pointwise smaller solution.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; fixed real shift `c`; pointwise
potential order `G.potential i ≤ W.potential i`; strict positivity of
`c + G.potential i` (hence also of `c + W.potential i`); a
coordinatewise nonnegative common source; and candidate solutions of
both displayed equations. No connectedness or uniform positive
lower edge-weight bound is required. The result is conditional on
the two candidate solutions. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_potential_monotone
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c : ℝ)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (hpotential : ∀ i : Fin n, G.potential i ≤ W.potential i)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x y f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = f i) :
    ∀ i, y i ≤ x i := by
  have hWdiag : ∀ i : Fin n, 0 < c + W.potential i := by
    intro i
    linarith [hdiag i, hpotential i]
  have hy_nonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      W c hWdiag y f hf hy
  have haction (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hoperator (i : Fin n) :
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) =
        (W.potential i - G.potential i) * y i := by
    rw [haction i]
    have hlap :
        finiteWeightedGraphP123LaplacianAction G y i =
          finiteWeightedGraphP123LaplacianAction W y i := by
      simp only [finiteWeightedGraphP123LaplacianAction]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hweights i j]
    linarith [hx i, hy i]
  have hsource : ∀ i, 0 ≤ (W.potential i - G.potential i) * y i := by
    intro i
    exact mul_nonneg (sub_nonneg.mpr (hpotential i)) (hy_nonneg i)
  have hnonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag (fun i => x i - y i)
      (fun i => (W.potential i - G.potential i) * y i)
      hsource hoperator
  intro i
  exact sub_nonneg.mp (hnonneg i)




/-- Strict comparison under a pointwise increase of the on-site
potential. With the graph and source fixed, increasing the potential
strictly at even one vertex strictly decreases the resolvent solution
at every vertex when the positive-edge graph is connected.

**Assumptions:** finite vertex type; identical symmetric,
nonnegative edge weights; pointwise ordered potentials with strict
inequality somewhere; positive total diagonal coefficients for the
smaller-potential operator; a common nonnegative source that is
strictly positive somewhere; positive-edge connectedness; and
candidate solutions of both coordinatewise equations. No uniform
positive lower bound on edge weights is required. The statement is
conditional on the two solutions and makes no separate existence
claim. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_strict_potential_monotone_of_connected
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c : ℝ)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (hpotential : ∀ i : Fin n, G.potential i ≤ W.potential i)
    (hpotentialStrict : ∃ j : Fin n, G.potential j < W.potential j)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x y f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hsource : ∃ j, 0 < f j)
    (hconnected : ∀ i j,
      FiniteWeightedGraphP123PositiveConnected G i j)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = f i) :
    ∀ i, y i < x i := by
  have hWdiag : ∀ i : Fin n, 0 < c + W.potential i := by
    intro i
    linarith [hdiag i, hpotential i]
  have hconnectedW : ∀ i j,
      FiniteWeightedGraphP123PositiveConnected W i j := by
    intro i j
    induction hconnected i j with
    | refl i => exact FiniteWeightedGraphP123PositiveConnected.refl i
    | edge h =>
        apply FiniteWeightedGraphP123PositiveConnected.edge
        rwa [← hweights]
    | trans _ _ ih1 ih2 =>
        exact FiniteWeightedGraphP123PositiveConnected.trans ih1 ih2
  have hypos :=
    finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected
      W c hWdiag y f hf hsource hconnectedW hy
  let z : Fin n → ℝ := fun i => x i - y i
  have haction (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G z i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    simp only [finiteWeightedGraphP123LaplacianAction, z]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hzsolve : ∀ i,
      c * z i +
        (G.potential i * z i +
          finiteWeightedGraphP123LaplacianAction G z i) =
        (W.potential i - G.potential i) * y i := by
    intro i
    rw [haction i, hsameL i]
    dsimp [z]
    linear_combination hx i - hy i
  have hsourceNonneg : ∀ i,
      0 ≤ (W.potential i - G.potential i) * y i := by
    intro i
    exact mul_nonneg
      (sub_nonneg.mpr (hpotential i)) (le_of_lt (hypos i))
  obtain ⟨j, hj⟩ := hpotentialStrict
  have hsourceStrict : 0 <
      (W.potential j - G.potential j) * y j :=
    mul_pos (by linarith) (hypos j)
  have hzpos :=
    finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected
      G c hdiag z
      (fun i => (W.potential i - G.potential i) * y i)
      hsourceNonneg ⟨j, hsourceStrict⟩ hconnected hzsolve
  intro i
  have hi := hzpos i
  dsimp [z] at hi
  linarith


/-- Joint comparison for the finite weighted-graph Schrödinger
resolvent. If both the on-site potential and the source are increased
pointwise, with the larger-potential source nonnegative, then the
corresponding solution cannot increase. The graph Laplacian and shift
are held fixed.

**Assumptions:** finite vertex type Fin n; two graph structures with
pointwise identical symmetric nonnegative edge weights; fixed real
shift c; pointwise ordered potentials; strict positivity of
c + G.potential i; pointwise ordered sources with the source for W
nonnegative; and candidate solutions of both coordinatewise equations.
No connectedness or uniform positive lower edge-weight bound is
required. The result is conditional on both candidate solutions. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_joint_monotone
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c : ℝ)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (hpotential : ∀ i : Fin n, G.potential i ≤ W.potential i)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x y f g : Fin n → ℝ)
    (hsourceOrder : ∀ i, g i ≤ f i)
    (hg : ∀ i, 0 ≤ g i)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    ∀ i, y i ≤ x i := by
  have hWdiag : ∀ i : Fin n, 0 < c + W.potential i := by
    intro i
    linarith [hdiag i, hpotential i]
  have hy_nonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      W c hWdiag y g hg hy
  have haction (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hlap (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hoperator (i : Fin n) :
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) =
        (f i - g i) + (W.potential i - G.potential i) * y i := by
    rw [haction i]
    rw [hlap i]
    linarith [hx i, hy i]
  have hsource : ∀ i,
      0 ≤ (f i - g i) +
        (W.potential i - G.potential i) * y i := by
    intro i
    apply add_nonneg
    · exact sub_nonneg.mpr (hsourceOrder i)
    · exact mul_nonneg
        (sub_nonneg.mpr (hpotential i)) (hy_nonneg i)
  have hnonneg :=
    finiteWeightedGraphP123Schrodinger_resolvent_nonneg
      G c hdiag (fun i => x i - y i)
      (fun i =>
        (f i - g i) +
          (W.potential i - G.potential i) * y i)
      hsource hoperator
  intro i
  exact sub_nonneg.mp (hnonneg i)

/-- The finite real Schrödinger operator with on-site potential,
represented as a linear endomorphism of the vertex fields. -/
def finiteWeightedGraphP123SchrodingerOperatorLinearMap
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := fun i =>
    c * x i +
      (G.potential i * x i +
        finiteWeightedGraphP123LaplacianAction G x i)
  map_add' x y := by
    funext i
    simp [finiteWeightedGraphP123LaplacianAction, mul_add]
    rw [show (∑ j, G.kappa i j * (x i + y i - (x j + y j))) =
        (∑ j, G.kappa i j * (x i - x j)) + ∑ j, G.kappa i j * (y i - y j) from by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring]
    ring
  map_smul' a x := by
    funext i
    simp [finiteWeightedGraphP123LaplacianAction, mul_add]
    rw [show (∑ j, G.kappa i j * (a * x i - a * x j)) =
        ∑ j, a * (G.kappa i j * (x i - x j)) from by
      apply Finset.sum_congr rfl
      intro j _
      ring]
    congr 1
    · ring
    congr 1
    · ring
    rw [Finset.mul_sum]

/-- Every finite real source has exactly one solution of the
weighted-graph Schrödinger resolvent equation whenever the total
diagonal coefficient c + Vᵢ is strictly positive at every vertex.
The proof identifies the coordinate operator as a linear endomorphism,
uses the existing positivity-based uniqueness theorem for injectivity,
and obtains surjectivity from finite dimensionality.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure and fixed real on-site potential;
real shift c with pointwise 0 < c + G.potential i; and an arbitrary
real source f. No connectedness or positive lower bound on edge
weights is required. This is a finite-dimensional existence-and-
uniqueness result; it makes no continuum or infinite-dimensional
claim. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_existsUnique
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (f : Fin n → ℝ) :
    ∃! x : Fin n → ℝ, ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i := by
  let T := finiteWeightedGraphP123SchrodingerOperatorLinearMap G c
  have hinj : Function.Injective T := by
    intro x y hxy
    have hx : ∀ i,
        c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i) =
          (T x) i := by
      intro i
      rfl
    have hy : ∀ i,
        c * y i +
          (G.potential i * y i +
            finiteWeightedGraphP123LaplacianAction G y i) =
          (T x) i := by
      intro i
      show c * y i +
          (G.potential i * y i +
            finiteWeightedGraphP123LaplacianAction G y i) = T x i
      have h := congrFun hxy i
      rw [h]
      rfl
    exact finiteWeightedGraphP123Schrodinger_resolvent_unique
      G c hdiag (T x) x y hx hy
  have hsurj : Function.Surjective T :=
    LinearMap.surjective_of_injective hinj
  obtain ⟨x, hx⟩ := hsurj f
  refine ⟨x, ?_, ?_⟩
  · intro i
    have hi := congrFun hx i
    simpa [T, finiteWeightedGraphP123SchrodingerOperatorLinearMap] using hi
  · intro y hy
    apply (hinj ?_).symm
    funext i
    have hxi := congrFun hx i
    have hyi := hy i
    change (T x) i = (T y) i
    rw [hxi]
    exact hyi.symm



/-- Finite Green representation for an arbitrary source: if each
column of a supplied kernel solves the unit point-source equation,
then the solution for any source is the finite weighted sum of those
columns. This is the exact discrete Green-kernel superposition formula.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and real potential; a real shift `c`;
an arbitrary real source; and a family of Green columns satisfying
the displayed point-source equations. No positivity, connectedness,
or diagonal coercivity is needed for this conditional representation.
When the point-source columns are obtained from the existing
existence-and-uniqueness theorem, the formula gives the unique
resolvent solution. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_green_representation
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (green : Fin n → Fin n → ℝ)
    (hgreen : ∀ j i,
      c * green j i +
        (G.potential i * green j i +
          finiteWeightedGraphP123LaplacianAction G (green j) i) =
        (if i = j then 1 else 0))
    (f : Fin n → ℝ) :
    ∀ i,
      c * (∑ j, f j * green j i) +
        (G.potential i * (∑ j, f j * green j i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun k => ∑ j, f j * green j k) i) = f i := by
  let T := finiteWeightedGraphP123SchrodingerOperatorLinearMap G c
  have hT (j : Fin n) :
      T (green j) = fun i => if i = j then 1 else 0 := by
    funext i
    exact hgreen j i
  intro i
  have hsum :
      T (∑ j, f j • green j) =
        ∑ j, f j • T (green j) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact map_smul T (f j) (green j)
  have hi := congrFun hsum i
  change
    c * (∑ j, f j * green j i) +
      (G.potential i * (∑ j, f j * green j i) +
        finiteWeightedGraphP123LaplacianAction G
          (fun k => ∑ j, f j * green j k) i) = f i
  calc
    _ = T (∑ j, f j • green j) i := by
      show c * (∑ j, f j * green j i) +
          (G.potential i * (∑ j, f j * green j i) +
            finiteWeightedGraphP123LaplacianAction G
              (fun k => ∑ j, f j * green j k) i) =
        c * (∑ j, f j • green j) i +
          (G.potential i * (∑ j, f j • green j) i +
            finiteWeightedGraphP123LaplacianAction G
              (∑ j, f j • green j) i)
      have hfun : (fun k => ∑ j, f j * green j k) =
          ∑ j, f j • green j := by
        funext k
        simp [Finset.sum_apply, Pi.smul_apply]
      rw [hfun]
      simp [Finset.sum_apply, Pi.smul_apply]
    _ = (∑ j, f j • T (green j)) i := hi
    _ = f i := by
      simp [hT]



/-- The Green kernel of a finite weighted-graph Schrödinger
resolvent has a strictly positive quadratic form on every nonzero
real source. In particular, the inverse resolvent is positive
definite, not merely entrywise nonnegative.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted graph and real potential; strict pointwise
positivity of c + Vᵢ; a supplied Green-column family satisfying
the point-source resolvent equations; and a nonzero real source.
No connectedness or uniform positive lower bound on edge weights
is required. -/
theorem finiteWeightedGraphP123Schrodinger_greenKernel_quadratic_form_pos
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (green : Fin n → Fin n → ℝ)
    (hgreen : ∀ j i,
      c * green j i +
        (G.potential i * green j i +
          finiteWeightedGraphP123LaplacianAction G (green j) i) =
        (if i = j then 1 else 0))
    (f : Fin n → ℝ) (hf : f ≠ 0) :
    0 < ∑ i, f i * (∑ j, f j * green j i) := by
  have hsolve :=
    finiteWeightedGraphP123Schrodinger_resolvent_green_representation
      G c green hgreen f
  exact finiteWeightedGraphP123Schrodinger_resolvent_strict_positive_pairing_of_nonzero_source
    G c hdiag (fun i => ∑ j, f j * green j i) f hf hsolve



/-- Exact resolvent identity for two scalar shifts of the same
finite weighted-graph Schrödinger operator. If x solves the equation
at shift c with source f, y solves it at shift d with the same source,
and z solves the equation at shift c with source y, then
x = y + (d - c) z. Equivalently, the difference of the two shifted
solutions is exactly (d - c) times the c-resolvent applied to y.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted graph and fixed real potential; pointwise
strict positivity of c + Vᵢ, ensuring existence and uniqueness for
the c-resolvent; and candidate fields x, y, z satisfying the three
displayed coordinatewise equations. No connectedness or positive
lower bound on edge weights is needed. The result is finite-
dimensional and conditional on the supplied d-shift solution y. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_shift_identity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c d : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (f x y z : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      d * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = f i)
    (hz : ∀ i,
      c * z i +
        (G.potential i * z i +
          finiteWeightedGraphP123LaplacianAction G z i) = y i) :
    ∀ i, x i = y i + (d - c) * z i := by
  let T := finiteWeightedGraphP123SchrodingerOperatorLinearMap G c
  have hTy : T y = f - (d - c) • y := by
    funext i
    change c * y i +
      (G.potential i * y i +
        finiteWeightedGraphP123LaplacianAction G y i) =
      f i - (d - c) * y i
    linear_combination (hy i)
  have hTz : T z = y := by
    funext i
    exact hz i
  have hTsum : T (y + (d - c) • z) = f := by
    calc
      T (y + (d - c) • z) = T y + T ((d - c) • z) := by
        rw [map_add]
      _ = T y + (d - c) • T z := by
        rw [map_smul]
      _ = (f - (d - c) • y) + (d - c) • y := by
        rw [hTy, hTz]
      _ = f := by
        ext i
        simp
  have hcand : ∀ i,
      c * (y + (d - c) • z) i +
        (G.potential i * (y + (d - c) • z) i +
          finiteWeightedGraphP123LaplacianAction G
            (y + (d - c) • z) i) = f i := by
    intro i
    have hi := congrFun hTsum i
    change c * (y + (d - c) • z) i +
      (G.potential i * (y + (d - c) • z) i +
        finiteWeightedGraphP123LaplacianAction G
          (y + (d - c) • z) i) = f i
    exact hi
  obtain ⟨u, hu, huniq⟩ :=
    finiteWeightedGraphP123Schrodinger_resolvent_existsUnique
      G c hdiag f
  have hxu : x = u := huniq x hx
  have hcu : y + (d - c) • z = u := huniq (y + (d - c) • z) hcand
  have hresult : x = y + (d - c) • z := hxu.trans hcu.symm
  intro i
  have hi := congrFun hresult i
  simpa using hi


/-- Two-shift Green-kernel composition identity for a finite
weighted-graph Schrödinger operator. The Green kernel at shift c,
composed with the Green kernel at shift d, gives their difference
divided by the shift gap. The formula is stated without division, so
it remains valid even when c = d.

**Assumptions:** finite vertex type; one fixed symmetric
nonnegative weighted graph and real on-site potential; pointwise
strict positivity of c + Vᵢ (which supplies uniqueness for the
c-resolvent); and two arbitrary Green-column families satisfying
the point-source equations at shifts c and d. No positivity,
connectedness, or invertibility assumption at shift d is needed
beyond the supplied Green equations. -/
theorem finiteWeightedGraphP123Schrodinger_greenKernel_two_shift_composition
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c d : ℝ)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (greenC greenD : Fin n → Fin n → ℝ)
    (hgreenC : ∀ j i,
      c * greenC j i +
        (G.potential i * greenC j i +
          finiteWeightedGraphP123LaplacianAction G (greenC j) i) =
        (if i = j then 1 else 0))
    (hgreenD : ∀ j i,
      d * greenD j i +
        (G.potential i * greenD j i +
          finiteWeightedGraphP123LaplacianAction G (greenD j) i) =
        (if i = j then 1 else 0)) :
    ∀ j i,
      greenC j i =
        greenD j i +
          (d - c) * (∑ k, greenD j k * greenC k i) := by
  intro j i
  let f : Fin n → ℝ := fun k => if k = j then 1 else 0
  let x : Fin n → ℝ := greenC j
  let y : Fin n → ℝ := greenD j
  let z : Fin n → ℝ := fun v => ∑ k, greenD j k * greenC k v
  have hx : ∀ v,
      c * x v +
        (G.potential v * x v +
          finiteWeightedGraphP123LaplacianAction G x v) = f v := by
    intro v
    simpa [x, f] using hgreenC j v
  have hy : ∀ v,
      d * y v +
        (G.potential v * y v +
          finiteWeightedGraphP123LaplacianAction G y v) = f v := by
    intro v
    simpa [y, f] using hgreenD j v
  have hz : ∀ v,
      c * z v +
        (G.potential v * z v +
          finiteWeightedGraphP123LaplacianAction G z v) = y v := by
    intro v
    simpa [z, y] using
      (finiteWeightedGraphP123Schrodinger_resolvent_green_representation
        G c greenC hgreenC (fun k => greenD j k) v)
  have hresult :=
    finiteWeightedGraphP123Schrodinger_resolvent_shift_identity
      G c d hdiag f x y z hx hy hz
  simpa [x, y, z] using hresult i



/-- Three-shift Green-kernel composition law for a finite
weighted-graph Schrödinger operator. Composing the resolvent
difference between shifts c and d on the left with the Green kernel
at a third shift e gives the corresponding triple finite convolution.
This is the operator-level associativity law behind iterated
resolvent identities, without division by any shift difference.

**Assumptions:** a finite vertex type; one fixed symmetric
nonnegative weighted graph and real on-site potential; pointwise
strict positivity of c + Vᵢ; and Green-column families at shifts c,
d, and e satisfying their point-source equations. No positivity at
d or e, connectedness, or nonzero shift-gap assumption is needed. -/
theorem finiteWeightedGraphP123Schrodinger_greenKernel_three_shift_composition
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c d e : ℝ)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (greenC greenD greenE : Fin n → Fin n → ℝ)
    (hgreenC : ∀ j i,
      c * greenC j i +
        (G.potential i * greenC j i +
          finiteWeightedGraphP123LaplacianAction G (greenC j) i) =
        (if i = j then 1 else 0))
    (hgreenD : ∀ j i,
      d * greenD j i +
        (G.potential i * greenD j i +
          finiteWeightedGraphP123LaplacianAction G (greenD j) i) =
        (if i = j then 1 else 0))
    (hgreenE : ∀ j i,
      e * greenE j i +
        (G.potential i * greenE j i +
          finiteWeightedGraphP123LaplacianAction G (greenE j) i) =
        (if i = j then 1 else 0)) :
    ∀ j i,
      (∑ l, greenE j l * (greenC l i - greenD l i)) =
        (d - c) * (∑ l, ∑ k,
          greenE j l * greenD l k * greenC k i) := by
  intro j i
  have hCD :=
    finiteWeightedGraphP123Schrodinger_greenKernel_two_shift_composition
      G c d hdiag greenC greenD hgreenC hgreenD
  calc
    (∑ l, greenE j l * (greenC l i - greenD l i)) =
        ∑ l, greenE j l *
          ((d - c) * (∑ k, greenD l k * greenC k i)) := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [hCD l i]
            ring
    _ = (d - c) * (∑ l, ∑ k,
          greenE j l * greenD l k * greenC k i) := by
            simp_rw [mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l hl
            apply Finset.sum_congr rfl
            intro k hk
            ring


/-- Four-layer finite Green-kernel composition law. The three-shift
resolvent-difference convolution remains valid after arbitrary finite
left-composition by an additional kernel. Thus the identity records
the full four-factor chronological convolution without dividing by
any shift difference.

**Assumptions:** a finite vertex type; one fixed symmetric,
nonnegative weighted graph and real on-site potential; pointwise
strict positivity of c + Vᵢ; Green-column families at shifts c, d,
and e satisfying their point-source equations; and an arbitrary
finite outer kernel. No equation or positivity assumption is needed
for the outer kernel, and no positivity at d or e, connectedness, or
nonzero shift-gap assumption is required. -/
theorem finiteWeightedGraphP123Schrodinger_greenKernel_four_layer_composition
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c d e : ℝ)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (greenC greenD greenE outer : Fin n → Fin n → ℝ) :
    (∀ j i,
      c * greenC j i +
        (G.potential i * greenC j i +
          finiteWeightedGraphP123LaplacianAction G (greenC j) i) =
        (if i = j then 1 else 0)) →
    (∀ j i,
      d * greenD j i +
        (G.potential i * greenD j i +
          finiteWeightedGraphP123LaplacianAction G (greenD j) i) =
        (if i = j then 1 else 0)) →
    (∀ j i,
      e * greenE j i +
        (G.potential i * greenE j i +
          finiteWeightedGraphP123LaplacianAction G (greenE j) i) =
        (if i = j then 1 else 0)) →
    ∀ j i,
      (∑ m, outer j m *
        (∑ l, greenE m l * (greenC l i - greenD l i))) =
      (d - c) * (∑ m, ∑ l, ∑ k,
        outer j m * greenE m l * greenD l k * greenC k i) := by
  intro hgreenC hgreenD hgreenE j i
  have hthree :=
    finiteWeightedGraphP123Schrodinger_greenKernel_three_shift_composition
      G c d e hdiag greenC greenD greenE hgreenC hgreenD hgreenE
  calc
    (∑ m, outer j m *
        (∑ l, greenE m l * (greenC l i - greenD l i))) =
      ∑ m, outer j m *
        ((d - c) * (∑ l, ∑ k,
          greenE m l * greenD l k * greenC k i)) := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [hthree m i]
    _ = (d - c) *
        (∑ m, outer j m *
          (∑ l, ∑ k,
            greenE m l * greenD l k * greenC k i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          ring
    _ = (d - c) * (∑ m, ∑ l, ∑ k,
          outer j m * greenE m l * greenD l k * greenC k i) := by
          congr 1
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring

/-- Strict positivity of every Green column for a connected finite
weighted-graph Schrödinger resolvent. The point source at any chosen
vertex has a unique solution, and that solution is strictly positive
at every vertex.

**Assumptions:** finite vertex type; the existing symmetric,
nonnegative edge weights and real on-site potential; pointwise
positivity of the total diagonal coefficient c + Vᵢ; positive-edge
connectivity between every pair of vertices; and the finite
coordinatewise Schrödinger operator. No uniform positive lower bound
on edge weights is required. -/
theorem finiteWeightedGraphP123Schrodinger_green_column_pos
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (hconnected : ∀ i j,
      FiniteWeightedGraphP123PositiveConnected G i j)
    (j : Fin n) :
    ∃ x : Fin n → ℝ,
      (∀ i,
        c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i) =
          (if i = j then 1 else 0)) ∧
      ∀ i, 0 < x i := by
  obtain ⟨x, hx, _hunique⟩ :=
    finiteWeightedGraphP123Schrodinger_resolvent_existsUnique
      G c hdiag (fun i => if i = j then 1 else 0)
  refine ⟨x, hx, ?_⟩
  apply finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected
    G c hdiag x (fun i => if i = j then 1 else 0)
  · intro i
    by_cases hij : i = j <;> simp [hij]
  · exact ⟨j, by simp⟩
  · exact hconnected
  · exact hx



/-- Green reciprocity for the finite weighted-graph Schrödinger
resolvent. If x and y solve the same operator equation with sources
f and g, respectively, then the source-solution pairings agree:
⟪y,f⟫ = ⟪x,g⟫. This is the finite-dimensional symmetry of the
resolvent pairing; it needs no positivity, connectedness, or
invertibility assumption because it is conditional on the two
displayed solutions. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_reciprocity
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    (∑ i, y i * f i) = ∑ i, x i * g i := by
  have hL :
      (∑ i, y i * finiteWeightedGraphP123LaplacianAction G x i) =
        ∑ i, x i * finiteWeightedGraphP123LaplacianAction G y i := by
    rw [finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy
      G y x, finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy
      G x y]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hdiag :
      (∑ i, y i * (c * x i + G.potential i * x i)) =
        ∑ i, x i * (c * y i + G.potential i * y i) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hoperator :
      (∑ i, y i *
        (c * x i + (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i))) =
        ∑ i, x i *
        (c * y i + (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i)) := by
    calc
      _ = ∑ i, (y i * (c * x i + G.potential i * x i) +
          y i * finiteWeightedGraphP123LaplacianAction G x i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, y i * (c * x i + G.potential i * x i)) +
          ∑ i, y i * finiteWeightedGraphP123LaplacianAction G x i := by
            rw [Finset.sum_add_distrib]
      _ = (∑ i, x i * (c * y i + G.potential i * y i)) +
          ∑ i, x i * finiteWeightedGraphP123LaplacianAction G y i := by
            rw [hdiag, hL]
      _ = ∑ i, (x i * (c * y i + G.potential i * y i) +
          x i * finiteWeightedGraphP123LaplacianAction G y i) := by
            rw [Finset.sum_add_distrib]
      _ = _ := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
  calc
    (∑ i, y i * f i) =
        ∑ i, y i *
          (c * x i + (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [← hx i]
    _ = ∑ i, x i *
        (c * y i + (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i)) := hoperator
    _ = ∑ i, x i * g i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hy i]


/-- Two-shift Green identity for the finite weighted-graph
Schrödinger resolvent. If x and y solve the equations with possibly
different real shifts c and d, then the difference of the two
source-solution pairings is exactly the shift difference times the
cross-pairing.

**Assumptions:** a finite symmetric nonnegative weighted graph, a
fixed real on-site potential, arbitrary real shifts c and d, and
arbitrary real sources and solutions satisfying the displayed
equations. No positivity, connectedness, invertibility, or existence
assumption is needed beyond the two stated solution equations. This
is a finite-dimensional algebraic identity. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_two_shift_pairing
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c d : ℝ)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      d * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    (∑ i, y i * f i) =
      (∑ i, x i * g i) +
        (c - d) * (∑ i, y i * x i) := by
  have hx0 : ∀ i,
      (0 : ℝ) * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) =
        f i - c * x i := by
    intro i
    linarith [hx i]
  have hy0 : ∀ i,
      (0 : ℝ) * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        g i - d * y i := by
    intro i
    linarith [hy i]
  have hrec :=
    finiteWeightedGraphP123Schrodinger_resolvent_reciprocity
      G 0 (fun i => f i - c * x i)
      (fun i => g i - d * y i) x y hx0 hy0
  have hleft :
      (∑ i, y i * f i) =
        (∑ i, y i * (f i - c * x i)) +
          c * (∑ i, y i * x i) := by
    calc
      (∑ i, y i * f i) =
          ∑ i, (y i * (f i - c * x i) + c * (y i * x i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, y i * (f i - c * x i)) +
          c * (∑ i, y i * x i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hright :
      (∑ i, x i * g i) =
        (∑ i, x i * (g i - d * y i)) +
          d * (∑ i, y i * x i) := by
    calc
      (∑ i, x i * g i) =
          ∑ i, (x i * (g i - d * y i) + d * (y i * x i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, x i * (g i - d * y i)) +
          d * (∑ i, y i * x i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hleft, hrec, hright]
  ring


/-- Cross-pairing identity for two finite weighted-graph
Schrödinger resolvents with the same edge couplings and shift but
different on-site potentials. The discrepancy between the two
source-solution pairings is exactly the potential difference
weighted by the product of the two solutions.

**Assumptions:** finite vertex type; identical edge-coupling
coefficients (hence the same graph Laplacian); arbitrary real
potentials and shift; and two candidate solutions satisfying their
coordinatewise resolvent equations. No positivity, connectedness,
invertibility, or existence premise is needed beyond the displayed
solutions. This is an exact finite-dimensional resolvent identity. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_two_potential_pairing
    {n : ℕ} (G W : FiniteWeightedGraphP123 n) (c : ℝ)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    (∑ i, y i * f i) =
      (∑ i, x i * g i) +
        ∑ i, (G.potential i - W.potential i) * x i * y i := by
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        g i + (G.potential i - W.potential i) * y i := by
    intro i
    rw [hsameL i]
    linarith [hy i]
  have hrec :=
    finiteWeightedGraphP123Schrodinger_resolvent_reciprocity
      G c f
      (fun i => g i + (G.potential i - W.potential i) * y i)
      x y hx hyG
  calc
    (∑ i, y i * f i) =
        ∑ i, x i *
          (g i + (G.potential i - W.potential i) * y i) := hrec
    _ = (∑ i, x i * g i) +
          ∑ i, (G.potential i - W.potential i) * x i * y i := by
      calc
        _ = ∑ i, (x i * g i +
              x i * ((G.potential i - W.potential i) * y i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (∑ i, x i * g i) +
              ∑ i, x i * ((G.potential i - W.potential i) * y i) := by
          rw [Finset.sum_add_distrib]
        _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring


/-- Quantitative L² stability of the finite weighted-graph
Schrödinger resolvent under a change of on-site potential. For two
solutions with the same source, shift, and edge couplings, the
difference of the solutions is controlled by the pointwise potential
difference acting on the second solution.

**Assumptions:** finite vertex type; identical edge-coupling
coefficients for the two graphs; the first graph's symmetric
nonnegative weighted-graph structure; a coercivity margin μ > 0
with μ ≤ c + G.potential i at every vertex; and two candidate
solutions for the same source and shift. No connectedness or positive
lower bound on edge weights is required. No positivity condition on
the second potential is imposed. This is a finite-dimensional
conditional perturbation estimate. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_two_potential_l2_stability
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (f x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = f i) :
    μ ^ 2 * (∑ i, (x i - y i) ^ 2) ≤
      ∑ i, ((W.potential i - G.potential i) * y i) ^ 2 := by
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hlinear (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    change
      (∑ j, G.kappa i j * ((x i - y i) - (x j - y j))) =
        (∑ j, G.kappa i j * (x i - x j)) -
          (∑ j, G.kappa i j * (y i - y j))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        f i + (G.potential i - W.potential i) * y i := by
    intro i
    rw [hsameL i]
    linarith [hy i]
  have hdiff : ∀ i,
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) =
        (W.potential i - G.potential i) * y i := by
    intro i
    rw [hlinear i]
    rw [show
      c * (x i - y i) +
          (G.potential i * (x i - y i) +
            (finiteWeightedGraphP123LaplacianAction G x i -
              finiteWeightedGraphP123LaplacianAction G y i)) =
        (c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i)) -
        (c * y i +
          (G.potential i * y i +
            finiteWeightedGraphP123LaplacianAction G y i)) by ring]
    rw [hx i, hyG i]
    ring
  exact finiteWeightedGraphP123Schrodinger_resolvent_l2_bound
    G c μ hμ hcoercive
    (fun i => x i - y i)
    (fun i => (W.potential i - G.potential i) * y i) hdiff


/-- Pointwise L-infinity stability of the finite weighted-graph
Schrödinger resolvent under a bounded change of on-site potential.
For solutions with the same source, shift, and edge couplings, a
uniform bound δ on the potential difference and a uniform bound B
on the second solution imply the pointwise estimate
|xᵢ - yᵢ| ≤ δ B / μ.

**Assumptions:** finite vertex type; identical edge-coupling
coefficients; the first graph's symmetric nonnegative weights;
μ > 0 and μ ≤ c + G.potential i at every vertex; δ,B ≥ 0;
pointwise bounds |W.potential i - G.potential i| ≤ δ and
|y i| ≤ B; and both coordinatewise resolvent equations with the
same source and shift. No connectedness, lower edge-weight bound,
or positivity condition on the second potential is required. The
result is conditional on the displayed solutions. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_two_potential_linf_stability
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c μ δ B : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (f x y : Fin n → ℝ)
    (hpotential : ∀ i, |W.potential i - G.potential i| ≤ δ)
    (hybound : ∀ i, |y i| ≤ B)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = f i) :
    ∀ i, |x i - y i| ≤ δ * B / μ := by
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        f i + (G.potential i - W.potential i) * y i := by
    intro i
    rw [hsameL i]
    linarith [hy i]
  have hdiff : ∀ i,
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) =
        (W.potential i - G.potential i) * y i := by
    intro i
    have hlinear (i : Fin n) :
        finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i =
          finiteWeightedGraphP123LaplacianAction G x i -
            finiteWeightedGraphP123LaplacianAction G y i := by
      change
        (∑ j, G.kappa i j * ((x i - y i) - (x j - y j))) =
          (∑ j, G.kappa i j * (x i - x j)) -
            (∑ j, G.kappa i j * (y i - y j))
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hlinear i]
    rw [show
      c * (x i - y i) +
          (G.potential i * (x i - y i) +
            (finiteWeightedGraphP123LaplacianAction G x i -
              finiteWeightedGraphP123LaplacianAction G y i)) =
        (c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i)) -
        (c * y i +
          (G.potential i * y i +
            finiteWeightedGraphP123LaplacianAction G y i)) by ring]
    rw [hx i, hyG i]
    ring
  have hsource : ∀ i,
      |(W.potential i - G.potential i) * y i| ≤ δ * B := by
    intro i
    rw [abs_mul]
    exact mul_le_mul (hpotential i) (hybound i)
      (abs_nonneg _) hδ
  have hbound :=
    finiteWeightedGraphP123Schrodinger_resolvent_abs_bound
      G c μ (δ * B) hμ hcoercive
      (fun i => x i - y i)
      (fun i => (W.potential i - G.potential i) * y i)
      hsource hdiff
  exact hbound


/-- Symmetry of the finite weighted-graph Schrödinger Green kernel.
For point sources at vertices i and j, the unique solutions have
cross-components equal: the response at j to a unit source at i
equals the response at i to a unit source at j.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted graph and real on-site potential; and strict
pointwise positivity of c + Vᵢ. No connectedness or positive
lower bound on edge weights is required. Existence and uniqueness
of the two point-source solutions follow from the same diagonal
positivity premise. This is a finite-dimensional identity. -/
theorem finiteWeightedGraphP123Schrodinger_greenKernel_symmetric
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ k : Fin n, 0 < c + G.potential k)
    (i j : Fin n) :
    ∃ x y : Fin n → ℝ,
      (∀ k,
        c * x k +
          (G.potential k * x k +
            finiteWeightedGraphP123LaplacianAction G x k) =
          (if k = i then 1 else 0)) ∧
      (∀ k,
        c * y k +
          (G.potential k * y k +
            finiteWeightedGraphP123LaplacianAction G y k) =
          (if k = j then 1 else 0)) ∧
      x j = y i := by
  obtain ⟨x, hx, _huniqueX⟩ :=
    finiteWeightedGraphP123Schrodinger_resolvent_existsUnique
      G c hdiag (fun k => if k = i then 1 else 0)
  obtain ⟨y, hy, _huniqueY⟩ :=
    finiteWeightedGraphP123Schrodinger_resolvent_existsUnique
      G c hdiag (fun k => if k = j then 1 else 0)
  have hrec :=
    finiteWeightedGraphP123Schrodinger_resolvent_reciprocity
      G c (fun k => if k = i then 1 else 0)
      (fun k => if k = j then 1 else 0) x y hx hy
  have hleft :
      (∑ k, y k * (if k = i then 1 else 0)) = y i := by
    simp
  have hright :
      (∑ k, x k * (if k = j then 1 else 0)) = x j := by
    simp
  rw [hleft, hright] at hrec
  exact ⟨x, y, hx, hy, hrec.symm⟩



/-- Proposition 12.4 finite-graph unitarity. The weighted-graph
Hamiltonian generates a unitary propagator at every real time with
the explicit positive action scale hbar. Consequently the finite
graph evolution preserves total squared amplitude. This is a
finite-dimensional statement; no continuum or unbounded-operator
claim is made. -/
theorem finiteWeightedGraphP123Schrodinger_propagator_unitary
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (t hbar : ℝ) (hhbar : 0 < hbar) :
    let H : Matrix (Fin n) (Fin n) ℂ :=
      fun i j => finiteWeightedGraphP123Hamiltonian G i j
    (_root_.finiteGraphP124SchrodingerPropagator H t hbar).conjTranspose *
        _root_.finiteGraphP124SchrodingerPropagator H t hbar = 1 ∧
      _root_.finiteGraphP124SchrodingerPropagator H t hbar *
        (_root_.finiteGraphP124SchrodingerPropagator H t hbar).conjTranspose = 1 := by
  classical
  let H : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => finiteWeightedGraphP123Hamiltonian G i j
  let A : Matrix (Fin n) (Fin n) ℂ :=
    ((Complex.I : ℂ) * (-(t / hbar : ℝ))) • H
  have hH : H.conjTranspose = H := by
    ext i j
    simp [H, Matrix.conjTranspose_apply,
      finiteWeightedGraphP123Hamiltonian_hermitian G i j]
  have hA : A.conjTranspose = -A := by
    simp only [A, Matrix.conjTranspose_smul, hH]
    ext i j
    simp [Complex.conj_I]
    <;> ring
  have hcomm : Commute (-A) A := by
    simp only [Commute, SemiconjBy, mul_neg, neg_mul]
  have hunit :
      (NormedSpace.exp ℂ A).conjTranspose * NormedSpace.exp ℂ A = 1 ∧
        NormedSpace.exp ℂ A * (NormedSpace.exp ℂ A).conjTranspose = 1 := by
    constructor
    · rw [← Matrix.exp_conjTranspose ℂ A, hA]
      rw [← Matrix.exp_add_of_commute ℂ (-A) A hcomm]
      simp
    · rw [← Matrix.exp_conjTranspose ℂ A, hA]
      rw [← Matrix.exp_add_of_commute ℂ A (-A) hcomm.symm]
      simp
  simpa [H, A, _root_.finiteGraphP124SchrodingerPropagator,
    _root_.finiteGraphP124MatrixExp] using hunit



/-- Pointwise L-infinity stability of the finite weighted-graph
Schrödinger resolvent with respect to its source. For two candidate
solutions of the same operator, a uniform source difference bound
M yields the sharp coordinatewise estimate |xᵢ - yᵢ| ≤ M / μ.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted-graph structure and fixed real on-site
potential; μ > 0 and μ ≤ c + G.potential i at every vertex;
two real candidate solutions of the coordinatewise resolvent
equation with sources f and g; and the pointwise bound
|f i - g i| ≤ M. No connectedness or positive lower edge-weight
bound is required. The result is conditional on both candidate
solutions and makes no existence or invertibility claim. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_source_linf_stability
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ M : ℝ) (hμ : 0 < μ)
    (hdiag : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x y f g : Fin n → ℝ)
    (hsource : ∀ i, |f i - g i| ≤ M)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    ∀ i, |x i - y i| ≤ M / μ := by
  have hlinear (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    change
      (∑ j, G.kappa i j * ((x i - y i) - (x j - y j))) =
        (∑ j, G.kappa i j * (x i - x j)) -
          (∑ j, G.kappa i j * (y i - y j))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hdiff : ∀ i,
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) = f i - g i := by
    intro i
    rw [hlinear i]
    linear_combination hx i - hy i
  exact finiteWeightedGraphP123Schrodinger_resolvent_abs_bound
    G c μ M hμ hdiag
    (fun i => x i - y i) (fun i => f i - g i)
    hsource hdiff




/-- Strict total-mass defect for the finite weighted-graph
Schrödinger resolvent. If the source is nonnegative and nonzero, the
positive-edge graph is connected, and the diagonal coefficient is
at least μ everywhere and strictly larger at one vertex, then the
total solution mass is strictly smaller than the total source mass
divided by μ.

**Assumptions:** finite vertex type; symmetric nonnegative weighted
graph; μ > 0; μ ≤ c + G.potential i at every vertex, with strict
inequality at at least one vertex; nonnegative source with at least
one strictly positive coordinate; positive-edge connectivity; and
a candidate solution of the coordinatewise resolvent equation.
No uniform positive lower bound on edge weights is required. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_strict_mass_defect_of_connected
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (hstrict : ∃ j : Fin n, μ < c + G.potential j)
    (x f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hsource : ∃ j, 0 < f j)
    (hconnected : ∀ i j,
      FiniteWeightedGraphP123PositiveConnected G i j)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    μ * (∑ i, x i) < ∑ i, f i := by
  have hdiag : ∀ i : Fin n, 0 < c + G.potential i := by
    intro i
    exact lt_of_lt_of_le hμ (hcoercive i)
  have hxpos :=
    finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected
      G c hdiag x f hf hsource hconnected hsolve
  have hmass :=
    finiteWeightedGraphP123Schrodinger_resolvent_total_mass
      G c x f hsolve
  obtain ⟨j, hj⟩ := hstrict
  have hdefect_nonneg : ∀ i : Fin n,
      0 ≤ (c + G.potential i - μ) * x i := by
    intro i
    exact mul_nonneg
      (sub_nonneg.mpr (hcoercive i))
      (le_of_lt (hxpos i))
  have hdefect_pos :
      0 < (c + G.potential j - μ) * x j :=
    mul_pos (by linarith) (hxpos j)
  have hsum_defect :
      0 < ∑ i, (c + G.potential i - μ) * x i := by
    exact lt_of_lt_of_le hdefect_pos
      (Finset.single_le_sum
        (fun i hi => hdefect_nonneg i) (Finset.mem_univ j))
  have hdecomp :
      (∑ i, (c + G.potential i) * x i) =
        μ * (∑ i, x i) +
          ∑ i, (c + G.potential i - μ) * x i := by
    calc
      _ = ∑ i, (μ * x i +
            (c + G.potential i - μ) * x i) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, μ * x i) +
            ∑ i, (c + G.potential i - μ) * x i := by
              rw [Finset.sum_add_distrib]
      _ = _ := by rw [← Finset.mul_sum]
  rw [← hmass, hdecomp]
  linarith



/-- Quantitative L¹ stability of the finite weighted-graph
Schrödinger resolvent with respect to its source. The difference of
the two solutions is controlled in L¹ by the L¹ difference of the
sources, with the coercivity constant as the inverse operator bound.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and real potential; `0 < μ` and
`μ ≤ c + G.potential i` at every vertex; and two candidate fields
solving the displayed resolvent equations for sources f and g.
No connectedness or lower bound on individual edge weights is
required. The finite-dimensional positive-diagonal existence and
uniqueness theorem supplies the auxiliary solution for `|f-g|`.
-/
theorem finiteWeightedGraphP123Schrodinger_resolvent_source_l1_stability
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hdiag : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x y f g : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    μ * (∑ i, |x i - y i|) ≤ ∑ i, |f i - g i| := by
  have hpositive : ∀ i : Fin n, 0 < c + G.potential i := by
    intro i
    exact lt_of_lt_of_le hμ (hdiag i)
  obtain ⟨z, hz, hzu⟩ :=
    finiteWeightedGraphP123Schrodinger_resolvent_existsUnique
      G c hpositive (fun i => |f i - g i|)
  have hlinear (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G
          (fun j => x j - y j) i =
        finiteWeightedGraphP123LaplacianAction G x i -
          finiteWeightedGraphP123LaplacianAction G y i := by
    change
      (∑ j, G.kappa i j * ((x i - y i) - (x j - y j))) =
        (∑ j, G.kappa i j * (x i - x j)) -
          (∑ j, G.kappa i j * (y i - y j))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hdiff : ∀ i,
      c * (x i - y i) +
        (G.potential i * (x i - y i) +
          finiteWeightedGraphP123LaplacianAction G
            (fun j => x j - y j) i) = f i - g i := by
    intro i
    rw [hlinear i]
    linear_combination hx i - hy i
  exact finiteWeightedGraphP123Schrodinger_resolvent_l1_absolute_source_bound
    G c μ hμ hdiag (fun i => x i - y i) (fun i => z i)
    (fun i => f i - g i) hdiff hz



/-- L¹ stability of the finite weighted-graph Schrödinger resolvent
under a change of on-site potential. When two graphs have identical
edge couplings and the same source, the solution difference is
controlled by the L¹ norm of the potential perturbation multiplied
by the second solution.

**Assumptions:** finite vertex type `Fin n`; two symmetric,
nonnegative weighted graphs with identical edge-coupling arrays;
a common real shift c; a strictly positive coercivity margin μ for
the reference potential G, namely 0 < μ and
μ ≤ c + G.potential i at every vertex; and two candidate fields
satisfying the displayed resolvent equations with the same source.
No connectedness or positive lower bound on individual edge weights
is required. This is a finite-dimensional conditional stability
estimate; no existence assumption for the candidate solutions is
needed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_two_potential_l1_stability
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (f x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = f i) :
    μ * (∑ i, |x i - y i|) ≤
      ∑ i, |(W.potential i - G.potential i) * y i| := by
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        f i + (G.potential i - W.potential i) * y i := by
    intro i
    rw [hsameL i]
    linarith [hy i]
  have hsource :=
    finiteWeightedGraphP123Schrodinger_resolvent_source_l1_stability
      G c μ hμ hcoercive x y f
      (fun i => f i + (G.potential i - W.potential i) * y i)
      hx hyG
  have hsource_eq (i : Fin n) :
      f i - (f i + (G.potential i - W.potential i) * y i) =
        (W.potential i - G.potential i) * y i := by
    ring
  simpa only [hsource_eq] using hsource


/-- Joint L¹ stability of the finite weighted-graph Schrödinger
resolvent under simultaneous changes of source and on-site
potential. With unchanged edge couplings, the solution difference
is controlled by the L¹ norm of the combined forcing perturbation:
the source difference plus the potential difference multiplied
pointwise by the second solution.

**Assumptions:** finite vertex type `Fin n`; two symmetric,
nonnegative weighted graphs with identical edge-coupling arrays;
a common real shift c; a coercivity margin `0 < μ` and
`μ ≤ c + G.potential i` at every vertex for the reference graph;
and two candidate fields satisfying the displayed equations for
possibly different sources f and g. No connectedness or positive
lower bound on individual edge weights is required. The result is
conditional on the supplied candidate solutions and asserts no
existence theorem. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_joint_l1_stability
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    μ * (∑ i, |x i - y i|) ≤
      ∑ i, |(f i - g i) +
        (W.potential i - G.potential i) * y i| := by
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        g i + (G.potential i - W.potential i) * y i := by
    intro i
    rw [hsameL i]
    linarith [hy i]
  have hbound :=
    finiteWeightedGraphP123Schrodinger_resolvent_source_l1_stability
      G c μ hμ hcoercive x y f
      (fun i => g i + (G.potential i - W.potential i) * y i)
      hx hyG
  have hsource_eq (i : Fin n) :
      f i - (g i + (G.potential i - W.potential i) * y i) =
        (f i - g i) + (W.potential i - G.potential i) * y i := by
    ring
  simpa only [hsource_eq] using hbound

/-- Joint L² stability of the finite weighted-graph Schrödinger
resolvent under simultaneous changes of source and on-site potential.
With unchanged edge couplings, the squared L² solution difference,
weighted by the squared coercivity margin, is bounded by the squared
L² norm of the combined source/potential residual.

**Assumptions:** finite vertex type `Fin n`; two symmetric,
nonnegative weighted graphs with identical edge-coupling arrays;
a common real shift c; μ > 0 and
`μ ≤ c + G.potential i` for the reference graph; two candidate
fields satisfying their respective coordinatewise resolvent
equations. No connectedness or positive lower bound on individual
edge weights is required. Candidate solutions are supplied
conditionally; no existence claim is made. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_joint_l2_stability
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    μ ^ 2 * (∑ i, (x i - y i) ^ 2) ≤
      ∑ i, ((f i - g i) +
        (W.potential i - G.potential i) * y i) ^ 2 := by
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        g i + (G.potential i - W.potential i) * y i := by
    intro i
    rw [hsameL i]
    linarith [hy i]
  have hsource_eq (i : Fin n) :
      f i - (g i + (G.potential i - W.potential i) * y i) =
        (f i - g i) + (W.potential i - G.potential i) * y i := by
    ring
  have hdiff :=
    finiteWeightedGraphP123Schrodinger_resolvent_l2_difference_bound
      G c μ hμ hcoercive x y f
      (fun i => g i + (G.potential i - W.potential i) * y i)
      hx hyG
  simpa only [hsource_eq] using hdiff


theorem finiteWeightedGraphP123Schrodinger_resolvent_joint_linf_stability
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c μ M : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (f g x y : Fin n → ℝ)
    (hresidual : ∀ i,
      |(f i - g i) + (W.potential i - G.potential i) * y i| ≤ M)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    ∀ i, |x i - y i| ≤ M / μ := by
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        g i + (G.potential i - W.potential i) * y i := by
    intro i
    rw [hsameL i]
    linarith [hy i]
  have hsource : ∀ i,
      |f i - (g i + (G.potential i - W.potential i) * y i)| ≤ M := by
    intro i
    have heq :
        f i - (g i + (G.potential i - W.potential i) * y i) =
          (f i - g i) + (W.potential i - G.potential i) * y i := by
      ring
    rw [heq]
    exact hresidual i
  exact finiteWeightedGraphP123Schrodinger_resolvent_source_linf_stability
    G c μ M hμ hcoercive x y f
    (fun i => g i + (G.potential i - W.potential i) * y i)
    hsource hx hyG


/-- Joint L-infinity stability of finite weighted-graph
Schrödinger resolvents under simultaneous source, potential, and
edge-coupling perturbations. Unlike the preceding joint stability
bound, the two graphs need not have identical edge weights: the
residual explicitly includes the Laplacian difference applied to
the reference solution.

**Assumptions:** a finite vertex type; two symmetric nonnegative
weighted graphs on that type; a real shift c and a uniform diagonal
coercivity bound μ > 0 for the first graph; two candidate solutions
of their respective coordinatewise resolvent equations; and a
pointwise bound M on the complete residual consisting of the source
difference, the on-site potential difference, and the edge-Laplacian
difference acting on the second solution. No equality of edge
weights, connectedness, or positive lower edge-weight bound is
required. The conclusion is conditional on the supplied solutions. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_joint_edge_linf_stability
    {n : ℕ} (G W : FiniteWeightedGraphP123 n)
    (c μ M : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (f g x y : Fin n → ℝ)
    (hresidual : ∀ i,
      |(f i - g i) +
        (W.potential i - G.potential i) * y i +
        (finiteWeightedGraphP123LaplacianAction W y i -
          finiteWeightedGraphP123LaplacianAction G y i)| ≤ M)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    ∀ i, |x i - y i| ≤ M / μ := by
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        g i +
          (G.potential i - W.potential i) * y i +
          (finiteWeightedGraphP123LaplacianAction G y i -
            finiteWeightedGraphP123LaplacianAction W y i) := by
    intro i
    linarith [hy i]
  have hsource : ∀ i,
      |f i -
        (g i +
          (G.potential i - W.potential i) * y i +
          (finiteWeightedGraphP123LaplacianAction G y i -
            finiteWeightedGraphP123LaplacianAction W y i))| ≤ M := by
    intro i
    have heq :
        f i -
          (g i +
            (G.potential i - W.potential i) * y i +
            (finiteWeightedGraphP123LaplacianAction G y i -
              finiteWeightedGraphP123LaplacianAction W y i)) =
          (f i - g i) +
            (W.potential i - G.potential i) * y i +
            (finiteWeightedGraphP123LaplacianAction W y i -
              finiteWeightedGraphP123LaplacianAction G y i) := by
      ring
    rw [heq]
    exact hresidual i
  exact finiteWeightedGraphP123Schrodinger_resolvent_source_linf_stability
    G c μ M hμ hcoercive x y f
    (fun i =>
      g i +
        (G.potential i - W.potential i) * y i +
        (finiteWeightedGraphP123LaplacianAction G y i -
          finiteWeightedGraphP123LaplacianAction W y i))
    hsource hx hyG


/-- Quantitative coercivity of the finite weighted-graph
Schrödinger resolvent in the Euclidean squared norm. If the shifted
on-site coefficient is bounded below by μ > 0 at every vertex, then
the source-solution pairing dominates μ times the squared norm of
the solution. The weighted edge-difference energy supplies an
additional nonnegative contribution.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph; real shift c and μ with μ > 0;
the pointwise bound `μ ≤ c + G.potential i`; and real fields x,f
satisfying the coordinatewise resolvent equation. No connectedness,
source sign, or positive lower bound on individual edge weights is
required. The result is conditional on the supplied solution. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_coercive_energy_lower_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    μ * (∑ i, (x i) ^ 2) ≤ ∑ i, f i * x i := by
  have hpotential :
      μ * (∑ i, (x i) ^ 2) ≤
        ∑ i, (c + G.potential i) * (x i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (hcoercive i) (sq_nonneg (x i))
  have hedge :
      0 ≤ (1 / 2 : ℝ) *
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  rw [finiteWeightedGraphP123Schrodinger_resolvent_energy_identity
    G c x f hsolve]
  exact le_trans hpotential (le_add_of_nonneg_right hedge)



/-- Exact defect decomposition for the coercive energy bound of the
finite weighted-graph Schrödinger resolvent. The excess of the
source-solution pairing over μ times the squared Euclidean norm is
the sum of the pointwise diagonal-coercivity defect and the graph
Dirichlet energy.

**Assumptions:** finite vertex type Fin n; the existing symmetric,
nonnegative weighted graph; real shift c and μ; and real fields x,f
satisfying the coordinatewise resolvent equation. No positivity
assumption on μ or on the shifted diagonal is needed for the identity,
and no connectedness or positive lower bound on edge weights is
required. The result is conditional on the supplied solution. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_coercivity_defect_identity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ) (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, f i * x i) - μ * (∑ i, (x i) ^ 2) =
      (∑ i, (c + G.potential i - μ) * (x i) ^ 2) +
        (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
  have hdiag :
      (∑ i, (c + G.potential i) * (x i) ^ 2) -
          μ * (∑ i, (x i) ^ 2) =
        ∑ i, (c + G.potential i - μ) * (x i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    (∑ i, f i * x i) - μ * (∑ i, (x i) ^ 2) =
        ((∑ i, (c + G.potential i) * (x i) ^ 2) -
          μ * (∑ i, (x i) ^ 2)) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
      rw [finiteWeightedGraphP123Schrodinger_resolvent_energy_identity
        G c x f hsolve]
      ring
    _ = _ := by rw [hdiag]


/-- Equality characterization for the coercive energy lower bound
of the finite weighted-graph Schrödinger resolvent. Equality holds
exactly when both the pointwise diagonal-coercivity defect and every
weighted edge-difference contribution vanish.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph; real shift c and μ; the pointwise
coercivity bound `μ ≤ c + G.potential i`; and real fields x,f
satisfying the coordinatewise resolvent equation. No connectedness
or positive lower bound on edge weights is required. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_coercive_energy_equality_iff_vanishing_defects
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c μ : ℝ)
    (hcoercive : ∀ i : Fin n, μ ≤ c + G.potential i)
    (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, f i * x i) = μ * (∑ i, (x i) ^ 2) ↔
      (∀ i, (c + G.potential i - μ) * (x i) ^ 2 = 0) ∧
      (∀ i j, G.kappa i j * (x i - x j) ^ 2 = 0) := by
  have hdiag_nonneg (i : Fin n) :
      0 ≤ (c + G.potential i - μ) * (x i) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hcoercive i)) (sq_nonneg (x i))
  have hedge_inner_nonneg (i : Fin n) :
      0 ≤ ∑ j, G.kappa i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun j hj =>
      mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  have hedge_nonneg :
      0 ≤ ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i hi => hedge_inner_nonneg i
  have hdiag_sum_nonneg :
      0 ≤ ∑ i, (c + G.potential i - μ) * (x i) ^ 2 :=
    Finset.sum_nonneg fun i hi => hdiag_nonneg i
  have hid :=
    finiteWeightedGraphP123Schrodinger_resolvent_coercivity_defect_identity
      G c μ x f hsolve
  constructor
  · intro heq
    have hpair :
        (∑ i, f i * x i) - μ * (∑ i, (x i) ^ 2) = 0 := by
      rw [heq]
      ring
    rw [hid] at hpair
    have hdiag_zero :
        (∑ i, (c + G.potential i - μ) * (x i) ^ 2) = 0 := by
      have hhalf :
          0 ≤ (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 :=
        mul_nonneg (by norm_num) hedge_nonneg
      linarith
    have hedge_zero :
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) = 0 := by
      have hhalf_nonneg :
          0 ≤ (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 :=
        mul_nonneg (by norm_num) hedge_nonneg
      linarith
    have hdiag_each :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => hdiag_nonneg i)).mp hdiag_zero
    have hedge_outer :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => hedge_inner_nonneg i)).mp hedge_zero
    constructor
    · intro i
      exact hdiag_each i (Finset.mem_univ i)
    · intro i j
      have hinner := hedge_outer i (Finset.mem_univ i)
      have hterms :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj =>
            mul_nonneg (G.kappa_nonneg i j)
              (sq_nonneg (x i - x j)))).mp hinner
      exact hterms j (Finset.mem_univ j)
  · rintro ⟨hdiag_each, hedge_each⟩
    have hdiag_zero :
        (∑ i, (c + G.potential i - μ) * (x i) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact hdiag_each i
    have hedge_zero :
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      exact hedge_each i j
    have hpair := hid
    rw [hdiag_zero, hedge_zero] at hpair
    linarith

/-- A quantitative Poincare inequality for a complete finite weighted
graph. If every off-diagonal coupling is bounded below by a common
constant `c > 0`, then the graph Laplacian has spectral gap at
least `n * c` on the mean-zero subspace:
`c * n * Σᵢ xᵢ² ≤ Σᵢ xᵢ (Lx)ᵢ`.

**Assumptions:** finite vertex type `Fin n`, symmetric nonnegative
graph weights from `G`, a uniform strictly positive lower bound on
every off-diagonal coupling, and zero mean of `x`. No potential term
or continuum limit is involved. The uniform lower-bound premise is
deliberately stronger than connectedness and is appropriate to this
complete-graph estimate. -/
theorem finiteWeightedGraphP123Laplacian_complete_spectral_gap
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hc : 0 < c)
    (hκ : ∀ i j : Fin n, i ≠ j → c ≤ G.kappa i j)
    (x : Fin n → ℝ) (hmean : ∑ i, x i = 0) :
    0 < c ∧
      c * (n : ℝ) * (∑ i, (x i) ^ 2) ≤
        ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i := by
  constructor
  · exact hc
  ·
    classical
    rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
    have hterm (i j : Fin n) :
        c * (x i - x j) ^ 2 ≤
          G.kappa i j * (x i - x j) ^ 2 := by
      by_cases hij : i = j
      · subst j
        simp
      · exact mul_le_mul_of_nonneg_right (hκ i j hij)
          (sq_nonneg (x i - x j))
    have hedge :
        c * (∑ i, ∑ j, (x i - x j) ^ 2) ≤
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
      calc
        c * (∑ i, ∑ j, (x i - x j) ^ 2) =
            ∑ i, ∑ j, c * (x i - x j) ^ 2 := by
              simp [Finset.mul_sum]
        _ ≤ ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
              apply Finset.sum_le_sum
              intro i hi
              apply Finset.sum_le_sum
              intro j hj
              exact hterm i j
    have hpair :
        (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
          2 * (n : ℝ) * (∑ i : Fin n, (x i) ^ 2) := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, (x i) ^ 2) =
          (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
        have hinner : ∀ i : Fin n, (∑ j : Fin n, (x i) ^ 2) =
            (n : ℝ) * (x i) ^ 2 := by
          intro i
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.sum_congr rfl (fun i _ => hinner i),
          ← Finset.mul_sum]
      have h2 : (∑ i : Fin n, ∑ j : Fin n, (x j) ^ 2) =
          (n : ℝ) * ∑ j : Fin n, (x j) ^ 2 := by
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin n, (∑ i : Fin n, (x j) ^ 2) =
            (n : ℝ) * (x j) ^ 2 := by
          intro j
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.sum_congr rfl (fun j _ => hinner j),
          ← Finset.mul_sum]
      have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * x i * x j) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [← Finset.mul_sum, hmean, mul_zero]
      calc
        (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
            (∑ i : Fin n, ∑ j : Fin n, (x i) ^ 2) -
              (∑ i : Fin n, ∑ j : Fin n, 2 * x i * x j) +
              (∑ i : Fin n, ∑ j : Fin n, (x j) ^ 2) := by
                have hinner : ∀ i : Fin n,
                    (∑ j : Fin n, (x i - x j) ^ 2) =
                      (∑ j : Fin n, (x i) ^ 2) -
                        (∑ j : Fin n, 2 * x i * x j) +
                        (∑ j : Fin n, (x j) ^ 2) := by
                  intro i
                  rw [← Finset.sum_sub_distrib,
                    ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
                rw [Finset.sum_congr rfl (fun i _ => hinner i),
                  Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 2 * (n : ℝ) * (∑ i : Fin n, (x i) ^ 2) := by
              rw [h1, h2, h3]
              ring
    calc
      c * (n : ℝ) * (∑ i, (x i) ^ 2) =
          (1 / 2 : ℝ) *
            (c * (∑ i, ∑ j, (x i - x j) ^ 2)) := by
              rw [hpair]
              ring
      _ ≤ (1 / 2 : ℝ) *
          (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hedge (by norm_num)

/-- Joint shift-and-potential resolvent pairing identity for finite
weighted-graph Schrödinger operators. When the two equations use the
same edge couplings but different scalar shifts and on-site
potentials, the difference of their source-solution pairings is the
sum of both perturbations weighted by the product of the solutions.

**Assumptions:** a finite vertex type; two weighted graphs with
identical edge coefficients; arbitrary real shifts and potentials;
and arbitrary candidate solutions satisfying the two displayed
resolvent equations. No positivity, connectedness, coercivity,
invertibility, or existence assumption is needed beyond those
solutions. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_two_potential_shift_pairing
    {n : ℕ} (G W : FiniteWeightedGraphP123 n) (c d : ℝ)
    (hweights : ∀ i j : Fin n, G.kappa i j = W.kappa i j)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      d * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    (∑ i, y i * f i) =
      (∑ i, x i * g i) +
        ∑ i, ((c - d) + (G.potential i - W.potential i)) * x i * y i := by
  have hsameL (i : Fin n) :
      finiteWeightedGraphP123LaplacianAction G y i =
        finiteWeightedGraphP123LaplacianAction W y i := by
    simp only [finiteWeightedGraphP123LaplacianAction]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hweights i j]
  have hyG : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) =
        g i + ((c - d) +
          (G.potential i - W.potential i)) * y i := by
    intro i
    rw [hsameL i]
    linarith [hy i]
  have hrec :=
    finiteWeightedGraphP123Schrodinger_resolvent_reciprocity
      G c f
      (fun i => g i + ((c - d) +
        (G.potential i - W.potential i)) * y i)
      x y hx hyG
  calc
    (∑ i, y i * f i) =
        ∑ i, x i * (g i + ((c - d) +
          (G.potential i - W.potential i)) * y i) := hrec
    _ = ∑ i, (x i * g i +
          x i * (((c - d) +
            (G.potential i - W.potential i)) * y i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, x i * g i) +
          ∑ i, ((c - d) +
            (G.potential i - W.potential i)) * x i * y i := by
      rw [Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring


/-- Exact excess-energy decomposition for the complete-graph spectral
gap estimate. After subtracting the universal lower bound
`c * n * ‖x‖²`, the remaining energy is precisely the sum of
the edge differences weighted by the excess coupling above `c`.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
weighted graph; an arbitrary real comparison level `c`; and a
mean-zero real field. No sign or lower-bound condition on `c` or the
edge couplings is required for this exact algebraic identity. -/
theorem finiteWeightedGraphP123Laplacian_complete_spectral_gap_defect_identity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (x : Fin n → ℝ) (hmean : ∑ i, x i = 0) :
    (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) -
        c * (n : ℝ) * (∑ i, (x i) ^ 2) =
      (1 / 2 : ℝ) *
        ∑ i, ∑ j, (G.kappa i j - c) * (x i - x j) ^ 2 := by
  have hpair :
      (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
        2 * (n : ℝ) * (∑ i : Fin n, (x i) ^ 2) := by
    have h1 :
        (∑ i : Fin n, ∑ j : Fin n, (x i) ^ 2) =
          (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, (x i) ^ 2) = (n : ℝ) * (x i) ^ 2 := by
        intro i
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun i _ => hinner i), ← Finset.mul_sum]
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, (x j) ^ 2) =
          (n : ℝ) * ∑ j : Fin n, (x j) ^ 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin n,
          (∑ i : Fin n, (x j) ^ 2) = (n : ℝ) * (x j) ^ 2 := by
        intro j
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum]
    have hcross :
        (∑ i : Fin n, ∑ j : Fin n, 2 * x i * x j) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [← Finset.mul_sum, hmean, mul_zero]
    calc
      (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, (x i) ^ 2) -
            (∑ i : Fin n, ∑ j : Fin n, 2 * x i * x j) +
            (∑ i : Fin n, ∑ j : Fin n, (x j) ^ 2) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 2 * (n : ℝ) * (∑ i : Fin n, (x i) ^ 2) := by
        rw [h1, h2, hcross]
        ring
  have hsum :
      (∑ i, ∑ j, (G.kappa i j - c) * (x i - x j) ^ 2) =
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) -
          c * (∑ i, ∑ j, (x i - x j) ^ 2) := by
    calc
      (∑ i, ∑ j, (G.kappa i j - c) * (x i - x j) ^ 2) =
          ∑ i, ∑ j,
            (G.kappa i j * (x i - x j) ^ 2 -
              c * (x i - x j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ i,
          ((∑ j, G.kappa i j * (x i - x j) ^ 2) -
            ∑ j, c * (x i - x j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) -
          ∑ i, ∑ j, c * (x i - x j) ^ 2 := by
        rw [Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) -
          c * (∑ i, ∑ j, (x i - x j) ^ 2) := by
        congr 1
        simp [Finset.mul_sum]
  calc
    (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) -
        c * (n : ℝ) * (∑ i, (x i) ^ 2) =
      (1 / 2 : ℝ) *
          (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) -
        c * (n : ℝ) * (∑ i, (x i) ^ 2) := by
          rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
    _ = (1 / 2 : ℝ) *
          ((∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) -
            c * (∑ i, ∑ j, (x i - x j) ^ 2)) := by
          rw [hpair]
          ring
    _ = (1 / 2 : ℝ) *
        ∑ i, ∑ j, (G.kappa i j - c) * (x i - x j) ^ 2 := by
          rw [← hsum]



/-- Edgewise exact defect decomposition for the finite weighted-graph
Dirichlet energy. Unlike the scalar-threshold spectral-gap identity,
the comparison level may vary independently on every ordered edge.
No mean-zero condition or symmetry assumption on the comparison
field is needed; symmetry of the graph couplings is already part of
the graph structure.

**Assumptions:** a finite vertex type `Fin n`, a
`FiniteWeightedGraphP123 n`, an arbitrary real edge-threshold
function `c`, and an arbitrary real field `x`. -/
theorem finiteWeightedGraphP123Laplacian_edgewise_defect_identity
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) -
        (1 / 2 : ℝ) * (∑ i, ∑ j, c i j * (x i - x j) ^ 2) =
      (1 / 2 : ℝ) *
        ∑ i, ∑ j, (G.kappa i j - c i j) * (x i - x j) ^ 2 := by
  classical
  have hsum :
      (∑ i, ∑ j,
        (G.kappa i j - c i j) * (x i - x j) ^ 2) =
        (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) -
          ∑ i, ∑ j, c i j * (x i - x j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    (∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i) -
        (1 / 2 : ℝ) * (∑ i, ∑ j, c i j * (x i - x j) ^ 2) =
      (1 / 2 : ℝ) *
        ((∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) -
          ∑ i, ∑ j, c i j * (x i - x j) ^ 2) := by
            rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
            ring
    _ = (1 / 2 : ℝ) *
        ∑ i, ∑ j, (G.kappa i j - c i j) * (x i - x j) ^ 2 := by
          rw [← hsum]


/-- Edge-dependent Dirichlet-energy comparison for a finite weighted
graph. A nonnegative threshold may vary independently from edge to
edge; if every graph coupling dominates its corresponding threshold,
the graph energy dominates the threshold-weighted edge energy.

**Assumptions:** a finite vertex type `Fin n`, a
`FiniteWeightedGraphP123 n`, a nonnegative real threshold
`c : Fin n → Fin n → ℝ`, and pointwise domination
`c i j ≤ G.kappa i j`. No mean-zero, connectedness, or
strict-positivity assumption is required. -/
theorem finiteWeightedGraphP123Laplacian_edgewise_energy_comparison
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hc : ∀ i j, 0 ≤ c i j)
    (hdom : ∀ i j, c i j ≤ G.kappa i j) :
    0 ≤ (1 / 2 : ℝ) * (∑ i, ∑ j, c i j * (x i - x j) ^ 2) ∧
      (1 / 2 : ℝ) * (∑ i, ∑ j, c i j * (x i - x j) ^ 2) ≤
        ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i := by
  constructor
  · apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (hc i j) (sq_nonneg (x i - x j))
  · have hdefect :
        0 ≤ (1 / 2 : ℝ) *
          ∑ i, ∑ j, (G.kappa i j - c i j) * (x i - x j) ^ 2 := by
      apply mul_nonneg
      · norm_num
      · apply Finset.sum_nonneg
        intro i hi
        apply Finset.sum_nonneg
        intro j hj
        exact mul_nonneg (sub_nonneg.mpr (hdom i j))
          (sq_nonneg (x i - x j))
    have hidentity :=
      finiteWeightedGraphP123Laplacian_edgewise_defect_identity G c x
    apply (sub_nonneg).mp
    rw [hidentity]
    exact hdefect


/-- Equality characterization for the edge-dependent Dirichlet-energy
comparison. The threshold-weighted energy reaches the full graph
energy exactly when every edge contribution from the excess coupling
vanishes.

**Assumptions:** a finite vertex type `Fin n`, a finite symmetric
weighted graph `G), an arbitrary real threshold profile
`c : Fin n → Fin n → ℝ), an arbitrary real field `x), and the
pointwise domination `c i j ≤ G.kappa i j`. No strict positivity,
connectedness, mean-zero, or threshold symmetry is required. -/
theorem finiteWeightedGraphP123Laplacian_edgewise_energy_equality_iff_vanishing_defects
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hdom : ∀ i j, c i j ≤ G.kappa i j) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, c i j * (x i - x j) ^ 2) =
        ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i ↔
      ∀ i j, (G.kappa i j - c i j) * (x i - x j) ^ 2 = 0 := by
  have hterm_nonneg (i j : Fin n) :
      0 ≤ (G.kappa i j - c i j) * (x i - x j) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hdom i j)) (sq_nonneg (x i - x j))
  have hinner_nonneg (i : Fin n) :
      0 ≤ ∑ j, (G.kappa i j - c i j) * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun j hj => hterm_nonneg i j
  have htotal_nonneg :
      0 ≤ ∑ i, ∑ j, (G.kappa i j - c i j) * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i hi => hinner_nonneg i
  have hidentity :=
    finiteWeightedGraphP123Laplacian_edgewise_defect_identity G c x
  constructor
  · intro heq
    have hidentity' := hidentity
    rw [heq] at hidentity'
    have hzero :
        (∑ i, ∑ j,
          (G.kappa i j - c i j) * (x i - x j) ^ 2) = 0 := by
      linarith
    have houter :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => hinner_nonneg i)).mp hzero
    intro i j
    have hinner :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => hterm_nonneg i j)).mp
          (houter i (Finset.mem_univ i))
    exact hinner j (Finset.mem_univ j)
  · intro heach
    have hzero :
        (∑ i, ∑ j,
          (G.kappa i j - c i j) * (x i - x j) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      exact heach i j
    have hidentity' := hidentity
    rw [hzero] at hidentity'
    linarith


/-- Exact support characterization for a finite weighted-graph
Schrödinger resolvent. A solution is strictly positive at a vertex
exactly when the nonnegative source is strictly positive somewhere in
the same positive-coupling component. Thus the positive support of
the resolvent solution is precisely the union of the positive-edge
components meeting the positive support of the source.

**Assumptions:** a finite vertex type; the existing symmetric
nonnegative weighted graph and real on-site potential; strictly
positive total diagonal coefficient at every vertex; a pointwise
nonnegative source; and a candidate solution of the displayed
coordinatewise resolvent equation. No global connectedness, uniform
positive edge-weight bound, or existence/invertibility premise is
added. This is an exact finite-graph support statement, not a
continuum Schrödinger claim. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_positive_support_iff_source_component
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    ∀ i, 0 < x i ↔
      ∃ j, 0 < f j ∧ FiniteWeightedGraphP123PositiveConnected G i j := by
  classical
  intro i
  constructor
  · intro hxi
    let component := Finset.univ.filter
      fun j : Fin n => FiniteWeightedGraphP123PositiveConnected G i j
    have hcomponent_nonempty : component.Nonempty := by
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      exact FiniteWeightedGraphP123PositiveConnected.refl i
    obtain ⟨k, hk, hmax⟩ :=
      component.exists_max_image (fun j => x j) hcomponent_nonempty
    have hik : FiniteWeightedGraphP123PositiveConnected G i k :=
      (Finset.mem_filter.mp hk).2
    have hxk : 0 < x k := by
      have hmemi : i ∈ component :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, FiniteWeightedGraphP123PositiveConnected.refl i⟩
      exact lt_of_lt_of_le hxi (hmax i hmemi)
    have hlap_nonneg :
        0 ≤ finiteWeightedGraphP123LaplacianAction G x k := by
      unfold finiteWeightedGraphP123LaplacianAction
      apply Finset.sum_nonneg
      intro j hj
      by_cases hedge : 0 < G.kappa k j
      · have hcomponent_j :
            FiniteWeightedGraphP123PositiveConnected G i j :=
          FiniteWeightedGraphP123PositiveConnected.trans hik
            (FiniteWeightedGraphP123PositiveConnected.edge hedge)
        have hmemj : j ∈ component :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcomponent_j⟩
        exact mul_nonneg (G.kappa_nonneg k j)
          (sub_nonneg.mpr (hmax j hmemj))
      · have hkzero : G.kappa k j = 0 :=
          le_antisymm (le_of_not_gt hedge) (G.kappa_nonneg k j)
        simp [hkzero]
    have hdiag_term : 0 < (c + G.potential k) * x k :=
      mul_pos (hdiag k) hxk
    have hsolve' :
        (c + G.potential k) * x k +
          finiteWeightedGraphP123LaplacianAction G x k = f k := by
      calc
        (c + G.potential k) * x k +
            finiteWeightedGraphP123LaplacianAction G x k =
          c * x k +
            (G.potential k * x k +
              finiteWeightedGraphP123LaplacianAction G x k) := by ring
        _ = f k := hsolve k
    have hfk : 0 < f k := by
      linarith
    exact ⟨k, hfk, hik⟩
  · intro hsource
    exact
      finiteWeightedGraphP123Schrodinger_resolvent_pos_on_positive_component
        G c hdiag x f hf hsolve i hsource


/-- Two-graph Green pairing identity for finite weighted-graph
Schrödinger resolvents. The two operators may differ simultaneously
in their scalar shifts, on-site potentials, and symmetric edge
couplings. The source-pairing discrepancy is exactly the sum of the
diagonal perturbation weighted by x*y and the edge perturbation
weighted by the product of endpoint differences.

**Assumptions:** a finite vertex type; two finite symmetric
nonnegative weighted graphs; arbitrary real shifts, potentials,
sources, and candidate solutions; and the two displayed
coordinatewise resolvent equations. No equality of edge weights,
positivity of the solutions or sources, connectedness, coercivity,
or invertibility assumption is required. This is an exact
finite-dimensional identity. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_two_graph_pairing
    {n : ℕ} (G W : FiniteWeightedGraphP123 n) (c d : ℝ)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      d * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    (∑ i, y i * f i) =
      (∑ i, x i * g i) +
        (∑ i, ((c - d) +
          (G.potential i - W.potential i)) * x i * y i) +
        (1 / 2 : ℝ) *
          (∑ i, ∑ j,
            (G.kappa i j - W.kappa i j) *
              (x i - x j) * (y i - y j)) := by
  have hdiag :
      (∑ i, y i * (c * x i + G.potential i * x i)) =
        (∑ i, x i * (d * y i + W.potential i * y i)) +
          ∑ i, ((c - d) +
            (G.potential i - W.potential i)) * x i * y i := by
    calc
      (∑ i, y i * (c * x i + G.potential i * x i)) =
          ∑ i, (x i * (d * y i + W.potential i * y i) +
            ((c - d) + (G.potential i - W.potential i)) *
              x i * y i) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
      _ = (∑ i, x i * (d * y i + W.potential i * y i)) +
            ∑ i, ((c - d) +
              (G.potential i - W.potential i)) * x i * y i := by
                rw [Finset.sum_add_distrib]
  have hL :
      (∑ i, y i *
        finiteWeightedGraphP123LaplacianAction G x i) =
        (∑ i, x i *
          finiteWeightedGraphP123LaplacianAction W y i) +
          (1 / 2 : ℝ) *
            (∑ i, ∑ j,
              (G.kappa i j - W.kappa i j) *
                (x i - x j) * (y i - y j)) := by
    rw [finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy
      G y x,
      finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy
      W x y]
    calc
      (1 / 2 : ℝ) *
          (∑ i, ∑ j,
            G.kappa i j * (y i - y j) * (x i - x j)) =
        (1 / 2 : ℝ) *
          ((∑ i, ∑ j,
              W.kappa i j * (x i - x j) * (y i - y j)) +
            ∑ i, ∑ j,
              (G.kappa i j - W.kappa i j) *
                (x i - x j) * (y i - y j)) := by
                  congr 1
                  congr 1
                  calc
                    (∑ i, ∑ j,
                        G.kappa i j * (y i - y j) * (x i - x j)) =
                      ∑ i, ∑ j,
                        (W.kappa i j * (x i - x j) * (y i - y j) +
                          (G.kappa i j - W.kappa i j) *
                            (x i - x j) * (y i - y j)) := by
                              apply Finset.sum_congr rfl
                              intro i hi
                              apply Finset.sum_congr rfl
                              intro j hj
                              ring
                    _ = (∑ i, ∑ j,
                          W.kappa i j * (x i - x j) * (y i - y j)) +
                          ∑ i, ∑ j,
                            (G.kappa i j - W.kappa i j) *
                              (x i - x j) * (y i - y j) := by
                                simp_rw [Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) *
            (∑ i, ∑ j,
              W.kappa i j * (x i - x j) * (y i - y j)) +
          (1 / 2 : ℝ) *
            (∑ i, ∑ j,
              (G.kappa i j - W.kappa i j) *
                (x i - x j) * (y i - y j)) := by
                  rw [mul_add]

  have hleft :
      (∑ i, y i *
        (c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i))) =
        (∑ i, y i * (c * x i + G.potential i * x i)) +
          ∑ i, y i *
            finiteWeightedGraphP123LaplacianAction G x i := by
    calc
      (∑ i, y i *
          (c * x i +
            (G.potential i * x i +
              finiteWeightedGraphP123LaplacianAction G x i))) =
        ∑ i, (y i * (c * x i + G.potential i * x i) +
          y i * finiteWeightedGraphP123LaplacianAction G x i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, y i * (c * x i + G.potential i * x i)) +
          ∑ i, y i *
            finiteWeightedGraphP123LaplacianAction G x i := by
              rw [Finset.sum_add_distrib]
  have hright :
      (∑ i, x i *
        (d * y i +
          (W.potential i * y i +
            finiteWeightedGraphP123LaplacianAction W y i))) =
        (∑ i, x i * (d * y i + W.potential i * y i)) +
          ∑ i, x i *
            finiteWeightedGraphP123LaplacianAction W y i := by
    calc
      (∑ i, x i *
          (d * y i +
            (W.potential i * y i +
              finiteWeightedGraphP123LaplacianAction W y i))) =
        ∑ i, (x i * (d * y i + W.potential i * y i) +
          x i * finiteWeightedGraphP123LaplacianAction W y i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, x i * (d * y i + W.potential i * y i)) +
          ∑ i, x i *
            finiteWeightedGraphP123LaplacianAction W y i := by
              rw [Finset.sum_add_distrib]
  have hoperator :
      (∑ i, y i *
        (c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i))) =
        (∑ i, x i *
          (d * y i +
            (W.potential i * y i +
              finiteWeightedGraphP123LaplacianAction W y i))) +
          (∑ i, ((c - d) +
            (G.potential i - W.potential i)) * x i * y i) +
          (1 / 2 : ℝ) *
            (∑ i, ∑ j,
              (G.kappa i j - W.kappa i j) *
                (x i - x j) * (y i - y j)) := by
    rw [hleft, hright, hdiag, hL]
    ring
  calc
    (∑ i, y i * f i) =
        ∑ i, y i *
          (c * x i +
            (G.potential i * x i +
              finiteWeightedGraphP123LaplacianAction G x i)) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [← hx i]
    _ =
        (∑ i, x i *
          (d * y i +
            (W.potential i * y i +
              finiteWeightedGraphP123LaplacianAction W y i))) +
          (∑ i, ((c - d) +
            (G.potential i - W.potential i)) * x i * y i) +
          (1 / 2 : ℝ) *
            (∑ i, ∑ j,
              (G.kappa i j - W.kappa i j) *
                (x i - x j) * (y i - y j)) := hoperator
    _ =
        (∑ i, x i * g i) +
          (∑ i, ((c - d) +
            (G.potential i - W.potential i)) * x i * y i) +
          (1 / 2 : ℝ) *
            (∑ i, ∑ j,
              (G.kappa i j - W.kappa i j) *
                (x i - x j) * (y i - y j)) := by
                  have hsum :
                      (∑ i, x i *
                        (d * y i +
                          (W.potential i * y i +
                            finiteWeightedGraphP123LaplacianAction W y i))) =
                        ∑ i, x i * g i :=
                    Finset.sum_congr rfl (fun i _ => by rw [hy i])
                  rw [hsum]


/-- Exact criterion for reciprocity between solutions of two
possibly different finite weighted-graph Schrödinger operators.
Cross-pairing symmetry holds precisely when the potential/shift
mismatch and the weighted-edge mismatch cancel in the associated
bilinear defect. Thus equality of the two operators is sufficient,
but not necessary: nonzero operator differences may still cancel on
the particular pair of solutions.

**Assumptions:** a common finite vertex type; two symmetric
nonnegative weighted graphs; arbitrary real shifts, sources, and
candidate solutions satisfying their respective coordinatewise
resolvent equations. No connectedness, invertibility, or equality of
the graph coefficients is assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_reciprocity_iff_operator_defect_cancellation
    {n : ℕ} (G W : FiniteWeightedGraphP123 n) (c d : ℝ)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      d * y i +
        (W.potential i * y i +
          finiteWeightedGraphP123LaplacianAction W y i) = g i) :
    (∑ i, y i * f i) = (∑ i, x i * g i) ↔
      (∑ i, ((c - d) +
        (G.potential i - W.potential i)) * x i * y i) +
        (1 / 2 : ℝ) *
          (∑ i, ∑ j,
            (G.kappa i j - W.kappa i j) *
              (x i - x j) * (y i - y j)) = 0 := by
  have hpair :=
    finiteWeightedGraphP123Schrodinger_resolvent_two_graph_pairing
      G W c d f g x y hx hy
  constructor
  · intro hrec
    rw [hpair] at hrec
    linarith
  · intro hdefect
    rw [hpair]
    linarith


/-- Green reciprocity for two finite weighted-graph Schrödinger
resolvents with the same operator. Pairing the solution of either
source equation against the other source gives the same scalar.

**Assumptions:** a finite vertex type, one symmetric nonnegative
weighted graph, one real shift, arbitrary real source fields, and
candidate real solutions satisfying the two displayed coordinatewise
resolvent equations. No positivity, connectedness, or invertibility
assumption is required; the statement applies to any such solutions. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_green_reciprocity
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (f g x y : Fin n → ℝ)
    (hx : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i)
    (hy : ∀ i,
      c * y i +
        (G.potential i * y i +
          finiteWeightedGraphP123LaplacianAction G y i) = g i) :
    (∑ i, y i * f i) = ∑ i, x i * g i := by
  have hpair :=
    finiteWeightedGraphP123Schrodinger_resolvent_two_graph_pairing
      G G c c f g x y hx hy
  simpa using hpair


/-- A finite weighted-graph Schrödinger resolvent with strictly
positive shifted on-site coefficient has trivial homogeneous kernel.

**Assumptions:** a finite vertex type, the existing symmetric
nonnegative weighted graph, a real shift (c), and
(0 < c + V_i) at every vertex. The field is a real-valued solution
of the homogeneous coordinatewise resolvent equation. No graph
connectedness or strict positivity of individual edge weights is
required. This is the finite-dimensional coercivity/injectivity
statement for the shifted graph Schrödinger operator. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_kernel_trivial
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = 0) :
    x = 0 := by
  classical
  have hsum :
      (∑ i, x i *
        (c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hsolve i]
    simp
  have hsplit :
      (∑ i, x i *
        (c * x i +
          (G.potential i * x i +
            finiteWeightedGraphP123LaplacianAction G x i))) =
        (∑ i, (c + G.potential i) * (x i) ^ 2) +
          ∑ i, x i *
            finiteWeightedGraphP123LaplacianAction G x i := by
    calc
      (∑ i, x i *
          (c * x i +
            (G.potential i * x i +
              finiteWeightedGraphP123LaplacianAction G x i))) =
          ∑ i, ((c + G.potential i) * (x i) ^ 2 +
            x i * finiteWeightedGraphP123LaplacianAction G x i) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, (c + G.potential i) * (x i) ^ 2) +
          ∑ i, x i *
            finiteWeightedGraphP123LaplacianAction G x i := by
              rw [Finset.sum_add_distrib]
  have henergy :=
    finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy G x
  have hedge_nonneg :
      0 ≤ (1 / 2 : ℝ) *
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  have hdiag_sum_zero :
      (∑ i, (c + G.potential i) * (x i) ^ 2) = 0 := by
    rw [hsplit, henergy] at hsum
    have hdiag_nonneg :
        0 ≤ ∑ i, (c + G.potential i) * (x i) ^ 2 := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (le_of_lt (hdiag i)) (sq_nonneg (x i))
    linarith
  have hterm_zero (i : Fin n) :
      (c + G.potential i) * (x i) ^ 2 = 0 := by
    have hterms_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (c + G.potential j) * (x j) ^ 2 := by
      intro j hj
      exact mul_nonneg (le_of_lt (hdiag j)) (sq_nonneg (x j))
    exact (Finset.sum_eq_zero_iff_of_nonneg hterms_nonneg).mp
      hdiag_sum_zero i (Finset.mem_univ i)
  funext i
  have hx2 : (x i) ^ 2 = 0 := by
    rcases mul_eq_zero.mp (hterm_zero i) with hcoef | hsq
    · linarith [hdiag i]
    · exact hsq
  simp only [Pi.zero_apply]
  exact pow_eq_zero hx2


/-- A finite weighted-graph Schrödinger resolvent solution satisfies
an a priori quadratic energy bound: a uniform lower bound on the
shifted on-site coefficient controls the squared Euclidean norm of the
solution by its source pairing. The nonnegative graph Dirichlet energy
provides the remaining coercive contribution.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real potential and shift, a
uniform real lower bound on the shifted on-site coefficients, and a
real solution of the coordinatewise inhomogeneous resolvent equation.
No connectedness or strict positivity of individual edge weights is
required; the lower bound itself need not be positive. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_solution_energy_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c δ : ℝ)
    (hdiag : ∀ i : Fin n, δ ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    δ * (∑ i, (x i) ^ 2) ≤ ∑ i, x i * f i := by
  have hdecomp :
      (∑ i, x i * f i) =
        (∑ i, (c + G.potential i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    calc
      (∑ i, x i * f i) =
          ∑ i, x i *
            (c * x i +
              (G.potential i * x i +
                finiteWeightedGraphP123LaplacianAction G x i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hsolve i]
      _ = ∑ i,
          ((c + G.potential i) * (x i) ^ 2 +
            x i * finiteWeightedGraphP123LaplacianAction G x i) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, (c + G.potential i) * (x i) ^ 2) +
          ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i :=
            Finset.sum_add_distrib
      _ = (∑ i, (c + G.potential i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
              rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
  have hdiag_bound :
      δ * (∑ i, (x i) ^ 2) ≤
        ∑ i, (c + G.potential i) * (x i) ^ 2 := by
    calc
      δ * (∑ i, (x i) ^ 2) =
          ∑ i, δ * (x i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i, (c + G.potential i) * (x i) ^ 2 :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg (x i)))
  have hedge_nonneg :
      0 ≤ (1 / 2 : ℝ) *
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  calc
    δ * (∑ i, (x i) ^ 2) ≤
        ∑ i, (c + G.potential i) * (x i) ^ 2 := hdiag_bound
    _ ≤ (∑ i, (c + G.potential i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 :=
      le_add_of_nonneg_right hedge_nonneg
    _ = ∑ i, x i * f i := hdecomp.symm


/-- Equality characterization for the finite weighted-graph
Schrödinger resolvent energy estimate. Equality in the lower-bound
estimate holds exactly when both nonnegative remainder terms vanish:
the excess of the shifted on-site quadratic form over its uniform
lower bound, and the graph Dirichlet energy.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real potential and shift, a
uniform lower bound on the shifted on-site coefficients, and a real
solution of the coordinatewise inhomogeneous resolvent equation.
No connectedness, strict edge positivity, or positivity of the lower
bound is assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_energy_bound_eq_iff_remainders_zero
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c δ : ℝ)
    (hdiag : ∀ i : Fin n, δ ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    δ * (∑ i, (x i) ^ 2) = ∑ i, x i * f i ↔
      (∑ i, (c + G.potential i - δ) * (x i) ^ 2) = 0 ∧
        (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 = 0 := by
  have hdecomp :
      (∑ i, x i * f i) =
        (∑ i, (c + G.potential i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    calc
      (∑ i, x i * f i) =
          ∑ i, x i *
            (c * x i +
              (G.potential i * x i +
                finiteWeightedGraphP123LaplacianAction G x i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hsolve i]
      _ = ∑ i,
          ((c + G.potential i) * (x i) ^ 2 +
            x i * finiteWeightedGraphP123LaplacianAction G x i) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, (c + G.potential i) * (x i) ^ 2) +
          ∑ i, x i * finiteWeightedGraphP123LaplacianAction G x i :=
            Finset.sum_add_distrib
      _ = (∑ i, (c + G.potential i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
              rw [finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy]
  have hdiag_split :
      (∑ i, (c + G.potential i) * (x i) ^ 2) =
        δ * (∑ i, (x i) ^ 2) +
          ∑ i, (c + G.potential i - δ) * (x i) ^ 2 := by
    calc
      (∑ i, (c + G.potential i) * (x i) ^ 2) =
          ∑ i, (δ * (x i) ^ 2 +
            (c + G.potential i - δ) * (x i) ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, δ * (x i) ^ 2) +
          ∑ i, (c + G.potential i - δ) * (x i) ^ 2 :=
            Finset.sum_add_distrib
      _ = δ * (∑ i, (x i) ^ 2) +
          ∑ i, (c + G.potential i - δ) * (x i) ^ 2 := by
            rw [Finset.mul_sum]
  have hgap :
      (∑ i, x i * f i) - δ * (∑ i, (x i) ^ 2) =
        (∑ i, (c + G.potential i - δ) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    rw [hdecomp, hdiag_split]
    ring
  have hdiag_nonneg :
      0 ≤ ∑ i, (c + G.potential i - δ) * (x i) ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (hdiag i)) (sq_nonneg (x i))
  have hedge_nonneg :
      0 ≤ (1 / 2 : ℝ) *
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  constructor
  · intro heq
    have hzero :
        (∑ i, (c + G.potential i - δ) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 = 0 := by
      rw [← hgap]
      linarith
    constructor <;> linarith
  · rintro ⟨hdiag_zero, hedge_zero⟩
    have hzero :
        (∑ i, x i * f i) - δ * (∑ i, (x i) ^ 2) = 0 := by
      rw [hgap, hdiag_zero, hedge_zero]
      ring
    linarith


/-- Pointwise saturation criterion for equality in the finite
weighted-graph Schrödinger resolvent energy estimate. Equality holds
exactly when the solution vanishes at every vertex whose shifted
on-site coefficient is strictly above the chosen lower bound, and is
constant across every edge of strictly positive weight.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real potential and shift, a
uniform lower bound on the shifted on-site coefficients, and a real
solution of the coordinatewise inhomogeneous resolvent equation.
No connectedness or strict positivity of all edge weights is assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_energy_bound_eq_iff_pointwise_saturation
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c δ : ℝ)
    (hdiag : ∀ i : Fin n, δ ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    δ * (∑ i, (x i) ^ 2) = ∑ i, x i * f i ↔
      (∀ i, c + G.potential i > δ → x i = 0) ∧
        (∀ i j, 0 < G.kappa i j → x i = x j) := by
  have hrem :=
    finiteWeightedGraphP123Schrodinger_resolvent_energy_bound_eq_iff_remainders_zero
      G c δ hdiag f x hsolve
  have hdiag_nonneg (i : Fin n) :
      0 ≤ (c + G.potential i - δ) * (x i) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hdiag i)) (sq_nonneg (x i))
  have hedge_nonneg (i j : Fin n) :
      0 ≤ G.kappa i j * (x i - x j) ^ 2 :=
    mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  constructor
  · intro heq
    obtain ⟨hdiag_zero, hedge_zero⟩ := hrem.mp heq
    have hdiag_term (i : Fin n) :
        (c + G.potential i - δ) * (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => hdiag_nonneg j)).mp hdiag_zero i (Finset.mem_univ i)
    have hrows (i : Fin n) :
        (∑ j, G.kappa i j * (x i - x j) ^ 2) = 0 := by
      have houter :
          (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) = 0 := by
        have : (1 / 2 : ℝ) *
            (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) = 0 := hedge_zero
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun k hk => Finset.sum_nonneg fun j hj => hedge_nonneg k j)).mp
          houter i (Finset.mem_univ i)
    have hedge_term (i j : Fin n) :
        G.kappa i j * (x i - x j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k hk => hedge_nonneg i k)).mp
          (hrows i) j (Finset.mem_univ j)
    constructor
    · intro i hstrict
      have hcoef : 0 < c + G.potential i - δ := by linarith
      have hx2 : (x i) ^ 2 = 0 := by
        rcases mul_eq_zero.mp (hdiag_term i) with hzero | hzero
        · linarith
        · exact hzero
      nlinarith
    · intro i j hedge
      have hdiff2 : (x i - x j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp (hedge_term i j) with hzero | hzero
        · linarith [G.kappa_nonneg i j]
        · exact hzero
      nlinarith
  · rintro ⟨hvertex, hedge⟩
    apply hrem.mpr
    constructor
    · apply Finset.sum_eq_zero
      intro i hi
      by_cases hstrict : c + G.potential i > δ
      · simp [hvertex i hstrict]
      · have hcoef : c + G.potential i - δ = 0 := by
          linarith [hdiag i]
        simp [hcoef]
    · have hsum :
          (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        apply Finset.sum_eq_zero
        intro j hj
        by_cases hedgepos : 0 < G.kappa i j
        · simp [hedge i j hedgepos]
        · have hweight : G.kappa i j = 0 :=
            le_antisymm (le_of_not_gt hedgepos) (G.kappa_nonneg i j)
          simp [hweight]
      have : (1 / 2 : ℝ) *
          (∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2) = 0 := by
        rw [hsum]
        ring
      exact this



/-- Strictness criterion for the finite weighted-graph Schrödinger
resolvent energy estimate. The source-solution pairing exceeds the
coercive baseline exactly when the solution activates either a vertex
whose shifted on-site coefficient is strictly above the baseline, or
an edge of positive weight across which the solution is nonconstant.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, a real shift and baseline, a pointwise
lower bound on every shifted on-site coefficient, and a real solution
of the coordinatewise inhomogeneous resolvent equation. No
connectedness or strict positivity of all edge weights is required. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_energy_bound_strict_iff_active_defect
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c δ : ℝ)
    (hdiag : ∀ i : Fin n, δ ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    δ * (∑ i, (x i) ^ 2) < ∑ i, x i * f i ↔
      (∃ i, c + G.potential i > δ ∧ x i ≠ 0) ∨
        (∃ i j, 0 < G.kappa i j ∧ x i ≠ x j) := by
  classical
  have hbound :=
    finiteWeightedGraphP123Schrodinger_resolvent_solution_energy_bound
      G c δ hdiag f x hsolve
  have hsat :=
    finiteWeightedGraphP123Schrodinger_resolvent_energy_bound_eq_iff_pointwise_saturation
      G c δ hdiag f x hsolve
  constructor
  · intro hstrict
    by_contra hinactive
    have hvertex : ∀ i, c + G.potential i > δ → x i = 0 := by
      intro i hi
      by_contra hxi
      exact hinactive (Or.inl ⟨i, hi, hxi⟩)
    have hedge : ∀ i j, 0 < G.kappa i j → x i = x j := by
      intro i j hij
      by_contra hneq
      exact hinactive (Or.inr ⟨i, j, hij, hneq⟩)
    have heq :
        δ * (∑ i, (x i) ^ 2) = ∑ i, x i * f i :=
      hsat.mpr ⟨hvertex, hedge⟩
    linarith
  · intro hactive
    have hne :
        δ * (∑ i, (x i) ^ 2) ≠ ∑ i, x i * f i := by
      intro heq
      have hs := hsat.mp heq
      rcases hactive with hvertex | hedge
      · obtain ⟨i, hi, hxi⟩ := hvertex
        exact hxi (hs.1 i hi)
      · obtain ⟨i, j, hij, hneq⟩ := hedge
        exact hneq (hs.2 i j hij)
    exact lt_of_le_of_ne hbound hne


/-- Under a strictly positive shifted on-site coefficient, the
source-solution pairing for the finite weighted-graph Schrödinger
resolvent is strictly positive exactly when the source is nonzero.
This strengthens the one-way strict positivity estimate to a
necessary-and-sufficient nondegeneracy criterion.

**Assumptions:** a finite symmetric nonnegative weighted graph, a
real shift with strictly positive shifted potential at every vertex,
and a candidate solution satisfying the coordinatewise resolvent
equation. No connectedness or lower bound on individual edge weights
is required. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_positive_pairing_iff_nonzero_source
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (0 < ∑ i, f i * x i) ↔ f ≠ 0 := by
  constructor
  · intro hpair hf
    have hzero : f = 0 := by
      funext i
      exact congrFun hf i
    have henergy :=
      finiteWeightedGraphP123Schrodinger_resolvent_energy_identity
        G c x f hsolve
    have hsum :
        (∑ i, (c + G.potential i) * (x i) ^ 2) = 0 := by
      have hedge :
          0 ≤ (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
        apply mul_nonneg (by norm_num)
        apply Finset.sum_nonneg
        intro i hi
        apply Finset.sum_nonneg
        intro j hj
        exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
      rw [hzero] at henergy
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at henergy
      have hdiag_nonneg :
          0 ≤ ∑ i, (c + G.potential i) * (x i) ^ 2 := by
        apply Finset.sum_nonneg
        intro i hi
        exact mul_nonneg (le_of_lt (hdiag i)) (sq_nonneg (x i))
      linarith
    have hxzero : x = 0 := by
      funext i
      have hterm :
          0 ≤ (c + G.potential i) * (x i) ^ 2 :=
        mul_nonneg (le_of_lt (hdiag i)) (sq_nonneg (x i))
      have hle :
          (c + G.potential i) * (x i) ^ 2 ≤ 0 := by
        calc
          (c + G.potential i) * (x i) ^ 2 ≤
              ∑ j, (c + G.potential j) * (x j) ^ 2 :=
            Finset.single_le_sum
              (fun j hj => mul_nonneg (le_of_lt (hdiag j))
                (sq_nonneg (x j))) (Finset.mem_univ i)
          _ = 0 := hsum
      have hprod :
          (c + G.potential i) * (x i) ^ 2 = 0 :=
        le_antisymm hle hterm
      have hsq : (x i) ^ 2 = 0 :=
        (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (hdiag i))
      exact (sq_eq_zero_iff).mp hsq
    rw [hzero] at hpair
    simp at hpair
  · intro hf
    exact finiteWeightedGraphP123Schrodinger_resolvent_strict_positive_pairing_of_nonzero_source
      G c hdiag x f hf hsolve



/-- Nondegeneracy criterion for a finite weighted-graph
Schrödinger resolvent: under a strictly positive shifted on-site
coefficient, the source-solution pairing is positive exactly when the
solution itself is nonzero. The result combines strict coercive
positivity with injectivity of the homogeneous resolvent equation.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, a real shift making every shifted
on-site coefficient strictly positive, and a real solution of the
coordinatewise inhomogeneous resolvent equation. No connectedness
or strict positivity of individual edge weights is required. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_positive_pairing_iff_nonzero_solution
    {n : ℕ} (G : FiniteWeightedGraphP123 n)
    (c : ℝ) (hdiag : ∀ i : Fin n, 0 < c + G.potential i)
    (x f : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (0 < ∑ i, f i * x i) ↔ x ≠ 0 := by
  rw [finiteWeightedGraphP123Schrodinger_resolvent_positive_pairing_iff_nonzero_source
    G c hdiag x f hsolve]
  constructor
  · intro hf hx
    apply hf
    funext i
    have hi := hsolve i
    rw [hx] at hi
    simp only [Pi.zero_apply, mul_zero, zero_add,
      finiteWeightedGraphP123LaplacianAction] at hi
    simpa using hi.symm
  · intro hx hf
    apply hx
    apply finiteWeightedGraphP123Schrodinger_resolvent_kernel_trivial
      G c hdiag x
    intro i
    have hi := hsolve i
    rw [hf] at hi
    simpa using hi


/-- Vertex-dependent coercive energy bound for the finite weighted-graph
Schrödinger resolvent. Unlike the uniform-baseline estimate, each vertex
may have its own lower envelope for the shifted on-site coefficient.
The graph Dirichlet contribution remains nonnegative and supplies the
remaining part of the source-solution pairing.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real potential and shift, an
arbitrary real lower-bound function on vertices satisfying the
pointwise shifted-potential inequalities, and a real solution of the
coordinatewise inhomogeneous resolvent equation. The lower-bound
function need not be constant or positive. No connectedness or strict
positivity of individual edge weights is required. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (δ : Fin n → ℝ)
    (hdiag : ∀ i : Fin n, δ i ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, δ i * (x i) ^ 2) ≤ ∑ i, f i * x i := by
  have hdecomp :=
    finiteWeightedGraphP123Schrodinger_resolvent_energy_identity
      G c x f hsolve
  have hdiag_bound :
      (∑ i, δ i * (x i) ^ 2) ≤
        ∑ i, (c + G.potential i) * (x i) ^ 2 := by
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg (x i)))
  have hedge_nonneg :
      0 ≤ (1 / 2 : ℝ) *
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  calc
    (∑ i, δ i * (x i) ^ 2) ≤
        ∑ i, (c + G.potential i) * (x i) ^ 2 := hdiag_bound
    _ ≤ (∑ i, (c + G.potential i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 :=
      le_add_of_nonneg_right hedge_nonneg
    _ = ∑ i, f i * x i := hdecomp.symm





/-- Equality characterization for the vertex-dependent finite
weighted-graph Schrödinger resolvent energy bound. Equality holds
exactly when the sum of the vertexwise diagonal excess energies and
the graph Dirichlet energy both vanish.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real potential and shift, a
real lower-bound function satisfying the pointwise shifted-potential
inequalities, and a real solution of the coordinatewise inhomogeneous
resolvent equation. The lower-bound function need not be constant or
positive; no connectedness or strict edge positivity is assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound_eq_iff_remainders_zero
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (δ : Fin n → ℝ)
    (hdiag : ∀ i : Fin n, δ i ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, δ i * (x i) ^ 2) = ∑ i, f i * x i ↔
      (∑ i, (c + G.potential i - δ i) * (x i) ^ 2) = 0 ∧
        (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 = 0 := by
  have hdecomp :=
    finiteWeightedGraphP123Schrodinger_resolvent_energy_identity
      G c x f hsolve
  have hgap :
      (∑ i, f i * x i) - (∑ i, δ i * (x i) ^ 2) =
        (∑ i, (c + G.potential i - δ i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    rw [hdecomp]
    have hsplit :
        (∑ i, (c + G.potential i) * (x i) ^ 2) -
            (∑ i, δ i * (x i) ^ 2) =
          ∑ i, (c + G.potential i - δ i) * (x i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    linarith [hsplit]
  have hdiag_nonneg :
      0 ≤ ∑ i, (c + G.potential i - δ i) * (x i) ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (hdiag i)) (sq_nonneg (x i))
  have hedge_nonneg :
      0 ≤ (1 / 2 : ℝ) *
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  constructor
  · intro heq
    have hzero :
        (∑ i, (c + G.potential i - δ i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 = 0 := by
      rw [← hgap]
      linarith
    constructor <;> linarith
  · rintro ⟨hdiag_zero, hedge_zero⟩
    have hzero :
        (∑ i, f i * x i) - (∑ i, δ i * (x i) ^ 2) = 0 := by
      rw [hgap, hdiag_zero, hedge_zero]
      ring
    linarith


/-- Strong discrete minimum principle on positive-weight components.
If a real field is harmonic at every vertex and attains a global
minimum at a chosen vertex, then it is constant on the entire
positive-coupling component of that vertex. The graph may be sparse
and its nonnegative edge weights need not have a uniform positive
lower bound.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, a real-valued field harmonic at every
vertex, and a chosen vertex whose value is a global minimum. -/
theorem finiteWeightedGraphP123Laplacian_strong_minimum_principle
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (x : Fin n → ℝ)
    (i : Fin n)
    (hmin : ∀ j, x i ≤ x j)
    (hharmonic : ∀ v,
      finiteWeightedGraphP123LaplacianAction G x v = 0) :
    ∀ j, FiniteWeightedGraphP123PositiveConnected G i j →
      x j = x i := by
  have hnegmax : ∀ j, -x j ≤ -x i := by
    intro j
    linarith [hmin j]
  have hnegharmonic : ∀ v,
      finiteWeightedGraphP123LaplacianAction G (-x) v = 0 := by
    intro v
    have h := hharmonic v
    have hneg :
        finiteWeightedGraphP123LaplacianAction G (-x) v =
          -finiteWeightedGraphP123LaplacianAction G x v := by
      simp [finiteWeightedGraphP123LaplacianAction]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hneg, h]
    ring
  have hconstant :=
    finiteWeightedGraphP123Laplacian_strong_maximum_principle
      G (-x) i hnegmax hnegharmonic
  intro j hj
  have h := hconstant j hj
  simp only [Pi.neg_apply] at h
  linarith


/-- Pointwise diagonal saturation criterion for equality in the
vertex-dependent finite weighted-graph Schrödinger energy bound.
The diagonal part of the energy defect vanishes exactly when every
vertex carrying a nonzero solution value saturates its prescribed
lower envelope; the remaining graph Dirichlet defect must also vanish.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real shift and potential, a
vertexwise lower-bound function for the shifted diagonal coefficient,
and a real solution of the coordinatewise inhomogeneous resolvent
equation. No connectedness or strict positivity of edge weights is
assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound_eq_iff_pointwise_diagonal_saturation
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (δ : Fin n → ℝ)
    (hdiag : ∀ i : Fin n, δ i ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, δ i * (x i) ^ 2) = ∑ i, f i * x i ↔
      (∀ i, (c + G.potential i - δ i) * (x i) ^ 2 = 0) ∧
        (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 = 0 := by
  have hbase :=
    finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound_eq_iff_remainders_zero
      G c δ hdiag f x hsolve
  have hterm_nonneg : ∀ i,
      0 ≤ (c + G.potential i - δ i) * (x i) ^ 2 := by
    intro i
    exact mul_nonneg (sub_nonneg.mpr (hdiag i)) (sq_nonneg (x i))
  constructor
  · intro heq
    have hremainders := hbase.mp heq
    constructor
    · intro i
      have hle :
          (c + G.potential i - δ i) * (x i) ^ 2 ≤
            ∑ j, (c + G.potential j - δ j) * (x j) ^ 2 :=
        Finset.single_le_sum
          (fun j hj => hterm_nonneg j) (Finset.mem_univ i)
      rw [hremainders.1] at hle
      exact le_antisymm hle (hterm_nonneg i)
    · exact hremainders.2
  · rintro ⟨hpointwise, hedge⟩
    apply hbase.mpr
    constructor
    · calc
        (∑ i, (c + G.potential i - δ i) * (x i) ^ 2) =
            ∑ i, 0 := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hpointwise i
        _ = 0 := by simp
    · exact hedge




/-- Strictness decomposition for the vertex-dependent finite
weighted-graph Schrödinger resolvent energy estimate. The estimate is
strict exactly when at least one of two independent defect channels is
positive: the vertexwise excess of the shifted on-site coefficient
above its prescribed lower envelope, or the graph Dirichlet energy.
This separates local coercive excess from nonconstant coupling across
positive-weight edges.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real shift and potential, a
vertexwise real lower-bound function satisfying the pointwise
shifted-potential inequalities, and a real solution of the
coordinatewise inhomogeneous resolvent equation. The lower-bound
function may vary by vertex and need not be positive. No connectedness
or strict positivity of individual edge weights is assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound_strict_iff_positive_defect_channel
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (δ : Fin n → ℝ)
    (hdiag : ∀ i : Fin n, δ i ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, δ i * (x i) ^ 2) < ∑ i, f i * x i ↔
      0 < ∑ i, (c + G.potential i - δ i) * (x i) ^ 2 ∨
        0 < (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
  have hdecomp :=
    finiteWeightedGraphP123Schrodinger_resolvent_energy_identity
      G c x f hsolve
  have hgap :
      (∑ i, f i * x i) - (∑ i, δ i * (x i) ^ 2) =
        (∑ i, (c + G.potential i - δ i) * (x i) ^ 2) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    rw [hdecomp]
    have hsplit :
        (∑ i, (c + G.potential i) * (x i) ^ 2) -
            (∑ i, δ i * (x i) ^ 2) =
          ∑ i, (c + G.potential i - δ i) * (x i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    linarith [hsplit]
  have hdiag_nonneg :
      0 ≤ ∑ i, (c + G.potential i - δ i) * (x i) ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (hdiag i)) (sq_nonneg (x i))
  have hedge_nonneg :
      0 ≤ (1 / 2 : ℝ) *
        ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  constructor
  · intro hstrict
    have hpositive :
        0 <
          (∑ i, (c + G.potential i - δ i) * (x i) ^ 2) +
            (1 / 2 : ℝ) *
              ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
      rw [← hgap]
      linarith
    rcases lt_or_le 0
        (∑ i, (c + G.potential i - δ i) * (x i) ^ 2) with hdiagpos | hdiagneg
    · exact Or.inl hdiagpos
    · exact Or.inr (by linarith)
  · rintro (hdiagpos | hedgepos)
    · linarith [hgap]
    · linarith [hgap]



/-- Local-to-edge characterization of strictness for the vertexwise
finite weighted-graph Schrödinger energy estimate. Strictness occurs
precisely when either some vertex has both a nonzero solution value
and a strict diagonal lower-envelope gap, or some positively weighted
edge joins vertices with different solution values. Thus the global
energy defect is detected by a concrete local witness.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real shift and potential, a
vertexwise real lower-bound function bounded above by the shifted
potential, and a real solution of the coordinatewise inhomogeneous
resolvent equation. No connectedness, uniform lower bound, or strict
positivity of individual edge weights is assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound_strict_iff_local_or_edge_defect
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (δ : Fin n → ℝ)
    (hdiag : ∀ i : Fin n, δ i ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, δ i * (x i) ^ 2) < ∑ i, f i * x i ↔
      (∃ i, δ i < c + G.potential i ∧ x i ≠ 0) ∨
        (∃ i j, 0 < G.kappa i j ∧ x i ≠ x j) := by
  have hstrict :=
    finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound_strict_iff_positive_defect_channel
      G c δ hdiag f x hsolve
  have hsum_pos {ι : Type} [Fintype ι] (g : ι → ℝ)
      (hg : ∀ i, 0 ≤ g i) :
      0 < ∑ i, g i ↔ ∃ i, 0 < g i := by
    constructor
    · intro hs
      by_contra hnone
      have hz : ∀ i, g i = 0 := by
        intro i
        apply le_antisymm
        · exact le_of_not_gt (by
            intro hpos
            exact hnone ⟨i, hpos⟩)
        · exact hg i
      have hzero : (∑ i, g i) = 0 := by simp [hz]
      linarith
    · rintro ⟨i, hi⟩
      have hle : g i ≤ ∑ j, g j :=
        Finset.single_le_sum (fun j hj => hg j) (Finset.mem_univ i)
      linarith
  have hdiag_nonneg : ∀ i,
      0 ≤ (c + G.potential i - δ i) * (x i) ^ 2 := by
    intro i
    exact mul_nonneg (sub_nonneg.mpr (hdiag i)) (sq_nonneg (x i))
  have hedge_nonneg : ∀ i,
      0 ≤ ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
    intro i
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
  have hdiag_character :
      0 < ∑ i, (c + G.potential i - δ i) * (x i) ^ 2 ↔
        ∃ i, δ i < c + G.potential i ∧ x i ≠ 0 := by
    rw [hsum_pos _ hdiag_nonneg]
    constructor
    · rintro ⟨i, hi⟩
      have hgap_nonneg : 0 ≤ c + G.potential i - δ i :=
        sub_nonneg.mpr (hdiag i)
      have hgap_pos : 0 < c + G.potential i - δ i := by
        rcases lt_or_eq_of_le hgap_nonneg with hpos | heq
        · exact hpos
        · rw [← heq] at hi; simp at hi
      have hx2 : 0 < (x i) ^ 2 :=
        (mul_pos_iff_of_pos_left hgap_pos).mp hi
      exact ⟨i, by linarith, (sq_pos_iff).mp hx2⟩
    · rintro ⟨i, hgap, hx⟩
      exact ⟨i, mul_pos (by linarith) (sq_pos_of_ne_zero hx)⟩
  have hedge_character :
      0 < (1 / 2 : ℝ) *
          ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 ↔
        ∃ i j, 0 < G.kappa i j ∧ x i ≠ x j := by
    constructor
    · intro hpos
      have houter :
          0 < ∑ i, ∑ j, G.kappa i j * (x i - x j) ^ 2 := by
        nlinarith
      obtain ⟨i, hi⟩ := (hsum_pos _ hedge_nonneg).mp houter
      have hinner :
          0 < ∑ j, G.kappa i j * (x i - x j) ^ 2 := hi
      have hterm_nonneg : ∀ j,
          0 ≤ G.kappa i j * (x i - x j) ^ 2 := by
        intro j
        exact mul_nonneg (G.kappa_nonneg i j) (sq_nonneg (x i - x j))
      obtain ⟨j, hj⟩ := (hsum_pos _ hterm_nonneg).mp hinner
      have hk : 0 < G.kappa i j := by
        by_contra hnot
        have hk0 : G.kappa i j = 0 :=
          le_antisymm (not_lt.mp hnot) (G.kappa_nonneg i j)
        simp [hk0] at hj
      have hdiff : x i ≠ x j := by
        intro heq
        simp [heq] at hj
      exact ⟨i, j, hk, hdiff⟩
    · rintro ⟨i, j, hk, hdiff⟩
      have hterm : 0 < G.kappa i j * (x i - x j) ^ 2 :=
        mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff))
      have hinner_nonneg := hedge_nonneg i
      have hinner : 0 < ∑ k, G.kappa i k * (x i - x k) ^ 2 :=
        lt_of_lt_of_le hterm
          (Finset.single_le_sum
            (fun k hk' => mul_nonneg (G.kappa_nonneg i k)
              (sq_nonneg (x i - x k))) (Finset.mem_univ j))
      have houter_nonneg :
          ∀ k, 0 ≤ ∑ j, G.kappa k j * (x k - x j) ^ 2 :=
        hedge_nonneg
      have houter :
          0 < ∑ k, ∑ j, G.kappa k j * (x k - x j) ^ 2 :=
        lt_of_lt_of_le hinner
          (Finset.single_le_sum (fun k _ => houter_nonneg k) (Finset.mem_univ i))
      nlinarith
  rw [hstrict, hdiag_character, hedge_character]



/-- Edgewise rigidity of equality in the vertexwise finite weighted-graph
Schrödinger resolvent estimate. Equality holds precisely when every
vertex carrying a nonzero solution value saturates its diagonal lower
envelope, and the solution is constant across every edge of positive
weight. This refines the aggregate Dirichlet-defect equality condition
to a local condition on each active vertex and edge.

**Assumptions:** a finite undirected weighted graph with symmetric
nonnegative edge weights, an arbitrary real shift and potential, a
vertexwise real lower-bound function satisfying the pointwise
shifted-potential inequalities, and a real solution of the
coordinatewise inhomogeneous resolvent equation. No connectedness,
uniform lower bound, or strict positivity of all edge weights is
assumed. -/
theorem finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound_eq_iff_local_rigidity
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (c : ℝ)
    (δ : Fin n → ℝ)
    (hdiag : ∀ i : Fin n, δ i ≤ c + G.potential i)
    (f x : Fin n → ℝ)
    (hsolve : ∀ i,
      c * x i +
        (G.potential i * x i +
          finiteWeightedGraphP123LaplacianAction G x i) = f i) :
    (∑ i, δ i * (x i) ^ 2) = ∑ i, f i * x i ↔
      (∀ i, δ i = c + G.potential i ∨ x i = 0) ∧
        (∀ i j, 0 < G.kappa i j → x i = x j) := by
  rw [finiteWeightedGraphP123Schrodinger_resolvent_vertexwise_energy_bound_eq_iff_pointwise_diagonal_saturation
    G c δ hdiag f x hsolve]
  constructor
  · rintro ⟨hdiagZero, hedgeZero⟩
    constructor
    · intro i
      have hterm := hdiagZero i
      by_cases hx : x i = 0
      · exact Or.inr hx
      · left
        by_contra hsat
        have hgap_nonneg : 0 ≤ c + G.potential i - δ i :=
          sub_nonneg.mpr (hdiag i)
        have hgap : 0 < c + G.potential i - δ i := by
          rcases lt_or_eq_of_le hgap_nonneg with hpos | heq
          · exact hpos
          · apply hsat
            linarith
        have hsquare : (x i) ^ 2 ≠ 0 := pow_ne_zero 2 hx
        have hprod : (c + G.potential i - δ i) * (x i) ^ 2 ≠ 0 :=
          mul_ne_zero (ne_of_gt hgap) hsquare
        exact hprod hterm
    · intro i j hij
      have hrow_nonneg : ∀ k,
          0 ≤ ∑ l, G.kappa k l * (x k - x l) ^ 2 := by
        intro k
        apply Finset.sum_nonneg
        intro l hl
        exact mul_nonneg (G.kappa_nonneg k l) (sq_nonneg (x k - x l))
      have hrow : ∑ l, G.kappa i l * (x i - x l) ^ 2 = 0 := by
        have hle : ∑ l, G.kappa i l * (x i - x l) ^ 2 ≤
            ∑ k, ∑ l, G.kappa k l * (x k - x l) ^ 2 :=
          Finset.single_le_sum (fun k hk => hrow_nonneg k) (Finset.mem_univ i)
        have htotal : ∑ k, ∑ l, G.kappa k l * (x k - x l) ^ 2 = 0 := by
          have := hedgeZero
          nlinarith
        exact le_antisymm (by rw [htotal] at hle; exact hle)
          (hrow_nonneg i)
      have hterm_nonneg : ∀ l,
          0 ≤ G.kappa i l * (x i - x l) ^ 2 := by
        intro l
        exact mul_nonneg (G.kappa_nonneg i l) (sq_nonneg (x i - x l))
      have hterm_le : G.kappa i j * (x i - x j) ^ 2 ≤
          ∑ l, G.kappa i l * (x i - x l) ^ 2 :=
        Finset.single_le_sum (fun l hl => hterm_nonneg l) (Finset.mem_univ j)
      have htermzero : G.kappa i j * (x i - x j) ^ 2 = 0 := by
        rw [hrow] at hterm_le
        exact le_antisymm hterm_le (hterm_nonneg j)
      have hsqzero : (x i - x j) ^ 2 = 0 :=
        (mul_eq_zero.mp htermzero).resolve_left (ne_of_gt hij)
      exact sub_eq_zero.mp (pow_eq_zero hsqzero)
  · rintro ⟨hdiagLocal, hedgeLocal⟩
    constructor
    · apply Finset.sum_eq_zero
      intro i hi
      rcases hdiagLocal i with hsat | hx
      · rw [hsat]
        simp
      · simp [hx]
    · have htermzero : ∀ i j, G.kappa i j * (x i - x j) ^ 2 = 0 := by
        intro i j
        by_cases hk : 0 < G.kappa i j
        · rw [hedgeLocal i j hk]
          simp
        · have hkzero : G.kappa i j = 0 :=
            le_antisymm (le_of_not_gt hk) (G.kappa_nonneg i j)
          simp [hkzero]
      simp [htermzero]

end CRPCRD
