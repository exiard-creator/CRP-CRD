import Mathlib
import CRPCRD.FiniteHermitianCurrent
import CRPCRD.FiniteContinuity

/-!
# Section 12, Propositions 12.2–12.4: finite-graph Schrödinger propagation

This module formalizes finite-dimensional graph specializations of
Propositions 12.2, 12.3, and the graph-distance power-vanishing statement
in Proposition 12.4 of *Complementary Relational Dynamics and
Three-Dimensional Closure*.

The generator supplied to the current/continuity results is understood
to include the factor 1/ℏ. The current/continuity theorems are stated for
a general finite Hermitian matrix; they can be specialized to the
weighted graph Hamiltonian after identifying its off-diagonal entries
with −κᵢⱼ/ℏ. The explicit κᵢⱼ parameterization and its nonnegativity
conditions are not separately bundled as a graph-Hamiltonian structure.
The results reuse FiniteHermitianCurrent and FiniteContinuity; they do
not redefine their current or divergence operations.

The graph-distance result is stated for a finite index type equipped
with a distance satisfying the zero-diagonal and triangle inequalities,
and a generator whose nonzero matrix entries connect vertices at
distance at most one. It proves that matrix-power coefficients vanish
below the graph distance.

Mathlib 4.19.0 provides the matrix exponential through
NormedSpace.exp: MatrixExponential.lean identifies the matrix normed
algebra instances, NormedSpace.exp_eq_tsum gives the factorial power
series, and NormedSpace.exp_series_hasSum_exp' supplies its convergence.
The entrywise truncation identity in equation (138) is now stated
for the finite matrix exponential. The theorem is generic in its
matrix argument and specializes to the paper's propagator by taking
A = (−it/ℏ)H. It uses `Matrix.tsum_apply` to extract coefficients
and `Summable.sum_add_tsum_nat_add` to split the factorial series;
the finite prefix vanishes by the graph-distance matrix-power theorem.
The chosen norm is Mathlib's L-infinity induced operator norm, equal
to the maximum absolute row-sum norm. The paper states `‖H‖ ≤ M`
and calls this an operator-norm estimate, but does not further specify
the underlying operator-space norm in Proposition 12.4. This module
therefore makes one explicit valid choice; another norm convention
requires a separate norm-comparison proof. `Matrix.norm_apply_le_norm`
and `norm_pow` provide the entry and matrix-power estimates.

The full scalar exponential-tail comparison in equation (139) is not
yet proved. The remaining step is the factorial comparison
x^(m+r)/(m+r)! ≤ (x^r/r!) * x^m/m!, followed by the shifted scalar
exponential-series identity and summation comparison. The current
module therefore formalizes equation (138) and the matrix-power
operator-norm estimate, but not the final closed exponential bound
in equation (139).
The regular-lattice continuum limit in Proposition 12.5 is expressly
excluded. This module has not been build-verified; verification awaits
the next full Lean 4.19.0 / Mathlib 4.19.0 build.
-/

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

/-- A finite graph-distance structure, with distance measured in
numbers of edges. The triangle inequality is the only metric property
needed by the matrix-power argument. -/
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
  · simp [finiteWeightedGraphP123Hamiltonian, hij, hij.symm,
      G.kappa_symm]

/-- Dividing the Hamiltonian by the positive action scale gives the
generator in ψ̇ = −iHψ/ℏ, matching the existing finite Schrödinger
vector-field convention. -/
def finiteWeightedGraphP123Generator {n : ℕ}
    (G : FiniteWeightedGraphP123 n) (hbar : ℝ) (_hhbar : 0 < hbar)
    (i j : Fin n) : ℂ :=
  (1 / (hbar : ℝ) : ℝ) • finiteWeightedGraphP123Hamiltonian G i j

/-- The action-scaled weighted-graph generator remains Hermitian. -/
theorem finiteWeightedGraphP123Generator_hermitian
    {n : ℕ} (G : FiniteWeightedGraphP123 n) (hbar : ℝ) (hhbar : 0 < hbar) :
    ∀ i j, finiteWeightedGraphP123Generator G hbar hhbar j i =
      star (finiteWeightedGraphP123Generator G hbar i j) := by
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


/-- The finite matrix exponential used for Proposition 12.4. Its norm
is Mathlib's L-infinity induced operator norm (the maximum absolute
row-sum norm). The local normed-algebra choice is explicit because
Mathlib deliberately does not choose a canonical matrix norm. -/
noncomputable def finiteGraphP124MatrixExp {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := by
  letI : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  exact NormedSpace.exp H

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
      ∑' m : ℕ, ((m + r)!⁻¹ : ℝ) • (H ^ (m + r)) i j := by
  letI : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  change (NormedSpace.exp H) i j = _
  let f : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun m => (m !⁻¹ : ℝ) • H ^ m
  have hs : HasSum f (NormedSpace.exp H) := by
    simpa [f] using (NormedSpace.exp_series_hasSum_exp' H)
  have hshift : Summable (fun m : ℕ => f (m + r)) :=
    (summable_nat_add_iff r).mpr hs.summable
  have hsplit := hs.summable.sum_add_tsum_nat_add r
  have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) hsplit
  rw [hs.tsum_eq] at hentry
  rw [Matrix.tsum_apply hshift i j] at hentry
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply] at hentry
  have hlow :
      (∑ m ∈ Finset.range r, (m !⁻¹ : ℝ) • (H ^ m) i j) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm' : m < r := Finset.mem_range.mp hm
    have hfar : m < G.dist i j := lt_of_lt_of_le hm' hr
    rw [finiteGraphP124_matrixPower_eq_zero_below_distance
      G H hlocal m i j hfar]
    simp
  rw [hlow, zero_add] at hentry
  simpa [f, Nat.add_comm] using hentry

/-- Each matrix-power entry is bounded by the corresponding power of
the L-infinity induced operator norm. This is the norm choice used
for M in the finite-graph exponential estimate; it is the maximum
absolute row-sum norm, not the Hilbert-space L2 operator norm. -/
theorem finiteGraphP124_matrixPower_entry_norm_le
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (m : ℕ) (i j : Fin n) :
    ‖(H ^ m) i j‖ ≤ ‖H‖ ^ m := by
  letI : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  calc
    ‖(H ^ m) i j‖ ≤ ‖H ^ m‖ := Matrix.norm_apply_le_norm _
    _ = ‖H‖ ^ m := norm_pow H m

end CRPCRD
