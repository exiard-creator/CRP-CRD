import Mathlib

/-!
# Finite discrete continuity equation

A finite directed-graph specialization of the local conservation
structure appearing in Theorem 24.1 of
"Complementary Relational Dynamics and Three-Dimensional Closure".

An antisymmetric edge current has zero total divergence. Defining
the density derivative as minus the divergence gives a local
continuity equation and exact conservation of total density.
This is a finite graph identity, not the continuum differential
continuity equation or the physical current-curl construction.
-/

namespace CRPCRD

/-- Divergence of a finite edge current at a vertex. -/
def finiteDivergence {n : ℕ}
    (J : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, J i j

/-- Local density derivative induced by the negative current divergence. -/
def finiteDensityDerivative {n : ℕ}
    (J : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  -finiteDivergence J i

/-- The finite local continuity equation holds by construction. -/
theorem finiteContinuityEquation
    {n : ℕ} (J : Fin n → Fin n → ℝ) (i : Fin n) :
    finiteDensityDerivative J i + finiteDivergence J i = 0 := by
  simp [finiteDensityDerivative]

/--
An antisymmetric current has zero total divergence: every directed
edge contribution cancels with its reverse.
-/
theorem finiteDivergence_total_zero
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j) :
    ∑ i, finiteDivergence J i = 0 := by
  unfold finiteDivergence
  let S : ℝ := ∑ i, ∑ j, J i j
  have hswap : (∑ i, ∑ j, J i j) = ∑ i, ∑ j, J j i := by
    rw [Finset.sum_comm]
  have hneg : (∑ i, ∑ j, J j i) = -∑ i, ∑ j, J i j := by
    calc
      (∑ i, ∑ j, J j i) =
          ∑ i, ∑ j, -J i j := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact hanti i j
      _ = -∑ i, ∑ j, J i j := by
            simp [Finset.sum_neg_distrib]
  have hS : S = -S := by
    dsimp [S]
    exact hswap.trans hneg
  change S = 0
  linarith

/-- The total density derivative vanishes, so total density is conserved. -/
theorem finiteDensityDerivative_total_zero
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j) :
    ∑ i, finiteDensityDerivative J i = 0 := by
  simp [finiteDensityDerivative, finiteDivergence_total_zero J hanti]



/-- Net current leaving a finite region of vertices. -/
def finiteCutFlux {n : ℕ}
    (J : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, J i j

/-- Antisymmetry cancels every current contribution internal to a
finite region, including all pairs of vertices in that region. -/
theorem finiteInternalCurrent_zero
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    ∑ i ∈ S, ∑ j ∈ S, J i j = 0 := by
  classical
  let I : ℝ := ∑ i ∈ S, ∑ j ∈ S, J i j
  have hswap :
      (∑ i ∈ S, ∑ j ∈ S, J i j) =
        ∑ i ∈ S, ∑ j ∈ S, J j i := by
    dsimp [I]
    rw [Finset.sum_comm]
  have hneg :
      (∑ i ∈ S, ∑ j ∈ S, J j i) = -I := by
    calc
      (∑ i ∈ S, ∑ j ∈ S, J j i) =
          ∑ i ∈ S, ∑ j ∈ S, -J i j := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact hanti i j
      _ = -I := by
        simp [I, Finset.sum_neg_distrib]
  have hI : I = -I := by
    dsimp [I]
    exact hswap.trans hneg
  linarith

/-- The sum of divergences inside a finite region equals the current
crossing its boundary. Contributions from internal edges cancel. -/
theorem finiteDivergence_sum_eq_cutFlux
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    ∑ i ∈ S, finiteDivergence J i = finiteCutFlux J S := by
  classical
  have hdisj : Disjoint S Sᶜ := by
    exact Finset.disjoint_left.mpr (by
      intro a ha
      simp [ha])
  have hsplit (i : Fin n) :
      (∑ j, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
    calc
      (∑ j, J i j) = ∑ j ∈ S ∪ Sᶜ, J i j := by
        rw [Finset.union_compl]
      _ = (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
        rw [Finset.sum_union hdisj]
  unfold finiteDivergence finiteCutFlux
  calc
    (∑ i ∈ S, ∑ j, J i j) =
        ∑ i ∈ S,
          ((∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hsplit i
    _ = (∑ i ∈ S, ∑ j ∈ S, J i j) +
        (∑ i ∈ S, ∑ j ∈ Sᶜ, J i j) := by
          rw [Finset.sum_add_distrib]
    _ = 0 + (∑ i ∈ S, ∑ j ∈ Sᶜ, J i j) := by
          rw [finiteInternalCurrent_zero J hanti S]
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, J i j := by simp

/-- The density rate in a finite region is the negative of its
outward boundary flux: a finite control-volume continuity law. -/
theorem finiteDensityDerivative_sum_eq_neg_cutFlux
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    ∑ i ∈ S, finiteDensityDerivative J i =
      -finiteCutFlux J S := by
  simp [finiteDensityDerivative, finiteDivergence_sum_eq_cutFlux
    J hanti S, Finset.sum_neg_distrib]



/-- The outward flux of a region is the negative of the outward flux
of its complement, provided the edge current is antisymmetric. -/
theorem finiteCutFlux_complement
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    finiteCutFlux J Sᶜ = -finiteCutFlux J S := by
  classical
  unfold finiteCutFlux
  have hcompl : (Sᶜ)ᶜ = S := by
    ext x
    simp
  rw [hcompl]
  calc
    (∑ i ∈ Sᶜ, ∑ j ∈ S, J i j) =
        ∑ i ∈ Sᶜ, ∑ j ∈ S, -J j i := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [hanti j i]
    _ = -(∑ i ∈ Sᶜ, ∑ j ∈ S, J j i) := by
          simp [Finset.sum_neg_distrib]
    _ = -(∑ i ∈ S, ∑ j ∈ Sᶜ, J i j) := by
          congr 1
          rw [Finset.sum_comm]


/-- For an arbitrary finite real directed edge current, the sum of
the outward fluxes of a region and its complement is exactly the
aggregate symmetric-current defect across their shared boundary.
Thus complementary fluxes are negatives precisely when this defect
vanishes; pointwise antisymmetry is sufficient but not required.

**Assumptions:** a finite vertex type, an arbitrary real directed
edge current, and a finite vertex region. No antisymmetry, sign,
Hermiticity, or nonvanishing assumption is imposed. -/
theorem finiteCutFlux_complement_defect
    {n : ℕ} (J : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    finiteCutFlux J Sᶜ + finiteCutFlux J S =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, (J i j + J j i) := by
  classical
  unfold finiteCutFlux
  have hcomp : (Sᶜ)ᶜ = S := by
    ext x
    simp
  rw [hcomp]
  have hswap :
      (∑ i ∈ Sᶜ, ∑ j ∈ S, J i j) =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, J j i := by
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- For an arbitrary finite real directed edge current, equality
of complementary outward fluxes with opposite signs is equivalent to
vanishing of the aggregate symmetric-current defect across the shared
boundary. This is weaker than requiring pointwise antisymmetry and
therefore gives an exact boundary-level criterion.

**Assumptions:** a finite vertex type, an arbitrary real directed
edge current, and a finite vertex region. No pointwise
antisymmetry, sign, Hermiticity, or nonvanishing assumption is
imposed. -/
theorem finiteCutFlux_complement_antisymmetry_iff_boundary_symmetric_defect_zero
    {n : ℕ} (J : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    finiteCutFlux J Sᶜ = -finiteCutFlux J S ↔
      (∑ i ∈ S, ∑ j ∈ Sᶜ, (J i j + J j i)) = 0 := by
  have h := finiteCutFlux_complement_defect J S
  constructor
  · intro hflux
    linarith
  · intro hdefect
    linarith

/-- The density-rate sums on a region and its complement cancel
exactly. This is the partition form of finite global conservation. -/
theorem finiteDensityDerivative_region_complement
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    (∑ i ∈ S, finiteDensityDerivative J i) +
      (∑ i ∈ Sᶜ, finiteDensityDerivative J i) = 0 := by
  rw [finiteDensityDerivative_sum_eq_neg_cutFlux J hanti S,
    finiteDensityDerivative_sum_eq_neg_cutFlux J hanti Sᶜ,
    finiteCutFlux_complement J hanti S]
  ring


/-- The outward flux through the boundary of a disjoint union is the
sum of the outward fluxes of its pieces. The currents crossing between
the two pieces cancel in opposite orientations, so only flux to the
complement of the union remains.

**Assumptions:** a finite vertex type, an antisymmetric real edge
current, and two disjoint finite vertex regions. -/
theorem finiteCutFlux_disjoint_union
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S T : Finset (Fin n)) (hdisj : Disjoint S T) :
    finiteCutFlux J (S ∪ T) =
      finiteCutFlux J S + finiteCutFlux J T := by
  classical
  let U := (S ∪ T)ᶜ
  have hS : Sᶜ = T ∪ U := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, U]
    constructor
    · intro hx
      by_cases ht : x ∈ T
      · exact Or.inl ht
      · exact Or.inr (by
          intro h
          rcases h with hs | ht'
          · exact hx hs
          · exact ht ht')
    · intro hx hs
      rcases hx with ht | hu
      · exact (Finset.disjoint_left.mp hdisj) hs ht
      · exact hu (Or.inl hs)
  have hT : Tᶜ = S ∪ U := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, U]
    constructor
    · intro hx
      by_cases hs : x ∈ S
      · exact Or.inl hs
      · exact Or.inr (by
          intro h
          rcases h with hs' | ht
          · exact hs hs'
          · exact hx ht)
    · intro hx ht
      rcases hx with hs | hu
      · exact (Finset.disjoint_left.mp hdisj) hs ht
      · exact hu (Or.inr ht)
  have hTU : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro x hxT hxU
    exact (Finset.mem_compl.mp hxU) (Finset.mem_union.mpr (Or.inr hxT))
  have hSU : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxU
    exact (Finset.mem_compl.mp hxU) (Finset.mem_union.mpr (Or.inl hxS))
  have hcross :
      (∑ i ∈ S, ∑ j ∈ T, J i j) +
        (∑ i ∈ T, ∑ j ∈ S, J i j) = 0 := by
    have hswap :
        (∑ i ∈ T, ∑ j ∈ S, J i j) =
          ∑ i ∈ S, ∑ j ∈ T, J j i := by
      rw [Finset.sum_comm]
    have hneg :
        (∑ i ∈ S, ∑ j ∈ T, J j i) =
          -∑ i ∈ S, ∑ j ∈ T, J i j := by
      calc
        (∑ i ∈ S, ∑ j ∈ T, J j i) =
            ∑ i ∈ S, ∑ j ∈ T, -J i j := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              rw [hanti i j]
        _ = -∑ i ∈ S, ∑ j ∈ T, J i j := by
              simp [Finset.sum_neg_distrib]
    rw [hswap, hneg]
    ring
  have hinnerS (i : Fin n) :
      (∑ j ∈ Sᶜ, J i j) =
        (∑ j ∈ T, J i j) + (∑ j ∈ U, J i j) := by
    rw [hS, Finset.sum_union hTU]
  have hinnerT (i : Fin n) :
      (∑ j ∈ Tᶜ, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ U, J i j) := by
    rw [hT, Finset.sum_union hSU]
  change (∑ i ∈ S ∪ T, ∑ j ∈ U, J i j) =
    (∑ i ∈ S, ∑ j ∈ Sᶜ, J i j) +
      (∑ i ∈ T, ∑ j ∈ Tᶜ, J i j)
  rw [Finset.sum_union hdisj]
  simp_rw [hinnerS, hinnerT]
  simp_rw [Finset.sum_add_distrib]
  linear_combination -hcross


/-- The outward flux of a union plus the outward flux of the
intersection equals the sum of the two individual outward fluxes.
Unlike the disjoint-union law, this modularity identity allows the
two regions to overlap arbitrarily; the shared region is counted
exactly once on each side.

**Assumptions:** a finite vertex type, an antisymmetric real edge
current, and any two finite vertex regions. -/
theorem finiteCutFlux_union_intersection
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S T : Finset (Fin n)) :
    finiteCutFlux J (S ∪ T) + finiteCutFlux J (S ∩ T) =
      finiteCutFlux J S + finiteCutFlux J T := by
  classical
  rw [← finiteDivergence_sum_eq_cutFlux J hanti (S ∪ T),
    ← finiteDivergence_sum_eq_cutFlux J hanti (S ∩ T),
    ← finiteDivergence_sum_eq_cutFlux J hanti S,
    ← finiteDivergence_sum_eq_cutFlux J hanti T]
  exact Finset.sum_union_inter


/-- A weighted regional density-rate balance for any antisymmetric
finite real edge current splits into a symmetric internal-edge
difference pairing and the outward flux to the complement. This is
the graph-theoretic identity underlying the Hermitian quantum
specialization, but it requires only antisymmetry of the current.

**Assumptions:** a finite vertex type, an arbitrary real edge current
satisfying pairwise antisymmetry, a real vertex test function, and a
finite vertex region. -/
theorem finiteWeightedDensityDerivative_region_internal_edge_boundary_split
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteDensityDerivative J i) =
      -(1 / 2 : ℝ) *
        (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) -
      (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
  classical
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
            rw [hanti j i]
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
  have hsplit (i : Fin n) :
      (∑ j, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
    simpa using
      (Finset.sum_add_sum_compl
        (s := S) (f := fun j => J i j)).symm
  have hbase :
      (∑ i ∈ S, φ i * finiteDensityDerivative J i) =
        -(∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) -
          (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
    calc
      (∑ i ∈ S, φ i * finiteDensityDerivative J i) =
          ∑ i ∈ S, -(φ i * (∑ j, J i j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [finiteDensityDerivative, finiteDivergence]
      _ = ∑ i ∈ S,
            -(φ i *
              ((∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hsplit i]
      _ = -(∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) -
            (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
            simp only [mul_add, neg_add, Finset.sum_add_distrib,
              Finset.sum_neg_distrib]
            ring
  rw [hinternal] at hbase
  simpa [neg_mul] using hbase


/-- For an arbitrary directed real edge current, the weighted density
rate in a finite region splits into three terms: antisymmetric
internal transport paired with test-function differences, the
symmetric internal-current defect, and weighted outward boundary
transport. This is the unrestricted finite graph identity; unlike
the antisymmetric specialization above, it imposes no symmetry
condition on the directed current.

**Assumptions:** a finite vertex type, an arbitrary real directed
edge current, a real vertex test function, and a finite vertex
region. No antisymmetry, sign, or nonvanishing assumption is required. -/
theorem finiteWeightedDensityDerivative_region_nonHermitian_internal_defect_split
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (φ : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteDensityDerivative J i) =
      -(1 / 2 : ℝ) *
        (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) -
      (1 / 2 : ℝ) *
        (∑ i ∈ S, ∑ j ∈ S, φ i * (J i j + J j i)) -
      (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
  classical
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
  have hsplit (i : Fin n) :
      (∑ j, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
    simpa using
      (Finset.sum_add_sum_compl
        (s := S) (f := fun j => J i j)).symm
  have hbase :
      (∑ i ∈ S, φ i * finiteDensityDerivative J i) =
        -(∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) -
          (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
    calc
      (∑ i ∈ S, φ i * finiteDensityDerivative J i) =
          ∑ i ∈ S, -(φ i * (∑ j, J i j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [finiteDensityDerivative, finiteDivergence]
      _ = ∑ i ∈ S,
            -(φ i *
              ((∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hsplit i]
      _ = -(∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) -
            (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
            simp only [mul_add, neg_add, Finset.sum_add_distrib,
              Finset.sum_neg_distrib]
            ring
  rw [hinternal] at hbase
  rw [hbase]
  ring


/-- The outward boundary flux of a finite region is the sum of the
outward boundary fluxes of the pieces of any finite disjoint
partition. This extends the binary disjoint-union law to an arbitrary
finite partition, with all internal interfaces cancelling globally.

**Assumptions:** a finite vertex type and finite partition-index type,
an arbitrary real edge current satisfying pairwise antisymmetry, a
finite target region, subregions contained in and covering the target,
and pairwise disjointness of distinct pieces. -/
theorem finiteCutFlux_finite_partition_additive
    {n m : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (R a) (R b)) :
    finiteCutFlux J S = ∑ a ∈ A, finiteCutFlux J (R a) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hiR⟩ := hcover i hi
      exact ⟨a, ha, hiR⟩
  rw [← finiteDivergence_sum_eq_cutFlux J hanti S]
  simp_rw [← finiteDivergence_sum_eq_cutFlux J hanti]
  rw [← hunion]
  exact Finset.sum_biUnion
    (fun a ha b hb hab =>
      hdisj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab)


/--
For an arbitrary directed finite edge current, the excess of the sum
of the outward fluxes of a disjoint partition over the outward flux
of the whole region is exactly the total current crossing between
distinct partition blocks. This identifies the complete interface
defect without assuming edge antisymmetry.

**Assumptions:** a finite vertex type and finite partition-index type,
an arbitrary real directed edge current, a finite target region,
subregions contained in and covering the target, and pairwise
disjointness of distinct pieces. No symmetry or sign condition is
imposed.
-/
theorem finiteCutFlux_finite_partition_interface_defect
    {n m : ℕ} (J : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (R a) (R b)) :
    (∑ a ∈ A, finiteCutFlux J (R a)) - finiteCutFlux J S =
      (∑ i ∈ S, ∑ j ∈ S, J i j) -
        ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hiR⟩ := hcover i hi
      exact ⟨a, ha, hiR⟩
  have hdiv (T : Finset (Fin n)) :
      (∑ i ∈ T, finiteDivergence J i) =
        finiteCutFlux J T +
          ∑ i ∈ T, ∑ j ∈ T, J i j := by
    unfold finiteDivergence finiteCutFlux
    have hsplit (i : Fin n) :
        (∑ j, J i j) =
          (∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j) := by
      calc
        (∑ j, J i j) = ∑ j ∈ T ∪ Tᶜ, J i j := by
          rw [Finset.union_compl]
        _ = (∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j) := by
          rw [Finset.sum_union (disjoint_compl_right)]
    calc
      (∑ i ∈ T, ∑ j, J i j) =
          ∑ i ∈ T,
            ((∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hsplit i
      _ = (∑ i ∈ T, ∑ j ∈ T, J i j) +
          (∑ i ∈ T, ∑ j ∈ Tᶜ, J i j) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ i ∈ T, ∑ j ∈ T, J i j) +
          finiteCutFlux J T := by rfl
      _ = finiteCutFlux J T +
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by ring
  have hdiv_partition :
      (∑ a ∈ A, ∑ i ∈ R a, finiteDivergence J i) =
        ∑ i ∈ S, finiteDivergence J i := by
    rw [← hunion]
    exact (Finset.sum_biUnion
      (fun a ha b hb hab =>
        hdisj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab)).symm
  have hpieces :
      (∑ a ∈ A, finiteCutFlux J (R a)) =
        (∑ i ∈ S, finiteDivergence J i) -
          ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j := by
    have h := hdiv_partition
    have hsum :
        (∑ a ∈ A, finiteCutFlux J (R a)) =
          ∑ a ∈ A,
            ((∑ i ∈ R a, finiteDivergence J i) -
              ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
      apply Finset.sum_congr rfl
      intro a ha
      have := hdiv (R a)
      linarith
    rw [hsum]
    rw [Finset.sum_sub_distrib, hdiv_partition]
  have hwhole := hdiv S
  rw [hpieces, hwhole]
  ring


/-- A weighted density-rate observable is exactly additive over any
finite partition of a region into pairwise disjoint subregions. The
partition may be indexed by an arbitrary finite type; the result does
not require an antisymmetric current or a Hermitian coupling.

**Assumptions:** a finite vertex type and finite partition-index type,
an arbitrary real directed edge current, a real vertex test function,
a finite target region, subregions contained in the target, exhaustive
coverage of the target, and pairwise disjointness of distinct pieces.
No sign, symmetry, or nonvanishing condition is imposed. -/

theorem finiteDensityDerivative_weighted_partition_additive
    {n m : ℕ} (J : Fin n → Fin n → ℝ)
    (φ : Fin n → ℝ) (S : Finset (Fin n))
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (R a) (R b)) :
    (∑ i ∈ S, φ i * finiteDensityDerivative J i) =
      ∑ a ∈ A, ∑ i ∈ R a, φ i * finiteDensityDerivative J i := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hiR⟩ := hcover i hi
      exact ⟨a, ha, hiR⟩
  rw [← hunion]
  exact Finset.sum_biUnion (fun a ha b hb hab => hdisj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab)


/-- On a finite region with an antisymmetric edge current, invariance
of every weighted density-rate pairing under addition of an arbitrary
constant to the test function is equivalent to zero net outward
boundary flux. The equivalence is local to the chosen region; global
conservation alone does not force it for a proper subregion.

**Assumptions:** a finite vertex type, an arbitrary real directed edge
current satisfying pairwise antisymmetry, and a finite vertex region.
The test function and the added real constant are universally
quantified; no sign or nonvanishing condition is imposed. -/
theorem finiteDensityDerivative_region_constant_shift_invariant_iff_cutFlux_zero
    {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    (∀ (φ : Fin n → ℝ) (c : ℝ),
      (∑ i ∈ S, (φ i + c) * finiteDensityDerivative J i) =
        ∑ i ∈ S, φ i * finiteDensityDerivative J i) ↔
      finiteCutFlux J S = 0 := by
  constructor
  · intro hinvariant
    have hzero :
        (∑ i ∈ S, finiteDensityDerivative J i) = 0 := by
      have h := hinvariant (fun _ => 0) 1
      simpa using h
    rw [finiteDensityDerivative_sum_eq_neg_cutFlux J hanti S] at hzero
    linarith
  · intro hflux φ c
    calc
      (∑ i ∈ S, (φ i + c) * finiteDensityDerivative J i) =
          (∑ i ∈ S, φ i * finiteDensityDerivative J i) +
            c * (∑ i ∈ S, finiteDensityDerivative J i) := by
              simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i ∈ S, φ i * finiteDensityDerivative J i := by
            rw [finiteDensityDerivative_sum_eq_neg_cutFlux J hanti S, hflux]
            ring


/-- For an arbitrary finite directed current, invariance of every
regional weighted density-rate pairing under adding a constant to the
test function is equivalent to vanishing of the total density rate
inside that region. Unlike the boundary-flux criterion above, this
statement does not assume antisymmetry; it isolates exactly the
algebraic condition needed for constant-mode cancellation.

**Assumptions:** a finite vertex type, an arbitrary real directed edge
current, and a finite vertex region. The test function and real
constant are universally quantified. No antisymmetry, sign, or
nonvanishing condition is imposed. -/
theorem finiteDensityDerivative_region_constant_shift_invariant_iff_zero_total
    {n : ℕ} (J : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∀ (φ : Fin n → ℝ) (c : ℝ),
      (∑ i ∈ S, (φ i + c) * finiteDensityDerivative J i) =
        ∑ i ∈ S, φ i * finiteDensityDerivative J i) ↔
      (∑ i ∈ S, finiteDensityDerivative J i) = 0 := by
  constructor
  · intro hinvariant
    have h := hinvariant (fun _ => 0) 1
    simpa using h
  · intro htotal φ c
    calc
      (∑ i ∈ S, (φ i + c) * finiteDensityDerivative J i) =
          (∑ i ∈ S, φ i * finiteDensityDerivative J i) +
            c * (∑ i ∈ S, finiteDensityDerivative J i) := by
              simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i ∈ S, φ i * finiteDensityDerivative J i := by
            simp [htotal]


/-- A finite partition turns the regional continuity equation into an
exact coarse-grained balance: the weighted rate of the block
populations is the negative exterior transport plus the antisymmetric
exchange between distinct blocks. Internal currents within each block
cancel, while each interface between two blocks is counted once with
the difference of their block test values.

**Assumptions:** finite vertex and block-index types, an antisymmetric
real directed edge current, a finite region partitioned exactly by
pairwise disjoint blocks, and an arbitrary real value assigned to
each block. No positivity, connectedness, or nonzero-current
assumption is required. -/
theorem finiteDensityDerivative_partition_coarse_grained_balance
    {n m : ℕ} (J : Fin n → Fin n → ℝ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (c : Fin m → ℝ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, c a *
        (∑ i ∈ R a, finiteDensityDerivative J i)) =
      -(∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ Sᶜ, J i j)) -
        (1 / 2 : ℝ) *
          (∑ a ∈ A, ∑ b ∈ A,
            (c a - c b) *
              (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hblock (a : Fin m) :
      (∑ i ∈ R a, ∑ j ∈ S, J i j) =
        ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j := by
    have hinner (i : Fin n) :
        (∑ j ∈ A.biUnion R, J i j) =
          ∑ b ∈ A, ∑ j ∈ R b, J i j :=
      Finset.sum_biUnion
        (fun b hb d hd hbd =>
          hdisj b (Finset.mem_coe.mp hb) d
            (Finset.mem_coe.mp hd) hbd)
    rw [← hunion]
    simp_rw [hinner]
    rw [Finset.sum_comm]
  have hcross :
      (∑ a ∈ A, ∑ b ∈ A,
        c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
      -(∑ a ∈ A, ∑ b ∈ A,
        c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
    calc
      (∑ a ∈ A, ∑ b ∈ A,
          c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
        ∑ b ∈ A, ∑ a ∈ A,
          c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j) := by
            rw [Finset.sum_comm]
      _ = ∑ b ∈ A, ∑ a ∈ A,
          -(c b * (∑ i ∈ R b, ∑ j ∈ R a, J i j)) := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro a ha
            have hswap :
                (∑ i ∈ R a, ∑ j ∈ R b, J i j) =
                  -(∑ i ∈ R b, ∑ j ∈ R a, J i j) := by
              calc
                (∑ i ∈ R a, ∑ j ∈ R b, J i j) =
                    ∑ j ∈ R b, ∑ i ∈ R a, J i j := by
                      rw [Finset.sum_comm]
                _ = ∑ j ∈ R b, ∑ i ∈ R a, -J j i := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      apply Finset.sum_congr rfl
                      intro i hi
                      rw [hanti]
                _ = -(∑ j ∈ R b, ∑ i ∈ R a, J j i) := by
                      simp [Finset.sum_neg_distrib]
                _ = -(∑ i ∈ R b, ∑ j ∈ R a, J i j) := by
                      congr 1
            rw [hswap]
            ring
      _ = -(∑ b ∈ A, ∑ a ∈ A,
          c b * (∑ i ∈ R b, ∑ j ∈ R a, J i j)) := by
            simp only [Finset.sum_neg_distrib]
      _ = -(∑ a ∈ A, ∑ b ∈ A,
          c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
            congr 1
  have hsymm :
      (∑ a ∈ A, ∑ b ∈ A,
        (c a - c b) *
          (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
      2 * (∑ a ∈ A, c a *
        (∑ i ∈ R a, ∑ j ∈ S, J i j)) := by
    calc
      (∑ a ∈ A, ∑ b ∈ A,
          (c a - c b) *
            (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
        (∑ a ∈ A, ∑ b ∈ A,
          c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) -
        (∑ a ∈ A, ∑ b ∈ A,
          c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
            simp only [sub_mul, Finset.sum_sub_distrib]
      _ = 2 * (∑ a ∈ A, ∑ b ∈ A,
          c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
            rw [hcross]
            ring
      _ = 2 * (∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ S, J i j)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Finset.mul_sum, ← hblock a]
  have hsplit (i : Fin n) :
      (∑ j, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
    exact (Finset.sum_add_sum_compl (s := S) (f := fun j => J i j)).symm
  have hrate :
      (∑ a ∈ A, c a *
          (∑ i ∈ R a, finiteDensityDerivative J i)) =
      -(∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ S, J i j)) -
        (∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ Sᶜ, J i j)) := by
    simp only [finiteDensityDerivative, finiteDivergence]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, mul_add, mul_neg, neg_add,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  rw [hrate, hsymm]
  ring









/-- For a finite disjoint partition, the total real symmetric-current
defect on a region is exactly the sum of all ordered block-pair
defects. Thus the region-level defect is reconstructed without loss
from the complete finite matrix of block-to-block defects.

**Assumptions:** finite vertex and block-index types, an arbitrary
real directed edge current, a finite region exactly covered by
pairwise disjoint blocks. No antisymmetry, sign, positivity,
connectedness, or nonvanishing assumption is required. -/
theorem finitePartitionSymmetryDefect_total_eq_block_pair_sum
    {n m : ℕ} (J : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
      (J i j + J j i)) =
      ∑ i ∈ S, ∑ j ∈ S, (J i j + J j i) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hinner (i : Fin n) :
      (∑ j ∈ A.biUnion R, (J i j + J j i)) =
        ∑ b ∈ A, ∑ j ∈ R b, (J i j + J j i) :=
    Finset.sum_biUnion
      (fun b hb d hd hbd =>
        hdisj b (Finset.mem_coe.mp hb) d
          (Finset.mem_coe.mp hd) hbd)
  calc
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
        (J i j + J j i)) =
        ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ S, (J i j + J j i) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp_rw [← hunion, hinner]
          exact Finset.sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S, (J i j + J j i) := by
          rw [← hunion, ← Finset.sum_biUnion
            (fun a ha b hb hab =>
              hdisj a (Finset.mem_coe.mp ha) b
                (Finset.mem_coe.mp hb) hab)]



/-- A vertex-weighted symmetric-current defect over a finite region
is exactly reconstructed by the ordered block-pair defects of any
finite disjoint partition. The test weight remains attached to the
source vertex, so the identity retains spatially varying observables
rather than only the unweighted aggregate.

**Assumptions:** finite vertex and block-index types, an arbitrary
real directed edge current, an arbitrary real vertex weight, and a
finite region exactly covered by pairwise disjoint blocks. No
antisymmetry, sign, positivity, or nonvanishing assumption is imposed. -/
theorem finitePartitionWeightedSymmetryDefect_total_eq_block_pair_sum
    {n m : ℕ} (J : Fin n → Fin n → ℝ) (φ : Fin n → ℝ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
      φ i * (J i j + J j i)) =
      ∑ i ∈ S, ∑ j ∈ S, φ i * (J i j + J j i) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hinner (i : Fin n) :
      (∑ j ∈ S, φ i * (J i j + J j i)) =
        ∑ b ∈ A, ∑ j ∈ R b, φ i * (J i j + J j i) := by
    rw [← hunion]
    exact Finset.sum_biUnion
      (fun b hb d hd hbd =>
        hdisj b (Finset.mem_coe.mp hb) d
          (Finset.mem_coe.mp hd) hbd)
  calc
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
        φ i * (J i j + J j i)) =
      ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ S,
        φ i * (J i j + J j i) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp_rw [hinner]
          exact Finset.sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S, φ i * (J i j + J j i) := by
          rw [← hunion, ← Finset.sum_biUnion
            (fun a ha b hb hab =>
              hdisj a (Finset.mem_coe.mp ha) b
                (Finset.mem_coe.mp hb) hab)]



/-- Exact two-sided complex-weighted reconstruction of the symmetric
current defect over a finite disjoint partition. Independent complex
observables on source and target vertices are retained in every
ordered block-pair contribution, so the full bilinear defect is
recovered without imposing antisymmetry or Hermiticity.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, two arbitrary complex vertex weights,
and a finite region exactly covered by pairwise disjoint blocks. No
sign, positivity, antisymmetry, Hermiticity, or nonvanishing
assumption is imposed. -/
theorem finiteComplexPartitionTwoSidedWeightedSymmetryDefect_total_eq_block_pair_sum
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (φ ψ : Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
      φ i * ψ j * (J i j + J j i)) =
      ∑ i ∈ S, ∑ j ∈ S,
        φ i * ψ j * (J i j + J j i) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hinner (i : Fin n) :
      (∑ j ∈ S, φ i * ψ j * (J i j + J j i)) =
        ∑ b ∈ A, ∑ j ∈ R b,
          φ i * ψ j * (J i j + J j i) := by
    rw [← hunion]
    exact Finset.sum_biUnion
      (fun b hb d hd hbd =>
        hdisj b (Finset.mem_coe.mp hb) d
          (Finset.mem_coe.mp hd) hbd)
  calc
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
        φ i * ψ j * (J i j + J j i)) =
      ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ S,
        φ i * ψ j * (J i j + J j i) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp_rw [hinner]
          exact Finset.sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S,
        φ i * ψ j * (J i j + J j i) := by
          rw [← hunion, ← Finset.sum_biUnion
            (fun a ha b hb hab =>
              hdisj a (Finset.mem_coe.mp ha) b
                (Finset.mem_coe.mp hb) hab)]









/-- For an arbitrary real directed current, the sum of outward
fluxes over a finite disjoint partition differs from the flux of the
whole region by exactly the ordered inter-block current minus the
within-block current. This exposes the full interface contribution,
including cancellation between oppositely directed block pairs.

**Assumptions:** finite vertex and block-index types, an arbitrary
real directed edge current, a finite region exactly covered by
pairwise disjoint blocks. No antisymmetry, sign, or nonvanishing
assumption is imposed. -/
theorem finiteCutFlux_finite_partition_cross_current
    {n m : ℕ} (J : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, finiteCutFlux J (R a)) =
      finiteCutFlux J S +
        (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hflux (T : Finset (Fin n)) :
      finiteCutFlux J T =
        (∑ i ∈ T, finiteDivergence J i) -
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by
    unfold finiteCutFlux finiteDivergence
    have hsplit (i : Fin n) :
        (∑ j ∈ Tᶜ, J i j) =
          (∑ j, J i j) - (∑ j ∈ T, J i j) := by
      have hsum :
          (∑ j, J i j) =
            (∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j) := by
        calc
          (∑ j, J i j) = ∑ j ∈ T ∪ Tᶜ, J i j := by
            rw [Finset.union_compl]
          _ = (∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j) := by
            exact Finset.sum_union (disjoint_compl_right)
      exact (eq_sub_iff_add_eq).2 (by
        simpa [add_comm] using hsum.symm)
    calc
      (∑ i ∈ T, ∑ j ∈ Tᶜ, J i j) =
          ∑ i ∈ T,
            ((∑ j, J i j) - (∑ j ∈ T, J i j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hsplit i
      _ = (∑ i ∈ T, ∑ j, J i j) -
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by
            rw [Finset.sum_sub_distrib]
  have hblockDiv :
      (∑ a ∈ A, ∑ i ∈ R a, finiteDivergence J i) =
        ∑ i ∈ S, finiteDivergence J i := by
    rw [← hunion]
    exact (Finset.sum_biUnion hdisj).symm
  have hpair :
      (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) =
        ∑ i ∈ S, ∑ j ∈ S, J i j := by
    calc
      (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) =
          ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ S, J i j := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← hunion]
            exact (Finset.sum_biUnion hdisj).symm
      _ = ∑ i ∈ S, ∑ j ∈ S, J i j := by
            rw [← hunion]
            exact (Finset.sum_biUnion hdisj).symm
  have hcombine :
      finiteCutFlux J S +
          (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) =
        ∑ i ∈ S, finiteDivergence J i := by
    rw [hflux S, hpair]
    simp
  calc
    (∑ a ∈ A, finiteCutFlux J (R a)) =
        ∑ a ∈ A,
          ((∑ i ∈ R a, finiteDivergence J i) -
            (∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
              apply Finset.sum_congr rfl
              intro a ha
              exact hflux (R a)
    _ = (∑ a ∈ A, ∑ i ∈ R a, finiteDivergence J i) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ i ∈ S, finiteDivergence J i) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
          rw [hblockDiv]
    _ = (finiteCutFlux J S +
          (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j)) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
          rw [← hcombine]
    _ = finiteCutFlux J S +
          (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
          ring






end CRPCRD


/-- Complex-valued extension of the unrestricted finite regional
density-rate balance. For an arbitrary complex directed edge current
and an arbitrary complex vertex test function, the weighted regional
rate splits into antisymmetric internal transport, the symmetric
internal-current defect, and weighted outward boundary transport.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current, a complex vertex test function, and a finite vertex
region. No Hermiticity, antisymmetry, sign, or nonvanishing assumption
is required. -/
noncomputable def finiteComplexDivergence {n : ℕ}
    (J : Fin n → Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j, J i j

/-- Complex density derivative defined as minus the complex divergence. -/
noncomputable def finiteComplexDensityDerivative {n : ℕ}
    (J : Fin n → Fin n → ℂ) (i : Fin n) : ℂ :=
  -finiteComplexDivergence J i

/--
For arbitrary complex directed edge currents, the regional weighted
density rate is the sum of an antisymmetric transport pairing, a
symmetric internal defect, and the weighted outward boundary flux.
This is the complex-scalar finite graph identity without a Hermiticity
or antisymmetry restriction.
-/
theorem finiteComplexWeightedDensityDerivative_region_nonHermitian_internal_defect_split
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (φ : Fin n → ℂ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * finiteComplexDensityDerivative J i) =
      -(1 / 2 : ℂ) *
        (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) -
      (1 / 2 : ℂ) *
        (∑ i ∈ S, ∑ j ∈ S, φ i * (J i j + J j i)) -
      (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
  classical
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
        (1 / 2 : ℂ) *
          ((∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) +
            ∑ i ∈ S, ∑ j ∈ S, φ i * (J i j + J j i)) := by
    have hmul :
        (∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) =
          ∑ i ∈ S, ∑ j ∈ S, φ i * J i j := by
      simp_rw [Finset.mul_sum]
    rw [hmul, hexpand]
    ring
  have hsplit (i : Fin n) :
      (∑ j, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
    simpa using
      (Finset.sum_add_sum_compl
        (s := S) (f := fun j => J i j)).symm
  have hbase :
      (∑ i ∈ S, φ i * finiteComplexDensityDerivative J i) =
        -(∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) -
          (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
    calc
      (∑ i ∈ S, φ i * finiteComplexDensityDerivative J i) =
          ∑ i ∈ S, -(φ i * (∑ j, J i j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [finiteComplexDensityDerivative, finiteComplexDivergence]
      _ = ∑ i ∈ S,
            -(φ i *
              ((∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hsplit i]
      _ = -(∑ i ∈ S, φ i * (∑ j ∈ S, J i j)) -
            (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
            simp only [mul_add, neg_add, Finset.sum_add_distrib,
              Finset.sum_neg_distrib]
            ring
  rw [hinternal] at hbase
  rw [hbase]
  ring

/-- A finite partition gives an exact complex coarse-grained continuity
balance for an arbitrary antisymmetric complex directed edge current.
The weighted block density rate is the sum of the exterior complex
transport and the antisymmetric exchange between distinct blocks;
currents internal to each block cancel. The statement is complex-linear
and does not require the current to arise from a Hamiltonian.

**Assumptions:** finite vertex and block-index types, an antisymmetric
complex directed edge current, a finite region exactly partitioned by
pairwise disjoint blocks, and arbitrary complex block weights. No
positivity, Hermiticity, connectedness, or nonvanishing assumption is
required. -/
theorem finiteComplexDensityDerivative_partition_coarse_grained_balance
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (c : Fin m → ℂ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, c a *
        (∑ i ∈ R a, finiteComplexDensityDerivative J i)) =
      -(∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ Sᶜ, J i j)) -
        (1 / 2 : ℂ) *
          (∑ a ∈ A, ∑ b ∈ A,
            (c a - c b) *
              (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hblock (a : Fin m) :
      (∑ i ∈ R a, ∑ j ∈ S, J i j) =
        ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j := by
    have hinner (i : Fin n) :
        (∑ j ∈ A.biUnion R, J i j) =
          ∑ b ∈ A, ∑ j ∈ R b, J i j :=
      Finset.sum_biUnion
        (fun b hb d hd hbd =>
          hdisj b (Finset.mem_coe.mp hb) d
            (Finset.mem_coe.mp hd) hbd)
    rw [← hunion]
    simp_rw [hinner]
    rw [Finset.sum_comm]
  have hcross :
      (∑ a ∈ A, ∑ b ∈ A,
        c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
      -(∑ a ∈ A, ∑ b ∈ A,
        c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
    calc
      (∑ a ∈ A, ∑ b ∈ A,
          c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
        ∑ b ∈ A, ∑ a ∈ A,
          c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j) := by
            rw [Finset.sum_comm]
      _ = ∑ b ∈ A, ∑ a ∈ A,
          -(c b * (∑ i ∈ R b, ∑ j ∈ R a, J i j)) := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro a ha
            have hswap :
                (∑ i ∈ R a, ∑ j ∈ R b, J i j) =
                  -(∑ i ∈ R b, ∑ j ∈ R a, J i j) := by
              calc
                (∑ i ∈ R a, ∑ j ∈ R b, J i j) =
                    ∑ j ∈ R b, ∑ i ∈ R a, J i j := by
                      rw [Finset.sum_comm]
                _ = ∑ j ∈ R b, ∑ i ∈ R a, -J j i := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      apply Finset.sum_congr rfl
                      intro i hi
                      rw [hanti]
                _ = -(∑ j ∈ R b, ∑ i ∈ R a, J j i) := by
                      simp [Finset.sum_neg_distrib]
                _ = -(∑ i ∈ R b, ∑ j ∈ R a, J i j) := by
                      congr 1
            rw [hswap]
            ring
      _ = -(∑ b ∈ A, ∑ a ∈ A,
          c b * (∑ i ∈ R b, ∑ j ∈ R a, J i j)) := by
            simp only [Finset.sum_neg_distrib]
      _ = -(∑ a ∈ A, ∑ b ∈ A,
          c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
            congr 1
  have hsymm :
      (∑ a ∈ A, ∑ b ∈ A,
        (c a - c b) *
          (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
      2 * (∑ a ∈ A, c a *
        (∑ i ∈ R a, ∑ j ∈ S, J i j)) := by
    calc
      (∑ a ∈ A, ∑ b ∈ A,
          (c a - c b) *
            (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
        (∑ a ∈ A, ∑ b ∈ A,
          c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) -
        (∑ a ∈ A, ∑ b ∈ A,
          c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
            simp only [sub_mul, Finset.sum_sub_distrib]
      _ = 2 * (∑ a ∈ A, ∑ b ∈ A,
          c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) := by
            rw [hcross]
            ring
      _ = 2 * (∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ S, J i j)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Finset.mul_sum, ← hblock a]
  have hsplit (i : Fin n) :
      (∑ j, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
    exact (Finset.sum_add_sum_compl (s := S) (f := fun j => J i j)).symm
  have hrate :
      (∑ a ∈ A, c a *
          (∑ i ∈ R a, finiteComplexDensityDerivative J i)) =
      -(∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ S, J i j)) -
        (∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ Sᶜ, J i j)) := by
    simp only [finiteComplexDensityDerivative, finiteComplexDivergence]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, mul_add, mul_neg, neg_add,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  rw [hrate, hsymm]
  ring

namespace CRPCRD

/-- Exact coarse-grained balance for an arbitrary complex directed edge
current on a finite partition. The weighted block density rate splits
into exterior transport, antisymmetric transport between blocks, and
the symmetric internal-current defect. The last term records the
failure of current antisymmetry inside and across the partition.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, a finite region exactly covered by
pairwise disjoint blocks, and arbitrary complex block weights. No
Hermiticity, antisymmetry, positivity, connectedness, or
nonvanishing assumption is imposed. -/
theorem finiteComplexDensityDerivative_partition_nonHermitian_coarse_grained_balance
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (c : Fin m → ℂ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, c a *
        (∑ i ∈ R a, _root_.finiteComplexDensityDerivative J i)) =
      -(∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ Sᶜ, J i j)) -
        (1 / 2 : ℂ) *
          (∑ a ∈ A, ∑ b ∈ A,
            (c a - c b) *
              (∑ i ∈ R a, ∑ j ∈ R b, J i j)) -
        (1 / 2 : ℂ) *
          (∑ a ∈ A, ∑ b ∈ A,
            c a *
              (∑ i ∈ R a, ∑ j ∈ R b, (J i j + J j i))) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hblock (a : Fin m) :
      (∑ i ∈ R a, ∑ j ∈ S, J i j) =
        ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j := by
    have hinner (i : Fin n) :
        (∑ j ∈ A.biUnion R, J i j) =
          ∑ b ∈ A, ∑ j ∈ R b, J i j :=
      Finset.sum_biUnion
        (fun b hb d hd hbd =>
          hdisj b (Finset.mem_coe.mp hb) d
            (Finset.mem_coe.mp hd) hbd)
    rw [← hunion]
    simp_rw [hinner]
    rw [Finset.sum_comm]
  have htranspose :
      (∑ a ∈ A, ∑ b ∈ A,
        c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
      (∑ a ∈ A, ∑ b ∈ A,
        c a * (∑ i ∈ R a, ∑ j ∈ R b, J j i)) := by
    calc
      (∑ a ∈ A, ∑ b ∈ A,
          c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j)) =
        ∑ b ∈ A, ∑ a ∈ A,
          c b * (∑ i ∈ R a, ∑ j ∈ R b, J i j) := by
            rw [Finset.sum_comm]
      _ = ∑ b ∈ A, ∑ a ∈ A,
          c b * (∑ i ∈ R b, ∑ j ∈ R a, J j i) := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro a ha
            congr 1
            rw [Finset.sum_comm]
      _ = ∑ a ∈ A, ∑ b ∈ A,
          c a * (∑ i ∈ R a, ∑ j ∈ R b, J j i) := by
            rw [Finset.sum_comm]
  have hsymm :
      (∑ a ∈ A, ∑ b ∈ A,
        (c a - c b) *
          (∑ i ∈ R a, ∑ j ∈ R b, J i j)) +
      (∑ a ∈ A, ∑ b ∈ A,
        c a * (∑ i ∈ R a, ∑ j ∈ R b, (J i j + J j i))) =
      2 * (∑ a ∈ A, c a *
        (∑ i ∈ R a, ∑ j ∈ S, J i j)) := by
    have hmul :
        (∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ S, J i j)) =
        ∑ a ∈ A, ∑ b ∈ A,
          c a * (∑ i ∈ R a, ∑ j ∈ R b, J i j) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hblock a, Finset.mul_sum]
    rw [hmul]
    simp only [sub_mul, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [htranspose]
    ring
  have hsplit (i : Fin n) :
      (∑ j, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
    exact (Finset.sum_add_sum_compl (s := S) (f := fun j => J i j)).symm
  have hrate :
      (∑ a ∈ A, c a *
          (∑ i ∈ R a, _root_.finiteComplexDensityDerivative J i)) =
      -(∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ S, J i j)) -
        (∑ a ∈ A, c a *
          (∑ i ∈ R a, ∑ j ∈ Sᶜ, J i j)) := by
    simp only [_root_.finiteComplexDensityDerivative,
      _root_.finiteComplexDivergence]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, mul_add, mul_neg, neg_add,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  rw [hrate]
  linear_combination (1 / 2 : ℂ) * hsymm


/-- The symmetric-current defect of a finite complex coarse graining is
undetectable by every complex block test function exactly when its
aggregate vanishes on each individual block. This is a finite dual
separation principle: it does not require pointwise antisymmetry of the
directed current, only the vanishing of each block's total symmetric
current.

**Assumptions:** a finite block-index type, a finite vertex type, an
arbitrary complex directed edge current, and a finite family of blocks.
No disjointness, covering, Hermiticity, positivity, or nonvanishing
assumption is required. -/
theorem finiteComplexCoarseGrainedSymmetryDefect_invisible_iff_each_block_zero
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) :
    (∀ c : Fin m → ℂ,
      (∑ a ∈ A, c a *
        (∑ i ∈ R a, ∑ j ∈ S, (J i j + J j i))) = 0) ↔
    ∀ a ∈ A, (∑ i ∈ R a, ∑ j ∈ S, (J i j + J j i)) = 0 := by
  classical
  constructor
  · intro hall a ha
    have htest := hall (fun b => if b = a then (1 : ℂ) else 0)
    have hsum :
        (∑ b ∈ A, (if b = a then (1 : ℂ) else 0) *
          (∑ i ∈ R b, ∑ j ∈ S, (J i j + J j i))) =
          (∑ i ∈ R a, ∑ j ∈ S, (J i j + J j i)) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b hb hba
        simp [hba]
      · intro hnot
        exact (hnot ha).elim
    rw [hsum] at htest
    exact htest
  · intro h c
    apply Finset.sum_eq_zero
    intro a ha
    simp [h a ha]


/-- The symmetric-current defect aggregated over a finite partition is
invisible to every complex block weight exactly when each block has
zero total symmetric current against the whole partition. This is the
partition-resolved dual separation criterion; it strengthens the
single-region criterion by identifying the block-pair aggregate.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, a finite region exactly covered by
pairwise disjoint blocks. No Hermiticity, antisymmetry, positivity,
connectedness, or nonvanishing assumption is required. -/
theorem finiteComplexPartitionSymmetryDefect_invisible_iff_each_block_zero
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∀ c : Fin m → ℂ,
      (∑ a ∈ A, c a *
        (∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
          (J i j + J j i))) = 0) ↔
    ∀ a ∈ A,
      (∑ i ∈ R a, ∑ j ∈ S, (J i j + J j i)) = 0 := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hblock (a : Fin m) :
      (∑ i ∈ R a, ∑ j ∈ S, (J i j + J j i)) =
        ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
          (J i j + J j i) := by
    have hinner (i : Fin n) :
        (∑ j ∈ A.biUnion R, (J i j + J j i)) =
          ∑ b ∈ A, ∑ j ∈ R b, (J i j + J j i) :=
      Finset.sum_biUnion
        (fun b hb d hd hbd =>
          hdisj b (Finset.mem_coe.mp hb) d
            (Finset.mem_coe.mp hd) hbd)
    rw [← hunion]
    simp_rw [hinner]
    rw [Finset.sum_comm]
  have hdual :=
    finiteComplexCoarseGrainedSymmetryDefect_invisible_iff_each_block_zero
      J S A R
  constructor
  · intro hall
    apply hdual.mp
    intro c
    simpa only [← hblock] using hall c
  · intro hzero c
    have hvanish := (hdual.mpr hzero) c
    simpa only [hblock] using hvanish


/-- A finite weighted density-rate pairing is unchanged by coarsening
a disjoint finite partition: blocks with the same coarse label may be
merged, provided their test weight is the value assigned to that
label. This is an exact finite aggregation law and does not require
antisymmetry or any sign condition on the directed edge current.

**Assumptions:** finite vertex, fine-block, and coarse-label types; an
arbitrary real directed edge current; a finite region exactly covered
by pairwise disjoint fine blocks; and an arbitrary real weight on
coarse labels. The coarse partition is the image of the fine
partition under the specified labeling map. -/
theorem finiteDensityDerivative_partition_coarsening_invariant
    {n m k : ℕ} (J : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (d : Fin k → ℝ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ b ∈ A.image q,
      d b *
        (∑ i ∈ (A.filter (fun a => q a = b)).biUnion R,
          finiteDensityDerivative J i)) =
    ∑ a ∈ A,
      d (q a) * (∑ i ∈ R a, finiteDensityDerivative J i) := by
  classical
  have hfiber_disjoint :
      ∀ b ∈ A.image q, ∀ c ∈ A.image q, b ≠ c →
        Disjoint
          (A.filter (fun a => q a = b))
          (A.filter (fun a => q a = c)) := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro a hab hac
    have hab' : q a = b := (Finset.mem_filter.mp hab).2
    have hac' : q a = c := (Finset.mem_filter.mp hac).2
    exact hbc (hab'.symm.trans hac')
  have hfiber_union :
      (A.image q).biUnion (fun b => A.filter (fun a => q a = b)) = A := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_image]
    constructor
    · rintro ⟨b, ⟨a', ha', rfl⟩, ha, -⟩
      exact ha
    · intro ha
      exact ⟨q a, ⟨a, ha, rfl⟩, ha, rfl⟩
  have hblock (b : Fin k) :
      (∑ i ∈ (A.filter (fun a => q a = b)).biUnion R,
        finiteDensityDerivative J i) =
      ∑ a ∈ A.filter (fun a => q a = b),
        ∑ i ∈ R a, finiteDensityDerivative J i := by
    apply Finset.sum_biUnion
    intro a ha c hc hac
    apply hdisj a (Finset.mem_filter.mp ha |>.1)
      c (Finset.mem_filter.mp hc |>.1)
    intro h
    subst c
    exact hac rfl
  calc
    (∑ b ∈ A.image q,
        d b *
          (∑ i ∈ (A.filter (fun a => q a = b)).biUnion R,
            finiteDensityDerivative J i)) =
      ∑ b ∈ A.image q,
        ∑ a ∈ A.filter (fun a => q a = b),
          d b * (∑ i ∈ R a, finiteDensityDerivative J i) := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [hblock, ← Finset.mul_sum]
    _ =
      ∑ b ∈ A.image q,
        ∑ a ∈ A.filter (fun a => q a = b),
          d (q a) * (∑ i ∈ R a, finiteDensityDerivative J i) := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro a ha
            rw [(Finset.mem_filter.mp ha).2]
    _ =
      ∑ a ∈ A,
        d (q a) * (∑ i ∈ R a, finiteDensityDerivative J i) := by
          conv_rhs => rw [← hfiber_union]
          exact (Finset.sum_biUnion
            (fun b hb c hc hbc =>
              hfiber_disjoint b (Finset.mem_coe.mp hb) c
                (Finset.mem_coe.mp hc) hbc)).symm

/-- Iterated coarsening of a finite real density-rate partition agrees
with direct coarsening by the composite label map. This gives an
associativity law for finite aggregation: merging fine blocks by an
intermediate label and then merging those labels produces exactly the
same weighted pairing as assigning the composite label at once.

**Assumptions:** finite vertex, fine-block, intermediate-label, and
final-label types; an arbitrary real directed edge current; a finite
region exactly covered by pairwise disjoint fine blocks; and an
arbitrary real weight on final labels. No antisymmetry, positivity,
surjectivity, or nonvanishing assumption is imposed. -/
theorem finiteDensityDerivative_partition_iterated_coarsening_invariant
    {n m k l : ℕ} (J : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (q : Fin m → Fin k) (r : Fin k → Fin l)
    (d : Fin l → ℝ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ c ∈ (A.image q).image r,
      d c *
        (∑ i ∈
          ((A.image q).filter (fun b => r b = c)).biUnion
            (fun b => (A.filter (fun a => q a = b)).biUnion R),
          finiteDensityDerivative J i)) =
      ∑ a ∈ A,
        d (r (q a)) *
          (∑ i ∈ R a, finiteDensityDerivative J i) := by
  classical
  let B : Finset (Fin k) := A.image q
  let Q : Fin k → Finset (Fin n) :=
    fun b => (A.filter (fun a => q a = b)).biUnion R
  have hQcontained : ∀ b ∈ B, Q b ⊆ S := by
    intro b hb i hi
    obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
    exact hcontained a (Finset.mem_filter.mp ha).1 hia
  have hQcover : ∀ i ∈ S, ∃ b ∈ B, i ∈ Q b := by
    intro i hi
    obtain ⟨a, ha, hia⟩ := hcover i hi
    refine ⟨q a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    exact Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, hia⟩
  have hQdisj : ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
      Disjoint (Q b) (Q c) := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro i hib hic
    obtain ⟨a, hab, hia⟩ := Finset.mem_biUnion.mp hib
    obtain ⟨a', hac, hia'⟩ := Finset.mem_biUnion.mp hic
    have ha : a ∈ A := (Finset.mem_filter.mp hab).1
    have ha' : a' ∈ A := (Finset.mem_filter.mp hac).1
    have hqa : q a = b := (Finset.mem_filter.mp hab).2
    have hqa' : q a' = c := (Finset.mem_filter.mp hac).2
    by_cases haa' : a = a'
    · subst a'
      exact hbc (hqa.symm.trans hqa')
    · exact (Finset.disjoint_left.mp (hdisj a ha a' ha' haa')) hia hia'
  have hsecond :=
    finiteDensityDerivative_partition_coarsening_invariant
      J S B Q r d hQcontained hQcover hQdisj
  have hfirst :=
    finiteDensityDerivative_partition_coarsening_invariant
      J S A R q (fun b => d (r b)) hcontained hcover hdisj
  simpa [B, Q] using hsecond.trans hfirst

/-- A complex-valued density-rate pairing is invariant under
coarsening a disjoint finite partition. Fine blocks carrying the same
coarse label may be merged, and the resulting coarse weighted sum is
exactly the original fine weighted sum. This extends finite
coarse-graining invariance to arbitrary complex directed edge currents,
including non-Hermitian currents.

**Assumptions:** finite vertex, fine-block, and coarse-label types; an
arbitrary complex directed edge current; a finite region exactly
covered by pairwise disjoint fine blocks; and arbitrary complex
coarse-label weights. No antisymmetry, Hermiticity, positivity, or
nonvanishing assumption is imposed. -/
theorem finiteComplexDensityDerivative_partition_coarsening_invariant
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (d : Fin k → ℂ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ b ∈ A.image q,
      d b *
        (∑ i ∈ (A.filter (fun a => q a = b)).biUnion R,
          finiteComplexDensityDerivative J i)) =
    ∑ a ∈ A,
      d (q a) * (∑ i ∈ R a, finiteComplexDensityDerivative J i) := by
  classical
  have hfiber_disjoint :
      ∀ b ∈ A.image q, ∀ c ∈ A.image q, b ≠ c →
        Disjoint
          (A.filter (fun a => q a = b))
          (A.filter (fun a => q a = c)) := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro a hab hac
    have hab' : q a = b := (Finset.mem_filter.mp hab).2
    have hac' : q a = c := (Finset.mem_filter.mp hac).2
    exact hbc (hab'.symm.trans hac')
  have hfiber_union :
      (A.image q).biUnion (fun b => A.filter (fun a => q a = b)) = A := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_image]
    constructor
    · rintro ⟨b, ⟨a', ha', rfl⟩, ha, -⟩
      exact ha
    · intro ha
      exact ⟨q a, ⟨a, ha, rfl⟩, ha, rfl⟩
  have hblock (b : Fin k) :
      (∑ i ∈ (A.filter (fun a => q a = b)).biUnion R,
        finiteComplexDensityDerivative J i) =
      ∑ a ∈ A.filter (fun a => q a = b),
        ∑ i ∈ R a, finiteComplexDensityDerivative J i := by
    apply Finset.sum_biUnion
    intro a ha c hc hac
    apply hdisj a (Finset.mem_filter.mp ha |>.1)
      c (Finset.mem_filter.mp hc |>.1)
    intro h
    subst c
    exact hac rfl
  calc
    (∑ b ∈ A.image q,
        d b *
          (∑ i ∈ (A.filter (fun a => q a = b)).biUnion R,
            finiteComplexDensityDerivative J i)) =
      ∑ b ∈ A.image q,
        ∑ a ∈ A.filter (fun a => q a = b),
          d b * (∑ i ∈ R a, finiteComplexDensityDerivative J i) := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [hblock, ← Finset.mul_sum]
    _ =
      ∑ b ∈ A.image q,
        ∑ a ∈ A.filter (fun a => q a = b),
          d (q a) * (∑ i ∈ R a, finiteComplexDensityDerivative J i) := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro a ha
            rw [(Finset.mem_filter.mp ha).2]
    _ =
      ∑ a ∈ A,
        d (q a) * (∑ i ∈ R a, finiteComplexDensityDerivative J i) := by
          conv_rhs => rw [← hfiber_union]
          exact (Finset.sum_biUnion
            (fun b hb c hc hbc =>
              hfiber_disjoint b (Finset.mem_coe.mp hb) c
                (Finset.mem_coe.mp hc) hbc)).symm


/-- Iterated finite coarsening is exactly equivalent to direct coarsening
by the composite label map. First merge fine blocks with q, then merge
those intermediate blocks with r; the resulting weighted complex
density-rate pairing is unchanged and equals the original fine-block
pairing with weight d (r (q a)).

**Assumptions:** finite vertex, fine-block, intermediate-label, and
final-label types; an arbitrary complex directed edge current; a finite
region exactly covered by pairwise disjoint fine blocks; and an
arbitrary complex weight on final labels. No antisymmetry, Hermiticity,
positivity, surjectivity of either label map, or nonvanishing
assumption is imposed. -/
theorem finiteComplexDensityDerivative_partition_iterated_coarsening_invariant
    {n m k l : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (q : Fin m → Fin k) (r : Fin k → Fin l)
    (d : Fin l → ℂ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ c ∈ (A.image q).image r,
      d c *
        (∑ i ∈
          ((A.image q).filter (fun b => r b = c)).biUnion
            (fun b => (A.filter (fun a => q a = b)).biUnion R),
          finiteComplexDensityDerivative J i)) =
      ∑ a ∈ A,
        d (r (q a)) *
          (∑ i ∈ R a, finiteComplexDensityDerivative J i) := by
  classical
  let B : Finset (Fin k) := A.image q
  let Q : Fin k → Finset (Fin n) :=
    fun b => (A.filter (fun a => q a = b)).biUnion R
  have hQcontained : ∀ b ∈ B, Q b ⊆ S := by
    intro b hb i hi
    obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
    exact hcontained a (Finset.mem_filter.mp ha).1 hia
  have hQcover : ∀ i ∈ S, ∃ b ∈ B, i ∈ Q b := by
    intro i hi
    obtain ⟨a, ha, hia⟩ := hcover i hi
    refine ⟨q a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    exact Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, hia⟩
  have hQdisj : ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
      Disjoint (Q b) (Q c) := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro i hib hic
    obtain ⟨a, hab, hia⟩ := Finset.mem_biUnion.mp hib
    obtain ⟨a', hac, hia'⟩ := Finset.mem_biUnion.mp hic
    have ha : a ∈ A := (Finset.mem_filter.mp hab).1
    have ha' : a' ∈ A := (Finset.mem_filter.mp hac).1
    have hqa : q a = b := (Finset.mem_filter.mp hab).2
    have hqa' : q a' = c := (Finset.mem_filter.mp hac).2
    by_cases haa' : a = a'
    · subst a'
      exact hbc (hqa.symm.trans hqa')
    · exact (Finset.disjoint_left.mp (hdisj a ha a' ha' haa')) hia hia'
  have hsecond :=
    finiteComplexDensityDerivative_partition_coarsening_invariant
      J S B Q r d hQcontained hQcover hQdisj
  have hfirst :=
    finiteComplexDensityDerivative_partition_coarsening_invariant
      J S A R q (fun b => d (r b)) hcontained hcover hdisj
  simpa [B, Q] using hsecond.trans hfirst


/-- For an arbitrary finite complex directed edge current, invariance
of every regional weighted density-rate pairing under adding a
constant complex mode to the test function is equivalent to
vanishing of the total complex density rate inside that region.
This isolates the exact algebraic condition for complex
constant-mode cancellation without assuming Hermiticity or
antisymmetry.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current, and a finite vertex region. The complex test function
and added complex constant are universally quantified. No
Hermiticity, antisymmetry, sign, or nonvanishing assumption is
imposed. -/
theorem finiteComplexDensityDerivative_region_constant_shift_invariant_iff_zero_total
    {n : ℕ} (J : Fin n → Fin n → ℂ) (S : Finset (Fin n)) :
    (∀ (φ : Fin n → ℂ) (c : ℂ),
      (∑ i ∈ S, (φ i + c) * finiteComplexDensityDerivative J i) =
        ∑ i ∈ S, φ i * finiteComplexDensityDerivative J i) ↔
      (∑ i ∈ S, finiteComplexDensityDerivative J i) = 0 := by
  constructor
  · intro hinvariant
    have h := hinvariant (fun _ => 0) 1
    simpa using h
  · intro htotal φ c
    calc
      (∑ i ∈ S, (φ i + c) * finiteComplexDensityDerivative J i) =
          (∑ i ∈ S, φ i * finiteComplexDensityDerivative J i) +
            c * (∑ i ∈ S, finiteComplexDensityDerivative J i) := by
              simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i ∈ S, φ i * finiteComplexDensityDerivative J i := by
            simp [htotal]


/-- Net complex current leaving a finite region of vertices. -/
noncomputable def finiteComplexCutFlux {n : ℕ}
    (J : Fin n → Fin n → ℂ) (S : Finset (Fin n)) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, J i j


/-- For an arbitrary finite complex directed edge current, the sum
of the outward fluxes of a region and its complement is exactly the
cross-boundary symmetric-current defect. Thus complement fluxes are
opposites precisely when this aggregate defect vanishes; pointwise
antisymmetry is sufficient but is not assumed here.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current, and a finite vertex region. No antisymmetry, Hermiticity,
positivity, or nonvanishing assumption is required. -/
theorem finiteComplexCutFlux_complement_defect
    {n : ℕ} (J : Fin n → Fin n → ℂ) (S : Finset (Fin n)) :
    finiteComplexCutFlux J Sᶜ + finiteComplexCutFlux J S =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, (J i j + J j i) := by
  classical
  unfold finiteComplexCutFlux
  have hcomp : (Sᶜ)ᶜ = S := by
    ext x
    simp
  rw [hcomp]
  have hswap :
      (∑ i ∈ Sᶜ, ∑ j ∈ S, J i j) =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, J j i := by
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [Finset.sum_add_distrib]
  ring


/-- For an arbitrary finite complex directed edge current, the
complementary outward fluxes are negatives exactly when the aggregate
symmetric-current defect across their shared boundary vanishes. This
is a boundary-level necessary-and-sufficient criterion and does not
require pointwise antisymmetry.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current, and a finite vertex region. No pointwise antisymmetry,
Hermiticity, positivity, or nonvanishing assumption is required. -/
theorem finiteComplexCutFlux_complement_antisymmetry_iff_boundary_symmetric_defect_zero
    {n : ℕ} (J : Fin n → Fin n → ℂ) (S : Finset (Fin n)) :
    finiteComplexCutFlux J Sᶜ = -finiteComplexCutFlux J S ↔
      (∑ i ∈ S, ∑ j ∈ Sᶜ, (J i j + J j i)) = 0 := by
  have h := finiteComplexCutFlux_complement_defect J S
  constructor
  · intro hflux
    calc
      (∑ i ∈ S, ∑ j ∈ Sᶜ, (J i j + J j i)) =
          finiteComplexCutFlux J Sᶜ + finiteComplexCutFlux J S :=
        h.symm
      _ = 0 := by rw [hflux]; simp
  · intro hdefect
    have hsum :
        finiteComplexCutFlux J Sᶜ + finiteComplexCutFlux J S = 0 := by
      rw [h]
      exact hdefect
    exact (eq_neg_iff_add_eq_zero).2 hsum

/-- For an antisymmetric finite complex edge current, the sum of
divergences over a region is exactly its outward complex cut flux.
All internal directed-edge contributions cancel in reverse pairs.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current satisfying pairwise antisymmetry, and a finite vertex
region. No Hermiticity, positivity, or nonvanishing assumption is
required. -/
theorem finiteComplexDivergence_sum_eq_cutFlux
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    ∑ i ∈ S, finiteComplexDivergence J i =
      finiteComplexCutFlux J S := by
  classical
  have hdisj : Disjoint S Sᶜ := by
    exact Finset.disjoint_left.mpr (by
      intro a ha
      simp [ha])
  have hsplit (i : Fin n) :
      (∑ j, J i j) =
        (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
    calc
      (∑ j, J i j) = ∑ j ∈ S ∪ Sᶜ, J i j := by
        rw [Finset.union_compl]
      _ = (∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j) := by
        rw [Finset.sum_union hdisj]
  have hinternal :
      (∑ i ∈ S, ∑ j ∈ S, J i j) = 0 := by
    let I : ℂ := ∑ i ∈ S, ∑ j ∈ S, J i j
    have hswap : I = ∑ i ∈ S, ∑ j ∈ S, J j i := by
      dsimp [I]
      rw [Finset.sum_comm]
    have hneg : (∑ i ∈ S, ∑ j ∈ S, J j i) = -I := by
      calc
        (∑ i ∈ S, ∑ j ∈ S, J j i) =
            ∑ i ∈ S, ∑ j ∈ S, -J i j := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              exact hanti i j
        _ = -I := by simp [I, Finset.sum_neg_distrib]
    have hI : I = -I := hswap.trans hneg
    have htwo : (2 : ℂ) * I = 0 := by
      linear_combination hI
    change I = 0
    exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      (by simpa using htwo))
  unfold finiteComplexDivergence finiteComplexCutFlux
  calc
    (∑ i ∈ S, ∑ j, J i j) =
        ∑ i ∈ S,
          ((∑ j ∈ S, J i j) + (∑ j ∈ Sᶜ, J i j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hsplit i
    _ = (∑ i ∈ S, ∑ j ∈ S, J i j) +
        (∑ i ∈ S, ∑ j ∈ Sᶜ, J i j) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, J i j := by rw [hinternal]; simp

/-- Under antisymmetry, invariance of every complex regional weighted
density-rate pairing under addition of a constant complex test mode
is equivalent to zero outward complex boundary flux. This is the
complex finite control-volume criterion.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current satisfying pairwise antisymmetry, and a finite vertex
region. The complex test function and constant are universally
quantified. No Hermiticity, positivity, or nonvanishing assumption
is required. -/
theorem finiteComplexDensityDerivative_region_constant_shift_invariant_iff_cutFlux_zero
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    (∀ (φ : Fin n → ℂ) (c : ℂ),
      (∑ i ∈ S, (φ i + c) * finiteComplexDensityDerivative J i) =
        ∑ i ∈ S, φ i * finiteComplexDensityDerivative J i) ↔
      finiteComplexCutFlux J S = 0 := by
  have hdiv := finiteComplexDivergence_sum_eq_cutFlux J hanti S
  have htotal_eq :
      (∑ i ∈ S, finiteComplexDensityDerivative J i) =
        -finiteComplexCutFlux J S := by
    simp only [finiteComplexDensityDerivative, Finset.sum_neg_distrib, hdiv]
  constructor
  · intro hinvariant
    have hzero :=
      (finiteComplexDensityDerivative_region_constant_shift_invariant_iff_zero_total
        J S).mp hinvariant
    rw [htotal_eq] at hzero
    exact neg_eq_zero.mp hzero
  · intro hflux
    apply (finiteComplexDensityDerivative_region_constant_shift_invariant_iff_zero_total
      J S).mpr
    rw [htotal_eq, hflux, neg_zero]

/-- The complex outward flux of a union plus that of the intersection
equals the sum of the two individual complex outward fluxes. This
modularity law allows arbitrary overlap between the two finite regions.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current satisfying pairwise antisymmetry, and two finite vertex
regions. No Hermiticity, positivity, or nonvanishing assumption is
required. -/
theorem finiteComplexCutFlux_union_intersection
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (S T : Finset (Fin n)) :
    finiteComplexCutFlux J (S ∪ T) +
        finiteComplexCutFlux J (S ∩ T) =
      finiteComplexCutFlux J S + finiteComplexCutFlux J T := by
  classical
  rw [← finiteComplexDivergence_sum_eq_cutFlux J hanti (S ∪ T),
    ← finiteComplexDivergence_sum_eq_cutFlux J hanti (S ∩ T),
    ← finiteComplexDivergence_sum_eq_cutFlux J hanti S,
    ← finiteComplexDivergence_sum_eq_cutFlux J hanti T]
  exact Finset.sum_union_inter

/-- For an arbitrary finite complex directed edge current, the
outward flux of a disjoint union is the sum of the two individual
outward fluxes minus the symmetric current defect across their
shared interface. This identifies exactly why ordinary flux
additivity can fail without antisymmetry.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current, and two disjoint finite vertex regions. No
antisymmetry, Hermiticity, positivity, or nonvanishing assumption
is imposed. -/
theorem finiteComplexCutFlux_disjoint_union_defect
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (S T : Finset (Fin n)) (hST : Disjoint S T) :
    finiteComplexCutFlux J (S ∪ T) +
        (∑ i ∈ S, ∑ j ∈ T, (J i j + J j i)) =
      finiteComplexCutFlux J S + finiteComplexCutFlux J T := by
  classical
  have hregion (R : Finset (Fin n)) :
      (∑ i ∈ R, finiteComplexDivergence J i) =
        finiteComplexCutFlux J R +
          ∑ i ∈ R, ∑ j ∈ R, J i j := by
    unfold finiteComplexDivergence finiteComplexCutFlux
    calc
      (∑ i ∈ R, ∑ j, J i j) =
          ∑ i ∈ R,
            ((∑ j ∈ R, J i j) + (∑ j ∈ Rᶜ, J i j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact (Finset.sum_add_sum_compl
                (s := R) (f := fun j => J i j)).symm
      _ = (∑ i ∈ R, ∑ j ∈ R, J i j) +
          (∑ i ∈ R, ∑ j ∈ Rᶜ, J i j) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ i ∈ R, ∑ j ∈ Rᶜ, J i j) +
          (∑ i ∈ R, ∑ j ∈ R, J i j) := by ring
  have hinter :
      (∑ i ∈ S ∪ T, ∑ j ∈ S ∪ T, J i j) =
        (∑ i ∈ S, ∑ j ∈ S, J i j) +
          (∑ i ∈ S, ∑ j ∈ T, J i j) +
          (∑ i ∈ T, ∑ j ∈ S, J i j) +
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by
    have hinner (i : Fin n) :
        (∑ j ∈ S ∪ T, J i j) =
          (∑ j ∈ S, J i j) + (∑ j ∈ T, J i j) :=
      Finset.sum_union hST
    calc
      (∑ i ∈ S ∪ T, ∑ j ∈ S ∪ T, J i j) =
          (∑ i ∈ S, ∑ j ∈ S ∪ T, J i j) +
            (∑ i ∈ T, ∑ j ∈ S ∪ T, J i j) := by
              rw [Finset.sum_union hST]
      _ = (∑ i ∈ S,
            ((∑ j ∈ S, J i j) + (∑ j ∈ T, J i j))) +
          (∑ i ∈ T,
            ((∑ j ∈ S, J i j) + (∑ j ∈ T, J i j))) := by
              simp_rw [hinner]
      _ = (∑ i ∈ S, ∑ j ∈ S, J i j) +
          (∑ i ∈ S, ∑ j ∈ T, J i j) +
          (∑ i ∈ T, ∑ j ∈ S, J i j) +
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            ring
  have hdiv :
      (∑ i ∈ S ∪ T, finiteComplexDivergence J i) =
        (∑ i ∈ S, finiteComplexDivergence J i) +
          (∑ i ∈ T, finiteComplexDivergence J i) := by
    rw [Finset.sum_union hST]
  rw [hregion (S ∪ T), hregion S, hregion T, hinter] at hdiv
  have hswap :
      (∑ i ∈ S, ∑ j ∈ T, J j i) =
        ∑ i ∈ T, ∑ j ∈ S, J i j :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib]
  linear_combination hdiv + hswap


/-- The union/intersection modularity law for complex cut fluxes
has an exact defect formula even when the directed current is not
antisymmetric. The correction is the symmetric-current defect across
the two exclusive parts of the regions; shared vertices contribute
only through the common intersection.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current, and two arbitrary finite vertex regions. No
antisymmetry, disjointness, Hermiticity, positivity, or
nonvanishing assumption is required. -/
theorem finiteComplexCutFlux_union_intersection_defect
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (S T : Finset (Fin n)) :
    finiteComplexCutFlux J (S ∪ T) +
        finiteComplexCutFlux J (S ∩ T) +
        (∑ i ∈ S \ T, ∑ j ∈ T \ S, (J i j + J j i)) =
      finiteComplexCutFlux J S + finiteComplexCutFlux J T := by
  classical
  let C : Finset (Fin n) := S ∩ T
  let A : Finset (Fin n) := S \ T
  let B : Finset (Fin n) := T \ S
  have hSC : C ∪ A = S := by
    ext i
    simp only [C, A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hTC : C ∪ B = T := by
    ext i
    simp only [C, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hUC : (C ∪ A) ∪ B = S ∪ T := by
    ext i
    simp only [C, A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hCB : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro i hiC hiB
    exact (Finset.mem_sdiff.mp hiB).2 (Finset.mem_inter.mp hiC).1
  have hCAB : Disjoint (C ∪ A) B := by
    apply Finset.disjoint_left.mpr
    intro i hiCA hiB
    rcases Finset.mem_union.mp hiCA with hiC | hiA
    · exact (Finset.mem_sdiff.mp hiB).2 (Finset.mem_inter.mp hiC).1
    · exact (Finset.mem_sdiff.mp hiA).2 (Finset.mem_sdiff.mp hiB).1
  have hcross :
      (∑ i ∈ C ∪ A, ∑ j ∈ B, (J i j + J j i)) =
        (∑ i ∈ C, ∑ j ∈ B, (J i j + J j i)) +
          (∑ i ∈ A, ∑ j ∈ B, (J i j + J j i)) := by
    rw [Finset.sum_union (Finset.disjoint_left.mpr (by
      intro i hiC hiA
      exact (Finset.mem_sdiff.mp hiA).2 (Finset.mem_inter.mp hiC).2))]
  have hCBflux :=
    finiteComplexCutFlux_disjoint_union_defect J C B hCB
  rw [hTC] at hCBflux
  have hCABflux :=
    finiteComplexCutFlux_disjoint_union_defect J (C ∪ A) B hCAB
  rw [hcross, hUC, hSC] at hCABflux
  linear_combination hCABflux - hCBflux


/-- For an arbitrary finite complex directed edge current, the
union-intersection cut-flux modularity identity holds exactly when
the symmetric-current defect summed across the two exclusive
subregions vanishes. Shared vertices do not enter this correction.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current, and two arbitrary finite vertex regions. No
antisymmetry, disjointness, Hermiticity, positivity, or
nonvanishing assumption is required. -/
theorem finiteComplexCutFlux_union_intersection_modular_iff_exclusive_boundary_defect_zero
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (S T : Finset (Fin n)) :
    finiteComplexCutFlux J (S ∪ T) +
        finiteComplexCutFlux J (S ∩ T) =
      finiteComplexCutFlux J S + finiteComplexCutFlux J T ↔
      (∑ i ∈ S \ T, ∑ j ∈ T \ S, (J i j + J j i)) = 0 := by
  have h := finiteComplexCutFlux_union_intersection_defect J S T
  constructor
  · intro hmod
    have hsum :
        finiteComplexCutFlux J (S ∪ T) +
            finiteComplexCutFlux J (S ∩ T) +
            (∑ i ∈ S \ T, ∑ j ∈ T \ S, (J i j + J j i)) =
          finiteComplexCutFlux J S + finiteComplexCutFlux J T := h
    rw [hmod] at hsum
    calc
      (∑ i ∈ S \ T, ∑ j ∈ T \ S, (J i j + J j i)) =
          (finiteComplexCutFlux J S + finiteComplexCutFlux J T) -
            (finiteComplexCutFlux J (S ∪ T) +
              finiteComplexCutFlux J (S ∩ T)) := by
                linear_combination hsum + hmod
      _ = 0 := by rw [hmod]; ring
  · intro hdefect
    calc
      finiteComplexCutFlux J (S ∪ T) +
          finiteComplexCutFlux J (S ∩ T) =
        finiteComplexCutFlux J (S ∪ T) +
          finiteComplexCutFlux J (S ∩ T) +
            (∑ i ∈ S \ T, ∑ j ∈ T \ S, (J i j + J j i)) := by
              rw [hdefect]
              simp
      _ = finiteComplexCutFlux J S + finiteComplexCutFlux J T := h


/-- Under antisymmetry of the complex edge current, the weighted
regional density rate splits exactly into internal antisymmetric
transport and weighted outward boundary flux; the symmetric-current
defect in the unrestricted complex identity vanishes.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current satisfying pairwise antisymmetry, a complex vertex test
function, and a finite vertex region. No Hermiticity, positivity,
connectedness, or nonvanishing assumption is required. -/
theorem finiteComplexWeightedDensityDerivative_region_antisymmetric_internal_boundary_split
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (φ : Fin n → ℂ) (S : Finset (Fin n)) :
    (∑ i ∈ S, φ i * _root_.finiteComplexDensityDerivative J i) =
      -(1 / 2 : ℂ) *
        (∑ i ∈ S, ∑ j ∈ S, (φ i - φ j) * J i j) -
      (∑ i ∈ S, φ i * (∑ j ∈ Sᶜ, J i j)) := by
  classical
  have hdefect :
      (∑ i ∈ S, ∑ j ∈ S, φ i * (J i j + J j i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [hanti i j]
    ring
  rw [_root_.finiteComplexWeightedDensityDerivative_region_nonHermitian_internal_defect_split
    J φ S]
  rw [hdefect]
  ring


/-- The complex outward flux of a finite disjoint union is the sum
of the outward fluxes of its blocks. Internal interfaces cancel
because the directed complex edge current is antisymmetric.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current satisfying pairwise antisymmetry, a finite block index
type, a finite family of vertex regions, and pairwise disjointness of
distinct indexed blocks. No Hermiticity, positivity, or
nonvanishing assumption is required. -/
theorem finiteComplexCutFlux_finite_partition_additive
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n))
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, finiteComplexCutFlux J (R a)) =
      finiteComplexCutFlux J (A.biUnion R) := by
  classical
  calc
    (∑ a ∈ A, finiteComplexCutFlux J (R a)) =
        ∑ a ∈ A, ∑ i ∈ R a, finiteComplexDivergence J i := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [← finiteComplexDivergence_sum_eq_cutFlux J hanti (R a)]
    _ = ∑ i ∈ A.biUnion R, finiteComplexDivergence J i := by
          exact (Finset.sum_biUnion hdisj).symm
    _ = finiteComplexCutFlux J (A.biUnion R) := by
          rw [finiteComplexDivergence_sum_eq_cutFlux J hanti]




/-- For an arbitrary finite complex directed current, the sum of the
outward fluxes of a finite disjoint partition differs from the flux of
the union by exactly the directed current carried between distinct
blocks. The correction is written as the total ordered block-pair
current minus the within-block current.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, and a finite region exactly covered by
pairwise disjoint blocks. No antisymmetry, Hermiticity, positivity,
connectedness, or nonvanishing assumption is imposed. -/
theorem finiteComplexCutFlux_finite_partition_cross_current
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, finiteComplexCutFlux J (R a)) =
      finiteComplexCutFlux J S +
        (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hflux (T : Finset (Fin n)) :
      finiteComplexCutFlux J T =
        (∑ i ∈ T, finiteComplexDivergence J i) -
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by
    unfold finiteComplexCutFlux finiteComplexDivergence
    have hsplit (i : Fin n) :
        (∑ j ∈ Tᶜ, J i j) =
          (∑ j, J i j) - (∑ j ∈ T, J i j) := by
      have hsum :
          (∑ j, J i j) =
            (∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j) := by
        calc
          (∑ j, J i j) = ∑ j ∈ T ∪ Tᶜ, J i j := by
            rw [Finset.union_compl]
          _ = (∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j) := by
            exact Finset.sum_union (disjoint_compl_right)
      exact (eq_sub_iff_add_eq).2 (by
        simpa [add_comm] using hsum.symm)
    calc
      (∑ i ∈ T, ∑ j ∈ Tᶜ, J i j) =
          ∑ i ∈ T,
            ((∑ j, J i j) - (∑ j ∈ T, J i j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hsplit i
      _ = (∑ i ∈ T, ∑ j, J i j) -
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by
            rw [Finset.sum_sub_distrib]
  have hblockDiv :
      (∑ a ∈ A, ∑ i ∈ R a, finiteComplexDivergence J i) =
        ∑ i ∈ S, finiteComplexDivergence J i := by
    rw [← hunion]
    exact (Finset.sum_biUnion hdisj).symm
  have hpair :
      (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) =
        ∑ i ∈ S, ∑ j ∈ S, J i j := by
    calc
      (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) =
          ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ S, J i j := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← hunion]
            exact (Finset.sum_biUnion hdisj).symm
      _ = ∑ i ∈ S, ∑ j ∈ S, J i j := by
            rw [← hunion]
            exact (Finset.sum_biUnion hdisj).symm
  have hcombine :
      finiteComplexCutFlux J S +
          (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) =
        ∑ i ∈ S, finiteComplexDivergence J i := by
    rw [hflux S, hpair]
    simp
  calc
    (∑ a ∈ A, finiteComplexCutFlux J (R a)) =
        ∑ a ∈ A,
          ((∑ i ∈ R a, finiteComplexDivergence J i) -
            (∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
              apply Finset.sum_congr rfl
              intro a ha
              exact hflux (R a)
    _ = (∑ a ∈ A, ∑ i ∈ R a, finiteComplexDivergence J i) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ i ∈ S, finiteComplexDivergence J i) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
          rw [hblockDiv]
    _ = (finiteComplexCutFlux J S +
          (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j)) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
          rw [← hcombine]
    _ = finiteComplexCutFlux J S +
          (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) -
        (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
          ring



/-- For an arbitrary complex directed current on a finite disjoint
partition, additivity of the block outward cut fluxes is equivalent
to equality between the total ordered block-pair current and the
within-block current. This is an exact criterion: nonzero interface
currents may cancel in the aggregate, so pointwise antisymmetry is
not required.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, a finite region exactly covered by
pairwise disjoint blocks, and no further condition on the current. -/
theorem finiteComplexCutFlux_finite_partition_additive_iff_aggregate_cross_current_matches_internal_current
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, finiteComplexCutFlux J (R a)) =
      finiteComplexCutFlux J S ↔
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) =
      (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
  classical
  have h := finiteComplexCutFlux_finite_partition_cross_current
    J S A R hcontained hcover hdisj
  constructor
  · intro hsum
    rw [hsum] at h
    linear_combination -h
  · intro hcross
    calc
      (∑ a ∈ A, finiteComplexCutFlux J (R a)) =
          finiteComplexCutFlux J S +
            (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j) -
            (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j) := h
      _ = finiteComplexCutFlux J S := by rw [hcross]; ring


/-- For an arbitrary complex directed current on a finite disjoint
partition, additivity of the block cut fluxes is equivalent to the
vanishing of the aggregate symmetric-current defect across distinct
blocks. This criterion permits nonzero interface currents that cancel
only after summing over all ordered block pairs.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, a finite region exactly covered by
pairwise disjoint blocks. No antisymmetry, Hermiticity, positivity,
connectedness, or nonvanishing assumption is imposed. -/
theorem finiteComplexCutFlux_finite_partition_additive_iff_symmetric_interface_defect_zero
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, finiteComplexCutFlux J (R a)) =
      finiteComplexCutFlux J S ↔
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
      (J i j + J j i)) =
      (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a,
        (J i j + J j i)) := by
  classical
  let C : ℂ :=
    ∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b, J i j
  let I : ℂ :=
    ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J i j
  have hbase := finiteComplexCutFlux_finite_partition_cross_current
    J S A R hcontained hcover hdisj
  have hreverse :
      (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
        J j i) = C := by
    dsimp [C]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
  have hwithinReverse :
      (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a, J j i) = I := by
    dsimp [I]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
  have hpair :
      (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
        (J i j + J j i)) = 2 * C := by
    simp_rw [Finset.sum_add_distrib]
    dsimp [C]
    rw [hreverse]
    ring
  have hdiag :
      (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a,
        (J i j + J j i)) = 2 * I := by
    simp_rw [Finset.sum_add_distrib]
    dsimp [I]
    rw [hwithinReverse]
    ring
  constructor
  · intro hadd
    rw [hadd] at hbase
    have hci : C = I := by
      dsimp [C, I] at hbase ⊢
      linear_combination -hbase
    rw [hpair, hdiag, hci]
  · intro hsym
    have hci : C = I := by
      rw [hpair, hdiag] at hsym
      dsimp [C, I] at hsym ⊢
      linear_combination hsym / 2
    dsimp [C, I] at hci
    linear_combination hbase + hci


/-- For a finite disjoint partition, the total symmetric-current
defect on the region is exactly the sum of all ordered block-pair
defects. Thus the region-level defect is reconstructed without loss
from the complete finite matrix of block-to-block defects.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, a finite region exactly covered by
pairwise disjoint blocks. No Hermiticity, antisymmetry, positivity,
connectedness, or nonvanishing assumption is required. -/
theorem finiteComplexPartitionSymmetryDefect_total_eq_block_pair_sum
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
      (J i j + J j i)) =
      ∑ i ∈ S, ∑ j ∈ S, (J i j + J j i) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hinner (i : Fin n) :
      (∑ j ∈ A.biUnion R, (J i j + J j i)) =
        ∑ b ∈ A, ∑ j ∈ R b, (J i j + J j i) :=
    Finset.sum_biUnion
      (fun b hb d hd hbd =>
        hdisj b (Finset.mem_coe.mp hb) d
          (Finset.mem_coe.mp hd) hbd)
  have houter (j : Fin n) :
      (∑ i ∈ A.biUnion R, (J i j + J j i)) =
        ∑ a ∈ A, ∑ i ∈ R a, (J i j + J j i) :=
    Finset.sum_biUnion
      (fun a ha b hb hab =>
        hdisj a (Finset.mem_coe.mp ha) b
          (Finset.mem_coe.mp hb) hab)
  calc
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
        (J i j + J j i)) =
        ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ S, (J i j + J j i) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp_rw [← hunion, hinner]
          exact Finset.sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S, (J i j + J j i) := by
          rw [← hunion, ← Finset.sum_biUnion
            (fun a ha b hb hab =>
              hdisj a (Finset.mem_coe.mp ha) b
                (Finset.mem_coe.mp hb) hab)]


/-- Two-sided weighted reconstruction of the symmetric-current defect
over a finite disjoint partition. Independent real observables are
attached to the source and target vertices, so the identity preserves
the full bilinear vertex weighting when the region is decomposed into
ordered block pairs.

**Assumptions:** finite vertex and block-index types, an arbitrary
real directed edge current, two arbitrary real vertex weights, and a
finite region exactly covered by pairwise disjoint blocks. No
antisymmetry, sign, positivity, or nonvanishing assumption is imposed. -/
theorem finitePartitionTwoSidedWeightedSymmetryDefect_total_eq_block_pair_sum
    {n m : ℕ} (J : Fin n → Fin n → ℝ)
    (φ ψ : Fin n → ℝ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n))
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
      φ i * ψ j * (J i j + J j i)) =
      ∑ i ∈ S, ∑ j ∈ S,
        φ i * ψ j * (J i j + J j i) := by
  classical
  have hunion : A.biUnion R = S := by
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hi⟩
      exact hcontained a ha hi
    · intro hi
      obtain ⟨a, ha, hi⟩ := hcover i hi
      exact ⟨a, ha, hi⟩
  have hinner (i : Fin n) :
      (∑ j ∈ S, φ i * ψ j * (J i j + J j i)) =
        ∑ b ∈ A, ∑ j ∈ R b,
          φ i * ψ j * (J i j + J j i) := by
    rw [← hunion]
    exact Finset.sum_biUnion
      (fun b hb d hd hbd =>
        hdisj b (Finset.mem_coe.mp hb) d
          (Finset.mem_coe.mp hd) hbd)
  calc
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
        φ i * ψ j * (J i j + J j i)) =
      ∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ S,
        φ i * ψ j * (J i j + J j i) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp_rw [hinner]
          exact Finset.sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S,
        φ i * ψ j * (J i j + J j i) := by
          rw [← hunion, ← Finset.sum_biUnion
            (fun a ha b hb hab =>
              hdisj a (Finset.mem_coe.mp ha) b
                (Finset.mem_coe.mp hb) hab)]


/-- A two-sided complex block-weighted symmetric-current defect
vanishes for every independent pair of block observables if and only
if every ordered block-pair defect vanishes separately. This is a
finite bilinear dual-separation theorem: independent source and target
weights recover every entry of the block-pair defect matrix.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, and an arbitrary finite family of
vertex blocks. No disjointness, covering, containment, Hermiticity,
antisymmetry, positivity, or nonvanishing assumption is required. -/
theorem finiteComplexTwoSidedWeightedSymmetryDefect_invisible_iff_each_block_pair_zero
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n)) :
    (∀ (φ ψ : Fin m → ℂ),
      (∑ a ∈ A, ∑ b ∈ A,
        φ a * ψ b *
          (∑ i ∈ R a, ∑ j ∈ R b, (J i j + J j i))) = 0) ↔
    ∀ a ∈ A, ∀ b ∈ A,
      (∑ i ∈ R a, ∑ j ∈ R b, (J i j + J j i)) = 0 := by
  classical
  constructor
  · intro hall a ha b hb
    have htest := hall
      (fun x => if x = a then (1 : ℂ) else 0)
      (fun x => if x = b then (1 : ℂ) else 0)
    have hsum :
        (∑ x ∈ A, ∑ y ∈ A,
          (if x = a then (1 : ℂ) else 0) *
            (if y = b then (1 : ℂ) else 0) *
            (∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i))) =
          ∑ i ∈ R a, ∑ j ∈ R b, (J i j + J j i) := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro y hy hyb
          simp [hyb]
        · intro hnot
          exact (hnot hb).elim
      · intro x hx hxa
        simp [hxa]
      · intro hnot
        exact (hnot ha).elim
    rw [hsum] at htest
    exact htest
  · intro hzero φ ψ
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    simp [hzero a ha b hb]


 
/-- For a finite family of vertex blocks grouped by a finite coarse
label map, the two-sided symmetric-current defect is invisible to every
independent pair of complex coarse-label weights exactly when each
ordered pair of coarse-label classes has zero aggregate defect. Thus
coarse observables detect precisely the block-pair defect matrix after
aggregation within label fibers.

**Assumptions:** finite vertex, block, and coarse-label types; an
arbitrary complex directed edge current; an arbitrary finite family
of vertex blocks; and an arbitrary coarse-label map. No disjointness,
covering, containment, Hermiticity, antisymmetry, positivity, or
nonvanishing assumption is required. -/
theorem finiteComplexCoarseGrainedTwoSidedSymmetryDefect_invisible_iff_each_label_pair_zero
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n))
    (q : Fin m → Fin k) :
    (∀ (φ ψ : Fin k → ℂ),
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        φ a * ψ b *
          (∑ x ∈ A.filter (fun x => q x = a),
            ∑ y ∈ A.filter (fun y => q y = b),
              ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i))) = 0) ↔
    ∀ a ∈ A.image q, ∀ b ∈ A.image q,
      (∑ x ∈ A.filter (fun x => q x = a),
        ∑ y ∈ A.filter (fun y => q y = b),
          ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i)) = 0 := by
  classical
  constructor
  · intro hall a ha b hb
    have htest := hall
      (fun x => if x = a then (1 : ℂ) else 0)
      (fun x => if x = b then (1 : ℂ) else 0)
    have hsum :
        (∑ x ∈ A.image q, ∑ y ∈ A.image q,
          (if x = a then (1 : ℂ) else 0) *
            (if y = b then (1 : ℂ) else 0) *
            (∑ u ∈ A.filter (fun u => q u = x),
              ∑ v ∈ A.filter (fun v => q v = y),
                ∑ i ∈ R u, ∑ j ∈ R v, (J i j + J j i))) =
          (∑ x ∈ A.filter (fun x => q x = a),
            ∑ y ∈ A.filter (fun y => q y = b),
              ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i)) := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro y hy hyb
          simp [hyb]
        · intro hnot
          exact (hnot hb).elim
      · intro x hx hxa
        simp [hxa]
      · intro hnot
        exact (hnot ha).elim
    rw [hsum] at htest
    exact htest
  · intro hzero φ ψ
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    simp [hzero a ha b hb]

/-- A single common complex coarse-label observable detects the
quadratic symmetric part of the coarse block-defect matrix. Since the
two-sided current defect makes that matrix symmetric, vanishing of
every diagonal quadratic probe is equivalent to vanishing of every
ordered coarse-label pair defect. This is the finite polarization
principle for coarse-grained two-sided defects.

**Assumptions:** finite vertex, block-index, and coarse-label types;
an arbitrary complex directed edge current; an arbitrary finite
family of vertex blocks; and an arbitrary coarse-label map. No
disjointness, covering, containment, Hermiticity, antisymmetry,
positivity, or nonvanishing assumption is imposed. -/
theorem finiteComplexCoarseGrainedQuadraticSymmetryDefect_invisible_iff_each_label_pair_zero
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n))
    (q : Fin m → Fin k) :
    (∀ φ : Fin k → ℂ,
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        φ a * φ b *
          (∑ x ∈ A.filter (fun x => q x = a),
            ∑ y ∈ A.filter (fun y => q y = b),
              ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i))) = 0) ↔
    ∀ a ∈ A.image q, ∀ b ∈ A.image q,
      (∑ x ∈ A.filter (fun x => q x = a),
        ∑ y ∈ A.filter (fun y => q y = b),
          ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i)) = 0 := by
  classical
  let D : Fin k → Fin k → ℂ := fun a b =>
    ∑ x ∈ A.filter (fun x => q x = a),
      ∑ y ∈ A.filter (fun y => q y = b),
        ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i)
  let B : (Fin k → ℂ) → (Fin k → ℂ) → ℂ := fun φ ψ =>
    ∑ a ∈ A.image q, ∑ b ∈ A.image q, φ a * ψ b * D a b
  have hsym (a b : Fin k) : D a b = D b a := by
    dsimp [D]
    calc
      (∑ x ∈ A.filter (fun x => q x = a),
        ∑ y ∈ A.filter (fun y => q y = b),
          ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i)) =
      ∑ y ∈ A.filter (fun y => q y = b),
        ∑ x ∈ A.filter (fun x => q x = a),
          ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i) := by
            exact Finset.sum_comm
      _ = ∑ y ∈ A.filter (fun y => q y = b),
          ∑ x ∈ A.filter (fun x => q x = a),
            ∑ j ∈ R y, ∑ i ∈ R x, (J i j + J j i) := by
              apply Finset.sum_congr rfl
              intro y hy
              apply Finset.sum_congr rfl
              intro x hx
              exact Finset.sum_comm
      _ = ∑ y ∈ A.filter (fun y => q y = b),
          ∑ x ∈ A.filter (fun x => q x = a),
            ∑ j ∈ R y, ∑ i ∈ R x, (J j i + J i j) := by
              apply Finset.sum_congr rfl
              intro y hy
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro j hj
              apply Finset.sum_congr rfl
              intro i hi
              ring
  have hcross (φ ψ : Fin k → ℂ) :
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        ψ a * φ b * D a b) = B φ ψ := by
    calc
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        ψ a * φ b * D a b) =
      ∑ b ∈ A.image q, ∑ a ∈ A.image q,
        ψ a * φ b * D a b := by
          exact Finset.sum_comm
      _ = ∑ b ∈ A.image q, ∑ a ∈ A.image q,
          φ b * ψ a * D b a := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro a ha
            rw [hsym a b]
            ring
  have hpolar (φ ψ : Fin k → ℂ) :
      B (fun x => φ x + ψ x) (fun x => φ x + ψ x) =
        B φ φ + B φ ψ + B φ ψ + B ψ ψ := by
    dsimp [B]
    calc
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        (φ a + ψ a) * (φ b + ψ b) * D a b) =
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        ((φ a * φ b * D a b + φ a * ψ b * D a b) +
        (ψ a * φ b * D a b + ψ a * ψ b * D a b))) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          ring
      _ = B φ φ + B φ ψ +
          (∑ a ∈ A.image q, ∑ b ∈ A.image q,
            ψ a * φ b * D a b) + B ψ ψ := by
          simp_rw [Finset.sum_add_distrib]
          dsimp [B]
          ring
      _ = B φ φ + B φ ψ + B φ ψ + B ψ ψ := by
          rw [hcross]
  constructor
  · intro hall
    have hbilin : ∀ φ ψ : Fin k → ℂ, B φ ψ = 0 := by
      intro φ ψ
      have h := hall (fun x => φ x + ψ x)
      have hφ := hall φ
      have hψ := hall ψ
      have hp := hpolar φ ψ
      change B (fun x => φ x + ψ x) (fun x => φ x + ψ x) = 0 at h
      rw [hp] at h
      have hdouble : 2 * B φ ψ = 0 := by
        linear_combination h - hφ - hψ
      exact (mul_eq_zero.mp hdouble).resolve_left (by norm_num)
    have hseparate :
        ∀ φ ψ : Fin k → ℂ,
          (∑ a ∈ A.image q, ∑ b ∈ A.image q,
            φ a * ψ b *
              (∑ x ∈ A.filter (fun x => q x = a),
                ∑ y ∈ A.filter (fun y => q y = b),
                  ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i))) = 0 := by
      intro φ ψ
      exact hbilin φ ψ
    exact (finiteComplexCoarseGrainedTwoSidedSymmetryDefect_invisible_iff_each_label_pair_zero
      J A R q).mp hseparate
  · intro hzero φ
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    simp [D, hzero a ha b hb]

/-- The quadratic form of a finite coarse-grained two-sided
symmetric-current defect determines its mixed bilinear pairing by
polarization. In particular, the cross term between two independent
complex coarse-label observables is recovered exactly from the
quadratic response of their sum after subtracting the two individual
quadratic responses.

**Assumptions:** finite vertex, block-index, and coarse-label types;
an arbitrary complex directed edge current; an arbitrary finite
family of vertex blocks; an arbitrary coarse-label map; and two
arbitrary complex coarse-label observables. No disjointness, covering,
containment, Hermiticity, antisymmetry, positivity, or nonvanishing
assumption is imposed. -/
theorem finiteComplexCoarseGrainedQuadraticSymmetryDefect_polarization_identity
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n))
    (q : Fin m → Fin k) (φ ψ : Fin k → ℂ) :
    (∑ a ∈ A.image q, ∑ b ∈ A.image q,
      (φ a + ψ a) * (φ b + ψ b) *
        (∑ x ∈ A.filter (fun x => q x = a),
          ∑ y ∈ A.filter (fun y => q y = b),
            ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i))) =
    (∑ a ∈ A.image q, ∑ b ∈ A.image q,
      φ a * φ b *
        (∑ x ∈ A.filter (fun x => q x = a),
          ∑ y ∈ A.filter (fun y => q y = b),
            ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i))) +
    2 * (∑ a ∈ A.image q, ∑ b ∈ A.image q,
      φ a * ψ b *
        (∑ x ∈ A.filter (fun x => q x = a),
          ∑ y ∈ A.filter (fun y => q y = b),
            ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i))) +
    (∑ a ∈ A.image q, ∑ b ∈ A.image q,
      ψ a * ψ b *
        (∑ x ∈ A.filter (fun x => q x = a),
          ∑ y ∈ A.filter (fun y => q y = b),
            ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i))) := by
  classical
  let D : Fin k → Fin k → ℂ := fun a b =>
    ∑ x ∈ A.filter (fun x => q x = a),
      ∑ y ∈ A.filter (fun y => q y = b),
        ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i)
  let B : (Fin k → ℂ) → (Fin k → ℂ) → ℂ := fun f g =>
    ∑ a ∈ A.image q, ∑ b ∈ A.image q, f a * g b * D a b
  have hsym (a b : Fin k) : D a b = D b a := by
    dsimp [D]
    calc
      (∑ x ∈ A.filter (fun x => q x = a),
        ∑ y ∈ A.filter (fun y => q y = b),
          ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i)) =
      ∑ y ∈ A.filter (fun y => q y = b),
        ∑ x ∈ A.filter (fun x => q x = a),
          ∑ i ∈ R x, ∑ j ∈ R y, (J i j + J j i) := by
            exact Finset.sum_comm
      _ = ∑ y ∈ A.filter (fun y => q y = b),
          ∑ x ∈ A.filter (fun x => q x = a),
            ∑ j ∈ R y, ∑ i ∈ R x, (J i j + J j i) := by
              apply Finset.sum_congr rfl
              intro y hy
              apply Finset.sum_congr rfl
              intro x hx
              exact Finset.sum_comm
      _ = ∑ y ∈ A.filter (fun y => q y = b),
          ∑ x ∈ A.filter (fun x => q x = a),
            ∑ j ∈ R y, ∑ i ∈ R x, (J j i + J i j) := by
              apply Finset.sum_congr rfl
              intro y hy
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro j hj
              apply Finset.sum_congr rfl
              intro i hi
              ring
  have hcross :
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        ψ a * φ b * D a b) = B φ ψ := by
    calc
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        ψ a * φ b * D a b) =
      ∑ b ∈ A.image q, ∑ a ∈ A.image q,
        ψ a * φ b * D a b := by
          exact Finset.sum_comm
      _ = ∑ b ∈ A.image q, ∑ a ∈ A.image q,
        φ b * ψ a * D b a := by
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro a ha
          rw [hsym a b]
          ring
  change B (fun x => φ x + ψ x) (fun x => φ x + ψ x) =
    B φ φ + 2 * B φ ψ + B ψ ψ
  have hpolar :
      B (fun x => φ x + ψ x) (fun x => φ x + ψ x) =
        B φ φ + B φ ψ + B φ ψ + B ψ ψ := by
    dsimp [B]
    calc
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        (φ a + ψ a) * (φ b + ψ b) * D a b) =
      (∑ a ∈ A.image q, ∑ b ∈ A.image q,
        ((φ a * φ b * D a b + φ a * ψ b * D a b) +
        (ψ a * φ b * D a b + ψ a * ψ b * D a b))) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          ring
      _ = B φ φ + B φ ψ +
          (∑ a ∈ A.image q, ∑ b ∈ A.image q,
            ψ a * φ b * D a b) + B ψ ψ := by
          simp_rw [Finset.sum_add_distrib]
          dsimp [B]
          ring
      _ = B φ φ + B φ ψ + B φ ψ + B ψ ψ := by
          rw [hcross]
  rw [hpolar]
  ring

/-- A complex regional density-rate pairing vanishes for every
complex vertex test function exactly when the complex density rate
vanishes at every vertex in the region. This is the finite local weak
separation criterion for arbitrary complex directed currents.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current, and a finite vertex region. No antisymmetry, Hermiticity,
positivity, or nonvanishing assumption is required. -/
theorem finiteComplexDensityDerivative_region_weak_zero_iff_pointwise_zero
    {n : ℕ} (J : Fin n → Fin n → ℂ) (S : Finset (Fin n)) :
    (∀ φ : Fin n → ℂ,
      (∑ i ∈ S, φ i * finiteComplexDensityDerivative J i) = 0) ↔
    ∀ i ∈ S, finiteComplexDensityDerivative J i = 0 := by
  classical
  constructor
  · intro hall i hi
    have htest := hall (fun j => if j = i then (1 : ℂ) else 0)
    have hsum :
        (∑ j ∈ S,
          (if j = i then (1 : ℂ) else 0) *
            finiteComplexDensityDerivative J j) =
          finiteComplexDensityDerivative J i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [hji]
      · intro hnot
        exact (hnot hi).elim
    rw [hsum] at htest
    exact htest
  · intro hzero φ
    apply Finset.sum_eq_zero
    intro i hi
    simp [hzero i hi]


/-- For an antisymmetric finite complex edge current, the density
rate vanishes pointwise throughout a finite region exactly when every
subregion has zero outward complex cut flux. The reverse implication
is detected by singleton subregions, giving a local characterization
from all finite control volumes.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current satisfying pairwise antisymmetry, and a finite vertex
region. No Hermiticity, positivity, or nonvanishing assumption is
required. -/
theorem finiteComplexDensityDerivative_region_pointwise_zero_iff_all_subregion_flux_zero
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    (∀ i ∈ S, finiteComplexDensityDerivative J i = 0) ↔
    ∀ T : Finset (Fin n), T ⊆ S → finiteComplexCutFlux J T = 0 := by
  constructor
  · intro hzero T hTS
    have hdiv := finiteComplexDivergence_sum_eq_cutFlux J hanti T
    have hrate :
        (∑ i ∈ T, finiteComplexDensityDerivative J i) =
          -finiteComplexCutFlux J T := by
      simp only [finiteComplexDensityDerivative,
        Finset.sum_neg_distrib, hdiv]
    have hsum :
        (∑ i ∈ T, finiteComplexDensityDerivative J i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact hzero i (hTS hi)
    rw [hsum] at hrate
    exact neg_eq_zero.mp hrate.symm
  · intro hall i hi
    have hsingle := hall {i} (by
      intro j hj
      have hji : j = i := Finset.mem_singleton.mp hj
      simpa [hji] using hi)
    have hdiv := finiteComplexDivergence_sum_eq_cutFlux J hanti ({i} : Finset (Fin n))
    have hrate :
        (∑ j ∈ ({i} : Finset (Fin n)),
          finiteComplexDensityDerivative J j) =
          -finiteComplexCutFlux J {i} := by
      simp only [finiteComplexDensityDerivative,
        Finset.sum_neg_distrib, hdiv]
    simpa using (hrate.trans (by rw [hsingle]; simp))


/-- For an antisymmetric finite complex edge current, vanishing of
the regional weak density-rate pairing against every complex test
function is equivalent to vanishing of the outward complex cut flux
on every subregion. This combines weak separation with the local
control-volume characterization.

**Assumptions:** a finite vertex type, an arbitrary complex directed
edge current satisfying pairwise antisymmetry, and a finite vertex
region. No Hermiticity, positivity, or nonvanishing assumption is
required. -/
theorem finiteComplexDensityDerivative_region_weak_zero_iff_all_subregion_flux_zero
    {n : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (S : Finset (Fin n)) :
    (∀ φ : Fin n → ℂ,
      (∑ i ∈ S, φ i * finiteComplexDensityDerivative J i) = 0) ↔
    ∀ T : Finset (Fin n), T ⊆ S → finiteComplexCutFlux J T = 0 := by
  exact
    (finiteComplexDensityDerivative_region_weak_zero_iff_pointwise_zero
      J S).trans
    (finiteComplexDensityDerivative_region_pointwise_zero_iff_all_subregion_flux_zero
      J hanti S)



/-- A complex block observable weights the outward cut flux of each
member of an arbitrary finite family of vertex regions. The resulting
weighted flux ledger splits exactly into the weighted regional
divergence and the weighted within-region directed-current defect.
The regions may overlap; no antisymmetry, disjointness, covering,
Hermiticity, positivity, or nonvanishing assumption is required.

**Assumptions:** a finite vertex type, a finite block-index type, an
arbitrary complex directed edge current, an arbitrary complex block
weight, and an arbitrary finite family of vertex regions. -/
theorem finiteComplexCutFlux_weighted_block_internal_defect
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n))
    (w : Fin m → ℂ) :
    (∑ a ∈ A, w a * finiteComplexCutFlux J (R a)) =
      (∑ a ∈ A, w a *
        (∑ i ∈ R a, finiteComplexDivergence J i)) -
      (∑ a ∈ A, w a *
        (∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
  classical
  have hflux (T : Finset (Fin n)) :
      finiteComplexCutFlux J T =
        (∑ i ∈ T, finiteComplexDivergence J i) -
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by
    unfold finiteComplexCutFlux finiteComplexDivergence
    have hsplit (i : Fin n) :
        (∑ j ∈ Tᶜ, J i j) =
          (∑ j, J i j) - (∑ j ∈ T, J i j) := by
      have hsum :
          (∑ j, J i j) =
            (∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j) := by
        calc
          (∑ j, J i j) = ∑ j ∈ T ∪ Tᶜ, J i j := by
            rw [Finset.union_compl]
          _ = (∑ j ∈ T, J i j) + (∑ j ∈ Tᶜ, J i j) := by
            exact Finset.sum_union (disjoint_compl_right)
      exact (eq_sub_iff_add_eq).2 (by
        simpa [add_comm] using hsum.symm)
    calc
      (∑ i ∈ T, ∑ j ∈ Tᶜ, J i j) =
          ∑ i ∈ T,
            ((∑ j, J i j) - (∑ j ∈ T, J i j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hsplit i
      _ = (∑ i ∈ T, ∑ j, J i j) -
          (∑ i ∈ T, ∑ j ∈ T, J i j) := by
            rw [Finset.sum_sub_distrib]
  calc
    (∑ a ∈ A, w a * finiteComplexCutFlux J (R a)) =
        ∑ a ∈ A, w a *
          ((∑ i ∈ R a, finiteComplexDivergence J i) -
            (∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [hflux (R a)]
    _ =
        (∑ a ∈ A, w a *
          (∑ i ∈ R a, finiteComplexDivergence J i)) -
        (∑ a ∈ A, w a *
          (∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
            calc
              (∑ a ∈ A, w a *
                  ((∑ i ∈ R a, finiteComplexDivergence J i) -
                    (∑ i ∈ R a, ∑ j ∈ R a, J i j))) =
                  ∑ a ∈ A,
                    (w a * (∑ i ∈ R a, finiteComplexDivergence J i) -
                      w a * (∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
                        apply Finset.sum_congr rfl
                        intro a ha
                        rw [mul_sub]
              _ =
                  (∑ a ∈ A, w a *
                    (∑ i ∈ R a, finiteComplexDivergence J i)) -
                  (∑ a ∈ A, w a *
                    (∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
                      rw [Finset.sum_sub_distrib]


/-- Coarsening a finite disjoint partition changes the weighted sum
of block cut fluxes by exactly the directed current crossing between
distinct fine blocks that receive the same coarse label. This gives
the interface correction for arbitrary real currents, for which
internal interfaces need not cancel.

**Assumptions:** finite vertex, fine-block, and coarse-label types;
an arbitrary real directed edge current; a finite region exactly
covered by pairwise disjoint fine blocks; and arbitrary real
coarse-label weights. No antisymmetry, Hermiticity, positivity,
surjectivity, or nonvanishing assumption is imposed. -/
theorem finiteCutFlux_coarsening_interface_correction
    {n m k : ℕ} (J : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (d : Fin k → ℝ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ b ∈ A.image q,
      d b * finiteCutFlux J
        ((A.filter (fun a => q a = b)).biUnion R)) =
    (∑ b ∈ A.image q,
      d b * (∑ a ∈ A.filter (fun a => q a = b),
        finiteCutFlux J (R a))) -
    (∑ b ∈ A.image q,
      d b *
        ((∑ a ∈ A.filter (fun a => q a = b),
          ∑ c ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
         (∑ a ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
  classical
  have hcoarse (b : Fin k) :
      finiteCutFlux J
          ((A.filter (fun a => q a = b)).biUnion R) =
        (∑ a ∈ A.filter (fun a => q a = b),
          finiteCutFlux J (R a)) -
        ((∑ a ∈ A.filter (fun a => q a = b),
            ∑ c ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
         (∑ a ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
    linear_combination -
      finiteCutFlux_finite_partition_cross_current
        J ((A.filter (fun a => q a = b)).biUnion R)
        (A.filter (fun a => q a = b)) R
        (by
          intro a ha i hi
          exact Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
        (by
          intro i hi
          exact Finset.mem_biUnion.mp hi)
        (by
          intro a ha c hc hac
          exact hdisj a (Finset.mem_filter.mp ha).1
            c (Finset.mem_filter.mp hc).1 hac)
  calc
    (∑ b ∈ A.image q,
        d b * finiteCutFlux J
          ((A.filter (fun a => q a = b)).biUnion R)) =
      ∑ b ∈ A.image q,
        d b *
          ((∑ a ∈ A.filter (fun a => q a = b),
              finiteCutFlux J (R a)) -
           ((∑ a ∈ A.filter (fun a => q a = b),
              ∑ c ∈ A.filter (fun a => q a = b),
                ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
            (∑ a ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
                apply Finset.sum_congr rfl
                intro b hb
                rw [hcoarse]
    _ =
      (∑ b ∈ A.image q,
        d b * (∑ a ∈ A.filter (fun a => q a = b),
          finiteCutFlux J (R a))) -
      (∑ b ∈ A.image q,
        d b *
          ((∑ a ∈ A.filter (fun a => q a = b),
            ∑ c ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
           (∑ a ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro b hb
                rw [mul_sub]



/-- Coarsening a finite disjoint partition changes the weighted sum
of block cut fluxes by exactly the directed current crossing between
distinct fine blocks that receive the same coarse label. This gives
the interface correction for arbitrary complex currents, for which
internal interfaces need not cancel.

**Assumptions:** finite vertex, fine-block, and coarse-label types;
an arbitrary complex directed edge current; a finite region exactly
covered by pairwise disjoint fine blocks; and arbitrary complex
coarse-label weights. No antisymmetry, Hermiticity, positivity,
surjectivity, or nonvanishing assumption is imposed. -/
theorem finiteComplexCutFlux_coarsening_interface_correction
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (d : Fin k → ℂ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ b ∈ A.image q,
      d b * finiteComplexCutFlux J
        ((A.filter (fun a => q a = b)).biUnion R)) =
    (∑ b ∈ A.image q,
      d b * (∑ a ∈ A.filter (fun a => q a = b),
        finiteComplexCutFlux J (R a))) -
    (∑ b ∈ A.image q,
      d b *
        ((∑ a ∈ A.filter (fun a => q a = b),
          ∑ c ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
         (∑ a ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
  classical
  have hcoarse (b : Fin k) :
      finiteComplexCutFlux J
          ((A.filter (fun a => q a = b)).biUnion R) =
        (∑ a ∈ A.filter (fun a => q a = b),
          finiteComplexCutFlux J (R a)) -
        ((∑ a ∈ A.filter (fun a => q a = b),
            ∑ c ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
         (∑ a ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
    linear_combination -
      finiteComplexCutFlux_finite_partition_cross_current
        J ((A.filter (fun a => q a = b)).biUnion R)
        (A.filter (fun a => q a = b)) R
        (by
          intro a ha i hi
          exact Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
        (by
          intro i hi
          exact Finset.mem_biUnion.mp hi)
        (by
          intro a ha c hc hac
          exact hdisj a (Finset.mem_filter.mp ha).1
            c (Finset.mem_filter.mp hc).1 hac)
  calc
    (∑ b ∈ A.image q,
        d b * finiteComplexCutFlux J
          ((A.filter (fun a => q a = b)).biUnion R)) =
      ∑ b ∈ A.image q,
        d b *
          ((∑ a ∈ A.filter (fun a => q a = b),
              finiteComplexCutFlux J (R a)) -
           ((∑ a ∈ A.filter (fun a => q a = b),
              ∑ c ∈ A.filter (fun a => q a = b),
                ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
            (∑ a ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
                apply Finset.sum_congr rfl
                intro b hb
                rw [hcoarse]
    _ =
      (∑ b ∈ A.image q,
        d b * (∑ a ∈ A.filter (fun a => q a = b),
          finiteComplexCutFlux J (R a))) -
      (∑ b ∈ A.image q,
        d b *
          ((∑ a ∈ A.filter (fun a => q a = b),
            ∑ c ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
           (∑ a ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro b hb
                rw [mul_sub]



/-- For an arbitrary complex directed current, the coarse-label-weighted
cut flux equals the sum of the fine-block weighted cut fluxes exactly
when the weighted total of all within-label directed interface
corrections vanishes. This is a necessary-and-sufficient criterion:
individual interfaces may be nonzero and cancel in the weighted sum.

**Assumptions:** finite vertex, fine-block, and coarse-label types;
an arbitrary complex directed edge current; a finite region exactly
covered by pairwise disjoint fine blocks; and arbitrary complex
coarse-label weights. No antisymmetry, Hermiticity, positivity,
surjectivity, or nonvanishing assumption is imposed. -/
theorem finiteComplexCutFlux_weighted_coarsening_additive_iff_interface_correction_zero
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (d : Fin k → ℂ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    ((∑ b ∈ A.image q,
        d b * finiteComplexCutFlux J
          ((A.filter (fun a => q a = b)).biUnion R)) =
      (∑ b ∈ A.image q,
        d b * (∑ a ∈ A.filter (fun a => q a = b),
          finiteComplexCutFlux J (R a)))) ↔
    (∑ b ∈ A.image q,
      d b *
        ((∑ a ∈ A.filter (fun a => q a = b),
          ∑ c ∈ A.filter (fun c => q c = b),
            ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
         (∑ a ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R a, J i j))) = 0 := by
  classical
  rw [finiteComplexCutFlux_coarsening_interface_correction
    J S A R q d hcontained hcover hdisj]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h



/-- Coarse-grained weighted cut-flux additivity holds for every choice
of complex coarse-label weights exactly when the directed interface
correction vanishes separately in every coarse-label class. The
universal weights separate the finite family of labelwise defects,
so cancellation between distinct labels cannot conceal a nonzero
class defect.

**Assumptions:** finite vertex, fine-block, and coarse-label types;
an arbitrary complex directed edge current; a finite region exactly
covered by pairwise disjoint fine blocks; and universal quantification
over all complex coarse-label weights. No antisymmetry, Hermiticity,
positivity, surjectivity, or nonvanishing assumption is imposed. -/
theorem finiteComplexCutFlux_coarsening_additive_for_all_weights_iff_each_interface_correction_zero
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∀ d : Fin k → ℂ,
      (∑ b ∈ A.image q,
        d b * finiteComplexCutFlux J
          ((A.filter (fun a => q a = b)).biUnion R)) =
      (∑ b ∈ A.image q,
        d b * (∑ a ∈ A.filter (fun a => q a = b),
          finiteComplexCutFlux J (R a)))) ↔
    ∀ b ∈ A.image q,
      ((∑ a ∈ A.filter (fun a => q a = b),
          ∑ c ∈ A.filter (fun c => q c = b),
            ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
       (∑ a ∈ A.filter (fun a => q a = b),
          ∑ i ∈ R a, ∑ j ∈ R a, J i j)) = 0 := by
  classical
  constructor
  · intro hall b hb
    have hsum := hall (fun c => if c = b then (1 : ℂ) else 0)
    rw [finiteComplexCutFlux_coarsening_interface_correction
      J S A R q (fun c => if c = b then (1 : ℂ) else 0)
      hcontained hcover hdisj] at hsum
    have hpick :
        (∑ c ∈ A.image q,
          (if c = b then (1 : ℂ) else 0) *
            ((∑ a ∈ A.filter (fun a => q a = c),
                ∑ e ∈ A.filter (fun e => q e = c),
                  ∑ i ∈ R a, ∑ j ∈ R e, J i j) -
             (∑ a ∈ A.filter (fun a => q a = c),
                ∑ i ∈ R a, ∑ j ∈ R a, J i j))) =
          ((∑ a ∈ A.filter (fun a => q a = b),
              ∑ c ∈ A.filter (fun c => q c = b),
                ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
           (∑ a ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro c hc hcb
        simp [hcb]
      · intro hnot
        exact (hnot hb).elim
    rw [hpick] at hsum
    linear_combination -hsum
  · intro hzero d
    rw [finiteComplexCutFlux_coarsening_interface_correction
      J S A R q d hcontained hcover hdisj]
    have hcorr :
        (∑ b ∈ A.image q,
          d b *
            ((∑ a ∈ A.filter (fun a => q a = b),
              ∑ c ∈ A.filter (fun c => q c = b),
                ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
             (∑ a ∈ A.filter (fun a => q a = b),
                ∑ i ∈ R a, ∑ j ∈ R a, J i j))) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      simp [hzero b hb]
    linear_combination -hcorr



/-- Under an antisymmetric complex edge current, grouping a finite
family of pairwise disjoint blocks by an arbitrary finite label map
does not change any coarse-label-weighted total cut flux. The identity
holds label by label because all internal interfaces cancel.

**Assumptions:** finite vertex, block-index, and coarse-label types;
an arbitrary complex directed edge current satisfying pairwise
antisymmetry; arbitrary block regions, an arbitrary label map, and
arbitrary complex coarse-label weights. Distinct indexed blocks are
assumed disjoint. No covering, Hermiticity, positivity, or
nonvanishing assumption is required. -/
theorem finiteComplexCutFlux_weighted_coarsening_additive_of_antisymmetric
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (hanti : ∀ i j, J j i = -J i j)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n))
    (q : Fin m → Fin k) (d : Fin k → ℂ)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ b ∈ A.image q,
      d b * finiteComplexCutFlux J
        ((A.filter (fun a => q a = b)).biUnion R)) =
    (∑ b ∈ A.image q,
      d b * (∑ a ∈ A.filter (fun a => q a = b),
        finiteComplexCutFlux J (R a))) := by
  classical
  apply Finset.sum_congr rfl
  intro b hb
  rw [← finiteComplexCutFlux_finite_partition_additive
    J hanti (A.filter (fun a => q a = b)) R
    (by
      intro a ha c hc hac
      exact hdisj a (Finset.mem_filter.mp ha).1
        c (Finset.mem_filter.mp hc).1 hac)]


/-- A two-sided vertex-weighted symmetric-current defect is exactly
reconstructed after finite blocks are grouped by an arbitrary coarse
label. Each coarse class retains all ordered fine-block interactions,
including cross-block terms; the identity therefore remains valid for
non-antisymmetric complex currents.

**Assumptions:** finite vertex, fine-block, and coarse-label types;
an arbitrary complex directed edge current; two arbitrary complex
vertex weights; an arbitrary finite family of pairwise disjoint blocks;
and an arbitrary coarse-label weight. No covering, containment,
antisymmetry, Hermiticity, positivity, surjectivity, or nonvanishing
assumption is required. -/
theorem finiteComplexPartitionTwoSidedWeightedSymmetryDefect_coarsening_exact
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (φ ψ : Fin n → ℂ)
    (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (d : Fin k → ℂ)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ b ∈ A.image q,
      d b * (∑ i ∈ (A.filter (fun a => q a = b)).biUnion R,
        ∑ j ∈ (A.filter (fun a => q a = b)).biUnion R,
          φ i * ψ j * (J i j + J j i))) =
    (∑ b ∈ A.image q,
      d b * (∑ a ∈ A.filter (fun a => q a = b),
        ∑ c ∈ A.filter (fun c => q c = b),
          ∑ i ∈ R a, ∑ j ∈ R c,
            φ i * ψ j * (J i j + J j i))) := by
  classical
  have hfiber (b : Fin k) :
      (∑ i ∈ (A.filter (fun a => q a = b)).biUnion R,
        ∑ j ∈ (A.filter (fun a => q a = b)).biUnion R,
          φ i * ψ j * (J i j + J j i)) =
      (∑ a ∈ A.filter (fun a => q a = b),
        ∑ c ∈ A.filter (fun a => q a = b),
          ∑ i ∈ R a, ∑ j ∈ R c,
            φ i * ψ j * (J i j + J j i)) := by
    exact (finiteComplexPartitionTwoSidedWeightedSymmetryDefect_total_eq_block_pair_sum
      J φ ψ
      ((A.filter (fun a => q a = b)).biUnion R)
      (A.filter (fun a => q a = b)) R
      (by
        intro a ha i hi
        exact Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
      (by
        intro i hi
        exact Finset.mem_biUnion.mp hi)
      (by
        intro a ha c hc hac
        exact hdisj a (Finset.mem_filter.mp ha).1
          c (Finset.mem_filter.mp hc).1 hac)).symm
  apply Finset.sum_congr rfl
  intro b hb
  rw [hfiber b]



/--
For a finite family of possibly overlapping blocks, equality between
the weighted sum of outward cut fluxes and the weighted sum of block
divergences holds for every complex block weight exactly when each
block's total internal directed current vanishes. The universal
complex weights separate the individual block defects, so cancellation
between different blocks cannot hide a nonzero internal contribution.

**Assumptions:** finite vertex and block-index types, an arbitrary
complex directed edge current, and an arbitrary finite family of
vertex regions. No antisymmetry, disjointness, covering, Hermiticity,
positivity, or nonvanishing assumption is imposed.
-/
theorem finiteComplexCutFlux_weighted_block_flux_equals_weighted_divergence_iff_each_block_internal_current_zero
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n)) :
    (∀ w : Fin m → ℂ,
      (∑ a ∈ A, w a * finiteComplexCutFlux J (R a)) =
        (∑ a ∈ A, w a *
          (∑ i ∈ R a, finiteComplexDivergence J i))) ↔
    ∀ a ∈ A, (∑ i ∈ R a, ∑ j ∈ R a, J i j) = 0 := by
  classical
  constructor
  · intro hall a ha
    let pick : Fin m → ℂ := fun b => if b = a then 1 else 0
    have h := hall pick
    rw [finiteComplexCutFlux_weighted_block_internal_defect] at h
    have hdiv :
        (∑ b ∈ A, pick b *
          (∑ i ∈ R b, finiteComplexDivergence J i)) =
          (∑ i ∈ R a, finiteComplexDivergence J i) := by
      rw [Finset.sum_eq_single a]
      · simp [pick]
      · intro b hb hba
        simp [pick, hba]
      · intro hnot
        exact (hnot ha).elim
    have hint :
        (∑ b ∈ A, pick b *
          (∑ i ∈ R b, ∑ j ∈ R b, J i j)) =
          (∑ i ∈ R a, ∑ j ∈ R a, J i j) := by
      rw [Finset.sum_eq_single a]
      · simp [pick]
      · intro b hb hba
        simp [pick, hba]
      · intro hnot
        exact (hnot ha).elim
    rw [hdiv, hint] at h
    linear_combination -h
  · intro hzero w
    rw [finiteComplexCutFlux_weighted_block_internal_defect]
    have hsum :
        (∑ a ∈ A, w a *
          (∑ i ∈ R a, ∑ j ∈ R a, J i j)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [hzero a ha]
    linear_combination -hsum
/-- For an arbitrary complex directed current and a finite pairwise
disjoint family of blocks, additivity of the block cut fluxes relative
to their own union is equivalent to cancellation of the aggregate
symmetric-current defect between distinct blocks. Unlike the
ambient-region formulation, the union is constructed directly from
the blocks, so no separate containment or covering data is required.

**Assumptions:** finite vertex and block-index types; an arbitrary
complex directed edge current; and a finite family of pairwise
disjoint vertex regions. No antisymmetry, Hermiticity, positivity,
connectedness, or nonvanishing assumption is imposed. -/
theorem finiteComplexCutFlux_biUnion_partition_additive_iff_symmetric_interface_defect_zero
    {n m : ℕ} (J : Fin n → Fin n → ℂ)
    (A : Finset (Fin m)) (R : Fin m → Finset (Fin n))
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∑ a ∈ A, finiteComplexCutFlux J (R a)) =
      finiteComplexCutFlux J (A.biUnion R) ↔
    (∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ R a, ∑ j ∈ R b,
      (J i j + J j i)) =
    (∑ a ∈ A, ∑ i ∈ R a, ∑ j ∈ R a,
      (J i j + J j i)) := by
  classical
  exact finiteComplexCutFlux_finite_partition_additive_iff_symmetric_interface_defect_zero
    J (A.biUnion R) A R
    (by
      intro a ha i hi
      exact Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
    (by
      intro i hi
      exact Finset.mem_biUnion.mp hi)
    hdisj


/-- For arbitrary complex directed edge currents, weighted cut-flux
additivity under finite block coarsening is equivalent to the vanishing
of the weighted sum of symmetric interface defects. This replaces the
directed-current correction by its orientation-symmetrized form, while
still allowing nonzero classwise defects to cancel under the chosen
coarse weights.

**Assumptions:** finite vertex, fine-block, and coarse-label types;
an arbitrary complex directed edge current; a finite region exactly
covered by pairwise disjoint fine blocks; and arbitrary complex
coarse-label weights. No antisymmetry, Hermiticity, positivity,
surjectivity, or nonvanishing assumption is imposed. -/
theorem finiteComplexCutFlux_weighted_coarsening_additive_iff_symmetric_interface_correction_zero
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (d : Fin k → ℂ)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    ((∑ b ∈ A.image q,
        d b * finiteComplexCutFlux J
          ((A.filter (fun a => q a = b)).biUnion R)) =
      (∑ b ∈ A.image q,
        d b * (∑ a ∈ A.filter (fun a => q a = b),
          finiteComplexCutFlux J (R a)))) ↔
    (∑ b ∈ A.image q,
      d b *
        ((∑ a ∈ A.filter (fun a => q a = b),
          ∑ c ∈ A.filter (fun c => q c = b),
            ∑ i ∈ R a, ∑ j ∈ R c, (J i j + J j i)) -
         (∑ a ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R a, (J i j + J j i)))) = 0 := by
  classical
  have hsym (b : Fin k) :
      (∑ a ∈ A.filter (fun a => q a = b),
        ∑ c ∈ A.filter (fun c => q c = b),
          ∑ i ∈ R a, ∑ j ∈ R c, (J i j + J j i)) -
      (∑ a ∈ A.filter (fun a => q a = b),
        ∑ i ∈ R a, ∑ j ∈ R a, (J i j + J j i)) =
      2 *
        ((∑ a ∈ A.filter (fun a => q a = b),
            ∑ c ∈ A.filter (fun c => q c = b),
              ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
         (∑ a ∈ A.filter (fun a => q a = b),
            ∑ i ∈ R a, ∑ j ∈ R a, J i j)) := by
    let B := A.filter (fun a => q a = b)
    let C : ℂ := ∑ a ∈ B, ∑ c ∈ B, ∑ i ∈ R a, ∑ j ∈ R c, J i j
    let I : ℂ := ∑ a ∈ B, ∑ i ∈ R a, ∑ j ∈ R a, J i j
    have hreverse :
        (∑ a ∈ B, ∑ c ∈ B, ∑ i ∈ R a, ∑ j ∈ R c, J j i) = C := by
      dsimp [C]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    have hwithinReverse :
        (∑ a ∈ B, ∑ i ∈ R a, ∑ j ∈ R a, J j i) = I := by
      dsimp [I]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    have hpair :
        (∑ a ∈ B, ∑ c ∈ B, ∑ i ∈ R a, ∑ j ∈ R c,
          (J i j + J j i)) = 2 * C := by
      simp_rw [Finset.sum_add_distrib]
      dsimp [C]
      rw [hreverse]
      ring
    have hdiag :
        (∑ a ∈ B, ∑ i ∈ R a, ∑ j ∈ R a,
          (J i j + J j i)) = 2 * I := by
      simp_rw [Finset.sum_add_distrib]
      dsimp [I]
      rw [hwithinReverse]
      ring
    rw [hpair, hdiag]
    ring
  have htwice :
      (∑ b ∈ A.image q,
        d b *
          ((∑ a ∈ A.filter (fun a => q a = b),
            ∑ c ∈ A.filter (fun c => q c = b),
              ∑ i ∈ R a, ∑ j ∈ R c, (J i j + J j i)) -
           (∑ a ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R a, (J i j + J j i)))) =
      2 *
      (∑ b ∈ A.image q,
        d b *
          ((∑ a ∈ A.filter (fun a => q a = b),
            ∑ c ∈ A.filter (fun c => q c = b),
              ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
           (∑ a ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
    calc
      _ = ∑ b ∈ A.image q,
          d b *
            (2 *
              ((∑ a ∈ A.filter (fun a => q a = b),
                ∑ c ∈ A.filter (fun c => q c = b),
                  ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
               (∑ a ∈ A.filter (fun a => q a = b),
                  ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [hsym]
      _ = 2 *
          (∑ b ∈ A.image q,
            d b *
              ((∑ a ∈ A.filter (fun a => q a = b),
                ∑ c ∈ A.filter (fun c => q c = b),
                  ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
               (∑ a ∈ A.filter (fun a => q a = b),
                  ∑ i ∈ R a, ∑ j ∈ R a, J i j))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            ring
  rw [finiteComplexCutFlux_weighted_coarsening_additive_iff_interface_correction_zero
    J S A R q d hcontained hcover hdisj]
  constructor
  · intro h
    rw [htwice]
    simp [h]
  · intro h
    have hzero :
        (∑ b ∈ A.image q,
          d b *
            ((∑ a ∈ A.filter (fun a => q a = b),
              ∑ c ∈ A.filter (fun c => q c = b),
                ∑ i ∈ R a, ∑ j ∈ R c, J i j) -
             (∑ a ∈ A.filter (fun a => q a = b),
                ∑ i ∈ R a, ∑ j ∈ R a, J i j))) = 0 := by
      rw [htwice] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact hzero



/-- Coarse-grained weighted cut-flux additivity holds for every
complex coarse-label weight exactly when each coarse-label class has
zero symmetric interface correction. Universal weights isolate each
label separately, so cancellation between distinct labels cannot hide
a nonzero symmetric class defect.

**Assumptions:** finite vertex, fine-block, and coarse-label types;
an arbitrary complex directed edge current; a finite region exactly
covered by pairwise disjoint fine blocks; and universal quantification
over all complex coarse-label weights. No antisymmetry, Hermiticity,
positivity, surjectivity, or nonvanishing assumption is imposed. -/
theorem finiteComplexCutFlux_coarsening_additive_for_all_weights_iff_each_symmetric_interface_correction_zero
    {n m k : ℕ} (J : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (A : Finset (Fin m))
    (R : Fin m → Finset (Fin n)) (q : Fin m → Fin k)
    (hcontained : ∀ a ∈ A, R a ⊆ S)
    (hcover : ∀ i ∈ S, ∃ a ∈ A, i ∈ R a)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (R a) (R b)) :
    (∀ d : Fin k → ℂ,
      (∑ b ∈ A.image q,
        d b * finiteComplexCutFlux J
          ((A.filter (fun a => q a = b)).biUnion R)) =
      (∑ b ∈ A.image q,
        d b * (∑ a ∈ A.filter (fun a => q a = b),
          finiteComplexCutFlux J (R a)))) ↔
    ∀ b ∈ A.image q,
      ((∑ a ∈ A.filter (fun a => q a = b),
          ∑ c ∈ A.filter (fun c => q c = b),
            ∑ i ∈ R a, ∑ j ∈ R c, (J i j + J j i)) -
       (∑ a ∈ A.filter (fun a => q a = b),
          ∑ i ∈ R a, ∑ j ∈ R a, (J i j + J j i))) = 0 := by
  classical
  constructor
  · intro hall b hb
    let pick : Fin k → ℂ := fun c => if c = b then 1 else 0
    have h := (finiteComplexCutFlux_weighted_coarsening_additive_iff_symmetric_interface_correction_zero
      J S A R q pick hcontained hcover hdisj).mp (hall pick)
    have hpick :
        (∑ c ∈ A.image q,
          pick c *
            ((∑ a ∈ A.filter (fun a => q a = c),
                ∑ e ∈ A.filter (fun e => q e = c),
                  ∑ i ∈ R a, ∑ j ∈ R e, (J i j + J j i)) -
             (∑ a ∈ A.filter (fun a => q a = c),
                ∑ i ∈ R a, ∑ j ∈ R a, (J i j + J j i)))) =
          ((∑ a ∈ A.filter (fun a => q a = b),
              ∑ c ∈ A.filter (fun c => q c = b),
                ∑ i ∈ R a, ∑ j ∈ R c, (J i j + J j i)) -
           (∑ a ∈ A.filter (fun a => q a = b),
              ∑ i ∈ R a, ∑ j ∈ R a, (J i j + J j i))) := by
      rw [Finset.sum_eq_single b]
      · simp [pick]
      · intro c hc hcb
        simp [pick, hcb]
      · intro hnot
        exact (hnot hb).elim
    rw [hpick] at h
    exact h
  · intro hzero d
    apply (finiteComplexCutFlux_weighted_coarsening_additive_iff_symmetric_interface_correction_zero
      J S A R q d hcontained hcover hdisj).mpr
    apply Finset.sum_eq_zero
    intro b hb
    simp [hzero b hb]

end CRPCRD
