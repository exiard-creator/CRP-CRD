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
  exact Finset.sum_union_inter (fun i => finiteDivergence J i) S T

end CRPCRD
