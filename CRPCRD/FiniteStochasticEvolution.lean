import Mathlib

/-!
# Finite stochastic evolution and state preservation

A separate finite stochastic-channel model for positivity and
total-mass preservation. It is not the unitary kernel–connection
feedback system of Theorem 11.1 in
"Omnidirectional Complementary Relational Dynamics".

A column-stochastic kernel maps finite probability states to finite
probability states. The module proves closure and associativity of
kernel composition and compatibility of composed and successive
evolution.
-/

namespace CRPCRD.Omnidirectional

/-- A finite probability state with nonnegative populations summing to one. -/
structure FiniteProbabilityState (n : ℕ) where
  population : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ population i
  total_one : ∑ i, population i = 1

/-- A finite column-stochastic transition kernel. -/
structure FiniteStochasticKernel (n : ℕ) where
  weight : Fin n → Fin n → ℝ
  weight_nonneg : ∀ i j, 0 ≤ weight i j
  column_sum_one : ∀ j, ∑ i, weight i j = 1

/--
Composition of two column-stochastic kernels, with K acting after L.
-/
def finiteStochasticKernelComp {n : ℕ}
    (K L : FiniteStochasticKernel n) : FiniteStochasticKernel n where
  weight i j := ∑ k, K.weight i k * L.weight k j
  weight_nonneg i j := by
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (K.weight_nonneg i k) (L.weight_nonneg k j)
  column_sum_one j := by
    calc
      (∑ i, ∑ k, K.weight i k * L.weight k j) =
          ∑ k, ∑ i, K.weight i k * L.weight k j := by
            rw [Finset.sum_comm]
      _ = ∑ k, (∑ i, K.weight i k) * L.weight k j := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [← Finset.sum_mul]
      _ = ∑ k, L.weight k j := by
            simp [K.column_sum_one]
      _ = 1 := L.column_sum_one j

/-- Extensionality for finite stochastic kernels. -/
theorem finiteStochasticKernel_ext {n : ℕ}
    {K L : FiniteStochasticKernel n}
    (h : ∀ i j, K.weight i j = L.weight i j) : K = L := by
  cases K with
  | mk kw hkn hkc =>
    cases L with
    | mk lw hln hlc =>
      have hw : kw = lw := by
        funext i
        funext j
        exact h i j
      cases hw
      rfl

/-- Extensionality for finite probability states. -/
theorem finiteProbabilityState_ext {n : ℕ}
    {ρ σ : FiniteProbabilityState n}
    (h : ∀ i, ρ.population i = σ.population i) : ρ = σ := by
  cases ρ with
  | mk rp hrn hrt =>
    cases σ with
    | mk sp hsn hst =>
      have hp : rp = sp := by
        funext i
        exact h i
      cases hp
      rfl

/-- Stochastic-kernel composition is associative. -/
theorem finiteStochasticKernelComp_assoc
    {n : ℕ} (K L M : FiniteStochasticKernel n) :
    finiteStochasticKernelComp (finiteStochasticKernelComp K L) M =
      finiteStochasticKernelComp K (finiteStochasticKernelComp L M) := by
  apply finiteStochasticKernel_ext
  intro i j
  simp only [finiteStochasticKernelComp]
  calc
    (∑ k, (∑ l, K.weight i l * L.weight l k) * M.weight k j) =
        ∑ k, ∑ l, K.weight i l * L.weight l k * M.weight k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_mul]
    _ = ∑ l, ∑ k, K.weight i l * L.weight l k * M.weight k j := by
          rw [Finset.sum_comm]
    _ = ∑ l, K.weight i l *
          (∑ k, L.weight l k * M.weight k j) := by
          apply Finset.sum_congr rfl
          intro l hl
          calc
            (∑ k, K.weight i l * L.weight l k * M.weight k j) =
                ∑ k, K.weight i l * (L.weight l k * M.weight k j) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  ring
            _ = K.weight i l *
                (∑ k, L.weight l k * M.weight k j) := by
                  rw [Finset.mul_sum]

/-- Uniform entrywise minorization constants compose multiplicatively
(up to the finite intermediate-state factor). If every entry of K is
at least εK and every entry of L is at least εL, then every entry of
the composed kernel K after L is at least n * εK * εL.

**Assumptions:** finite state space Fin n; two nonnegative
column-stochastic kernels K and L; nonnegative constants εK and εL;
and the stated uniform entrywise lower bounds. No irreducibility,
reversibility, invariant probability state, or strict positivity
beyond these explicit lower bounds is assumed. -/
theorem finiteStochasticKernelComp_uniformMinorization
    {n : ℕ} (K L : FiniteStochasticKernel n)
    (εK εL : ℝ)
    (hεK : 0 ≤ εK) (hεL : 0 ≤ εL)
    (hK : ∀ i j, εK ≤ K.weight i j)
    (hL : ∀ i j, εL ≤ L.weight i j) :
    ∀ i j,
      (n : ℝ) * εK * εL ≤
        (finiteStochasticKernelComp K L).weight i j := by
  intro i j
  change (n : ℝ) * εK * εL ≤
    ∑ k, K.weight i k * L.weight k j
  calc
    (n : ℝ) * εK * εL =
        ∑ k : Fin n, εK * εL := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
    _ ≤ ∑ k : Fin n, K.weight i k * L.weight k j := by
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul (hK i k) (hL k j) hεL (le_trans hεK (hK i k))


/-- Uniform entrywise minorization composes across an arbitrary
finite list of stochastic kernels. Starting from a kernel whose
entries are bounded below by ε₀, composing m further kernels whose
entries are each bounded below by ε yields the bound
n^m * ε₀ * ε^m.

**Assumptions:** a fixed finite state space Fin n; a seed finite
nonnegative column-stochastic kernel; a finite list of such kernels;
nonnegative lower-bound constants ε₀ and ε; and the stated
entrywise lower bounds for the seed and every listed kernel. No
irreducibility, reversibility, invariant state, or strict positivity
beyond the explicit lower bounds is assumed. The result iterates the
binary composition minorization law and is stated for an arbitrary
finite horizon. -/
theorem finiteStochasticKernelFiniteComposition_uniformMinorization
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ks : List (FiniteStochasticKernel n))
    (ε₀ ε : ℝ)
    (hε₀ : 0 ≤ ε₀) (hε : 0 ≤ ε)
    (hK : ∀ i j, ε₀ ≤ K.weight i j)
    (hks : ∀ L ∈ ks, ∀ i j, ε ≤ L.weight i j) :
    ∀ i j,
      (n : ℝ) ^ ks.length * ε₀ * ε ^ ks.length ≤
        (ks.foldl finiteStochasticKernelComp K).weight i j := by
  induction ks generalizing K ε₀ with
  | nil =>
      intro i j
      simpa using hK i j
  | cons L ks ih =>
      have hL : ∀ i j, ε ≤ L.weight i j := by
        intro i j
        exact hks L (by simp) i j
      have htail : ∀ M ∈ ks, ∀ i j, ε ≤ M.weight i j := by
        intro M hM i j
        exact hks M (by simp [hM]) i j
      have hfirst :
          ∀ i j, (n : ℝ) * ε₀ * ε ≤
            (finiteStochasticKernelComp K L).weight i j :=
        finiteStochasticKernelComp_uniformMinorization
          K L ε₀ ε hε₀ hε hK hL
      have hδ : 0 ≤ (n : ℝ) * ε₀ * ε :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε₀) hε
      have hrec :=
        ih (K := finiteStochasticKernelComp K L)
          (ε₀ := (n : ℝ) * ε₀ * ε) hδ hfirst htail
      intro i j
      have hrec' :
          (n : ℝ) ^ ks.length * ((n : ℝ) * ε₀ * ε) *
              ε ^ ks.length ≤
            (ks.foldl finiteStochasticKernelComp
              (finiteStochasticKernelComp K L)).weight i j := by
        simpa using hrec i j
      have hpow :
          (n : ℝ) ^ (ks.length + 1) * ε₀ * ε ^ (ks.length + 1) =
            (n : ℝ) ^ ks.length * ((n : ℝ) * ε₀ * ε) *
              ε ^ ks.length := by
        rw [pow_succ, pow_succ]
        ring
      have hbound :
          (n : ℝ) ^ (ks.length + 1) * ε₀ * ε ^ (ks.length + 1) ≤
            (ks.foldl finiteStochasticKernelComp
              (finiteStochasticKernelComp K L)).weight i j :=
        hpow ▸ hrec'
      simpa [List.length_cons, List.foldl_cons] using hbound


/-- One discrete evolution step by a column-stochastic kernel. -/
def finiteStochasticEvolution {n : ℕ}
    (K : FiniteStochasticKernel n) (ρ : FiniteProbabilityState n) :
    FiniteProbabilityState n where
  population i := ∑ j, K.weight i j * ρ.population j
  nonneg i := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (K.weight_nonneg i j) (ρ.nonneg j)
  total_one := by
    calc
      (∑ i, ∑ j, K.weight i j * ρ.population j) =
          ∑ j, ∑ i, K.weight i j * ρ.population j := by
            rw [Finset.sum_comm]
      _ = ∑ j, (∑ i, K.weight i j) * ρ.population j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _ = ∑ j, ρ.population j := by
            simp [K.column_sum_one]
      _ = 1 := ρ.total_one

/--
Evolution by a composed stochastic kernel equals successive
application of the two kernels.
-/
theorem finiteStochasticEvolution_comp
    {n : ℕ} (K L : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n) :
    finiteStochasticEvolution (finiteStochasticKernelComp K L) ρ =
      finiteStochasticEvolution K (finiteStochasticEvolution L ρ) := by
  apply finiteProbabilityState_ext
  intro i
  change
    (∑ j, (∑ k, K.weight i k * L.weight k j) * ρ.population j) =
      ∑ k, K.weight i k *
        (∑ j, L.weight k j * ρ.population j)
  calc
    (∑ j, (∑ k, K.weight i k * L.weight k j) * ρ.population j) =
        ∑ j, ∑ k, K.weight i k * L.weight k j * ρ.population j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_mul]
    _ = ∑ k, ∑ j, K.weight i k * L.weight k j * ρ.population j := by
          rw [Finset.sum_comm]
    _ = ∑ k, K.weight i k *
          (∑ j, L.weight k j * ρ.population j) := by
          apply Finset.sum_congr rfl
          intro k hk
          calc
            (∑ j, K.weight i k * L.weight k j * ρ.population j) =
                ∑ j, K.weight i k * (L.weight k j * ρ.population j) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = K.weight i k *
                (∑ j, L.weight k j * ρ.population j) := by
                  rw [Finset.mul_sum]

/-- Exact evolution law for a finite ordered list of stochastic
kernels folded into one composed kernel. Since kernel composition
`finiteStochasticKernelComp K L` means that K acts after L, the
listed kernels act in reverse list order before the seed kernel K.

**Assumptions:** one finite state space, a seed finite nonnegative
column-stochastic kernel, a finite list of finite nonnegative
column-stochastic kernels on that same space, and an arbitrary finite
probability state. No invariant state, reversibility, irreducibility,
or time-homogeneity assumption is required. -/
theorem finiteStochasticEvolution_finiteKernelComposition
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ks : List (FiniteStochasticKernel n))
    (ρ : FiniteProbabilityState n) :
    finiteStochasticEvolution (ks.foldl finiteStochasticKernelComp K) ρ =
      finiteStochasticEvolution K
        (ks.reverse.foldl
          (fun state L => finiteStochasticEvolution L state) ρ) := by
  induction ks generalizing K ρ with
  | nil =>
      rfl
  | cons L ks ih =>
      simp only [List.foldl_cons, List.reverse_cons,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      exact finiteStochasticEvolution_comp K L _


/-- Finite sequential compositions preserve a common invariant state.
For a seed kernel K and any finite list of further kernels, if the
same probability state is invariant under every kernel in the list
and under K, then it is invariant under the ordered composition
obtained by folding kernel composition from K.

**Assumptions:** one finite state space, finite nonnegative
column-stochastic kernels, and one probability state invariant under
each kernel in the finite sequence. No irreducibility, uniqueness,
reversibility, positivity lower bound, or time-homogeneity condition
beyond the finite list is required. -/
theorem finiteStochasticEvolution_invariant_under_finiteKernelComposition
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ks : List (FiniteStochasticKernel n))
    (ρ : FiniteProbabilityState n)
    (hK : finiteStochasticEvolution K ρ = ρ)
    (hks : ∀ L ∈ ks, finiteStochasticEvolution L ρ = ρ) :
    finiteStochasticEvolution (ks.foldl finiteStochasticKernelComp K) ρ = ρ := by
  induction ks generalizing K with
  | nil =>
      simpa using hK
  | cons L ks ih =>
      have hL : finiteStochasticEvolution L ρ = ρ :=
        hks L (by simp)
      have hcomp :
          finiteStochasticEvolution (finiteStochasticKernelComp K L) ρ = ρ := by
        rw [finiteStochasticEvolution_comp, hL, hK]
      have htail : ∀ M ∈ ks, finiteStochasticEvolution M ρ = ρ := by
        intro M hM
        exact hks M (by simp [hM])
      simpa only [List.foldl_cons] using
        (ih (K := finiteStochasticKernelComp K L) hcomp htail)


/-- A finite stochastic evolution preserves every probability state. -/
theorem finiteStochasticEvolution_preserves_state
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n) :
    (∑ i, (finiteStochasticEvolution K ρ).population i) = 1 :=
  (finiteStochasticEvolution K ρ).total_one


/-- A finite column-stochastic evolution contracts the ℓ¹ distance
between probability states. Equivalently, it is nonexpansive in total
variation (up to the conventional factor 1/2). The only hypotheses are
the existing nonnegative column-stochastic kernel and two probability
states; no irreducibility, reversibility, or strictly positive
transition probabilities are required. -/
theorem finiteStochasticEvolution_l1_contraction
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ σ : FiniteProbabilityState n) :
    (∑ i, |(finiteStochasticEvolution K ρ).population i -
        (finiteStochasticEvolution K σ).population i|) ≤
      ∑ j, |ρ.population j - σ.population j| := by
  have hdiff (i : Fin n) :
      (finiteStochasticEvolution K ρ).population i -
        (finiteStochasticEvolution K σ).population i =
      ∑ j, K.weight i j * (ρ.population j - σ.population j) := by
    simp only [finiteStochasticEvolution]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    (∑ i, |(finiteStochasticEvolution K ρ).population i -
        (finiteStochasticEvolution K σ).population i|) =
      ∑ i, |∑ j, K.weight i j *
        (ρ.population j - σ.population j)| := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← hdiff i]
    _ ≤ ∑ i, ∑ j, |K.weight i j *
        (ρ.population j - σ.population j)| := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, K.weight i j *
        |ρ.population j - σ.population j| := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [abs_mul, abs_of_nonneg (K.weight_nonneg i j)]
    _ = ∑ j, (∑ i, K.weight i j) *
        |ρ.population j - σ.population j| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.sum_mul]
    _ = ∑ j, |ρ.population j - σ.population j| := by
          simp [K.column_sum_one]


/-- Stability of one finite stochastic step under simultaneous
perturbations of the input probability state and the transition
kernel. The output L¹ distance is bounded by the input L¹ distance
plus the input-probability-weighted sum of the columnwise kernel
L¹ discrepancies.

**Assumptions:** two finite nonnegative column-stochastic kernels on
the same finite state space, and two finite probability states. No
irreducibility, reversibility, lower bound on transition weights, or
invariant-state assumption is required. This is a finite
discrete-time perturbation estimate. -/
theorem finiteStochasticEvolution_l1_perturbation_bound
    {n : ℕ} (K L : FiniteStochasticKernel n)
    (ρ σ : FiniteProbabilityState n) :
    (∑ i, |(finiteStochasticEvolution K ρ).population i -
        (finiteStochasticEvolution L σ).population i|) ≤
      (∑ j, |ρ.population j - σ.population j|) +
        ∑ j, ρ.population j *
          (∑ i, |K.weight i j - L.weight i j|) := by
  have hkernel :
      (∑ i, |(finiteStochasticEvolution K ρ).population i -
          (finiteStochasticEvolution L ρ).population i|) ≤
        ∑ j, ρ.population j *
          (∑ i, |K.weight i j - L.weight i j|) := by
    have hdiff (i : Fin n) :
        (finiteStochasticEvolution K ρ).population i -
          (finiteStochasticEvolution L ρ).population i =
        ∑ j, (K.weight i j - L.weight i j) * ρ.population j := by
      simp only [finiteStochasticEvolution]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    calc
      (∑ i, |(finiteStochasticEvolution K ρ).population i -
          (finiteStochasticEvolution L ρ).population i|) =
        ∑ i, |∑ j, (K.weight i j - L.weight i j) *
          ρ.population j| := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← hdiff i]
      _ ≤ ∑ i, ∑ j, |(K.weight i j - L.weight i j) *
          ρ.population j| := by
            apply Finset.sum_le_sum
            intro i hi
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, ρ.population j *
          (∑ i, |K.weight i j - L.weight i j|) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j hj
            calc
              (∑ i, |(K.weight i j - L.weight i j) *
                  ρ.population j|) =
                ∑ i, |K.weight i j - L.weight i j| *
                  ρ.population j := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [abs_mul, abs_of_nonneg (ρ.nonneg j)]
              _ = (∑ i, |K.weight i j - L.weight i j|) *
                    ρ.population j := by
                    rw [Finset.sum_mul]
              _ = ρ.population j *
                    (∑ i, |K.weight i j - L.weight i j|) := by
                    ring
  calc
    (∑ i, |(finiteStochasticEvolution K ρ).population i -
        (finiteStochasticEvolution L σ).population i|) ≤
      ∑ i, (|(finiteStochasticEvolution K ρ).population i -
          (finiteStochasticEvolution L ρ).population i| +
        |(finiteStochasticEvolution L ρ).population i -
          (finiteStochasticEvolution L σ).population i|) := by
            apply Finset.sum_le_sum
            intro i hi
            exact abs_sub_le
              ((finiteStochasticEvolution K ρ).population i)
              ((finiteStochasticEvolution L ρ).population i)
              ((finiteStochasticEvolution L σ).population i)
    _ = (∑ i, |(finiteStochasticEvolution K ρ).population i -
          (finiteStochasticEvolution L ρ).population i|) +
        (∑ i, |(finiteStochasticEvolution L ρ).population i -
          (finiteStochasticEvolution L σ).population i|) := by
            rw [Finset.sum_add_distrib]
    _ ≤ (∑ j, ρ.population j *
          (∑ i, |K.weight i j - L.weight i j|)) +
        (∑ j, |ρ.population j - σ.population j|) := by
          exact add_le_add hkernel
            (finiteStochasticEvolution_l1_contraction L ρ σ)
    _ = (∑ j, |ρ.population j - σ.population j|) +
        ∑ j, ρ.population j *
          (∑ i, |K.weight i j - L.weight i j|) := by
            ring


/-- A finite column-stochastic kernel is an ℓ¹ contraction on every
real signed vector, without a probability or zero-total-mass
assumption. This is the operator-norm form of total-variation
contraction. -/
theorem finiteStochasticKernel_l1_operator_bound
    {n : ℕ} (K : FiniteStochasticKernel n) (x : Fin n → ℝ) :
    (∑ i, |∑ j, K.weight i j * x j|) ≤
      ∑ j, |x j| := by
  calc
    (∑ i, |∑ j, K.weight i j * x j|) ≤
        ∑ i, ∑ j, |K.weight i j * x j| := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ i, K.weight i j) * |x j| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          calc
            (∑ i, |K.weight i j * x j|) =
                ∑ i, K.weight i j * |x j| := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [abs_mul, abs_of_nonneg (K.weight_nonneg i j)]
            _ = (∑ i, K.weight i j) * |x j| := by
                  rw [Finset.sum_mul]
    _ = ∑ j, |x j| := by
          simp [K.column_sum_one]


/-- A uniform positive lower bound on every entry of a finite
column-stochastic kernel gives a strict ℓ¹ contraction on
zero-mass signed vectors. The contraction factor is 1 - n * ε,
where ε is the common entrywise lower bound. -/
theorem finiteStochasticKernel_l1_zeroMass_strict_contraction
    {n : ℕ} (K : FiniteStochasticKernel n) (ε : ℝ)
    (hε : 0 < ε)
    (hlower : ∀ i j, ε ≤ K.weight i j)
    (hεmass : (n : ℝ) * ε ≤ 1)
    (x : Fin n → ℝ) (hx : ∑ j, x j = 0) :
    (∑ i, |∑ j, K.weight i j * x j|) ≤
      (1 - (n : ℝ) * ε) * ∑ j, |x j| := by
  have hcenter (i : Fin n) :
      (∑ j, K.weight i j * x j) =
        ∑ j, (K.weight i j - ε) * x j := by
    calc
      (∑ j, K.weight i j * x j) =
          ∑ j, ((K.weight i j - ε) * x j + ε * x j) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (∑ j, (K.weight i j - ε) * x j) +
          ε * (∑ j, x j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ j, (K.weight i j - ε) * x j := by
            rw [hx]
            ring
  have hcolumn (j : Fin n) :
      (∑ i, (K.weight i j - ε)) =
        1 - (n : ℝ) * ε := by
    rw [Finset.sum_sub_distrib, K.column_sum_one j]
    simp
  calc
    (∑ i, |∑ j, K.weight i j * x j|) =
        ∑ i, |∑ j, (K.weight i j - ε) * x j| := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hcenter i]
    _ ≤ ∑ i, ∑ j, |(K.weight i j - ε) * x j| := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ i, (K.weight i j - ε)) * |x j| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          calc
            (∑ i, |(K.weight i j - ε) * x j|) =
                ∑ i, (K.weight i j - ε) * |x j| := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hlower i j))]
            _ = (∑ i, (K.weight i j - ε)) * |x j| := by
                  rw [Finset.sum_mul]
    _ = (1 - (n : ℝ) * ε) * ∑ j, |x j| := by
          simp_rw [hcolumn]
          rw [← Finset.mul_sum]




/-- Doeblin-type strict ℓ¹ contraction from a common subprobability
minorization. A finite column-stochastic kernel contracts every
zero-total-mass signed vector by the factor 1 - ∑ᵢ νᵢ whenever each
column dominates the same nonnegative measure ν of strictly
positive total mass. This generalizes the uniform entrywise lower
bound by allowing a nonuniform minorizing measure.

**Assumptions:** finite state space; nonnegative column-stochastic
kernel; common minorizing vector ν with νᵢ ≥ 0,
νᵢ ≤ Kᵢⱼ for every i,j, and 0 < ∑ᵢ νᵢ ≤ 1; and a real signed
vector with zero total mass. No irreducibility, reversibility, or
strict positivity of individual entries is required. -/
theorem finiteStochasticKernel_l1_zeroMass_strict_contraction_of_common_minorization
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ν : Fin n → ℝ)
    (hνnonneg : ∀ i, 0 ≤ ν i)
    (hminor : ∀ i j, ν i ≤ K.weight i j)
    (hνmass_pos : 0 < ∑ i, ν i)
    (hνmass_le_one : ∑ i, ν i ≤ 1)
    (x : Fin n → ℝ) (hx : ∑ j, x j = 0) :
    (∑ i, |∑ j, K.weight i j * x j|) ≤
      (1 - ∑ i, ν i) * ∑ j, |x j| := by
  have hcenter (i : Fin n) :
      (∑ j, K.weight i j * x j) =
        ∑ j, (K.weight i j - ν i) * x j := by
    calc
      (∑ j, K.weight i j * x j) =
          ∑ j, ((K.weight i j - ν i) * x j + ν i * x j) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (∑ j, (K.weight i j - ν i) * x j) +
          ν i * (∑ j, x j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ j, (K.weight i j - ν i) * x j := by
            rw [hx]
            ring
  have hcolumn (j : Fin n) :
      (∑ i, (K.weight i j - ν i)) =
        1 - ∑ i, ν i := by
    rw [Finset.sum_sub_distrib, K.column_sum_one j]
  calc
    (∑ i, |∑ j, K.weight i j * x j|) =
        ∑ i, |∑ j, (K.weight i j - ν i) * x j| := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hcenter i]
    _ ≤ ∑ i, ∑ j, |(K.weight i j - ν i) * x j| := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ i, (K.weight i j - ν i)) * |x j| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          calc
            (∑ i, |(K.weight i j - ν i) * x j|) =
                ∑ i, (K.weight i j - ν i) * |x j| := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hminor i j))]
            _ = (∑ i, (K.weight i j - ν i)) * |x j| := by
                  rw [Finset.sum_mul]
    _ = (1 - ∑ i, ν i) * ∑ j, |x j| := by
          simp_rw [hcolumn]
          rw [← Finset.mul_sum]

/-- A finite column-stochastic kernel with a uniform positive lower
bound on every entry has at most one invariant probability state.
The proof applies the strict zero-mass ℓ¹ contraction to the
difference of two invariant states.

The explicit assumption 0 < n * ε records that the contraction
factor is strictly below one; for a nonempty probability space it
follows from ε > 0. -/
theorem finiteStochasticKernel_invariant_probability_unique
    {n : ℕ} (K : FiniteStochasticKernel n) (ε : ℝ)
    (hε : 0 < ε)
    (hlower : ∀ i j, ε ≤ K.weight i j)
    (hεmass : (n : ℝ) * ε ≤ 1)
    (hεtotal : 0 < (n : ℝ) * ε)
    (ρ σ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (hσ : finiteStochasticEvolution K σ = σ) :
    ρ = σ := by
  have hzero : ∑ j, (ρ.population j - σ.population j) = 0 := by
    rw [Finset.sum_sub_distrib, ρ.total_one, σ.total_one]
    ring
  have hcontract :=
    finiteStochasticKernel_l1_zeroMass_strict_contraction
      K ε hε hlower hεmass
      (fun j => ρ.population j - σ.population j) hzero
  have hρi (i : Fin n) :
      (∑ j, K.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg (fun s : FiniteProbabilityState n => s.population i) hρ
    simpa only [finiteStochasticEvolution] using h
  have hσi (i : Fin n) :
      (∑ j, K.weight i j * σ.population j) = σ.population i := by
    have h := congrArg (fun s : FiniteProbabilityState n => s.population i) hσ
    simpa only [finiteStochasticEvolution] using h
  have heq :
      (∑ i, |∑ j, K.weight i j *
          (ρ.population j - σ.population j)|) =
        ∑ j, |ρ.population j - σ.population j| := by
    calc
      (∑ i, |∑ j, K.weight i j *
          (ρ.population j - σ.population j)|) =
          ∑ i, |(∑ j, K.weight i j * ρ.population j) -
            (∑ j, K.weight i j * σ.population j)| := by
              apply Finset.sum_congr rfl
              intro i _
              congr 1
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro j _
              ring
      _ = ∑ i, |ρ.population i - σ.population i| := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hρi i, hσi i]
      _ = ∑ j, |ρ.population j - σ.population j| := rfl
  rw [heq] at hcontract
  have hdist_nonneg :
      0 ≤ ∑ j, |ρ.population j - σ.population j| := by
    apply Finset.sum_nonneg
    intro j hj
    exact abs_nonneg _
  have hdist_zero :
      (∑ j, |ρ.population j - σ.population j|) = 0 := by
    nlinarith
  apply finiteProbabilityState_ext
  intro i
  have hcoord :
      |ρ.population i - σ.population i| = 0 := by
    have hle :
        |ρ.population i - σ.population i| ≤
          ∑ j, |ρ.population j - σ.population j| :=
      Finset.single_le_sum
        (fun j hj => abs_nonneg (ρ.population j - σ.population j))
        (Finset.mem_univ i)
    rw [hdist_zero] at hle
    exact le_antisymm hle (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hcoord)


/-- The state obtained after a finite number of repeated applications
of one fixed stochastic kernel. -/
def finiteStochasticEvolutionIterate {n : ℕ}
    (K : FiniteStochasticKernel n) :
    ℕ → FiniteProbabilityState n → FiniteProbabilityState n
  | 0, ρ => ρ
  | m + 1, ρ =>
      finiteStochasticEvolution K
        (finiteStochasticEvolutionIterate K m ρ)

/-- The Cesàro average of the first m iterates of a finite
column-stochastic evolution has an L¹ one-step drift bounded by
2/m. Equivalently, the time-averaged state is an approximate
invariant state, with an explicit finite-horizon error that does not
assume irreducibility, reversibility, or existence of an invariant
state.

**Assumptions:** a finite nonnegative column-stochastic kernel, an
arbitrary finite probability state, and a positive integer horizon m.
This is a finite discrete-time estimate. -/
theorem finiteStochasticEvolutionIterate_cesaro_l1_drift
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n) (m : ℕ) (hm : 0 < m) :
    (∑ i, |(1 / (m : ℝ)) *
      (∑ r ∈ Finset.range m,
        ((finiteStochasticEvolutionIterate K (r + 1) ρ).population i -
          (finiteStochasticEvolutionIterate K r ρ).population i))|) ≤
      2 / (m : ℝ) := by
  have htel_all (k : ℕ) (i : Fin n) :
      (∑ r ∈ Finset.range k,
        ((finiteStochasticEvolutionIterate K (r + 1) ρ).population i -
          (finiteStochasticEvolutionIterate K r ρ).population i)) =
        (finiteStochasticEvolutionIterate K k ρ).population i -
          ρ.population i := by
    induction k with
    | zero => simp [finiteStochasticEvolutionIterate]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have htel (i : Fin n) := htel_all m i
  have hdist :
      (∑ i, |(finiteStochasticEvolutionIterate K m ρ).population i -
        ρ.population i|) ≤ 2 := by
    calc
      (∑ i, |(finiteStochasticEvolutionIterate K m ρ).population i -
          ρ.population i|) ≤
        ∑ i, ((finiteStochasticEvolutionIterate K m ρ).population i +
          ρ.population i) := by
            apply Finset.sum_le_sum
            intro i hi
            have hleft :
                0 ≤ (finiteStochasticEvolutionIterate K m ρ).population i :=
              (finiteStochasticEvolutionIterate K m ρ).nonneg i
            have hright : 0 ≤ ρ.population i := ρ.nonneg i
            have h := abs_sub_le
              ((finiteStochasticEvolutionIterate K m ρ).population i)
              0 (ρ.population i)
            simpa [abs_of_nonneg hleft, abs_of_nonneg hright] using h
      _ = (∑ i, (finiteStochasticEvolutionIterate K m ρ).population i) +
          ∑ i, ρ.population i := by
            rw [Finset.sum_add_distrib]
      _ = 2 := by
            rw [(finiteStochasticEvolutionIterate K m ρ).total_one,
              ρ.total_one]
            norm_num
  calc
    (∑ i, |(1 / (m : ℝ)) *
        (∑ r ∈ Finset.range m,
          ((finiteStochasticEvolutionIterate K (r + 1) ρ).population i -
            (finiteStochasticEvolutionIterate K r ρ).population i))|) =
      (1 / (m : ℝ)) *
        (∑ i, |(finiteStochasticEvolutionIterate K m ρ).population i -
          ρ.population i|) := by
            calc
              (∑ i, |(1 / (m : ℝ)) *
                  (∑ r ∈ Finset.range m,
                    ((finiteStochasticEvolutionIterate K (r + 1) ρ).population i -
                      (finiteStochasticEvolutionIterate K r ρ).population i))|) =
                ∑ i, (1 / (m : ℝ)) *
                  |(finiteStochasticEvolutionIterate K m ρ).population i -
                    ρ.population i| := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      rw [htel i, abs_mul,
                        abs_of_nonneg (by positivity)]
              _ = (1 / (m : ℝ)) *
                    (∑ i, |(finiteStochasticEvolutionIterate K m ρ).population i -
                      ρ.population i|) := by
                    rw [Finset.mul_sum]
    _ ≤ (1 / (m : ℝ)) * 2 := by
          apply mul_le_mul_of_nonneg_left hdist
          positivity
    _ = 2 / (m : ℝ) := by ring

/-- The one-step defect of the Cesàro average of the first m
iterates is exactly the endpoint defect divided by m. Thus the
approximate-invariance estimate is a finite-horizon boundary identity,
not an asymptotic assertion.

**Assumptions:** a finite state space, a nonnegative column-stochastic
kernel, an arbitrary probability initial state, and a positive integer
horizon m. No irreducibility, reversibility, aperiodicity, or invariant
state is assumed. -/
theorem finiteStochasticEvolutionIterate_cesaro_boundary_identity
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n) (m : ℕ) (hm : 0 < m)
    (i : Fin n) :
    (∑ j, K.weight i j *
        ((1 / (m : ℝ)) *
          (∑ r ∈ Finset.range m,
            (finiteStochasticEvolutionIterate K r ρ).population j))) -
      (1 / (m : ℝ)) *
        (∑ r ∈ Finset.range m,
          (finiteStochasticEvolutionIterate K r ρ).population i) =
      (1 / (m : ℝ)) *
        ((finiteStochasticEvolutionIterate K m ρ).population i -
          ρ.population i) := by
  let c : ℝ := 1 / (m : ℝ)
  have hstep (r : ℕ) :
      (∑ j, K.weight i j *
        (finiteStochasticEvolutionIterate K r ρ).population j) =
        (finiteStochasticEvolutionIterate K (r + 1) ρ).population i := by
    simp [finiteStochasticEvolutionIterate, finiteStochasticEvolution]
  have hfirst :
      (∑ j, K.weight i j *
        (c * (∑ r ∈ Finset.range m,
          (finiteStochasticEvolutionIterate K r ρ).population j))) =
      c * (∑ r ∈ Finset.range m,
        (finiteStochasticEvolutionIterate K (r + 1) ρ).population i) := by
    calc
      (∑ j, K.weight i j *
          (c * (∑ r ∈ Finset.range m,
            (finiteStochasticEvolutionIterate K r ρ).population j))) =
        c * (∑ j, K.weight i j *
          (∑ r ∈ Finset.range m,
            (finiteStochasticEvolutionIterate K r ρ).population j)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ = c * (∑ j, ∑ r ∈ Finset.range m,
          K.weight i j *
            (finiteStochasticEvolutionIterate K r ρ).population j) := by
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mul_sum]
      _ = c * (∑ r ∈ Finset.range m, ∑ j,
          K.weight i j *
            (finiteStochasticEvolutionIterate K r ρ).population j) := by
              congr 1
              rw [Finset.sum_comm]
      _ = c * (∑ r ∈ Finset.range m,
          (finiteStochasticEvolutionIterate K (r + 1) ρ).population i) := by
              congr 1
  have htel (k : ℕ) :
      (∑ r ∈ Finset.range k,
        (finiteStochasticEvolutionIterate K (r + 1) ρ).population i) -
      (∑ r ∈ Finset.range k,
        (finiteStochasticEvolutionIterate K r ρ).population i) =
      (finiteStochasticEvolutionIterate K k ρ).population i -
        ρ.population i := by
    induction k with
    | zero =>
        simp [finiteStochasticEvolutionIterate]
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have := ih
        simp only [finiteStochasticEvolutionIterate] at this ⊢
        linarith [this]
  change
    (∑ j, K.weight i j *
        (c * (∑ r ∈ Finset.range m,
          (finiteStochasticEvolutionIterate K r ρ).population j))) -
      c * (∑ r ∈ Finset.range m,
        (finiteStochasticEvolutionIterate K r ρ).population i) =
      c * ((finiteStochasticEvolutionIterate K m ρ).population i -
        ρ.population i)
  rw [hfirst, ← mul_sub, htel m]

/-- Quantitative geometric convergence toward a given invariant state
for a uniformly positive finite stochastic kernel.

The assumptions are explicit: every entry is at least ε > 0,
n * ε ≤ 1, and 0 < n * ε (so the contraction factor is strictly
below one), and σ is an invariant probability state. The conclusion
bounds the ℓ¹ distance after m steps by (1 - nε)^m times the
initial distance. This is conditional convergence to the supplied
invariant state; existence is not asserted here. -/
theorem finiteStochasticEvolutionIterate_l1_geometric_bound
    {n : ℕ} (K : FiniteStochasticKernel n) (ε : ℝ)
    (hε : 0 < ε)
    (hlower : ∀ i j, ε ≤ K.weight i j)
    (hεmass : (n : ℝ) * ε ≤ 1)
    (hεtotal : 0 < (n : ℝ) * ε)
    (ρ σ : FiniteProbabilityState n)
    (hσ : finiteStochasticEvolution K σ = σ)
    (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionIterate K m ρ).population i -
        σ.population i|) ≤
      (1 - (n : ℝ) * ε) ^ m *
        (∑ j, |ρ.population j - σ.population j|) := by
  have hq : 0 ≤ 1 - (n : ℝ) * ε := by
    exact sub_nonneg.mpr hεmass
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionIterate K m ρ
      have hzero : ∑ j, (τ.population j - σ.population j) = 0 := by
        rw [Finset.sum_sub_distrib, τ.total_one, σ.total_one]
        ring
      have hτi (i : Fin n) :
          (∑ j, K.weight i j * τ.population j) =
            (finiteStochasticEvolution K τ).population i := rfl
      have hσi (i : Fin n) :
          (∑ j, K.weight i j * σ.population j) = σ.population i := by
        have h := congrArg
          (fun s : FiniteProbabilityState n => s.population i) hσ
        simpa only [finiteStochasticEvolution] using h
      have hcontract :=
        finiteStochasticKernel_l1_zeroMass_strict_contraction
          K ε hε hlower hεmass
          (fun j => τ.population j - σ.population j) hzero
      have heq :
          (∑ i, |∑ j, K.weight i j *
              (τ.population j - σ.population j)|) =
            ∑ i, |(finiteStochasticEvolution K τ).population i -
              σ.population i| := by
        calc
          (∑ i, |∑ j, K.weight i j *
              (τ.population j - σ.population j)|) =
              ∑ i, |(∑ j, K.weight i j * τ.population j) -
                (∑ j, K.weight i j * σ.population j)| := by
                  apply Finset.sum_congr rfl
                  intro i _
                  congr 1
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
          _ = ∑ i, |(finiteStochasticEvolution K τ).population i -
                σ.population i| := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hτi i, hσi i]
      rw [heq] at hcontract
      change
        (∑ i, |(finiteStochasticEvolution K τ).population i -
          σ.population i|) ≤
        (1 - (n : ℝ) * ε) ^ (m + 1) *
          (∑ j, |ρ.population j - σ.population j|)
      calc
        (∑ i, |(finiteStochasticEvolution K τ).population i -
            σ.population i|) ≤
            (1 - (n : ℝ) * ε) *
              (∑ j, |τ.population j - σ.population j|) :=
          hcontract
        _ ≤ (1 - (n : ℝ) * ε) *
              ((1 - (n : ℝ) * ε) ^ m *
                (∑ j, |ρ.population j - σ.population j|)) :=
          mul_le_mul_of_nonneg_left ih hq
        _ = (1 - (n : ℝ) * ε) ^ (m + 1) *
              (∑ j, |ρ.population j - σ.population j|) := by
          rw [pow_succ]
          ring


/-- Two arbitrary initial probability states lose their initial
distinguishability at a geometric rate under repeated application of
the same uniformly positive finite stochastic kernel.

Unlike the convergence-to-a-stationary-state estimate, this pairwise
bound does not assume or select an invariant state. It compares any
two initial distributions directly.

**Assumptions:** a finite nonnegative column-stochastic kernel, a
uniform entrywise lower bound ε > 0, n * ε ≤ 1, and 0 < n * ε.
Both initial states are finite probability states. -/
theorem finiteStochasticEvolutionIterate_l1_pairwise_geometric_contraction
    {n : ℕ} (K : FiniteStochasticKernel n) (ε : ℝ)
    (hε : 0 < ε)
    (hlower : ∀ i j, ε ≤ K.weight i j)
    (hεmass : (n : ℝ) * ε ≤ 1)
    (hεtotal : 0 < (n : ℝ) * ε)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionIterate K m ρ).population i -
        (finiteStochasticEvolutionIterate K m σ).population i|) ≤
      (1 - (n : ℝ) * ε) ^ m *
        (∑ j, |ρ.population j - σ.population j|) := by
  have hq : 0 ≤ 1 - (n : ℝ) * ε := by
    exact sub_nonneg.mpr hεmass
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionIterate K m ρ
      let υ := finiteStochasticEvolutionIterate K m σ
      have hzero : ∑ j, (τ.population j - υ.population j) = 0 := by
        rw [Finset.sum_sub_distrib, τ.total_one, υ.total_one]
        ring
      have hτi (i : Fin n) :
          (∑ j, K.weight i j * τ.population j) =
            (finiteStochasticEvolution K τ).population i := rfl
      have hυi (i : Fin n) :
          (∑ j, K.weight i j * υ.population j) =
            (finiteStochasticEvolution K υ).population i := rfl
      have hcontract :=
        finiteStochasticKernel_l1_zeroMass_strict_contraction
          K ε hε hlower hεmass
          (fun j => τ.population j - υ.population j) hzero
      have heq :
          (∑ i, |∑ j, K.weight i j *
              (τ.population j - υ.population j)|) =
            ∑ i, |(finiteStochasticEvolution K τ).population i -
              (finiteStochasticEvolution K υ).population i| := by
        calc
          (∑ i, |∑ j, K.weight i j *
              (τ.population j - υ.population j)|) =
              ∑ i, |(∑ j, K.weight i j * τ.population j) -
                (∑ j, K.weight i j * υ.population j)| := by
                  apply Finset.sum_congr rfl
                  intro i _
                  congr 1
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
          _ = ∑ i, |(finiteStochasticEvolution K τ).population i -
                (finiteStochasticEvolution K υ).population i| := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hτi i, hυi i]
      rw [heq] at hcontract
      change
        (∑ i, |(finiteStochasticEvolution K τ).population i -
          (finiteStochasticEvolution K υ).population i|) ≤
        (1 - (n : ℝ) * ε) ^ (m + 1) *
          (∑ j, |ρ.population j - σ.population j|)
      calc
        (∑ i, |(finiteStochasticEvolution K τ).population i -
            (finiteStochasticEvolution K υ).population i|) ≤
            (1 - (n : ℝ) * ε) *
              (∑ j, |τ.population j - υ.population j|) :=
          hcontract
        _ ≤ (1 - (n : ℝ) * ε) *
              ((1 - (n : ℝ) * ε) ^ m *
                (∑ j, |ρ.population j - σ.population j|)) :=
          mul_le_mul_of_nonneg_left ih hq
        _ = (1 - (n : ℝ) * ε) ^ (m + 1) *
              (∑ j, |ρ.population j - σ.population j|) := by
          rw [pow_succ]
          ring

/-- Pairwise geometric L¹ mixing under a common nonuniform
minorization. Repeated application of one finite column-stochastic
kernel contracts the distance between any two initial probability
states by the m-th power of 1 - ∑ᵢ νᵢ.

This extends the uniform entrywise lower-bound estimate to a shared
minorizing subprobability vector whose coordinates may vary.

**Assumptions:** a finite nonnegative column-stochastic kernel; a
common vector ν with νᵢ ≥ 0, νᵢ ≤ Kᵢⱼ for every i,j, and
0 < ∑ᵢ νᵢ ≤ 1; two arbitrary finite probability states; and a
natural-number iteration horizon. No invariant state, irreducibility,
reversibility, or uniform entrywise lower bound is assumed. -/
theorem finiteStochasticEvolutionIterate_l1_pairwise_geometric_contraction_of_common_minorization
    {n : ℕ} (K : FiniteStochasticKernel n) (ν : Fin n → ℝ)
    (hνnonneg : ∀ i, 0 ≤ ν i)
    (hminor : ∀ i j, ν i ≤ K.weight i j)
    (hνmass_pos : 0 < ∑ i, ν i)
    (hνmass_le_one : ∑ i, ν i ≤ 1)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionIterate K m ρ).population i -
        (finiteStochasticEvolutionIterate K m σ).population i|) ≤
      (1 - ∑ i, ν i) ^ m *
        (∑ j, |ρ.population j - σ.population j|) := by
  have hq : 0 ≤ 1 - ∑ i, ν i :=
    sub_nonneg.mpr hνmass_le_one
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionIterate K m ρ
      let υ := finiteStochasticEvolutionIterate K m σ
      have hzero : ∑ j, (τ.population j - υ.population j) = 0 := by
        rw [Finset.sum_sub_distrib, τ.total_one, υ.total_one]
        ring
      have hτi (i : Fin n) :
          (∑ j, K.weight i j * τ.population j) =
            (finiteStochasticEvolution K τ).population i := rfl
      have hυi (i : Fin n) :
          (∑ j, K.weight i j * υ.population j) =
            (finiteStochasticEvolution K υ).population i := rfl
      have hcontract :=
        finiteStochasticKernel_l1_zeroMass_strict_contraction_of_common_minorization
          K ν hνnonneg hminor hνmass_pos hνmass_le_one
          (fun j => τ.population j - υ.population j) hzero
      have heq :
          (∑ i, |∑ j, K.weight i j *
              (τ.population j - υ.population j)|) =
            ∑ i, |(finiteStochasticEvolution K τ).population i -
              (finiteStochasticEvolution K υ).population i| := by
        calc
          (∑ i, |∑ j, K.weight i j *
              (τ.population j - υ.population j)|) =
              ∑ i, |(∑ j, K.weight i j * τ.population j) -
                (∑ j, K.weight i j * υ.population j)| := by
                  apply Finset.sum_congr rfl
                  intro i _
                  congr 1
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
          _ = ∑ i, |(finiteStochasticEvolution K τ).population i -
                (finiteStochasticEvolution K υ).population i| := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hτi i, hυi i]
      rw [heq] at hcontract
      change
        (∑ i, |(finiteStochasticEvolution K τ).population i -
          (finiteStochasticEvolution K υ).population i|) ≤
        (1 - ∑ i, ν i) ^ (m + 1) *
          (∑ j, |ρ.population j - σ.population j|)
      calc
        (∑ i, |(finiteStochasticEvolution K τ).population i -
            (finiteStochasticEvolution K υ).population i|) ≤
            (1 - ∑ i, ν i) *
              (∑ j, |τ.population j - υ.population j|) :=
          hcontract
        _ ≤ (1 - ∑ i, ν i) *
              ((1 - ∑ i, ν i) ^ m *
                (∑ j, |ρ.population j - σ.population j|)) :=
          mul_le_mul_of_nonneg_left ih hq
        _ = (1 - ∑ i, ν i) ^ (m + 1) *
              (∑ j, |ρ.population j - σ.population j|) := by
          rw [pow_succ]
          ring


/-- The state obtained after a finite number of steps with a
time-dependent sequence of finite stochastic kernels. At step m, the
kernel K m is applied to the state produced by the first m steps. -/
def finiteStochasticEvolutionNonautonomousIterate {n : ℕ}
    (K : ℕ → FiniteStochasticKernel n) :
    ℕ → FiniteProbabilityState n → FiniteProbabilityState n
  | 0, ρ => ρ
  | m + 1, ρ =>
      finiteStochasticEvolution (K m)
        (finiteStochasticEvolutionNonautonomousIterate K m ρ)

/-- Uniform positivity at every time step gives geometric contraction
between any two initial states, even when the stochastic kernel changes
at every step.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on the same finite state space; one common lower bound
0 < ε ≤ K m i j for every time m and every pair of states; n * ε ≤ 1
and 0 < n * ε; and two arbitrary finite probability states.
No time-homogeneity, invariant state, reversibility, or stationarity
assumption is made. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_pairwise_geometric_contraction
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n) (ε : ℝ)
    (hε : 0 < ε)
    (hlower : ∀ m i j, ε ≤ (K m).weight i j)
    (hεmass : (n : ℝ) * ε ≤ 1)
    (hεtotal : 0 < (n : ℝ) * ε)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate K m σ).population i|) ≤
      (1 - (n : ℝ) * ε) ^ m *
        (∑ j, |ρ.population j - σ.population j|) := by
  have hq : 0 ≤ 1 - (n : ℝ) * ε := by
    exact sub_nonneg.mpr hεmass
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionNonautonomousIterate K m ρ
      let υ := finiteStochasticEvolutionNonautonomousIterate K m σ
      have hzero : ∑ j, (τ.population j - υ.population j) = 0 := by
        rw [Finset.sum_sub_distrib, τ.total_one, υ.total_one]
        ring
      have hτi (i : Fin n) :
          (∑ j, (K m).weight i j * τ.population j) =
            (finiteStochasticEvolution (K m) τ).population i := rfl
      have hυi (i : Fin n) :
          (∑ j, (K m).weight i j * υ.population j) =
            (finiteStochasticEvolution (K m) υ).population i := rfl
      have hcontract :=
        finiteStochasticKernel_l1_zeroMass_strict_contraction
          (K m) ε hε (hlower m) hεmass
          (fun j => τ.population j - υ.population j) hzero
      have heq :
          (∑ i, |∑ j, (K m).weight i j *
              (τ.population j - υ.population j)|) =
            ∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i| := by
        calc
          (∑ i, |∑ j, (K m).weight i j *
              (τ.population j - υ.population j)|) =
              ∑ i, |(∑ j, (K m).weight i j * τ.population j) -
                (∑ j, (K m).weight i j * υ.population j)| := by
                  apply Finset.sum_congr rfl
                  intro i _
                  congr 1
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
          _ = ∑ i, |(finiteStochasticEvolution (K m) τ).population i -
                (finiteStochasticEvolution (K m) υ).population i| := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hτi i, hυi i]
      rw [heq] at hcontract
      change
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
          (finiteStochasticEvolution (K m) υ).population i|) ≤
        (1 - (n : ℝ) * ε) ^ (m + 1) *
          (∑ j, |ρ.population j - σ.population j|)
      calc
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (K m) υ).population i|) ≤
            (1 - (n : ℝ) * ε) *
              (∑ j, |τ.population j - υ.population j|) :=
          hcontract
        _ ≤ (1 - (n : ℝ) * ε) *
              ((1 - (n : ℝ) * ε) ^ m *
                (∑ j, |ρ.population j - σ.population j|)) :=
          mul_le_mul_of_nonneg_left ih hq
        _ = (1 - (n : ℝ) * ε) ^ (m + 1) *
              (∑ j, |ρ.population j - σ.population j|) := by
          rw [pow_succ]
          ring


/-- A time-dependent Doeblin minorization gives a product-form
contraction bound for a nonautonomous finite stochastic evolution.
The lower bound may vary from step to step; the accumulated factor is
the product of the individual one-step contraction factors.

**Assumptions:** a fixed finite state space; at each time m a
nonnegative column-stochastic kernel K m; a sequence ε m > 0 with
ε m ≤ K m.weight i j for every pair of states; n * ε m ≤ 1 and
0 < n * ε m at every step; and two arbitrary finite probability
initial states. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_time_dependent_geometric_contraction
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (ε : ℕ → ℝ)
    (hε : ∀ m, 0 < ε m)
    (hlower : ∀ m i j, ε m ≤ (K m).weight i j)
    (hεmass : ∀ m, (n : ℝ) * ε m ≤ 1)
    (hεtotal : ∀ m, 0 < (n : ℝ) * ε m)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate K m σ).population i|) ≤
      (∏ r ∈ Finset.range m, (1 - (n : ℝ) * ε r)) *
        (∑ j, |ρ.population j - σ.population j|) := by
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionNonautonomousIterate K m ρ
      let υ := finiteStochasticEvolutionNonautonomousIterate K m σ
      have hzero : ∑ j, (τ.population j - υ.population j) = 0 := by
        rw [Finset.sum_sub_distrib, τ.total_one, υ.total_one]
        ring
      have hτi (i : Fin n) :
          (∑ j, (K m).weight i j * τ.population j) =
            (finiteStochasticEvolution (K m) τ).population i := rfl
      have hυi (i : Fin n) :
          (∑ j, (K m).weight i j * υ.population j) =
            (finiteStochasticEvolution (K m) υ).population i := rfl
      have hcontract :=
        finiteStochasticKernel_l1_zeroMass_strict_contraction
          (K m) (ε m) (hε m) (hlower m) (hεmass m)
          (fun j => τ.population j - υ.population j) hzero
      have heq :
          (∑ i, |∑ j, (K m).weight i j *
              (τ.population j - υ.population j)|) =
            ∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i| := by
        calc
          (∑ i, |∑ j, (K m).weight i j *
              (τ.population j - υ.population j)|) =
              ∑ i, |(∑ j, (K m).weight i j * τ.population j) -
                (∑ j, (K m).weight i j * υ.population j)| := by
                  apply Finset.sum_congr rfl
                  intro i _
                  congr 1
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
          _ = ∑ i, |(finiteStochasticEvolution (K m) τ).population i -
                (finiteStochasticEvolution (K m) υ).population i| := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hτi i, hυi i]
      rw [heq] at hcontract
      have hq : 0 ≤ 1 - (n : ℝ) * ε m :=
        sub_nonneg.mpr (hεmass m)
      change
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
          (finiteStochasticEvolution (K m) υ).population i|) ≤
        (∏ r ∈ Finset.range (m + 1), (1 - (n : ℝ) * ε r)) *
          (∑ j, |ρ.population j - σ.population j|)
      calc
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (K m) υ).population i|) ≤
            (1 - (n : ℝ) * ε m) *
              (∑ j, |τ.population j - υ.population j|) :=
          hcontract
        _ ≤ (1 - (n : ℝ) * ε m) *
              ((∏ r ∈ Finset.range m, (1 - (n : ℝ) * ε r)) *
                (∑ j, |ρ.population j - σ.population j|)) :=
          mul_le_mul_of_nonneg_left ih hq
        _ = (∏ r ∈ Finset.range (m + 1), (1 - (n : ℝ) * ε r)) *
              (∑ j, |ρ.population j - σ.population j|) := by
          rw [Finset.prod_range_succ]
          ring


/-- Product-form pairwise L¹ mixing for a nonautonomous finite
stochastic evolution under time-dependent, possibly nonuniform
minorization vectors. At each step m, every column of K m dominates
the same nonnegative vector ν m; the contraction factor at that step
is 1 - ∑ᵢ ν m i.

**Assumptions:** a fixed finite state space; for every time m, a
nonnegative column-stochastic kernel K m; a vector ν m with
ν m i ≥ 0, ν m i ≤ (K m).weight i j for all i,j, and
0 < ∑ᵢ ν m i ≤ 1; two arbitrary finite probability initial states;
and a finite horizon. No invariant state, reversibility,
irreducibility, or time-independent minorizing measure is assumed. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_pairwise_geometric_contraction_of_time_dependent_common_minorization
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (ν : ℕ → Fin n → ℝ)
    (hνnonneg : ∀ m i, 0 ≤ ν m i)
    (hminor : ∀ m i j, ν m i ≤ (K m).weight i j)
    (hνmass_pos : ∀ m, 0 < ∑ i, ν m i)
    (hνmass_le_one : ∀ m, ∑ i, ν m i ≤ 1)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate K m σ).population i|) ≤
      (∏ r ∈ Finset.range m, (1 - ∑ i, ν r i)) *
        (∑ j, |ρ.population j - σ.population j|) := by
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionNonautonomousIterate K m ρ
      let υ := finiteStochasticEvolutionNonautonomousIterate K m σ
      have hzero : ∑ j, (τ.population j - υ.population j) = 0 := by
        rw [Finset.sum_sub_distrib, τ.total_one, υ.total_one]
        ring
      have hτi (i : Fin n) :
          (∑ j, (K m).weight i j * τ.population j) =
            (finiteStochasticEvolution (K m) τ).population i := rfl
      have hυi (i : Fin n) :
          (∑ j, (K m).weight i j * υ.population j) =
            (finiteStochasticEvolution (K m) υ).population i := rfl
      have hcontract :=
        finiteStochasticKernel_l1_zeroMass_strict_contraction_of_common_minorization
          (K m) (ν m) (hνnonneg m) (hminor m)
          (hνmass_pos m) (hνmass_le_one m)
          (fun j => τ.population j - υ.population j) hzero
      have heq :
          (∑ i, |∑ j, (K m).weight i j *
              (τ.population j - υ.population j)|) =
            ∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i| := by
        calc
          (∑ i, |∑ j, (K m).weight i j *
              (τ.population j - υ.population j)|) =
              ∑ i, |(∑ j, (K m).weight i j * τ.population j) -
                (∑ j, (K m).weight i j * υ.population j)| := by
                  apply Finset.sum_congr rfl
                  intro i _
                  congr 1
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
          _ = ∑ i, |(finiteStochasticEvolution (K m) τ).population i -
                (finiteStochasticEvolution (K m) υ).population i| := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hτi i, hυi i]
      rw [heq] at hcontract
      have hq : 0 ≤ 1 - ∑ i, ν m i :=
        sub_nonneg.mpr (hνmass_le_one m)
      change
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
          (finiteStochasticEvolution (K m) υ).population i|) ≤
        (∏ r ∈ Finset.range (m + 1), (1 - ∑ i, ν r i)) *
          (∑ j, |ρ.population j - σ.population j|)
      calc
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (K m) υ).population i|) ≤
            (1 - ∑ i, ν m i) *
              (∑ j, |τ.population j - υ.population j|) :=
          hcontract
        _ ≤ (1 - ∑ i, ν m i) *
              ((∏ r ∈ Finset.range m, (1 - ∑ i, ν r i)) *
                (∑ j, |ρ.population j - σ.population j|)) :=
          mul_le_mul_of_nonneg_left ih hq
        _ = (∏ r ∈ Finset.range (m + 1), (1 - ∑ i, ν r i)) *
              (∑ j, |ρ.population j - σ.population j|) := by
          rw [Finset.prod_range_succ]
          ring


/-- Finite-horizon exponential mixing estimate for a nonautonomous
sequence of finite stochastic kernels. At each step m, every matrix
entry is bounded below by ε m > 0 and n * ε m ≤ 1. The pairwise
L¹ distance contracts by exp(-n * Σ ε m) over the time interval.
The minorization parameter may vary arbitrarily with time; no common
positive lower bound is assumed. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_exponential_contraction
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (ε : ℕ → ℝ)
    (hε : ∀ m, 0 < ε m)
    (hlower : ∀ m i j, ε m ≤ (K m).weight i j)
    (hεmass : ∀ m, (n : ℝ) * ε m ≤ 1)
    (hεtotal : ∀ m, 0 < (n : ℝ) * ε m)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate K m σ).population i|) ≤
      Real.exp (-((n : ℝ) * (∑ r ∈ Finset.range m, ε r))) *
        (∑ j, |ρ.population j - σ.population j|) := by
  have hproduct :=
    finiteStochasticEvolutionNonautonomousIterate_l1_time_dependent_geometric_contraction
      K ε hε hlower hεmass hεtotal ρ σ m
  have hfactor : ∀ r ∈ Finset.range m, 0 ≤ 1 - (n : ℝ) * ε r := by
    intro r hr
    exact sub_nonneg.mpr (hεmass r)
  have hexp : ∀ r ∈ Finset.range m,
      1 - (n : ℝ) * ε r ≤ Real.exp (-((n : ℝ) * ε r)) := by
    intro r hr
    have h := Real.add_one_le_exp (-((n : ℝ) * ε r))
    convert h using 1 <;> ring
  have hprod :
      (∏ r ∈ Finset.range m, (1 - (n : ℝ) * ε r)) ≤
        Real.exp (-((n : ℝ) * (∑ r ∈ Finset.range m, ε r))) := by
    calc
      (∏ r ∈ Finset.range m, (1 - (n : ℝ) * ε r)) ≤
          ∏ r ∈ Finset.range m, Real.exp (-((n : ℝ) * ε r)) := by
            apply Finset.prod_le_prod
            · intro r hr
              exact hfactor r hr
            · intro r hr
              exact hexp r hr
      _ = Real.exp (-((n : ℝ) * (∑ r ∈ Finset.range m, ε r))) := by
            rw [← Real.exp_sum]
            congr 1
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hinitial : 0 ≤ ∑ j, |ρ.population j - σ.population j| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  calc
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate K m σ).population i|) ≤
      (∏ r ∈ Finset.range m, (1 - (n : ℝ) * ε r)) *
        (∑ j, |ρ.population j - σ.population j|) := hproduct
    _ ≤ Real.exp (-((n : ℝ) * (∑ r ∈ Finset.range m, ε r))) *
        (∑ j, |ρ.population j - σ.population j|) :=
      mul_le_mul_of_nonneg_right hprod hinitial



/-- The backward action of a column-stochastic kernel on observables. -/
def finiteStochasticKernelBackwardAction {n : ℕ}
    (K : FiniteStochasticKernel n) (f : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, K.weight i j * f i

/-- The real weighted inner product associated with a strictly
positive finite reference measure. -/
def finiteWeightedInnerProduct {n : ℕ}
    (π f g : Fin n → ℝ) : ℝ :=
  ∑ i, π i * f i * g i

/-- Detailed balance for a finite column-stochastic kernel with
respect to a positive reference measure π. -/
def finiteStochasticKernelDetailedBalance {n : ℕ}
    (K : FiniteStochasticKernel n) (π : Fin n → ℝ) : Prop :=
  ∀ i j, π j * K.weight i j = π i * K.weight j i

/-- A finite stochastic kernel is reversible with respect to π
exactly when its backward observable action is self-adjoint in the
π-weighted inner product. The reference weights are assumed strictly
positive; no stationarity or normalization premise is hidden, and the
identity is purely finite-dimensional. -/
theorem finiteStochasticKernelDetailedBalance_iff_backward_selfAdjoint
    {n : ℕ} (K : FiniteStochasticKernel n) (π : Fin n → ℝ)
    (hπ : ∀ i, 0 < π i) :
    finiteStochasticKernelDetailedBalance K π ↔
      ∀ f g : Fin n → ℝ,
        finiteWeightedInnerProduct π
          (finiteStochasticKernelBackwardAction K f) g =
        finiteWeightedInnerProduct π f
          (finiteStochasticKernelBackwardAction K g) := by
  constructor
  · intro hbal f g
    unfold finiteWeightedInnerProduct finiteStochasticKernelBackwardAction
    calc
      (∑ j, π j * (∑ i, K.weight i j * f i) * g j) =
          ∑ j, ∑ i, (π j * K.weight i j) * (f i * g j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ∑ i, ∑ j, (π i * K.weight j i) * (f i * g j) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            rw [hbal i j]
      _ = ∑ i, ∑ j, (π i * f i) * (K.weight j i * g j) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = ∑ i, π i * f i * (∑ j, K.weight j i * g j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
  · intro hself i j
    let f : Fin n → ℝ := fun k => if k = i then 1 else 0
    let g : Fin n → ℝ := fun k => if k = j then 1 else 0
    have h := hself f g
    change
      (∑ k, π k * (∑ l, K.weight l k * f l) * g k) =
        (∑ k, π k * f k * (∑ l, K.weight l k * g l)) at h
    simp [f, g, Finset.sum_ite_eq', Finset.sum_ite_eq] at h
    simpa [f, g] using h


/-- A normalized nonnegative detailed-balance weight is an invariant
probability state for the corresponding finite column-stochastic
kernel. No strict positivity of individual transition entries,
irreducibility, or uniqueness assumption is needed. -/
theorem finiteStochasticKernelDetailedBalance_invariantProbability
    {n : ℕ} (K : FiniteStochasticKernel n) (π : Fin n → ℝ)
    (hπ_nonneg : ∀ i, 0 ≤ π i)
    (hπ_total : ∑ i, π i = 1)
    (hbal : finiteStochasticKernelDetailedBalance K π) :
    finiteStochasticEvolution K
      ⟨π, hπ_nonneg, hπ_total⟩ =
    ⟨π, hπ_nonneg, hπ_total⟩ := by
  apply finiteProbabilityState_ext
  intro i
  change (∑ j, K.weight i j * π j) = π i
  calc
    (∑ j, K.weight i j * π j) =
        ∑ j, π i * K.weight j i := by
          apply Finset.sum_congr rfl
          intro j hj
          calc
            K.weight i j * π j = π j * K.weight i j := by ring
            _ = π i * K.weight j i := hbal i j
    _ = π i := by
          rw [← Finset.mul_sum]
          simp [K.column_sum_one i]


/-- For a finite reversible column-stochastic kernel, the weighted
quadratic form of I minus the backward action is the usual
sum-of-squared-differences Dirichlet energy. The reference weights
may be arbitrary real numbers; detailed balance and column
stochasticity supply the stationarity identity algebraically. -/
theorem finiteStochasticKernelDetailedBalance_dirichletForm_identity
    {n : ℕ} (K : FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hbal : finiteStochasticKernelDetailedBalance K π) :
    2 * finiteWeightedInnerProduct π f
        (fun j => f j - finiteStochasticKernelBackwardAction K f j) =
      ∑ j, ∑ i, π j * K.weight i j * (f i - f j) ^ 2 := by
  have hstationary (i : Fin n) :
      ∑ j, π j * K.weight i j = π i := by
    calc
      (∑ j, π j * K.weight i j) =
          ∑ j, π i * K.weight j i := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hbal i j
      _ = π i := by
            rw [← Finset.mul_sum]
            simp [K.column_sum_one i]
  have hA :
      (∑ j, ∑ i, π j * K.weight i j * f i ^ 2) =
        ∑ i, π i * f i ^ 2 := by
    calc
      (∑ j, ∑ i, π j * K.weight i j * f i ^ 2) =
          ∑ i, ∑ j, π j * K.weight i j * f i ^ 2 := by
            rw [Finset.sum_comm]
      _ = ∑ i, (∑ j, π j * K.weight i j) * f i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.sum_mul]
      _ = ∑ i, π i * f i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstationary i]
  have hB :
      (∑ j, ∑ i, π j * K.weight i j * f j ^ 2) =
        ∑ j, π j * f j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    calc
      (∑ i, π j * K.weight i j * f j ^ 2) =
          ∑ i, K.weight i j * (π j * f j ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, K.weight i j) * (π j * f j ^ 2) := by
            rw [← Finset.sum_mul]
      _ = π j * f j ^ 2 := by simp [K.column_sum_one j]
  have hC :
      (∑ j, ∑ i, π j * K.weight i j * (f i * f j)) =
        ∑ j, π j * f j * (∑ i, K.weight i j * f i) := by
    apply Finset.sum_congr rfl
    intro j hj
    calc
      (∑ i, π j * K.weight i j * (f i * f j)) =
          ∑ i, (π j * f j) * (K.weight i j * f i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = π j * f j * (∑ i, K.weight i j * f i) := by
            rw [Finset.mul_sum]
  have hExpand :
      (∑ j, ∑ i, π j * K.weight i j * (f i - f j) ^ 2) =
        (∑ j, ∑ i, π j * K.weight i j * f i ^ 2) +
        (∑ j, ∑ i, π j * K.weight i j * f j ^ 2) -
          2 * (∑ j, ∑ i, π j * K.weight i j * (f i * f j)) := by
    calc
      (∑ j, ∑ i, π j * K.weight i j * (f i - f j) ^ 2) =
          ∑ j, ∑ i,
            (π j * K.weight i j * f i ^ 2 +
              π j * K.weight i j * f j ^ 2 -
              2 * (π j * K.weight i j * (f i * f j))) := by
                apply Finset.sum_congr rfl
                intro j hj
                apply Finset.sum_congr rfl
                intro i hi
                ring
      _ =
          (∑ j, ∑ i, π j * K.weight i j * f i ^ 2) +
          (∑ j, ∑ i, π j * K.weight i j * f j ^ 2) -
            2 * (∑ j, ∑ i, π j * K.weight i j * (f i * f j)) := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                Finset.mul_sum]
  have hLeft :
      2 * (∑ j, π j * f j *
          (f j - (∑ i, K.weight i j * f i))) =
        2 * ((∑ j, π j * f j ^ 2) -
          (∑ j, π j * f j * (∑ i, K.weight i j * f i))) := by
    congr 1
    calc
      (∑ j, π j * f j * (f j - (∑ i, K.weight i j * f i))) =
          ∑ j, (π j * f j ^ 2 -
            π j * f j * (∑ i, K.weight i j * f i)) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ = (∑ j, π j * f j ^ 2) -
          (∑ j, π j * f j * (∑ i, K.weight i j * f i)) := by
            rw [Finset.sum_sub_distrib]
  unfold finiteWeightedInnerProduct finiteStochasticKernelBackwardAction
  rw [hExpand, hA, hB, hC, hLeft]
  ring



/-- The backward observable action of a finite reversible stochastic
kernel is contractive in the weighted L² seminorm. The reference
weights need only be nonnegative; they need not be normalized or
strictly positive. Detailed balance supplies the stationarity identity
used in the proof.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`, a pointwise nonnegative real reference weight `π`, and
detailed balance. This is a finite discrete-time statement only. -/
theorem finiteStochasticKernelDetailedBalance_backward_l2_contraction
    {n : ℕ} (K : FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hπ_nonneg : ∀ j, 0 ≤ π j)
    (hbal : finiteStochasticKernelDetailedBalance K π) :
    (∑ j, π j *
        (finiteStochasticKernelBackwardAction K f j) ^ 2) ≤
      ∑ i, π i * f i ^ 2 := by
  have hstationary (i : Fin n) :
      ∑ j, π j * K.weight i j = π i := by
    calc
      (∑ j, π j * K.weight i j) =
          ∑ j, π i * K.weight j i := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hbal i j
      _ = π i := by
            rw [← Finset.mul_sum]
            simp [K.column_sum_one i]
  have hlocal (j : Fin n) :
      (∑ i, K.weight i j * f i) ^ 2 ≤
        ∑ i, K.weight i j * f i ^ 2 := by
    let m := ∑ i, K.weight i j * f i
    have hcolumn : ∑ i, K.weight i j = 1 :=
      K.column_sum_one j
    have hvariance_nonneg :
        0 ≤ ∑ i, K.weight i j * (f i - m) ^ 2 := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (K.weight_nonneg i j) (sq_nonneg _)
    have hvariance :
        (∑ i, K.weight i j * (f i - m) ^ 2) =
          (∑ i, K.weight i j * f i ^ 2) - m ^ 2 := by
      calc
        (∑ i, K.weight i j * (f i - m) ^ 2) =
            ∑ i, (K.weight i j * f i ^ 2 -
              2 * m * (K.weight i j * f i) +
              K.weight i j * m ^ 2) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ = (∑ i, K.weight i j * f i ^ 2) -
              2 * m * (∑ i, K.weight i j * f i) +
              (∑ i, K.weight i j) * m ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ i, K.weight i j * f i ^ 2) - m ^ 2 := by
              simp [m, hcolumn]
              <;> ring
    dsimp [m] at hvariance_nonneg hvariance ⊢
    nlinarith
  calc
    (∑ j, π j *
        (finiteStochasticKernelBackwardAction K f j) ^ 2) ≤
        ∑ j, π j * (∑ i, K.weight i j * f i ^ 2) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (hlocal j) (hπ_nonneg j)
    _ = ∑ j, ∑ i, (π j * K.weight i j) * f i ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ i, ∑ j, (π j * K.weight i j) * f i ^ 2 := by
          rw [Finset.sum_comm]
    _ = ∑ i, (∑ j, π j * K.weight i j) * f i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_mul]
    _ = ∑ i, π i * f i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hstationary i]


/-- Exact weighted variance dissipation for a finite reversible kernel.
The loss of weighted L² mass under the backward observable action is
the stationary average of the one-step conditional variances.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`, a pointwise nonnegative real reference weight `π`, and
detailed balance. No normalization or strict positivity of `π`,
irreducibility, or aperiodicity is required. This is a finite
discrete-time identity only. -/
theorem finiteStochasticKernelDetailedBalance_backward_variance_identity
    {n : ℕ} (K : FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hπ_nonneg : ∀ j, 0 ≤ π j)
    (hbal : finiteStochasticKernelDetailedBalance K π) :
    (∑ i, π i * f i ^ 2) -
        (∑ j, π j *
          (finiteStochasticKernelBackwardAction K f j) ^ 2) =
      ∑ j, π j *
        ((∑ i, K.weight i j * f i ^ 2) -
          (finiteStochasticKernelBackwardAction K f j) ^ 2) := by
  have hstationary (i : Fin n) :
      ∑ j, π j * K.weight i j = π i := by
    calc
      (∑ j, π j * K.weight i j) =
          ∑ j, π i * K.weight j i := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hbal i j
      _ = π i := by
            rw [← Finset.mul_sum]
            simp [K.column_sum_one i]
  have hsecond :
      (∑ j, ∑ i, π j * K.weight i j * f i ^ 2) =
        ∑ i, π i * f i ^ 2 := by
    calc
      (∑ j, ∑ i, π j * K.weight i j * f i ^ 2) =
          ∑ i, ∑ j, π j * K.weight i j * f i ^ 2 := by
            rw [Finset.sum_comm]
      _ = ∑ i, (∑ j, π j * K.weight i j) * f i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.sum_mul]
      _ = ∑ i, π i * f i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstationary i]
  unfold finiteStochasticKernelBackwardAction
  calc
    (∑ i, π i * f i ^ 2) -
        (∑ j, π j * (∑ i, K.weight i j * f i) ^ 2) =
      (∑ j, ∑ i, π j * K.weight i j * f i ^ 2) -
        (∑ j, π j * (∑ i, K.weight i j * f i) ^ 2) := by
          rw [hsecond]
    _ = ∑ j,
        ((∑ i, π j * K.weight i j * f i ^ 2) -
          π j * (∑ i, K.weight i j * f i) ^ 2) := by
          rw [← Finset.sum_sub_distrib]
    _ = ∑ j, π j *
        ((∑ i, K.weight i j * f i ^ 2) -
          (∑ i, K.weight i j * f i) ^ 2) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [mul_sub, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring


/-- Equality case of the reversible finite-kernel backward L²
contraction. The dissipation vanishes exactly when, for every target
state j, the observable is constant on the support of the incoming
column K.weight · j. Equivalently, every source state with positive
transition weight into j has the same value as the conditional mean.

**Assumptions:** finite nonnegative column-stochastic kernel on
`Fin n`; strictly positive reference weights `π`; and detailed
balance. No irreducibility or aperiodicity is assumed. This is a
finite discrete-time equality characterization. -/
theorem finiteStochasticKernelDetailedBalance_backward_l2_equality_iff
    {n : ℕ} (K : FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hπ_pos : ∀ j, 0 < π j)
    (hbal : finiteStochasticKernelDetailedBalance K π) :
    (∑ i, π i * f i ^ 2) -
        (∑ j, π j *
          (finiteStochasticKernelBackwardAction K f j) ^ 2) = 0 ↔
      ∀ j i, 0 < K.weight i j →
        f i = finiteStochasticKernelBackwardAction K f j := by
  classical
  let m : Fin n → ℝ := fun j => ∑ i, K.weight i j * f i
  have hidentity :
      (∑ i, π i * f i ^ 2) - (∑ j, π j * (m j) ^ 2) =
        ∑ j, π j *
          ((∑ i, K.weight i j * f i ^ 2) - (m j) ^ 2) := by
    simpa [m, finiteStochasticKernelBackwardAction] using
      (finiteStochasticKernelDetailedBalance_backward_variance_identity
        K π f (fun j => le_of_lt (hπ_pos j)) hbal)
  have hlocal (j : Fin n) :
      (∑ i, K.weight i j * f i ^ 2) - (m j) ^ 2 =
        ∑ i, K.weight i j * (f i - m j) ^ 2 := by
    have hcolumn := K.column_sum_one j
    have hvariance :
        (∑ i, K.weight i j * (f i - m j) ^ 2) =
          (∑ i, K.weight i j * f i ^ 2) - (m j) ^ 2 := by
      calc
        (∑ i, K.weight i j * (f i - m j) ^ 2) =
            ∑ i, (K.weight i j * f i ^ 2 -
              2 * m j * (K.weight i j * f i) +
              K.weight i j * (m j) ^ 2) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ = (∑ i, K.weight i j * f i ^ 2) -
              2 * m j * (∑ i, K.weight i j * f i) +
              (∑ i, K.weight i j) * (m j) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ i, K.weight i j * f i ^ 2) - (m j) ^ 2 := by
              simp [m, hcolumn]
              <;> ring
    exact hvariance.symm
  have hlocal_nonneg (j : Fin n) :
      0 ≤ (∑ i, K.weight i j * f i ^ 2) - (m j) ^ 2 := by
    rw [hlocal j]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (K.weight_nonneg i j) (sq_nonneg (f i - m j))
  constructor
  · intro hzero
    have hsumzero :
        (∑ j, π j *
          ((∑ i, K.weight i j * f i ^ 2) - (m j) ^ 2)) = 0 := by
      calc
        _ = (∑ i, π i * f i ^ 2) -
              (∑ j, π j * (m j) ^ 2) := hidentity.symm
        _ = 0 := by
              simpa [m, finiteStochasticKernelBackwardAction] using hzero
    intro j i hweight
    have hterm_nonneg (l : Fin n) :
        0 ≤ π l *
          ((∑ a, K.weight a l * f a ^ 2) - (m l) ^ 2) :=
      mul_nonneg (le_of_lt (hπ_pos l)) (hlocal_nonneg l)
    have hterm_le :
        π j * ((∑ a, K.weight a j * f a ^ 2) - (m j) ^ 2) ≤ 0 := by
      calc
        _ ≤ ∑ l, π l *
            ((∑ a, K.weight a l * f a ^ 2) - (m l) ^ 2) :=
          Finset.single_le_sum (fun l hl => hterm_nonneg l)
            (Finset.mem_univ j)
        _ = 0 := hsumzero
    have hvariance_zero :
        (∑ a, K.weight a j * f a ^ 2) - (m j) ^ 2 = 0 := by
      have hmul :
          π j * ((∑ a, K.weight a j * f a ^ 2) - (m j) ^ 2) = 0 :=
        le_antisymm hterm_le (hterm_nonneg j)
      rcases mul_eq_zero.mp hmul with hπzero | hvarzero
      · exact False.elim ((ne_of_gt (hπ_pos j)) hπzero)
      · exact hvarzero
    have hdeviation_sum :
        (∑ a, K.weight a j * (f a - m j) ^ 2) = 0 := by
      rw [← hlocal j]
      exact hvariance_zero
    have hdeviation_nonneg (a : Fin n) :
        0 ≤ K.weight a j * (f a - m j) ^ 2 :=
      mul_nonneg (K.weight_nonneg a j) (sq_nonneg (f a - m j))
    have hdeviation_le :
        K.weight i j * (f i - m j) ^ 2 ≤ 0 := by
      calc
        _ ≤ ∑ a, K.weight a j * (f a - m j) ^ 2 :=
          Finset.single_le_sum
            (fun a ha => hdeviation_nonneg a) (Finset.mem_univ i)
        _ = 0 := hdeviation_sum
    have hproduct_zero :
        K.weight i j * (f i - m j) ^ 2 = 0 :=
      le_antisymm hdeviation_le (hdeviation_nonneg i)
    have hsquare_zero : (f i - m j) ^ 2 = 0 :=
      (mul_eq_zero.mp hproduct_zero).resolve_left (ne_of_gt hweight)
    have heq : f i - m j = 0 := by nlinarith [hsquare_zero]
    change f i = m j
    linarith
  · intro hconstant
    have hdeviation_sum (j : Fin n) :
        (∑ i, K.weight i j * (f i - m j) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases eq_or_lt_of_le (K.weight_nonneg i j) with hzero | hpositive
      · simp [← hzero]
      · have hmj : m j = finiteStochasticKernelBackwardAction K f j := rfl
        rw [hconstant j i hpositive, ← hmj]
        simp
    have hsumzero :
        (∑ j, π j *
          ((∑ i, K.weight i j * f i ^ 2) - (m j) ^ 2)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hlocal j, hdeviation_sum j]
      simp
    calc
      (∑ i, π i * f i ^ 2) -
          (∑ j, π j *
            (finiteStochasticKernelBackwardAction K f j) ^ 2) =
        ∑ j, π j *
          ((∑ i, K.weight i j * f i ^ 2) - (m j) ^ 2) := by
            simpa [m, finiteStochasticKernelBackwardAction] using hidentity
      _ = 0 := hsumzero


/-- Under reversibility, connected support and one positive self-loop
force equality in backward L² contraction to occur only for constant
observables. The self-loop rules out the alternating-class equality
modes that can persist on a bipartite reversible chain.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; a strictly positive reference weight π; detailed balance;
one state root with K(root,root) > 0; and every state reachable from
root by a finite chain of positive transition weights. No normalization
of π, uniform lower bound on transition weights, or separate
aperiodicity assumption is required. This is a finite discrete-time
statement. -/
theorem finiteStochasticKernelDetailedBalance_backward_l2_equality_iff_constant_of_connected_selfLoop
    {n : ℕ} (K : FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (root : Fin n) (hπ_pos : ∀ j, 0 < π j)
    (hbal : finiteStochasticKernelDetailedBalance K π)
    (hself : 0 < K.weight root root)
    (hconnected : ∀ i,
      Relation.ReflTransGen
        (fun a b : Fin n => 0 < K.weight b a) root i) :
    (∑ i, π i * f i ^ 2) -
        (∑ j, π j *
          (finiteStochasticKernelBackwardAction K f j) ^ 2) = 0 ↔
      ∃ c : ℝ, ∀ i, f i = c := by
  constructor
  · intro heq
    have hlocal :=
      (finiteStochasticKernelDetailedBalance_backward_l2_equality_iff
        K π f hπ_pos hbal).mp heq
    let m : Fin n → ℝ := finiteStochasticKernelBackwardAction K f
    have hrootmean : f root = m root := by
      exact hlocal root root hself
    have hstep {a b : Fin n}
        (hab : 0 < K.weight b a) (hmean : f a = m a) :
        f b = f a ∧ f b = m b := by
      have hproduct : 0 < π a * K.weight b a := mul_pos (hπ_pos a) hab
      have hreverse : 0 < K.weight a b := by
        have hbal' : π a * K.weight b a = π b * K.weight a b := hbal b a
        by_contra hnot
        have hle : K.weight a b ≤ 0 := le_of_not_gt hnot
        nlinarith [hπ_pos b]
      have hba := hlocal a b hab
      have hab' := hlocal b a hreverse
      constructor
      · calc
          f b = m a := hba
          _ = f a := hmean.symm
      · calc
          f b = f a := by
            calc
              f b = m a := hba
              _ = f a := hmean.symm
          _ = m b := hab'
    have hreach :
        ∀ {b : Fin n},
          Relation.ReflTransGen
            (fun a b : Fin n => 0 < K.weight b a) root b →
          f b = f root ∧ f b = m b := by
      intro b hpath
      induction hpath with
      | refl =>
          exact ⟨rfl, hrootmean⟩
      | tail hpath hab ih =>
          obtain ⟨hconstant, hmean⟩ := ih
          have hnext := hstep hab hmean
          exact ⟨hnext.1.trans hconstant, hnext.2⟩
    refine ⟨f root, ?_⟩
    intro i
    exact (hreach (hconnected i)).1
  · rintro ⟨c, hf⟩
    have hback (j : Fin n) :
        finiteStochasticKernelBackwardAction K f j = c := by
      change (∑ i, K.weight i j * f i) = c
      calc
        (∑ i, K.weight i j * f i) =
            ∑ i, K.weight i j * c := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hf i]
        _ = c := by
              rw [← Finset.sum_mul, K.column_sum_one j]
              ring
    have hfirst : (∑ i, π i * f i ^ 2) =
        ∑ i, π i * c ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hf i]
    have hsecond :
        (∑ j, π j *
          (finiteStochasticKernelBackwardAction K f j) ^ 2) =
        ∑ j, π j * c ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hback j]
    rw [hfirst, hsecond]
    exact sub_self _


/-- Equality characterization for the backward L² contraction using
only the support of the finite transition kernel. The dissipation
vanishes exactly when, for each target state, all source states with
positive transition weight into that target have the same observable
value. Thus the equality condition can be read directly from the
incoming-neighbor sets, without evaluating the backward conditional
mean.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; strictly positive reference weights π; and detailed balance
with respect to π. No irreducibility, connectedness, or aperiodicity
is assumed. This is a finite discrete-time characterization. -/
theorem finiteStochasticKernelDetailedBalance_backward_l2_equality_iff_support_pairwise_constant
    {n : ℕ} (K : FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hπ_pos : ∀ j, 0 < π j)
    (hbal : finiteStochasticKernelDetailedBalance K π) :
    (∑ i, π i * f i ^ 2) -
        (∑ j, π j *
          (finiteStochasticKernelBackwardAction K f j) ^ 2) = 0 ↔
      ∀ j i k, 0 < K.weight i j → 0 < K.weight k j →
        f i = f k := by
  constructor
  · intro heq
    have hlocal :=
      (finiteStochasticKernelDetailedBalance_backward_l2_equality_iff
        K π f hπ_pos hbal).mp heq
    intro j i k hij hkj
    calc
      f i = finiteStochasticKernelBackwardAction K f j := hlocal j i hij
      _ = f k := (hlocal j k hkj).symm
  · intro hpair
    apply
      (finiteStochasticKernelDetailedBalance_backward_l2_equality_iff
        K π f hπ_pos hbal).mpr
    intro j i hij
    have hexists : ∃ k, 0 < K.weight k j := by
      by_contra h
      push_neg at h
      have hzero : ∀ k, K.weight k j = 0 := by
        intro k
        exact le_antisymm (h k) (K.weight_nonneg k j)
      have hsum : (∑ k, K.weight k j) = 0 := by
        simp [hzero]
      rw [K.column_sum_one j] at hsum
      norm_num at hsum
    obtain ⟨k, hkj⟩ := hexists
    have hmean :
        finiteStochasticKernelBackwardAction K f j = f k := by
      change (∑ a, K.weight a j * f a) = f k
      calc
        (∑ a, K.weight a j * f a) =
            ∑ a, K.weight a j * f k := by
              apply Finset.sum_congr rfl
              intro a ha
              by_cases hweight : 0 < K.weight a j
              · rw [hpair j a k hweight hkj]
              · have hzero : K.weight a j = 0 :=
                  le_antisymm (le_of_not_gt hweight)
                    (K.weight_nonneg a j)
                simp [hzero]
        _ = f k := by
              rw [← Finset.sum_mul, K.column_sum_one j]
              ring
    calc
      f i = f k := hpair j i k hij hkj
      _ = finiteStochasticKernelBackwardAction K f j := hmean.symm


/-- A reversible finite stochastic kernel has at most one invariant
probability state when its positive-transition support is connected.
Unlike the uniform-minorization uniqueness theorem above, this does
not require every transition entry to be positive, nor any
self-loop/aperiodicity assumption.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; a strictly positive normalized reference probability π
satisfying detailed balance; connectedness of the undirected
positive-transition support; and an arbitrary invariant probability
state ρ. The conclusion is uniqueness relative to π. This is a
finite discrete-time statement. -/
theorem finiteStochasticKernelDetailedBalance_invariantProbability_unique_of_connected
    {n : ℕ} (K : FiniteStochasticKernel n) (π : Fin n → ℝ)
    (hπ_pos : ∀ i, 0 < π i)
    (hπ_total : ∑ i, π i = 1)
    (hbal : finiteStochasticKernelDetailedBalance K π)
    (hconnected : ∀ i j,
      Relation.ReflTransGen
        (fun a b : Fin n => 0 < K.weight b a) i j)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ) :
    ρ = ⟨π, fun i => le_of_lt (hπ_pos i), hπ_total⟩ := by
  classical
  let f : Fin n → ℝ := fun i => ρ.population i / π i
  have hρfixed (i : Fin n) :
      (∑ j, K.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hρ
    simpa only [finiteStochasticEvolution] using h
  have hbackfixed (i : Fin n) :
      finiteStochasticKernelBackwardAction K f i = f i := by
    have hbalance :
        π i * (∑ j, K.weight j i * f j) = ρ.population i := by
      calc
        π i * (∑ j, K.weight j i * f j) =
            ∑ j, K.weight i j * ρ.population j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              dsimp [f]
              have hb : π i * K.weight j i = π j * K.weight i j := hbal j i
              have hπj : π j ≠ 0 := ne_of_gt (hπ_pos j)
              field_simp
              have hmul := congrArg (fun x => x * ρ.population j) hb
              simp only [] at hmul
              nlinarith [hmul]
        _ = ρ.population i := hρfixed i
    dsimp [finiteStochasticKernelBackwardAction, f]
    apply (eq_div_iff (ne_of_gt (hπ_pos i))).2
    nlinarith [hbalance]
  have henergy :
      (∑ j, ∑ i, π j * K.weight i j * (f i - f j) ^ 2) = 0 := by
    have hid := finiteStochasticKernelDetailedBalance_dirichletForm_identity
      K π f hbal
    have hinner :
        finiteWeightedInnerProduct π f
          (fun j => f j -
            finiteStochasticKernelBackwardAction K f j) = 0 := by
      unfold finiteWeightedInnerProduct
      simp [hbackfixed]
    rw [hinner] at hid
    linarith
  have hedge {i j : Fin n} (hweight : 0 < K.weight i j) :
      f i = f j := by
    have hnonneg (a b : Fin n) :
        0 ≤ π b * K.weight a b * (f a - f b) ^ 2 :=
      mul_nonneg
        (mul_nonneg (le_of_lt (hπ_pos b)) (K.weight_nonneg a b))
        (sq_nonneg _)
    have hle :
        π j * K.weight i j * (f i - f j) ^ 2 ≤ 0 := by
      calc
        _ ≤ ∑ a, π j * K.weight a j * (f a - f j) ^ 2 := by
          exact Finset.single_le_sum
            (fun a ha => hnonneg a j) (Finset.mem_univ i)
        _ ≤ ∑ b, ∑ a, π b * K.weight a b * (f a - f b) ^ 2 := by
          exact Finset.single_le_sum
            (fun b hb => Finset.sum_nonneg fun a ha => hnonneg a b)
            (Finset.mem_univ j)
        _ = 0 := henergy
    have hprod :
        π j * K.weight i j * (f i - f j) ^ 2 = 0 :=
      le_antisymm hle (hnonneg i j)
    have hsq : (f i - f j) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hprod with hleft | hsquare
      · rcases mul_eq_zero.mp hleft with hπzero | hweightzero
        · exact False.elim ((ne_of_gt (hπ_pos j)) hπzero)
        · exact False.elim ((ne_of_gt hweight) hweightzero)
      · exact hsquare
    nlinarith [hsq]
  have hpath {i j : Fin n}
      (hij : Relation.ReflTransGen
        (fun a b : Fin n => 0 < K.weight b a) i j) :
      f i = f j := by
    induction hij with
    | refl => rfl
    | tail hpath hstep ih =>
        exact ih.trans (hedge hstep).symm
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with hzero | hpos
    · subst hzero
      simp at hπ_total
    · exact hpos
  have hconstant : ∃ c : ℝ, ∀ i, f i = c := by
    refine ⟨f ⟨0, hn⟩, ?_⟩
    intro i
    exact (hpath (hconnected ⟨0, hn⟩ i)).symm
  obtain ⟨c, hc⟩ := hconstant
  have hρeq (i : Fin n) : ρ.population i = c * π i := by
    have hi := hc i
    dsimp [f] at hi
    have := (div_eq_iff (ne_of_gt (hπ_pos i))).1 hi
    nlinarith
  have hc_one : c = 1 := by
    have hsum : (∑ i, ρ.population i) = c * (∑ i, π i) := by
      calc
        (∑ i, ρ.population i) = ∑ i, c * π i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hρeq i
        _ = c * (∑ i, π i) := by rw [Finset.mul_sum]
    rw [ρ.total_one, hπ_total] at hsum
    linarith
  apply finiteProbabilityState_ext
  intro i
  rw [hρeq i, hc_one]
  ring


/-- Every coordinate of an invariant probability state is strictly
positive when the directed positive-transition graph of a finite
column-stochastic kernel is strongly connected.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant probability state; and directed reachability
between every ordered pair, where an edge from a to b means
K.weight b a > 0. No reversibility, detailed balance, self-loop,
or a priori strict-positivity assumption on the invariant state is
required. This is a finite discrete-time result. -/
theorem finiteStochasticKernel_invariantProbability_positive_of_stronglyConnected
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (hconnected : ∀ i j,
      Relation.ReflTransGen
        (fun a b : Fin n => 0 < K.weight b a) i j) :
    ∀ i, 0 < ρ.population i := by
  have hfixed (i : Fin n) :
      (∑ j, K.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hρ
    simpa only [finiteStochasticEvolution] using h
  have hseed : ∃ i, 0 < ρ.population i := by
    by_contra hnone
    push_neg at hnone
    have hzero : ∀ i, ρ.population i = 0 := by
      intro i
      exact le_antisymm (hnone i) (ρ.nonneg i)
    have hsum : (∑ i, ρ.population i) = 0 := by
      simp [hzero]
    linarith [ρ.total_one]
  obtain ⟨seed, hseed⟩ := hseed
  have hstep {a b : Fin n}
      (hab : 0 < K.weight b a) (ha : 0 < ρ.population a) :
      0 < ρ.population b := by
    have hterm : 0 < K.weight b a * ρ.population a :=
      mul_pos hab ha
    have hle :
        K.weight b a * ρ.population a ≤
          ∑ j, K.weight b j * ρ.population j := by
      exact Finset.single_le_sum
        (fun j hj =>
          mul_nonneg (K.weight_nonneg b j) (ρ.nonneg j))
        (Finset.mem_univ a)
    rw [hfixed b] at hle
    exact lt_of_lt_of_le hterm hle
  have hreach : ∀ {b : Fin n},
      Relation.ReflTransGen
        (fun a b : Fin n => 0 < K.weight b a) seed b →
      0 < ρ.population b := by
    intro b hpath
    induction hpath with
    | refl => exact hseed
    | tail hpath hab ih => exact hstep hab ih
  intro i
  exact hreach (hconnected seed i)


/-- A finite stochastic kernel has at most one invariant probability
state when its directed positive-transition graph is strongly
connected. This does not require reversibility or detailed balance.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; two invariant probability states; and directed reachability
between every ordered pair, with an edge from a to b defined by
K.weight b a > 0. Strong connectivity supplies strict positivity of
the reference invariant state; a finite maximum-principle argument
then forces the ratio of the two invariant states to be constant.
This is a finite discrete-time result. -/
theorem finiteStochasticKernel_invariantProbability_unique_of_stronglyConnected
    {n : ℕ} (K : FiniteStochasticKernel n)
    (σ ρ : FiniteProbabilityState n)
    (hσ : finiteStochasticEvolution K σ = σ)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (hconnected : ∀ i j,
      Relation.ReflTransGen
        (fun a b : Fin n => 0 < K.weight b a) i j) :
    ρ = σ := by
  classical
  have hσpos :=
    finiteStochasticKernel_invariantProbability_positive_of_stronglyConnected
      K σ hσ hconnected
  let f : Fin n → ℝ := fun i => ρ.population i / σ.population i
  have hρfixed (i : Fin n) :
      (∑ j, K.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hρ
    simpa only [finiteStochasticEvolution] using h
  have hσfixed (i : Fin n) :
      (∑ j, K.weight i j * σ.population j) = σ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hσ
    simpa only [finiteStochasticEvolution] using h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with hzero | hpos
    · subst hzero
      have htot := σ.total_one
      simp at htot
    · exact hpos
  obtain ⟨root, hroot_mem, hroot_max⟩ :=
    Finset.exists_max_image Finset.univ f
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  let M : ℝ := f root
  have hmax (i : Fin n) : f i ≤ M :=
    hroot_max i (Finset.mem_univ i)
  have hlocal {a b : Fin n}
      (hab : 0 < K.weight b a) (hb : f b = M) :
      f a = M := by
    have hρratio (j : Fin n) :
        ρ.population j = σ.population j * f j := by
      dsimp [f]
      field_simp [ne_of_gt (hσpos j)]
    have hsumzero :
        (∑ j, K.weight b j * σ.population j * (M - f j)) = 0 := by
      calc
        (∑ j, K.weight b j * σ.population j * (M - f j)) =
            ∑ j, (M * (K.weight b j * σ.population j) -
              K.weight b j * ρ.population j) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [hρratio j]
                ring
        _ = M * (∑ j, K.weight b j * σ.population j) -
              (∑ j, K.weight b j * ρ.population j) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = M * σ.population b - ρ.population b := by
              rw [hσfixed b, hρfixed b]
        _ = 0 := by
              have hb' : ρ.population b = σ.population b * M := by
                have h := hρratio b
                rw [hb] at h
                exact h
              rw [hb']
              ring
    have hterm_nonneg (j : Fin n) :
        0 ≤ K.weight b j * σ.population j * (M - f j) :=
      mul_nonneg
        (mul_nonneg (K.weight_nonneg b j) (σ.nonneg j))
        (sub_nonneg.mpr (hmax j))
    have hterm_le :
        K.weight b a * σ.population a * (M - f a) ≤ 0 := by
      calc
        _ ≤ ∑ j, K.weight b j * σ.population j * (M - f j) := by
          exact Finset.single_le_sum
            (fun j hj => hterm_nonneg j) (Finset.mem_univ a)
        _ = 0 := hsumzero
    have hfactor : 0 < K.weight b a * σ.population a :=
      mul_pos hab (hσpos a)
    have hprod : K.weight b a * σ.population a * (M - f a) = 0 :=
      le_antisymm hterm_le (hterm_nonneg a)
    have hzero : M - f a = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hfactor)
    linarith
  have hreach : ∀ {i j : Fin n},
      Relation.ReflTransGen
        (fun a b : Fin n => 0 < K.weight b a) i j →
      f j = M → f i = M := by
    intro i j hpath
    induction hpath with
    | refl =>
        intro hj
        exact hj
    | tail hpath hstep ih =>
        intro hj
        exact ih (hlocal hstep hj)
  have hconstant (i : Fin n) : f i = M :=
    hreach (hconnected i root) rfl
  have hρeq (i : Fin n) :
      ρ.population i = M * σ.population i := by
    have hi := hconstant i
    dsimp [f] at hi
    have := (div_eq_iff (ne_of_gt (hσpos i))).1 hi
    nlinarith
  have hM : M = 1 := by
    have hsum : (∑ i, ρ.population i) =
        M * (∑ i, σ.population i) := by
      calc
        (∑ i, ρ.population i) =
            ∑ i, M * σ.population i := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hρeq i
        _ = M * (∑ i, σ.population i) := by
              rw [Finset.mul_sum]
    rw [ρ.total_one, σ.total_one] at hsum
    linarith
  apply finiteProbabilityState_ext
  intro i
  rw [hρeq i, hM]
  ring


/-- Positivity of an invariant probability propagates along every
directed path in the positive-transition support. This is the local
support-closure principle underlying the strongly-connected
full-support theorem, but does not require the entire graph to be
strongly connected.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant probability state; a seed coordinate with
strictly positive mass; and a finite directed path whose edge
a → b means K.weight b a > 0. No reversibility, irreducibility,
aperiodicity, or positivity outside the reachable set is assumed.
This is a finite discrete-time statement. -/
theorem finiteStochasticKernel_invariantProbability_positive_of_reachable
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (seed : Fin n) (hseed : 0 < ρ.population seed) :
    ∀ {i : Fin n},
      Relation.ReflTransGen
        (fun a b : Fin n => 0 < K.weight b a) seed i →
      0 < ρ.population i := by
  have hfixed (i : Fin n) :
      (∑ j, K.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hρ
    simpa only [finiteStochasticEvolution] using h
  have hstep {a b : Fin n}
      (hab : 0 < K.weight b a) (ha : 0 < ρ.population a) :
      0 < ρ.population b := by
    have hterm : 0 < K.weight b a * ρ.population a :=
      mul_pos hab ha
    have hle :
        K.weight b a * ρ.population a ≤
          ∑ j, K.weight b j * ρ.population j := by
      exact Finset.single_le_sum
        (fun j hj =>
          mul_nonneg (K.weight_nonneg b j) (ρ.nonneg j))
        (Finset.mem_univ a)
    rw [hfixed b] at hle
    exact lt_of_lt_of_le hterm hle
  intro i hpath
  induction hpath with
  | refl => exact hseed
  | tail hpath hab ih => exact hstep hab ih



/-- Quantitative one-edge propagation of invariant probability mass.
The mass at a target is at least the incoming transition weight
times the mass at any specified source. This strengthens mere
support propagation with an explicit lower bound.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant probability state; and any ordered pair of
states. No reversibility, irreducibility, connectedness, or strict
positivity of either coordinate is assumed. This is a finite
discrete-time estimate. -/
theorem finiteStochasticKernel_invariantProbability_edge_mass_lower_bound
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (a b : Fin n) :
    K.weight b a * ρ.population a ≤ ρ.population b := by
  have hfixed :
      (∑ j, K.weight b j * ρ.population j) =
        ρ.population b := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population b) hρ
    simpa only [finiteStochasticEvolution] using h
  have hle :
      K.weight b a * ρ.population a ≤
        ∑ j, K.weight b j * ρ.population j := by
    exact Finset.single_le_sum
      (fun j hj =>
        mul_nonneg (K.weight_nonneg b j) (ρ.nonneg j))
      (Finset.mem_univ a)
  rw [hfixed] at hle
  exact hle


/-- Every positive-mass state of a finite invariant probability
has at least one positive-mass predecessor connected to it by a
positive transition. Thus the directed positive-transition graph
induced on the support of an invariant probability has no vertex
without an incoming edge.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant probability state; and a target coordinate with
strictly positive invariant mass. No irreducibility, reversibility,
aperiodicity, or global positivity assumption is required. This is
a finite discrete-time support statement. -/
theorem finiteStochasticKernel_invariantProbability_positive_has_positive_predecessor
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (b : Fin n) (hb : 0 < ρ.population b) :
    ∃ a : Fin n,
      0 < ρ.population a ∧ 0 < K.weight b a := by
  have hfixed :
      (∑ a, K.weight b a * ρ.population a) =
        ρ.population b := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population b) hρ
    simpa only [finiteStochasticEvolution] using h
  have hexists :
      ∃ a : Fin n, 0 < K.weight b a * ρ.population a := by
    by_contra hnone
    push_neg at hnone
    have hzero : ∀ a : Fin n,
        K.weight b a * ρ.population a = 0 := by
      intro a
      exact le_antisymm (hnone a)
        (mul_nonneg (K.weight_nonneg b a) (ρ.nonneg a))
    have hsum :
        (∑ a, K.weight b a * ρ.population a) = 0 := by
      simp [hzero]
    rw [hfixed] at hsum
    linarith
  obtain ⟨a, hprod⟩ := hexists
  have ha : 0 < ρ.population a := by
    by_contra h
    have hle : ρ.population a ≤ 0 := le_of_not_gt h
    have hzero : ρ.population a = 0 :=
      le_antisymm hle (ρ.nonneg a)
    rw [hzero] at hprod
    norm_num at hprod
  have hweight : 0 < K.weight b a := by
    by_contra h
    have hle : K.weight b a ≤ 0 := le_of_not_gt h
    have hzero : K.weight b a = 0 :=
      le_antisymm hle (K.weight_nonneg b a)
    rw [hzero] at hprod
    norm_num at hprod
  exact ⟨a, ha, hweight⟩



/-- The support of a finite invariant probability state is closed
under every positive transition: a positive-mass source cannot send
positive transition weight to a zero-mass target.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n and an invariant finite probability state. No irreducibility,
reversibility, aperiodicity, or strict positivity of all transition
weights is assumed. This is a finite discrete-time support-closure
property. -/
theorem finiteStochasticKernel_invariantProbability_support_closed
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (a b : Fin n)
    (ha : 0 < ρ.population a)
    (hab : 0 < K.weight b a) :
    0 < ρ.population b := by
  have hfixed :
      (∑ j, K.weight b j * ρ.population j) =
        ρ.population b := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population b) hρ
    simpa only [finiteStochasticEvolution] using h
  have hterm :
      K.weight b a * ρ.population a ≤
        ∑ j, K.weight b j * ρ.population j := by
    exact Finset.single_le_sum
      (fun j hj =>
        mul_nonneg (K.weight_nonneg b j) (ρ.nonneg j))
      (Finset.mem_univ a)
  rw [hfixed] at hterm
  exact lt_of_lt_of_le (mul_pos hab ha) hterm


/-- Stationary probability mass is conserved on every finite subset
under one application of a column-stochastic kernel. The mass currently
in S equals the total incoming mass from all source states, weighted
by the probability of each source state.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant finite probability state; and an arbitrary
subset S of Fin n. No reversibility, irreducibility, connectedness,
or positivity of individual transition weights is assumed. This is
a finite discrete-time balance identity. -/
theorem finiteStochasticKernel_invariantProbability_subset_mass_balance
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (S : Finset (Fin n)) :
    (∑ b ∈ S, ρ.population b) =
      ∑ a, ρ.population a * (∑ b ∈ S, K.weight b a) := by
  have hfixed (b : Fin n) :
      (∑ a, K.weight b a * ρ.population a) =
        ρ.population b := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population b) hρ
    simpa only [finiteStochasticEvolution] using h
  calc
    (∑ b ∈ S, ρ.population b) =
        ∑ b ∈ S, ∑ a, K.weight b a * ρ.population a := by
          apply Finset.sum_congr rfl
          intro b hb
          exact (hfixed b).symm
    _ = ∑ a, ∑ b ∈ S, K.weight b a * ρ.population a := by
          rw [Finset.sum_comm]
    _ = ∑ a, ρ.population a * (∑ b ∈ S, K.weight b a) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          ring


/-- In a stationary finite stochastic system, the total probability
flow leaving any subset equals the total probability flow entering it.
The identity is a cut-balance law: internal transitions cancel, and
only transitions crossing the boundary remain.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n, an invariant finite probability state, and an arbitrary subset
S. No reversibility, irreducibility, connectedness, or positivity of
individual transition weights is assumed. This is a finite
discrete-time conservation law. -/
theorem finiteStochasticKernel_invariantProbability_cut_flow_balance
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (S : Finset (Fin n)) :
    (∑ a ∈ S, ρ.population a *
      (∑ b ∈ Finset.univ \ S, K.weight b a)) =
    ∑ a ∈ Finset.univ \ S, ρ.population a *
      (∑ b ∈ S, K.weight b a) := by
  let T : Finset (Fin n) := Finset.univ \ S
  have hdisj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro a haS haT
    exact (Finset.mem_sdiff.mp haT).2 haS
  have hunion : S ∪ T = Finset.univ := by
    ext a
    simp [T]
  have hsplit (f : Fin n → ℝ) :
      (∑ a ∈ S, f a) + (∑ a ∈ T, f a) = ∑ a, f a := by
    calc
      (∑ a ∈ S, f a) + (∑ a ∈ T, f a) =
          ∑ a ∈ S ∪ T, f a := (Finset.sum_union hdisj).symm
      _ = ∑ a, f a := by rw [hunion]
  have hcolumn (a : Fin n) :
      (∑ b ∈ S, K.weight b a) +
        (∑ b ∈ T, K.weight b a) = 1 := by
    have h := hsplit (fun b => K.weight b a)
    simpa only [K.column_sum_one a] using h
  have hstationary :=
    finiteStochasticKernel_invariantProbability_subset_mass_balance
      K ρ hρ S
  have hout :
      (∑ a ∈ S, ρ.population a) =
        (∑ a ∈ S, ρ.population a *
          (∑ b ∈ S, K.weight b a)) +
        (∑ a ∈ S, ρ.population a *
          (∑ b ∈ T, K.weight b a)) := by
    calc
      (∑ a ∈ S, ρ.population a) =
          ∑ a ∈ S, ρ.population a *
            ((∑ b ∈ S, K.weight b a) +
              (∑ b ∈ T, K.weight b a)) := by
                apply Finset.sum_congr rfl
                intro a ha
                rw [hcolumn a]
                ring
      _ = (∑ a ∈ S, ρ.population a *
            (∑ b ∈ S, K.weight b a)) +
          (∑ a ∈ S, ρ.population a *
            (∑ b ∈ T, K.weight b a)) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro a ha
              ring
  have hin :
      (∑ b ∈ S, ρ.population b) =
        (∑ a ∈ S, ρ.population a *
          (∑ b ∈ S, K.weight b a)) +
        (∑ a ∈ T, ρ.population a *
          (∑ b ∈ S, K.weight b a)) := by
    calc
      (∑ b ∈ S, ρ.population b) =
          ∑ a, ρ.population a * (∑ b ∈ S, K.weight b a) :=
            hstationary
      _ = (∑ a ∈ S, ρ.population a *
            (∑ b ∈ S, K.weight b a)) +
          (∑ a ∈ T, ρ.population a *
            (∑ b ∈ S, K.weight b a)) :=
              (hsplit (fun a =>
                ρ.population a * (∑ b ∈ S, K.weight b a))).symm
  linarith [hout, hin]


/-- Every real-valued observable has zero mean one-step increment
under an invariant probability state. Equivalently, the stationary
edge flow has zero pairing with every discrete observable gradient.

**Assumptions:** a finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant finite probability state;
and an arbitrary function `f : Fin n → ℝ`. No reversibility,
irreducibility, connectedness, or positivity of individual
transition weights is assumed. This is a finite discrete-time
stationary balance identity. -/
theorem finiteStochasticKernel_invariantProbability_observable_drift_zero
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (f : Fin n → ℝ) :
    (∑ a, ρ.population a *
      (∑ b, K.weight b a * (f b - f a))) = 0 := by
  have hfixed (b : Fin n) :
      (∑ a, K.weight b a * ρ.population a) =
        ρ.population b := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population b) hρ
    simpa only [finiteStochasticEvolution] using h
  have hfirst :
      (∑ a, ρ.population a *
        (∑ b, K.weight b a * f b)) =
      ∑ b, ρ.population b * f b := by
    calc
      (∑ a, ρ.population a *
          (∑ b, K.weight b a * f b)) =
          ∑ b, f b * (∑ a, K.weight b a * ρ.population a) := by
            calc
              _ = ∑ a, ∑ b,
                  (ρ.population a * K.weight b a) * f b := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro b hb
                    ring
              _ = ∑ b, ∑ a,
                  (K.weight b a * ρ.population a) * f b := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl
                    intro b hb
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
              _ = ∑ b, f b *
                  (∑ a, K.weight b a * ρ.population a) := by
                    apply Finset.sum_congr rfl
                    intro b hb
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
      _ = ∑ b, ρ.population b * f b := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [hfixed b]
            ring
  have hsecond :
      (∑ a, ρ.population a * f a *
        (∑ b, K.weight b a)) =
      ∑ a, ρ.population a * f a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [K.column_sum_one a]
    ring
  calc
    (∑ a, ρ.population a *
        (∑ b, K.weight b a * (f b - f a))) =
      (∑ a, ρ.population a *
        (∑ b, K.weight b a * f b)) -
      (∑ a, ρ.population a * f a *
        (∑ b, K.weight b a)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum, Finset.mul_sum]
          rw [show ρ.population a * f a * (∑ b, K.weight b a) =
              ∑ b, ρ.population a * (K.weight b a * f a) from by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            ring]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro b hb
          ring
    _ = (∑ b, ρ.population b * f b) -
        (∑ a, ρ.population a * f a) := by
          rw [hfirst, hsecond]
    _ = 0 := by ring





/-- The stationary mean squared one-step increment of any real
observable equals twice its stationary pairing with the defect of
the backward Markov action. This is the finite, not-necessarily-
reversible Dirichlet-form identity.

**Assumptions:** a finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant finite probability state;
and an arbitrary observable `f : Fin n → ℝ`. No detailed balance,
reversibility, irreducibility, or positivity of individual transition
weights is assumed. This is a finite discrete-time identity. -/
theorem finiteStochasticKernel_invariantProbability_dirichletForm_identity
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (f : Fin n → ℝ) :
    2 * finiteWeightedInnerProduct ρ.population f
        (fun j => f j - finiteStochasticKernelBackwardAction K f j) =
      ∑ j, ∑ i, ρ.population j * K.weight i j * (f i - f j) ^ 2 := by
  have hstationary (i : Fin n) :
      ∑ j, ρ.population j * K.weight i j = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hρ
    have hfixed :
        (∑ j, K.weight i j * ρ.population j) =
          ρ.population i := by
      simpa only [finiteStochasticEvolution] using h
    calc
      (∑ j, ρ.population j * K.weight i j) =
          ∑ j, K.weight i j * ρ.population j := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = ρ.population i := hfixed
  have hA :
      (∑ j, ∑ i, ρ.population j * K.weight i j * f i ^ 2) =
        ∑ i, ρ.population i * f i ^ 2 := by
    calc
      (∑ j, ∑ i, ρ.population j * K.weight i j * f i ^ 2) =
          ∑ i, ∑ j, ρ.population j * K.weight i j * f i ^ 2 := by
            rw [Finset.sum_comm]
      _ = ∑ i, (∑ j, ρ.population j * K.weight i j) * f i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.sum_mul]
      _ = ∑ i, ρ.population i * f i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hstationary i]
  have hB :
      (∑ j, ∑ i, ρ.population j * K.weight i j * f j ^ 2) =
        ∑ j, ρ.population j * f j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    calc
      (∑ i, ρ.population j * K.weight i j * f j ^ 2) =
          ∑ i, K.weight i j * (ρ.population j * f j ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, K.weight i j) * (ρ.population j * f j ^ 2) := by
            rw [← Finset.sum_mul]
      _ = ρ.population j * f j ^ 2 := by
            simp [K.column_sum_one j]
  have hC :
      (∑ j, ∑ i, ρ.population j * K.weight i j * (f i * f j)) =
        ∑ j, ρ.population j * f j *
          (∑ i, K.weight i j * f i) := by
    apply Finset.sum_congr rfl
    intro j hj
    calc
      (∑ i, ρ.population j * K.weight i j * (f i * f j)) =
          ∑ i, (ρ.population j * f j) * (K.weight i j * f i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ρ.population j * f j *
          (∑ i, K.weight i j * f i) := by
            rw [Finset.mul_sum]
  have hExpand :
      (∑ j, ∑ i, ρ.population j * K.weight i j *
          (f i - f j) ^ 2) =
        (∑ j, ∑ i, ρ.population j * K.weight i j * f i ^ 2) +
        (∑ j, ∑ i, ρ.population j * K.weight i j * f j ^ 2) -
          2 * (∑ j, ∑ i,
            ρ.population j * K.weight i j * (f i * f j)) := by
    calc
      (∑ j, ∑ i, ρ.population j * K.weight i j *
          (f i - f j) ^ 2) =
          ∑ j, ∑ i,
            (ρ.population j * K.weight i j * f i ^ 2 +
              ρ.population j * K.weight i j * f j ^ 2 -
              2 * (ρ.population j * K.weight i j * (f i * f j))) := by
                apply Finset.sum_congr rfl
                intro j hj
                apply Finset.sum_congr rfl
                intro i hi
                ring
      _ =
          (∑ j, ∑ i, ρ.population j * K.weight i j * f i ^ 2) +
          (∑ j, ∑ i, ρ.population j * K.weight i j * f j ^ 2) -
            2 * (∑ j, ∑ i,
              ρ.population j * K.weight i j * (f i * f j)) := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                Finset.mul_sum]
  have hLeft :
      2 * (∑ j, ρ.population j * f j *
          (f j - (∑ i, K.weight i j * f i))) =
        2 * ((∑ j, ρ.population j * f j ^ 2) -
          (∑ j, ρ.population j * f j *
            (∑ i, K.weight i j * f i))) := by
    congr 1
    calc
      (∑ j, ρ.population j * f j *
          (f j - (∑ i, K.weight i j * f i))) =
          ∑ j, (ρ.population j * f j ^ 2 -
            ρ.population j * f j * (∑ i, K.weight i j * f i)) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ = (∑ j, ρ.population j * f j ^ 2) -
          (∑ j, ρ.population j * f j *
            (∑ i, K.weight i j * f i)) := by
            rw [Finset.sum_sub_distrib]
  unfold finiteWeightedInnerProduct finiteStochasticKernelBackwardAction
  rw [hExpand, hA, hB, hC, hLeft]
  ring




/-- Every positive transition between states in the support of a
finite invariant probability lies on a directed cycle: if a has
positive invariant mass and a positive transition a → b, then b can
reach a by a finite path of positive transitions.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant finite probability state; positive invariant
mass at the source; and a positive transition from source to target.
No irreducibility, reversibility, aperiodicity, or global positivity
is assumed. The conclusion concerns finite directed reachability. -/
theorem finiteStochasticKernel_invariantProbability_positive_edge_return_path
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (a b : Fin n)
    (ha : 0 < ρ.population a)
    (hab : 0 < K.weight b a) :
    Relation.ReflTransGen
      (fun u v : Fin n => 0 < K.weight v u) b a := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter fun v =>
      Relation.ReflTransGen
        (fun u w : Fin n => 0 < K.weight w u) b v
  have hbS : b ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hclosed {u v : Fin n} (hu : u ∈ S)
      (huv : 0 < K.weight v u) : v ∈ S := by
    have hpath := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, Relation.ReflTransGen.tail hpath huv⟩
  have hout :
      (∑ u ∈ S, ρ.population u *
        (∑ v ∈ Finset.univ \ S, K.weight v u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hinner :
        (∑ v ∈ Finset.univ \ S, K.weight v u) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hvout : v ∉ S := (Finset.mem_sdiff.mp hv).2
      by_contra hne
      push_neg at hne
      have hpos : 0 < K.weight v u :=
        lt_of_le_of_ne (K.weight_nonneg v u) (Ne.symm hne)
      exact hvout (hclosed hu hpos)
    rw [hinner]
    ring
  have hcut :=
    finiteStochasticKernel_invariantProbability_cut_flow_balance
      K ρ hρ S
  rw [hout] at hcut
  by_contra hna
  push_neg at hna
  have haS : a ∉ S := by
    intro hmem
    exact hna (Finset.mem_filter.mp hmem).2
  have haout : a ∈ Finset.univ \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩
  have hinner :
      K.weight b a ≤ ∑ v ∈ S, K.weight v a := by
    exact Finset.single_le_sum
      (fun v hv => K.weight_nonneg v a) hbS
  have hterm :
      0 < ρ.population a * (∑ v ∈ S, K.weight v a) :=
    mul_pos ha (lt_of_lt_of_le hab hinner)
  have hle :
      ρ.population a * (∑ v ∈ S, K.weight v a) ≤
        ∑ u ∈ Finset.univ \ S,
          ρ.population u * (∑ v ∈ S, K.weight v u) := by
    exact Finset.single_le_sum
      (fun u hu =>
        mul_nonneg (ρ.nonneg u)
          (Finset.sum_nonneg fun v hv => K.weight_nonneg v u))
      haout
  rw [← hcut] at hle
  linarith


/-- Reachability inside the support of a finite invariant probability
is symmetric: if a positive-mass state can reach another state by a
finite path of positive transitions, then the latter can also reach
the former. Consequently, no transient vertex is reachable from the
stationary support.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; an invariant finite probability state; a source with
strictly positive invariant mass; and a finite path of strictly
positive transition weights from that source. No irreducibility,
reversibility, aperiodicity, or global positivity is assumed. -/
theorem finiteStochasticKernel_invariantProbability_positive_support_reachability_symmetric
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (a b : Fin n)
    (ha : 0 < ρ.population a)
    (hab : Relation.ReflTransGen
      (fun u v : Fin n => 0 < K.weight v u) a b) :
    Relation.ReflTransGen
      (fun u v : Fin n => 0 < K.weight v u) b a := by
  have hsupport : ∀ {v : Fin n},
      Relation.ReflTransGen
        (fun u v : Fin n => 0 < K.weight v u) a v →
      0 < ρ.population v := by
    intro v hpath
    induction hpath with
    | refl => exact ha
    | @tail u v hprev huv ih =>
        exact finiteStochasticKernel_invariantProbability_support_closed
          K ρ hρ u v ih huv
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v hprev huv ih =>
      have hu : 0 < ρ.population u := hsupport hprev
      have hback :=
        finiteStochasticKernel_invariantProbability_positive_edge_return_path
          K ρ hρ u v hu huv
      exact Relation.ReflTransGen.trans hback ih


/-- Every finite column-stochastic kernel on a nonempty finite state
space has an invariant probability state.

The proof uses Cesàro averages of the iterates of a point mass. Each
average lies in the standard probability simplex, which is compact.
The existing finiteStochasticEvolutionIterate_cesaro_l1_drift
bound gives a one-step defect at most 2 / (m + 1). A convergent
subsequence therefore has an invariant limit, since finite stochastic
evolution is continuous coordinatewise.

Assumptions: a finite nonnegative column-stochastic kernel on Fin n
and the explicit nonemptiness condition 0 < n. No irreducibility,
reversibility, aperiodicity, or positive lower bound on transition
weights is assumed. -/
theorem finiteStochasticKernel_exists_invariantProbability
    {n : ℕ} (K : FiniteStochasticKernel n) (hn : 0 < n) :
    ∃ σ : FiniteProbabilityState n,
      finiteStochasticEvolution K σ = σ := by
  classical
  let q : Fin n := ⟨0, hn⟩
  let ρ : FiniteProbabilityState n :=
    ⟨fun i => if i = q then (1 : ℝ) else 0, by
      intro i
      by_cases h : i = q <;> simp [h], by
      simp⟩
  let cesaro : ℕ → Fin n → ℝ := fun m i =>
    (1 / ((m + 1 : ℕ) : ℝ)) *
      ∑ r ∈ Finset.range (m + 1),
        (finiteStochasticEvolutionIterate K r ρ).population i
  have hsumIter (m : ℕ) :
      (∑ i, ∑ r ∈ Finset.range (m + 1),
        (finiteStochasticEvolutionIterate K r ρ).population i) =
        ((m + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    calc
      (∑ r ∈ Finset.range (m + 1), ∑ i,
          (finiteStochasticEvolutionIterate K r ρ).population i) =
          ∑ r ∈ Finset.range (m + 1), 1 := by
            apply Finset.sum_congr rfl
            intro r hr
            exact (finiteStochasticEvolutionIterate K r ρ).total_one
      _ = ((m + 1 : ℕ) : ℝ) := by simp
  have hcesaro_nonneg (m : ℕ) (i : Fin n) : 0 ≤ cesaro m i := by
    simp only [cesaro]
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro r hr
      exact (finiteStochasticEvolutionIterate K r ρ).nonneg i
  have hcesaro_total (m : ℕ) : ∑ i, cesaro m i = 1 := by
    calc
      (∑ i, cesaro m i) =
          (1 / ((m + 1 : ℕ) : ℝ)) *
            (∑ i, ∑ r ∈ Finset.range (m + 1),
              (finiteStochasticEvolutionIterate K r ρ).population i) := by
                simp only [cesaro]
                rw [← Finset.mul_sum]
      _ = (1 / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
            rw [hsumIter]
      _ = 1 := by
            have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
  let probabilitySimplex : Set (Fin n → ℝ) :=
    (stdSimplex ℝ (Fin n) : Set (Fin n → ℝ))
  have hcesaro_mem (m : ℕ) :
      cesaro m ∈ probabilitySimplex := by
    change (∀ i, 0 ≤ cesaro m i) ∧ ∑ i, cesaro m i = 1
    exact ⟨hcesaro_nonneg m, hcesaro_total m⟩
  have hsimplex_compact : IsCompact probabilitySimplex := by
    simpa [probabilitySimplex] using
      (isCompact_stdSimplex (Fin n))
  obtain ⟨x, hx, φ, hφ, hseq⟩ :=
    IsCompact.tendsto_subseq hsimplex_compact hcesaro_mem
  change (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 at hx
  let evolveVec : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p i => ∑ j, K.weight i j * p j
  have hevolve_cont : Continuous evolveVec := by
    fun_prop [evolveVec]
  have hcesaro_seq :
      Filter.Tendsto (fun m => cesaro (φ m)) Filter.atTop (nhds x) := by
    simpa only [Function.comp_apply] using hseq
  have htel (k : ℕ) (i : Fin n) :
      (∑ r ∈ Finset.range k,
        ((finiteStochasticEvolutionIterate K (r + 1) ρ).population i -
          (finiteStochasticEvolutionIterate K r ρ).population i)) =
        (finiteStochasticEvolutionIterate K k ρ).population i -
          ρ.population i := by
    induction k with
    | zero =>
        simp [finiteStochasticEvolutionIterate]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hboundary (m : ℕ) (i : Fin n) :
      evolveVec (cesaro m) i - cesaro m i =
        (1 / ((m + 1 : ℕ) : ℝ)) *
          ((finiteStochasticEvolutionIterate K (m + 1) ρ).population i -
            ρ.population i) := by
    simpa [evolveVec, cesaro] using
      (finiteStochasticEvolutionIterate_cesaro_boundary_identity
        K ρ (m + 1) (Nat.succ_pos m) i)
  have hcoordBound (m : ℕ) (i : Fin n) :
      |evolveVec (cesaro m) i - cesaro m i| ≤
        2 / ((m + 1 : ℕ) : ℝ) := by
    have hdrift :=
      finiteStochasticEvolutionIterate_cesaro_l1_drift
        K ρ (m + 1) (Nat.succ_pos m)
    have hsingle :
        |(1 / ((m + 1 : ℕ) : ℝ)) *
          (∑ r ∈ Finset.range (m + 1),
            ((finiteStochasticEvolutionIterate K (r + 1) ρ).population i -
              (finiteStochasticEvolutionIterate K r ρ).population i))| ≤
        ∑ j, |(1 / ((m + 1 : ℕ) : ℝ)) *
          (∑ r ∈ Finset.range (m + 1),
            ((finiteStochasticEvolutionIterate K (r + 1) ρ).population j -
              (finiteStochasticEvolutionIterate K r ρ).population j))| :=
      Finset.single_le_sum
        (s := Finset.univ)
        (f := fun j => |(1 / ((m + 1 : ℕ) : ℝ)) *
          (∑ r ∈ Finset.range (m + 1),
            ((finiteStochasticEvolutionIterate K (r + 1) ρ).population j -
              (finiteStochasticEvolutionIterate K r ρ).population j))|)
        (fun j hj => abs_nonneg _)
        (Finset.mem_univ i)
    calc
      |evolveVec (cesaro m) i - cesaro m i| =
          |(1 / ((m + 1 : ℕ) : ℝ)) *
            ((finiteStochasticEvolutionIterate K (m + 1) ρ).population i -
              ρ.population i)| := by rw [hboundary]
      _ = |(1 / ((m + 1 : ℕ) : ℝ)) *
            (∑ r ∈ Finset.range (m + 1),
              ((finiteStochasticEvolutionIterate K (r + 1) ρ).population i -
                (finiteStochasticEvolutionIterate K r ρ).population i))| := by
              rw [← htel (m + 1) i]
      _ ≤ ∑ j, |(1 / ((m + 1 : ℕ) : ℝ)) *
            (∑ r ∈ Finset.range (m + 1),
              ((finiteStochasticEvolutionIterate K (r + 1) ρ).population j -
                (finiteStochasticEvolutionIterate K r ρ).population j))| :=
              hsingle
      _ ≤ 2 / ((m + 1 : ℕ) : ℝ) := hdrift
  have hboundlim :
      Filter.Tendsto (fun m => 2 / ((φ m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
      ((Filter.tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hdefect_tendsto :
      Filter.Tendsto
        (fun m => evolveVec (cesaro (φ m)) - cesaro (φ m))
        Filter.atTop (nhds (0 : Fin n → ℝ)) := by
    refine tendsto_pi_nhds.2 ?_
    intro i
    have habs :
        Filter.Tendsto
          (fun m => |(evolveVec (cesaro (φ m)) - cesaro (φ m)) i|)
          Filter.atTop (nhds 0) := by
      apply squeeze_zero (fun m => abs_nonneg _) ?_ hboundlim
      intro m
      simpa using hcoordBound (φ m) i
    exact (tendsto_zero_iff_norm_tendsto_zero).2
      (by simpa only [Real.norm_eq_abs] using habs)
  have hevolve_seq :
      Filter.Tendsto (fun m => evolveVec (cesaro (φ m))) Filter.atTop
        (nhds (evolveVec x)) :=
    hevolve_cont.continuousAt.tendsto.comp hcesaro_seq
  have hdefect_limit :
      Filter.Tendsto
        (fun m => evolveVec (cesaro (φ m)) - cesaro (φ m))
        Filter.atTop (nhds (evolveVec x - x)) :=
    hevolve_seq.sub hcesaro_seq
  have hfixed : evolveVec x = x :=
    sub_eq_zero.mp (tendsto_nhds_unique hdefect_limit hdefect_tendsto)
  let σ : FiniteProbabilityState n := ⟨x, hx.1, hx.2⟩
  refine ⟨σ, ?_⟩
  apply finiteProbabilityState_ext
  intro i
  have hi := congrFun hfixed i
  simpa [σ, evolveVec, finiteStochasticEvolution] using hi


/-- Convex combinations of invariant finite probability states remain
invariant under the same finite stochastic kernel.

**Assumptions:** a finite nonnegative column-stochastic kernel; two
invariant finite probability states; and a mixing coefficient in
[0, 1]. No irreducibility, uniqueness, reversibility, or positivity
of individual transition weights is required. -/
theorem finiteStochasticEvolution_invariant_convexCombination
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ σ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (hσ : finiteStochasticEvolution K σ = σ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let τ : FiniteProbabilityState n :=
      ⟨fun i => t * ρ.population i + (1 - t) * σ.population i,
        (by
          intro i
          exact add_nonneg
            (mul_nonneg ht0 (ρ.nonneg i))
            (mul_nonneg (sub_nonneg.mpr ht1) (σ.nonneg i))),
        (by
          calc
            (∑ i, (t * ρ.population i + (1 - t) * σ.population i)) =
                t * (∑ i, ρ.population i) +
                  (1 - t) * (∑ i, σ.population i) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = 1 := by rw [ρ.total_one, σ.total_one]; ring)⟩
    finiteStochasticEvolution K τ = τ := by
  dsimp
  let τ : FiniteProbabilityState n :=
    ⟨fun i => t * ρ.population i + (1 - t) * σ.population i,
      (by
        intro i
        exact add_nonneg
          (mul_nonneg ht0 (ρ.nonneg i))
          (mul_nonneg (sub_nonneg.mpr ht1) (σ.nonneg i))),
      (by
        calc
          (∑ i, (t * ρ.population i + (1 - t) * σ.population i)) =
              t * (∑ i, ρ.population i) +
                (1 - t) * (∑ i, σ.population i) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 1 := by rw [ρ.total_one, σ.total_one]; ring)⟩
  have hρi (i : Fin n) :
      (∑ j, K.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hρ
    simpa [finiteStochasticEvolution] using h
  have hσi (i : Fin n) :
      (∑ j, K.weight i j * σ.population j) = σ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hσ
    simpa [finiteStochasticEvolution] using h
  apply finiteProbabilityState_ext
  intro i
  change
    (∑ j, K.weight i j *
      (t * ρ.population j + (1 - t) * σ.population j)) =
      t * ρ.population i + (1 - t) * σ.population i
  calc
    (∑ j, K.weight i j *
        (t * ρ.population j + (1 - t) * σ.population j)) =
        t * (∑ j, K.weight i j * ρ.population j) +
          (1 - t) * (∑ j, K.weight i j * σ.population j) := by
            calc
              _ = ∑ j,
                    (t * (K.weight i j * ρ.population j) +
                      (1 - t) * (K.weight i j * σ.population j)) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
              _ = _ := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = t * ρ.population i + (1 - t) * σ.population i := by
          rw [hρi i, hσi i]


/-- Convex combination of two finite column-stochastic kernels.
The first kernel is applied with weight t and the second with weight
1 - t. -/
def finiteStochasticKernelConvexCombination
    {n : ℕ} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (K L : FiniteStochasticKernel n) : FiniteStochasticKernel n where
  weight i j := t * K.weight i j + (1 - t) * L.weight i j
  weight_nonneg i j := by
    exact add_nonneg
      (mul_nonneg ht0 (K.weight_nonneg i j))
      (mul_nonneg (sub_nonneg.mpr ht1) (L.weight_nonneg i j))
  column_sum_one j := by
    calc
      (∑ i, (t * K.weight i j + (1 - t) * L.weight i j)) =
          t * (∑ i, K.weight i j) +
            (1 - t) * (∑ i, L.weight i j) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by
            rw [K.column_sum_one, L.column_sum_one]
            ring

/-- A common invariant probability state remains invariant when two
finite stochastic kernels are mixed convexly.

**Assumptions:** finite nonnegative column-stochastic kernels K and L;
a finite probability state ρ invariant under each kernel; and a real
mixing coefficient t with 0 ≤ t ≤ 1. The result does not require
irreducibility, uniqueness, reversibility, or strictly positive
transition weights. -/
theorem finiteStochasticEvolution_invariant_under_kernelConvexCombination
    {n : ℕ} (K L : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hK : finiteStochasticEvolution K ρ = ρ)
    (hL : finiteStochasticEvolution L ρ = ρ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    finiteStochasticEvolution
      (finiteStochasticKernelConvexCombination t ht0 ht1 K L) ρ = ρ := by
  apply finiteProbabilityState_ext
  intro i
  have hKi :
      (∑ j, K.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hK
    simpa [finiteStochasticEvolution] using h
  have hLi :
      (∑ j, L.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hL
    simpa [finiteStochasticEvolution] using h
  change
    (∑ j,
      (t * K.weight i j + (1 - t) * L.weight i j) *
        ρ.population j) = ρ.population i
  calc
    (∑ j,
        (t * K.weight i j + (1 - t) * L.weight i j) *
          ρ.population j) =
        t * (∑ j, K.weight i j * ρ.population j) +
          (1 - t) * (∑ j, L.weight i j * ρ.population j) := by
            calc
              _ = ∑ j,
                    (t * (K.weight i j * ρ.population j) +
                      (1 - t) * (L.weight i j * ρ.population j)) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
              _ = _ := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = ρ.population i := by
          rw [hKi, hLi]
          ring


/-- A finite convex mixture of a finite family of column-stochastic
kernels. The coefficient function is a probability distribution on
the finite index type. -/
def finiteStochasticKernelFiniteConvexCombination
    {α : Type} {n : ℕ} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a, w a = 1)
    (K : α → FiniteStochasticKernel n) :
    FiniteStochasticKernel n where
  weight i j := ∑ a, w a * (K a).weight i j
  weight_nonneg i j := by
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hw_nonneg a) ((K a).weight_nonneg i j)
  column_sum_one j := by
    calc
      (∑ i, ∑ a, w a * (K a).weight i j) =
          ∑ a, ∑ i, w a * (K a).weight i j := by
            rw [Finset.sum_comm]
      _ = ∑ a, w a * (∑ i, (K a).weight i j) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Finset.mul_sum]
      _ = ∑ a, w a * 1 := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [(K a).column_sum_one j]
      _ = 1 := by simp [hw_sum]

/-- Uniform entrywise minorization is preserved by finite convex
mixtures, with the minorization constants averaged using the same
mixture weights.

**Assumptions:** a finite index type of finite nonnegative
column-stochastic kernels; nonnegative mixture weights summing to one;
and, for each component kernel a, an entrywise lower bound ε a.
No positivity of ε a is required for the lower-bound identity itself,
and no irreducibility, reversibility, or invariant-state assumption
is imposed. The resulting bound can be used directly in the finite
minorization-based contraction theorems. -/
theorem finiteStochasticKernelFiniteConvexCombination_uniformMinorization
    {α : Type} {n : ℕ} [Fintype α] [DecidableEq α]
    (K : α → FiniteStochasticKernel n)
    (w ε : α → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a, w a = 1)
    (hminor : ∀ a i j, ε a ≤ (K a).weight i j) :
    ∀ i j,
      (∑ a, w a * ε a) ≤
        (finiteStochasticKernelFiniteConvexCombination
          w hw_nonneg hw_sum K).weight i j := by
  intro i j
  change (∑ a, w a * ε a) ≤
    ∑ a, w a * (K a).weight i j
  apply Finset.sum_le_sum
  intro a ha
  exact mul_le_mul_of_nonneg_left (hminor a i j) (hw_nonneg a)


/-- A common invariant probability state remains invariant under any
finite convex mixture of a finite family of stochastic kernels.

**Assumptions:** a finite index type of kernels; nonnegative mixture
weights summing to one; finite nonnegative column-stochastic kernels;
and one finite probability state invariant under every kernel in the
family. No irreducibility, uniqueness, reversibility, or strict
positivity of transition weights is assumed. -/
theorem finiteStochasticEvolution_invariant_under_finiteKernelConvexCombination
    {α : Type} {n : ℕ} [Fintype α] [DecidableEq α]
    (K : α → FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hK : ∀ a, finiteStochasticEvolution (K a) ρ = ρ)
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a, w a = 1) :
    finiteStochasticEvolution
      (finiteStochasticKernelFiniteConvexCombination
        w hw_nonneg hw_sum K) ρ = ρ := by
  apply finiteProbabilityState_ext
  intro i
  have hKi (a : α) :
      (∑ j, (K a).weight i j * ρ.population j) =
        ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) (hK a)
    simpa [finiteStochasticEvolution] using h
  change
    (∑ j, (∑ a, w a * (K a).weight i j) *
      ρ.population j) = ρ.population i
  calc
    (∑ j, (∑ a, w a * (K a).weight i j) *
        ρ.population j) =
        ∑ a, w a * (∑ j, (K a).weight i j * ρ.population j) := by
          calc
            _ = ∑ j, ∑ a, w a * (K a).weight i j *
                  ρ.population j := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [Finset.sum_mul]
            _ = ∑ a, ∑ j, w a * (K a).weight i j *
                  ρ.population j := by
                    rw [Finset.sum_comm]
            _ = ∑ a, w a *
                  (∑ j, (K a).weight i j * ρ.population j) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    simp_rw [mul_assoc]
                    rw [← Finset.mul_sum]
    _ = ρ.population i := by
          calc
            _ = ∑ a, w a * ρ.population i := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  rw [hKi a]
            _ = ρ.population i := by
                  rw [← Finset.sum_mul, hw_sum]
                  ring


/-- A finite convex mixture of stochastic kernels inherits the
weighted average of their pairwise L¹ contraction factors. Thus
randomizing among kernels cannot produce a larger contraction
coefficient than the mixture-weighted component coefficients.

**Assumptions:** a finite index type α; finite nonnegative
column-stochastic kernels K a; nonnegative mixture weights summing
to one; nonnegative real coefficients c a; and, for every component,
the stated pairwise L¹ contraction estimate on all finite probability
states. No irreducibility, reversibility, common invariant state,
or strict positivity of transition weights is required. -/
theorem finiteStochasticEvolution_finiteKernelConvexCombination_l1_contraction_bound
    {α : Type} {n : ℕ} [Fintype α] [DecidableEq α]
    (K : α → FiniteStochasticKernel n)
    (w c : α → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a, w a = 1)
    (hc_nonneg : ∀ a, 0 ≤ c a)
    (hcontract : ∀ a (ρ σ : FiniteProbabilityState n),
      (∑ i, |(finiteStochasticEvolution (K a) ρ).population i -
          (finiteStochasticEvolution (K a) σ).population i|) ≤
        c a * (∑ j, |ρ.population j - σ.population j|))
    (ρ σ : FiniteProbabilityState n) :
    (∑ i,
      |(finiteStochasticEvolution
          (finiteStochasticKernelFiniteConvexCombination
            w hw_nonneg hw_sum K) ρ).population i -
        (finiteStochasticEvolution
          (finiteStochasticKernelFiniteConvexCombination
            w hw_nonneg hw_sum K) σ).population i|) ≤
      (∑ a, w a * c a) * (∑ j, |ρ.population j - σ.population j|) := by
  let M := finiteStochasticKernelFiniteConvexCombination
    w hw_nonneg hw_sum K
  have hmix (ξ : FiniteProbabilityState n) (i : Fin n) :
      (finiteStochasticEvolution M ξ).population i =
        ∑ a, w a * (finiteStochasticEvolution (K a) ξ).population i := by
    change
      (∑ j, (∑ a, w a * (K a).weight i j) * ξ.population j) =
        ∑ a, w a * (∑ j, (K a).weight i j * ξ.population j)
    calc
      _ = ∑ j, ∑ a, w a * ((K a).weight i j * ξ.population j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = ∑ a, ∑ j, w a * ((K a).weight i j * ξ.population j) := by
            rw [Finset.sum_comm]
      _ = ∑ a, w a * (∑ j, (K a).weight i j * ξ.population j) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Finset.mul_sum]
  have hcoord (i : Fin n) :
      (finiteStochasticEvolution M ρ).population i -
          (finiteStochasticEvolution M σ).population i =
        ∑ a, w a *
          ((finiteStochasticEvolution (K a) ρ).population i -
            (finiteStochasticEvolution (K a) σ).population i) := by
    rw [hmix ρ i, hmix σ i, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  calc
    (∑ i,
        |(finiteStochasticEvolution M ρ).population i -
          (finiteStochasticEvolution M σ).population i|) =
      ∑ i, |∑ a, w a *
        ((finiteStochasticEvolution (K a) ρ).population i -
          (finiteStochasticEvolution (K a) σ).population i)| := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hcoord i]
    _ ≤ ∑ i, ∑ a, |w a *
        ((finiteStochasticEvolution (K a) ρ).population i -
          (finiteStochasticEvolution (K a) σ).population i)| := by
            apply Finset.sum_le_sum
            intro i hi
            exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, w a *
        (∑ i, |(finiteStochasticEvolution (K a) ρ).population i -
          (finiteStochasticEvolution (K a) σ).population i|) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            calc
              (∑ i, |w a *
                  ((finiteStochasticEvolution (K a) ρ).population i -
                    (finiteStochasticEvolution (K a) σ).population i)|) =
                ∑ i, w a *
                  |(finiteStochasticEvolution (K a) ρ).population i -
                    (finiteStochasticEvolution (K a) σ).population i| := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      rw [abs_mul, abs_of_nonneg (hw_nonneg a)]
              _ = w a *
                  (∑ i, |(finiteStochasticEvolution (K a) ρ).population i -
                    (finiteStochasticEvolution (K a) σ).population i|) := by
                      rw [Finset.mul_sum]
    _ ≤ ∑ a, w a *
        (c a * (∑ j, |ρ.population j - σ.population j|)) := by
            apply Finset.sum_le_sum
            intro a ha
            exact mul_le_mul_of_nonneg_left
              (hcontract a ρ σ) (hw_nonneg a)
    _ = (∑ a, w a * c a) *
        (∑ j, |ρ.population j - σ.population j|) := by
            calc
              _ = ∑ a, (w a * c a) *
                    (∑ j, |ρ.population j - σ.population j|) := by
                      apply Finset.sum_congr rfl
                      intro a ha
                      ring
              _ = _ := by rw [Finset.sum_mul]


/-- Stability of invariant probability states under perturbations of a
finite stochastic kernel. If the reference kernel K has a common
minorizing measure of mass m > 0, then an invariant state of K and
an invariant state of a perturbed kernel L differ in L¹ by at most
the stationary-state-weighted columnwise L¹ discrepancy divided by m.

**Assumptions:** finite nonnegative column-stochastic kernels K and L;
a common nonnegative minorizing vector ν with νᵢ ≤ Kᵢⱼ for all i,j
and 0 < ∑ᵢ νᵢ ≤ 1; and invariant probability states ρ for K and σ
for L. No irreducibility, reversibility, or entrywise positivity
assumption is required beyond the stated common minorization. -/
theorem finiteStochasticKernel_invariantProbability_l1_perturbation_bound
    {n : ℕ} (K L : FiniteStochasticKernel n)
    (ν : Fin n → ℝ)
    (hνnonneg : ∀ i, 0 ≤ ν i)
    (hminor : ∀ i j, ν i ≤ K.weight i j)
    (hνmass_pos : 0 < ∑ i, ν i)
    (hνmass_le_one : ∑ i, ν i ≤ 1)
    (ρ σ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (hσ : finiteStochasticEvolution L σ = σ) :
    (∑ i, |ρ.population i - σ.population i|) ≤
      (∑ j, σ.population j *
        (∑ i, |K.weight i j - L.weight i j|)) / (∑ i, ν i) := by
  let d : ℝ := ∑ i, |ρ.population i - σ.population i|
  let e : ℝ := ∑ j, σ.population j *
    (∑ i, |K.weight i j - L.weight i j|)
  have hρi (i : Fin n) :
      (∑ j, K.weight i j * ρ.population j) = ρ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hρ
    simpa [finiteStochasticEvolution] using h
  have hσi (i : Fin n) :
      (∑ j, L.weight i j * σ.population j) = σ.population i := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population i) hσ
    simpa [finiteStochasticEvolution] using h
  have hzero :
      ∑ j, (ρ.population j - σ.population j) = 0 := by
    rw [Finset.sum_sub_distrib, ρ.total_one, σ.total_one]
    ring
  have hraw :=
    finiteStochasticKernel_l1_zeroMass_strict_contraction_of_common_minorization
      K ν hνnonneg hminor hνmass_pos hνmass_le_one
      (fun j => ρ.population j - σ.population j) hzero
  have hfirst :
      (∑ i, |(finiteStochasticEvolution K ρ).population i -
          (finiteStochasticEvolution K σ).population i|) ≤
        (1 - ∑ i, ν i) * d := by
    have heq :
        (∑ i, |(finiteStochasticEvolution K ρ).population i -
            (finiteStochasticEvolution K σ).population i|) =
          (∑ i, |∑ j, K.weight i j *
            (ρ.population j - σ.population j)|) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      simp only [finiteStochasticEvolution]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [heq]
    simpa [d] using hraw
  have hsecond :
      (∑ i, |(finiteStochasticEvolution K σ).population i -
          (finiteStochasticEvolution L σ).population i|) ≤ e := by
    simpa [e] using
      (finiteStochasticEvolution_l1_perturbation_bound K L σ σ)
  have htriangle :
      d ≤
        (∑ i, |(finiteStochasticEvolution K ρ).population i -
          (finiteStochasticEvolution K σ).population i|) +
        (∑ i, |(finiteStochasticEvolution K σ).population i -
          (finiteStochasticEvolution L σ).population i|) := by
    have hcoord (i : Fin n) :
        ρ.population i - σ.population i =
          ((∑ j, K.weight i j * ρ.population j) -
            (∑ j, K.weight i j * σ.population j)) +
          ((∑ j, K.weight i j * σ.population j) -
            (∑ j, L.weight i j * σ.population j)) := by
      rw [hρi i, hσi i]
      ring
    calc
      d = ∑ i, |ρ.population i - σ.population i| := rfl
      _ ≤ ∑ i,
          (|(finiteStochasticEvolution K ρ).population i -
              (finiteStochasticEvolution K σ).population i| +
            |(finiteStochasticEvolution K σ).population i -
              (finiteStochasticEvolution L σ).population i|) := by
                apply Finset.sum_le_sum
                intro i hi
                rw [hcoord i]
                exact abs_add_le _ _
      _ = _ := by rw [Finset.sum_add_distrib]
  have hdist : d ≤ (1 - ∑ i, ν i) * d + e :=
    le_trans htriangle (add_le_add hfirst hsecond)
  have hresult : d ≤ e / (∑ i, ν i) := by
    apply (le_div_iff₀ hνmass_pos).2
    dsimp [d, e] at hdist ⊢
    nlinarith
  simpa [d, e] using hresult




/-- Finite-horizon stability of nonautonomous stochastic evolution
under stepwise kernel perturbations. Two time-dependent kernel
sequences may differ at every step; if the columnwise L¹ discrepancy
at step r is bounded by δ r uniformly over input states, then the
output distributions differ by at most the initial discrepancy plus
the sum of these per-step errors.

**Assumptions:** a fixed finite state space; two sequences of finite
nonnegative column-stochastic kernels; nonnegative error bounds δ r;
and a uniform columnwise L¹ bound
∑ᵢ |K r.weight i j - L r.weight i j| ≤ δ r for every r,j.
No minorization, irreducibility, invariant state, reversibility, or
time-homogeneity assumption is required. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_perturbation_bound
    {n : ℕ} (K L : ℕ → FiniteStochasticKernel n)
    (δ : ℕ → ℝ)
    (hcolumn : ∀ r j,
      (∑ i, |(K r).weight i j - (L r).weight i j|) ≤ δ r)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate L m σ).population i|) ≤
      (∑ j, |ρ.population j - σ.population j|) +
        ∑ r ∈ Finset.range m, δ r := by
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionNonautonomousIterate K m ρ
      let υ := finiteStochasticEvolutionNonautonomousIterate L m σ
      have hstep :=
        finiteStochasticEvolution_l1_perturbation_bound
          (K m) (L m) τ υ
      have hweighted :
          (∑ j, τ.population j *
            (∑ i, |(K m).weight i j - (L m).weight i j|)) ≤ δ m := by
        calc
          (∑ j, τ.population j *
              (∑ i, |(K m).weight i j - (L m).weight i j|)) ≤
              ∑ j, τ.population j * δ m := by
                apply Finset.sum_le_sum
                intro j hj
                exact mul_le_mul_of_nonneg_left
                  (hcolumn m j) (τ.nonneg j)
          _ = δ m := by
                rw [← Finset.sum_mul, τ.total_one]
                ring
      have hnext :
          (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤
            (∑ j, |τ.population j - υ.population j|) + δ m :=
        le_trans hstep (add_le_add_left hweighted _)
      change
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (L m) υ).population i|) ≤
          (∑ j, |ρ.population j - σ.population j|) +
            ∑ r ∈ Finset.range (m + 1), δ r
      calc
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (L m) υ).population i|) ≤
            (∑ j, |τ.population j - υ.population j|) + δ m :=
          hnext
        _ ≤ ((∑ j, |ρ.population j - σ.population j|) +
              ∑ r ∈ Finset.range m, δ r) + δ m :=
          add_le_add_right ih _
        _ = (∑ j, |ρ.population j - σ.population j|) +
              ∑ r ∈ Finset.range (m + 1), δ r := by
                rw [Finset.sum_range_succ]
                ring



/-- Finite-horizon perturbation stability with contraction of the
reference nonautonomous evolution. The initial-state discrepancy is
damped by the product of the reference kernels' one-step
minorization factors, while time-local kernel errors accumulate
additively.

**Assumptions:** a fixed finite state space; two sequences of finite
nonnegative column-stochastic kernels K and L; a time-dependent
nonnegative common minorizing vector ν for each reference kernel K r,
with mass in (0,1]; and a uniform columnwise L¹ discrepancy bound
δ r between K r and L r. No invariant state, reversibility,
irreducibility, or time-homogeneity is assumed. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_contraction_perturbation_bound
    {n : ℕ} (K L : ℕ → FiniteStochasticKernel n)
    (ν : ℕ → Fin n → ℝ) (δ : ℕ → ℝ)
    (hνnonneg : ∀ r i, 0 ≤ ν r i)
    (hminor : ∀ r i j, ν r i ≤ (K r).weight i j)
    (hνmass_pos : ∀ r, 0 < ∑ i, ν r i)
    (hνmass_le_one : ∀ r, ∑ i, ν r i ≤ 1)
    (hδ : ∀ r, 0 ≤ δ r)
    (hcolumn : ∀ r j,
      (∑ i, |(K r).weight i j - (L r).weight i j|) ≤ δ r)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate L m σ).population i|) ≤
      (∏ r ∈ Finset.range m, (1 - ∑ i, ν r i)) *
          (∑ j, |ρ.population j - σ.population j|) +
        ∑ r ∈ Finset.range m, δ r := by
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionNonautonomousIterate K m ρ
      let υ := finiteStochasticEvolutionNonautonomousIterate L m σ
      have hzero : ∑ j, (τ.population j - υ.population j) = 0 := by
        rw [Finset.sum_sub_distrib, τ.total_one, υ.total_one]
        ring
      have hτi (i : Fin n) :
          (∑ j, (K m).weight i j * τ.population j) =
            (finiteStochasticEvolution (K m) τ).population i := rfl
      have hυi (i : Fin n) :
          (∑ j, (K m).weight i j * υ.population j) =
            (finiteStochasticEvolution (K m) υ).population i := rfl
      have hcontract :=
        finiteStochasticKernel_l1_zeroMass_strict_contraction_of_common_minorization
          (K m) (ν m) (hνnonneg m) (hminor m)
          (hνmass_pos m) (hνmass_le_one m)
          (fun j => τ.population j - υ.population j) hzero
      have heq :
          (∑ i, |∑ j, (K m).weight i j *
              (τ.population j - υ.population j)|) =
            ∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i| := by
        calc
          (∑ i, |∑ j, (K m).weight i j *
              (τ.population j - υ.population j)|) =
              ∑ i, |(∑ j, (K m).weight i j * τ.population j) -
                (∑ j, (K m).weight i j * υ.population j)| := by
                  apply Finset.sum_congr rfl
                  intro i _
                  congr 1
                  rw [← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
          _ = ∑ i, |(finiteStochasticEvolution (K m) τ).population i -
                (finiteStochasticEvolution (K m) υ).population i| := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hτi i, hυi i]
      rw [heq] at hcontract
      have hq : 0 ≤ 1 - ∑ i, ν m i :=
        sub_nonneg.mpr (hνmass_le_one m)
      have hqle : 1 - ∑ i, ν m i ≤ 1 := by
        linarith [hνmass_pos m]
      have hweighted :
          (∑ j, υ.population j *
            (∑ i, |(K m).weight i j - (L m).weight i j|)) ≤ δ m := by
        calc
          (∑ j, υ.population j *
              (∑ i, |(K m).weight i j - (L m).weight i j|)) ≤
              ∑ j, υ.population j * δ m := by
                apply Finset.sum_le_sum
                intro j _
                exact mul_le_mul_of_nonneg_left
                  (hcolumn m j) (υ.nonneg j)
          _ = δ m := by
                rw [← Finset.sum_mul, υ.total_one]
                ring
      have hperturb :=
        finiteStochasticEvolution_l1_perturbation_bound
          (K m) (L m) υ υ
      have hsecond :
          (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤ δ m := by
        calc
          (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤
              (∑ j, |υ.population j - υ.population j|) +
                ∑ j, υ.population j *
                  (∑ i, |(K m).weight i j - (L m).weight i j|) :=
            hperturb
          _ ≤ δ m := by
            simpa using hweighted
      have htriangle :
          (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤
            (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i|) +
            (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) := by
        calc
          _ ≤ ∑ i, (|(finiteStochasticEvolution (K m) τ).population i -
                (finiteStochasticEvolution (K m) υ).population i| +
              |(finiteStochasticEvolution (K m) υ).population i -
                (finiteStochasticEvolution (L m) υ).population i|) := by
              apply Finset.sum_le_sum
              intro i _
              exact abs_sub_le _ _ _
          _ = _ := Finset.sum_add_distrib
      have hfirst :
          (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i|) ≤
            (1 - ∑ i, ν m i) * (∑ j, |τ.population j - υ.population j|) :=
        hcontract
      have hsum_nonneg :
          0 ≤ ∑ r ∈ Finset.range m, δ r :=
        Finset.sum_nonneg fun r _ => hδ r
      have hinitial_nonneg :
          0 ≤ ∑ j, |ρ.population j - σ.population j| :=
        Finset.sum_nonneg fun j _ => abs_nonneg _
      have hscaled :
          (1 - ∑ i, ν m i) *
              ((∏ r ∈ Finset.range m, (1 - ∑ i, ν r i)) *
                (∑ j, |ρ.population j - σ.population j|) +
                ∑ r ∈ Finset.range m, δ r) ≤
            (∏ r ∈ Finset.range (m + 1), (1 - ∑ i, ν r i)) *
                (∑ j, |ρ.population j - σ.population j|) +
              ∑ r ∈ Finset.range m, δ r := by
        rw [Finset.prod_range_succ]
        have hprod_nonneg :
            0 ≤ ∏ r ∈ Finset.range m, (1 - ∑ i, ν r i) :=
          Finset.prod_nonneg fun r hr =>
            sub_nonneg.mpr (hνmass_le_one r)
        nlinarith [mul_nonneg (sub_nonneg.mpr (hνmass_le_one m)) hsum_nonneg,
          mul_nonneg (sub_nonneg.mpr (hνmass_le_one m))
            (mul_nonneg hprod_nonneg hinitial_nonneg)]
      change
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (L m) υ).population i|) ≤
          (∏ r ∈ Finset.range (m + 1), (1 - ∑ i, ν r i)) *
              (∑ j, |ρ.population j - σ.population j|) +
            ∑ r ∈ Finset.range (m + 1), δ r
      calc
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (L m) υ).population i|) ≤
            (1 - ∑ i, ν m i) * (∑ j, |τ.population j - υ.population j|) +
              δ m := by
                exact le_trans htriangle (add_le_add hfirst hsecond)
        _ ≤
            (1 - ∑ i, ν m i) *
              ((∏ r ∈ Finset.range m, (1 - ∑ i, ν r i)) *
                (∑ j, |ρ.population j - σ.population j|) +
                ∑ r ∈ Finset.range m, δ r) + δ m := by
                apply add_le_add_right
                exact mul_le_mul_of_nonneg_left ih hq
        _ ≤
            (∏ r ∈ Finset.range (m + 1), (1 - ∑ i, ν r i)) *
                (∑ j, |ρ.population j - σ.population j|) +
              ∑ r ∈ Finset.range m, δ r + δ m := by
                exact add_le_add_right hscaled _
        _ = _ := by
              rw [Finset.sum_range_succ]
              ring




/-- Finite-horizon contraction for nonautonomous evolution whose
kernel at each step is a finite convex mixture. The contraction
factor is bounded by the product of the stepwise mixture-weighted
averages of the component contraction factors.

**Assumptions:** a finite component index type; at each time, finite
nonnegative column-stochastic component kernels; nonnegative mixture
weights summing to one; nonnegative component contraction factors;
and a pairwise L¹ contraction estimate for every component kernel
and every pair of finite probability states. No common invariant
state, time-homogeneity, irreducibility, or reversibility is assumed. -/
theorem finiteStochasticEvolutionNonautonomousIterate_finiteKernelConvexCombination_l1_contraction_bound
    {α : Type} {n : ℕ} [Fintype α] [DecidableEq α]
    (K : ℕ → α → FiniteStochasticKernel n)
    (w c : ℕ → α → ℝ)
    (hw_nonneg : ∀ r a, 0 ≤ w r a)
    (hw_sum : ∀ r, ∑ a, w r a = 1)
    (hc_nonneg : ∀ r a, 0 ≤ c r a)
    (hcontract : ∀ r a (ρ σ : FiniteProbabilityState n),
      (∑ i, |(finiteStochasticEvolution (K r a) ρ).population i -
          (finiteStochasticEvolution (K r a) σ).population i|) ≤
        c r a * (∑ j, |ρ.population j - σ.population j|))
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i,
      |(finiteStochasticEvolutionNonautonomousIterate
          (fun r => finiteStochasticKernelFiniteConvexCombination
            (w r) (hw_nonneg r) (hw_sum r) (K r)) m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate
          (fun r => finiteStochasticKernelFiniteConvexCombination
            (w r) (hw_nonneg r) (hw_sum r) (K r)) m σ).population i|) ≤
      (∏ r ∈ Finset.range m, ∑ a, w r a * c r a) *
        (∑ j, |ρ.population j - σ.population j|) := by
  let M : ℕ → FiniteStochasticKernel n := fun r =>
    finiteStochasticKernelFiniteConvexCombination
      (w r) (hw_nonneg r) (hw_sum r) (K r)
  have hfactor_nonneg (r : ℕ) : 0 ≤ ∑ a, w r a * c r a :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (hw_nonneg r a) (hc_nonneg r a)
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionNonautonomousIterate M m ρ
      let υ := finiteStochasticEvolutionNonautonomousIterate M m σ
      have hstep :=
        finiteStochasticEvolution_finiteKernelConvexCombination_l1_contraction_bound
          (K m) (w m) (c m) (hw_nonneg m) (hw_sum m) (hc_nonneg m)
          (hcontract m) τ υ
      change
        (∑ i, |(finiteStochasticEvolution (M m) τ).population i -
          (finiteStochasticEvolution (M m) υ).population i|) ≤
        (∏ r ∈ Finset.range (m + 1), ∑ a, w r a * c r a) *
          (∑ j, |ρ.population j - σ.population j|)
      calc
        (∑ i, |(finiteStochasticEvolution (M m) τ).population i -
            (finiteStochasticEvolution (M m) υ).population i|) ≤
            (∑ a, w m a * c m a) *
              (∑ j, |τ.population j - υ.population j|) := hstep
        _ ≤ (∑ a, w m a * c m a) *
              ((∏ r ∈ Finset.range m, ∑ a, w r a * c r a) *
                (∑ j, |ρ.population j - σ.population j|)) := by
              exact mul_le_mul_of_nonneg_left ih (hfactor_nonneg m)
        _ = (∏ r ∈ Finset.range (m + 1), ∑ a, w r a * c r a) *
              (∑ j, |ρ.population j - σ.population j|) := by
              rw [Finset.prod_range_succ]
              ring




/-- Finite-horizon perturbation stability under arbitrary
time-dependent one-step L¹ contraction factors. Unlike the
minorization-specific estimate above, this theorem accepts any
verified pairwise contraction coefficient q r in [0,1] for the
reference kernel at each step. The initial discrepancy is multiplied
by the product of these factors; uniform one-step kernel errors
accumulate additively.

**Assumptions:** a fixed finite state space; two sequences of finite
nonnegative column-stochastic kernels K and L; coefficients q r in
[0,1]; a pairwise L¹ contraction estimate with coefficient q r for
every pair of probability states under K r; and nonnegative bounds
δ r on every columnwise L¹ discrepancy between K r and L r. No
minorization, irreducibility, invariant state, reversibility, or
time-homogeneity is required. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_general_contraction_perturbation_bound
    {n : ℕ} (K L : ℕ → FiniteStochasticKernel n)
    (q δ : ℕ → ℝ)
    (hq_nonneg : ∀ r, 0 ≤ q r)
    (hq_le_one : ∀ r, q r ≤ 1)
    (hδ : ∀ r, 0 ≤ δ r)
    (hcontract : ∀ r (ρ σ : FiniteProbabilityState n),
      (∑ i, |(finiteStochasticEvolution (K r) ρ).population i -
          (finiteStochasticEvolution (K r) σ).population i|) ≤
        q r * (∑ j, |ρ.population j - σ.population j|))
    (hcolumn : ∀ r j,
      (∑ i, |(K r).weight i j - (L r).weight i j|) ≤ δ r)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate L m σ).population i|) ≤
      (∏ r ∈ Finset.range m, q r) *
          (∑ j, |ρ.population j - σ.population j|) +
        ∑ r ∈ Finset.range m, δ r := by
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate]
  | succ m ih =>
      let τ := finiteStochasticEvolutionNonautonomousIterate K m ρ
      let υ := finiteStochasticEvolutionNonautonomousIterate L m σ
      have hweighted :
          (∑ j, υ.population j *
            (∑ i, |(K m).weight i j - (L m).weight i j|)) ≤ δ m := by
        calc
          (∑ j, υ.population j *
              (∑ i, |(K m).weight i j - (L m).weight i j|)) ≤
              ∑ j, υ.population j * δ m := by
                apply Finset.sum_le_sum
                intro j hj
                exact mul_le_mul_of_nonneg_left
                  (hcolumn m j) (υ.nonneg j)
          _ = δ m := by
                rw [← Finset.sum_mul, υ.total_one]
                ring
      have hperturb :=
        finiteStochasticEvolution_l1_perturbation_bound
          (K m) (L m) υ υ
      have hsecond :
          (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤ δ m := by
        calc
          (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤
              (∑ j, |υ.population j - υ.population j|) +
                ∑ j, υ.population j *
                  (∑ i, |(K m).weight i j - (L m).weight i j|) :=
            hperturb
          _ ≤ δ m := by
            simpa using hweighted
      have hfirst :
          (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i|) ≤
            q m * (∑ j, |τ.population j - υ.population j|) :=
        hcontract m τ υ
      have htriangle :
          (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤
            (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i|) +
            (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) := by
        calc
          _ ≤ ∑ i,
              (|(finiteStochasticEvolution (K m) τ).population i -
                  (finiteStochasticEvolution (K m) υ).population i| +
                |(finiteStochasticEvolution (K m) υ).population i -
                  (finiteStochasticEvolution (L m) υ).population i|) := by
                apply Finset.sum_le_sum
                intro i hi
                exact abs_sub_le _ _ _
          _ = _ := Finset.sum_add_distrib
      have hsum_nonneg :
          0 ≤ ∑ r ∈ Finset.range m, δ r :=
        Finset.sum_nonneg fun r _ => hδ r
      have hinitial_nonneg :
          0 ≤ ∑ j, |ρ.population j - σ.population j| :=
        Finset.sum_nonneg fun j _ => abs_nonneg _
      have hprod_nonneg :
          0 ≤ ∏ r ∈ Finset.range m, q r :=
        Finset.prod_nonneg fun r hr => hq_nonneg r
      have hscaled :
          q m *
              ((∏ r ∈ Finset.range m, q r) *
                (∑ j, |ρ.population j - σ.population j|) +
                ∑ r ∈ Finset.range m, δ r) ≤
            (∏ r ∈ Finset.range (m + 1), q r) *
                (∑ j, |ρ.population j - σ.population j|) +
              ∑ r ∈ Finset.range m, δ r := by
        rw [Finset.prod_range_succ]
        nlinarith [mul_nonneg (hq_nonneg m) hsum_nonneg,
          mul_nonneg (sub_nonneg.mpr (hq_le_one m)) hsum_nonneg,
          mul_nonneg hprod_nonneg hinitial_nonneg]
      change
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (L m) υ).population i|) ≤
          (∏ r ∈ Finset.range (m + 1), q r) *
              (∑ j, |ρ.population j - σ.population j|) +
            ∑ r ∈ Finset.range (m + 1), δ r
      calc
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (L m) υ).population i|) ≤
            q m * (∑ j, |τ.population j - υ.population j|) + δ m := by
              exact le_trans htriangle (add_le_add hfirst hsecond)
        _ ≤ q m *
              ((∏ r ∈ Finset.range m, q r) *
                (∑ j, |ρ.population j - σ.population j|) +
                ∑ r ∈ Finset.range m, δ r) + δ m := by
              exact add_le_add_right
                (mul_le_mul_of_nonneg_left ih (hq_nonneg m)) _
        _ ≤ (∏ r ∈ Finset.range (m + 1), q r) *
              (∑ j, |ρ.population j - σ.population j|) +
              ∑ r ∈ Finset.range m, δ r + δ m := by
              exact add_le_add_right hscaled _
        _ = _ := by
              rw [Finset.sum_range_succ]
              ring



/-- A stationary finite probability state preserves the expectation of
any real-valued observable under one application of the transition
kernel. This is the dual, observable-side form of stationarity.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n, an invariant finite probability state, and an arbitrary
observable f : Fin n → ℝ. No reversibility, irreducibility, or
positivity of individual transition weights is required. -/
theorem finiteStochasticKernel_invariantProbability_observable_expectation_preserved
    {n : ℕ} (K : FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : finiteStochasticEvolution K ρ = ρ)
    (f : Fin n → ℝ) :
    (∑ a, ρ.population a * (∑ b, K.weight b a * f b)) =
      ∑ b, ρ.population b * f b := by
  have hfixed (b : Fin n) :
      (∑ a, K.weight b a * ρ.population a) = ρ.population b := by
    have h := congrArg
      (fun s : FiniteProbabilityState n => s.population b) hρ
    simpa only [finiteStochasticEvolution] using h
  calc
    (∑ a, ρ.population a * (∑ b, K.weight b a * f b)) =
        ∑ b, f b * (∑ a, K.weight b a * ρ.population a) := by
          calc
            _ = ∑ a, ∑ b, (ρ.population a * K.weight b a) * f b := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro b hb
                  ring
            _ = ∑ b, ∑ a, (K.weight b a * ρ.population a) * f b := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro b hb
                  apply Finset.sum_congr rfl
                  intro a ha
                  ring
            _ = ∑ b, f b * (∑ a, K.weight b a * ρ.population a) := by
                  apply Finset.sum_congr rfl
                  intro b hb
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro a ha
                  ring
    _ = ∑ b, f b * ρ.population b := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [hfixed b]
    _ = ∑ b, ρ.population b * f b := by
          apply Finset.sum_congr rfl
          intro b hb
          ring


/-- Finite iteration of the backward observable action of a stochastic
kernel. The iteration is defined by repeated application of the same
finite-dimensional operator. -/
def finiteStochasticKernelBackwardIterate {n : ℕ}
    (K : FiniteStochasticKernel n) :
    ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, f => f
  | m + 1, f =>
      finiteStochasticKernelBackwardAction K
        (finiteStochasticKernelBackwardIterate K m f)

/-- Every finite power of a reversible finite stochastic kernel is
contractive in the weighted L² seminorm. This lifts the one-step
backward-action contraction to an arbitrary finite horizon.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n, a pointwise nonnegative reference weight π, detailed
balance with respect to π, an arbitrary real observable, and a
finite iteration count. The weights need not be normalized or
strictly positive; no irreducibility or aperiodicity is assumed. -/
theorem finiteStochasticKernelDetailedBalance_backward_l2_iterate_contraction
    {n : ℕ} (K : FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hπ_nonneg : ∀ j, 0 ≤ π j)
    (hbal : finiteStochasticKernelDetailedBalance K π)
    (m : ℕ) :
    (∑ j, π j *
        (finiteStochasticKernelBackwardIterate K m f j) ^ 2) ≤
      ∑ i, π i * f i ^ 2 := by
  induction m with
  | zero =>
      simp [finiteStochasticKernelBackwardIterate]
  | succ m ih =>
      have hstep :=
        finiteStochasticKernelDetailedBalance_backward_l2_contraction
          K π (finiteStochasticKernelBackwardIterate K m f)
          hπ_nonneg hbal
      simpa [finiteStochasticKernelBackwardIterate] using
        le_trans hstep ih


/-- The weighted L² loss over any finite number of backward steps is
exactly the sum of the one-step conditional-variance dissipations.
This is a finite-horizon telescoping identity, not only a monotonicity
bound.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`, a pointwise nonnegative reference weight `π`, detailed
balance with respect to `π`, an arbitrary real observable, and a
finite horizon. The reference weight need not be normalized or
strictly positive; no irreducibility or aperiodicity is assumed. -/
theorem finiteStochasticKernelDetailedBalance_backward_l2_iterate_dissipation_identity
    {n : ℕ} (K : FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hπ_nonneg : ∀ j, 0 ≤ π j)
    (hbal : finiteStochasticKernelDetailedBalance K π)
    (m : ℕ) :
    (∑ i, π i * f i ^ 2) -
        (∑ j, π j *
          (finiteStochasticKernelBackwardIterate K m f j) ^ 2) =
      ∑ r ∈ Finset.range m, ∑ j, π j *
        ((∑ i, K.weight i j *
            (finiteStochasticKernelBackwardIterate K r f i) ^ 2) -
          (finiteStochasticKernelBackwardIterate K (r + 1) f j) ^ 2) := by
  induction m with
  | zero =>
      simp [finiteStochasticKernelBackwardIterate]
  | succ m ih =>
      have hstep :
          (∑ i, π i *
              (finiteStochasticKernelBackwardIterate K m f i) ^ 2) -
            (∑ j, π j *
              (finiteStochasticKernelBackwardIterate K (m + 1) f j) ^ 2) =
          ∑ j, π j *
            ((∑ i, K.weight i j *
                (finiteStochasticKernelBackwardIterate K m f i) ^ 2) -
              (finiteStochasticKernelBackwardIterate K (m + 1) f j) ^ 2) := by
        simpa only [finiteStochasticKernelBackwardIterate] using
          (finiteStochasticKernelDetailedBalance_backward_variance_identity
            K π (finiteStochasticKernelBackwardIterate K m f)
            hπ_nonneg hbal)
      calc
        (∑ i, π i * f i ^ 2) -
            (∑ j, π j *
              (finiteStochasticKernelBackwardIterate K (m + 1) f j) ^ 2) =
            ((∑ i, π i * f i ^ 2) -
              (∑ i, π i *
                (finiteStochasticKernelBackwardIterate K m f i) ^ 2)) +
            ((∑ i, π i *
                (finiteStochasticKernelBackwardIterate K m f i) ^ 2) -
              (∑ j, π j *
                (finiteStochasticKernelBackwardIterate K (m + 1) f j) ^ 2)) := by
                  ring
        _ = (∑ r ∈ Finset.range m, ∑ j, π j *
              ((∑ i, K.weight i j *
                  (finiteStochasticKernelBackwardIterate K r f i) ^ 2) -
                (finiteStochasticKernelBackwardIterate K (r + 1) f j) ^ 2)) +
            (∑ j, π j *
              ((∑ i, K.weight i j *
                  (finiteStochasticKernelBackwardIterate K m f i) ^ 2) -
                (finiteStochasticKernelBackwardIterate K (m + 1) f j) ^ 2)) := by
                  rw [ih, hstep]
        _ = ∑ r ∈ Finset.range (m + 1), ∑ j, π j *
              ((∑ i, K.weight i j *
                  (finiteStochasticKernelBackwardIterate K r f i) ^ 2) -
                (finiteStochasticKernelBackwardIterate K (r + 1) f j) ^ 2) := by
                  rw [Finset.sum_range_succ]


/-- Finite-horizon preservation of a stationary expectation under a
time-dependent sequence of backward observable actions. Each kernel
may differ from the others, but the same finite probability state is
invariant under every kernel in the sequence.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on a fixed finite state space; a finite probability state
invariant under every time-step kernel; an arbitrary real observable;
and a finite horizon. No reversibility, irreducibility, or
time-homogeneity is assumed. -/
def finiteStochasticKernelNonautonomousBackwardIterate {n : ℕ}
    (K : ℕ → FiniteStochasticKernel n) :
    ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, f => f
  | m + 1, f =>
      finiteStochasticKernelBackwardAction (K m)
        (finiteStochasticKernelNonautonomousBackwardIterate K m f)

/-- The expectation of an observable is unchanged by any finite
composition of backward actions when every time-dependent kernel
shares the same invariant finite probability state. -/
theorem finiteStochasticKernel_nonautonomous_invariantProbability_observable_expectation_preserved
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n)
    (hρ : ∀ m, finiteStochasticEvolution (K m) ρ = ρ)
    (f : Fin n → ℝ) (m : ℕ) :
    (∑ j, ρ.population j *
      finiteStochasticKernelNonautonomousBackwardIterate K m f j) =
    ∑ j, ρ.population j * f j := by
  induction m with
  | zero =>
      simp [finiteStochasticKernelNonautonomousBackwardIterate]
  | succ m ih =>
      calc
        (∑ j, ρ.population j *
            finiteStochasticKernelNonautonomousBackwardIterate K (m + 1) f j) =
          ∑ j, ρ.population j *
            finiteStochasticKernelNonautonomousBackwardIterate K m f j := by
              simpa [finiteStochasticKernelNonautonomousBackwardIterate,
                finiteStochasticKernelBackwardAction] using
                (finiteStochasticKernel_invariantProbability_observable_expectation_preserved
                  (K m) ρ (hρ m)
                  (finiteStochasticKernelNonautonomousBackwardIterate K m f))
        _ = ∑ j, ρ.population j * f j := ih


/-- A finite composition of time-dependent reversible stochastic kernels
is contractive in the same weighted L² seminorm when every kernel
satisfies detailed balance with respect to one common nonnegative
reference weight.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on a fixed finite state space; a pointwise nonnegative weight
π; detailed balance of every time-step kernel with respect to π; an
arbitrary real observable; and a finite horizon. The weight need not
be normalized or strictly positive. No irreducibility, aperiodicity,
or time-homogeneity is assumed. -/
theorem finiteStochasticKernelNonautonomousDetailedBalance_backward_l2_contraction
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hπ_nonneg : ∀ j, 0 ≤ π j)
    (hbal : ∀ m, finiteStochasticKernelDetailedBalance (K m) π)
    (m : ℕ) :
    (∑ j, π j *
      (finiteStochasticKernelNonautonomousBackwardIterate K m f j) ^ 2) ≤
    ∑ j, π j * f j ^ 2 := by
  induction m with
  | zero =>
      simp [finiteStochasticKernelNonautonomousBackwardIterate]
  | succ m ih =>
      have hstep :=
        finiteStochasticKernelDetailedBalance_backward_l2_contraction
          (K m) π
          (finiteStochasticKernelNonautonomousBackwardIterate K m f)
          hπ_nonneg (hbal m)
      simpa [finiteStochasticKernelNonautonomousBackwardIterate] using
        le_trans hstep ih


/-- The weighted L² energy loss along a finite sequence of
time-dependent reversible stochastic kernels is the sum of the
one-step conditional-variance dissipations evaluated along the
successive observable trajectory.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on a fixed finite state space; a common pointwise nonnegative
weight π satisfying detailed balance for every kernel; an arbitrary
real observable; and a finite horizon. The weight need not be
normalized or strictly positive. No irreducibility, aperiodicity,
or time-homogeneity is assumed. -/
theorem finiteStochasticKernelNonautonomousDetailedBalance_backward_l2_dissipation_identity
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n) (π f : Fin n → ℝ)
    (hπ_nonneg : ∀ j, 0 ≤ π j)
    (hbal : ∀ r, finiteStochasticKernelDetailedBalance (K r) π)
    (m : ℕ) :
    (∑ i, π i * f i ^ 2) -
        (∑ j, π j *
          (finiteStochasticKernelNonautonomousBackwardIterate K m f j) ^ 2) =
      ∑ r ∈ Finset.range m, ∑ j, π j *
        ((∑ i, (K r).weight i j *
            (finiteStochasticKernelNonautonomousBackwardIterate K r f i) ^ 2) -
          (finiteStochasticKernelNonautonomousBackwardIterate K (r + 1) f j) ^ 2) := by
  induction m with
  | zero =>
      simp [finiteStochasticKernelNonautonomousBackwardIterate]
  | succ m ih =>
      have hstep :
          (∑ i, π i *
              (finiteStochasticKernelNonautonomousBackwardIterate K m f i) ^ 2) -
            (∑ j, π j *
              (finiteStochasticKernelNonautonomousBackwardIterate K (m + 1) f j) ^ 2) =
          ∑ j, π j *
            ((∑ i, (K m).weight i j *
                (finiteStochasticKernelNonautonomousBackwardIterate K m f i) ^ 2) -
              (finiteStochasticKernelNonautonomousBackwardIterate K (m + 1) f j) ^ 2) := by
        simpa only [finiteStochasticKernelNonautonomousBackwardIterate] using
          (finiteStochasticKernelDetailedBalance_backward_variance_identity
            (K m) π
            (finiteStochasticKernelNonautonomousBackwardIterate K m f)
            hπ_nonneg (hbal m))
      calc
        (∑ i, π i * f i ^ 2) -
            (∑ j, π j *
              (finiteStochasticKernelNonautonomousBackwardIterate K (m + 1) f j) ^ 2) =
            ((∑ i, π i * f i ^ 2) -
              (∑ i, π i *
                (finiteStochasticKernelNonautonomousBackwardIterate K m f i) ^ 2)) +
            ((∑ i, π i *
                (finiteStochasticKernelNonautonomousBackwardIterate K m f i) ^ 2) -
              (∑ j, π j *
                (finiteStochasticKernelNonautonomousBackwardIterate K (m + 1) f j) ^ 2)) := by
                  ring
        _ = (∑ r ∈ Finset.range m, ∑ j, π j *
              ((∑ i, (K r).weight i j *
                  (finiteStochasticKernelNonautonomousBackwardIterate K r f i) ^ 2) -
                (finiteStochasticKernelNonautonomousBackwardIterate K (r + 1) f j) ^ 2)) +
            (∑ j, π j *
              ((∑ i, (K m).weight i j *
                  (finiteStochasticKernelNonautonomousBackwardIterate K m f i) ^ 2) -
                (finiteStochasticKernelNonautonomousBackwardIterate K (m + 1) f j) ^ 2)) := by
                  rw [ih, hstep]
        _ = ∑ r ∈ Finset.range (m + 1), ∑ j, π j *
              ((∑ i, (K r).weight i j *
                  (finiteStochasticKernelNonautonomousBackwardIterate K r f i) ^ 2) -
                (finiteStochasticKernelNonautonomousBackwardIterate K (r + 1) f j) ^ 2) := by
                  rw [Finset.sum_range_succ]


/-- Splitting a finite time-dependent backward evolution at an
arbitrary intermediate horizon is exactly equivalent to composing
the first segment with the shifted second segment.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on a fixed finite state space, an arbitrary real observable,
and two finite natural-number horizons. No invariant state,
reversibility, positivity beyond the kernel structure, or
time-homogeneity is required. This is the finite-horizon
concatenation law for nonautonomous observable evolution. -/
theorem finiteStochasticKernelNonautonomousBackwardIterate_split
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (m l : ℕ) (f : Fin n → ℝ) :
    finiteStochasticKernelNonautonomousBackwardIterate K (m + l) f =
      finiteStochasticKernelNonautonomousBackwardIterate
        (fun r => K (m + r)) l
        (finiteStochasticKernelNonautonomousBackwardIterate K m f) := by
  induction l with
  | zero =>
      simp [finiteStochasticKernelNonautonomousBackwardIterate]
  | succ l ih =>
      rw [Nat.add_succ]
      change
        finiteStochasticKernelBackwardAction (K (m + l))
          (finiteStochasticKernelNonautonomousBackwardIterate K (m + l) f) =
        finiteStochasticKernelBackwardAction (K (m + l))
          (finiteStochasticKernelNonautonomousBackwardIterate
            (fun r => K (m + r)) l
            (finiteStochasticKernelNonautonomousBackwardIterate K m f))
      exact congrArg
        (finiteStochasticKernelBackwardAction (K (m + l))) ih


/-- The adjoint observable evolution associated with a nonautonomous
finite stochastic evolution. At each new time step, the newest
backward action is prepended, which is the order required by the
duality with the forward state evolution. -/
def finiteStochasticKernelNonautonomousBackwardAdjointIterate
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n) :
    ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, f => f
  | m + 1, f =>
      finiteStochasticKernelNonautonomousBackwardAdjointIterate K m
        (finiteStochasticKernelBackwardAction (K m) f)

/-- Exact finite-time duality between nonautonomous forward state
evolution and its backward observable adjoint.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on a fixed finite state space, an arbitrary initial finite
probability state, an arbitrary real observable, and a finite horizon.
No invariant state, reversibility, irreducibility, or
time-homogeneity is assumed. The backward adjoint is composed in
reverse operator order, as required by the forward evolution. -/
theorem finiteStochasticKernelNonautonomous_forward_backward_adjoint_pairing
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n) (f : Fin n → ℝ) (m : ℕ) :
    (∑ i,
      (finiteStochasticEvolutionNonautonomousIterate K m ρ).population i *
        f i) =
      ∑ j, ρ.population j *
        finiteStochasticKernelNonautonomousBackwardAdjointIterate K m f j := by
  induction m generalizing f with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate,
        finiteStochasticKernelNonautonomousBackwardAdjointIterate]
  | succ m ih =>
      have hstep :
          (∑ i,
            (finiteStochasticEvolution (K m)
              (finiteStochasticEvolutionNonautonomousIterate K m ρ)).population i *
                f i) =
            ∑ j,
              (finiteStochasticEvolutionNonautonomousIterate K m ρ).population j *
                finiteStochasticKernelBackwardAction (K m) f j := by
        simp only [finiteStochasticEvolution,
          finiteStochasticKernelBackwardAction]
        calc
          (∑ i,
              (∑ j, (K m).weight i j *
                (finiteStochasticEvolutionNonautonomousIterate K m ρ).population j) *
                  f i) =
              ∑ i, ∑ j,
                ((K m).weight i j *
                  (finiteStochasticEvolutionNonautonomousIterate K m ρ).population j) *
                    f i := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      rw [Finset.sum_mul]
          _ = ∑ j, ∑ i,
                ((K m).weight i j *
                  (finiteStochasticEvolutionNonautonomousIterate K m ρ).population j) *
                    f i := by
                      rw [Finset.sum_comm]
          _ = ∑ j,
                (finiteStochasticEvolutionNonautonomousIterate K m ρ).population j *
                  (∑ i, (K m).weight i j * f i) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
      calc
        (∑ i,
            (finiteStochasticEvolutionNonautonomousIterate K (m + 1) ρ).population i *
              f i) =
            ∑ j,
              (finiteStochasticEvolutionNonautonomousIterate K m ρ).population j *
                finiteStochasticKernelBackwardAction (K m) f j := by
                  simpa [finiteStochasticEvolutionNonautonomousIterate] using hstep
        _ = ∑ j, ρ.population j *
              finiteStochasticKernelNonautonomousBackwardAdjointIterate K m
                (finiteStochasticKernelBackwardAction (K m) f) j :=
                  ih (finiteStochasticKernelBackwardAction (K m) f)
        _ = ∑ j, ρ.population j *
              finiteStochasticKernelNonautonomousBackwardAdjointIterate K (m + 1) f j := by
                rfl


/-- Splitting the adjoint of a nonautonomous finite stochastic
evolution reverses the order of the two time segments: the observable
is first acted on by the later, time-shifted segment, then by the
initial segment. This is the contravariant composition law for the
finite-time adjoint evolution.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on a fixed finite state space, an arbitrary real observable,
and two finite natural-number horizons. No invariant state,
reversibility, or time-homogeneity is required. -/
theorem finiteStochasticKernelNonautonomousBackwardAdjointIterate_split
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (m l : ℕ) (f : Fin n → ℝ) :
    finiteStochasticKernelNonautonomousBackwardAdjointIterate K (m + l) f =
      finiteStochasticKernelNonautonomousBackwardAdjointIterate K m
        (finiteStochasticKernelNonautonomousBackwardAdjointIterate
          (fun r => K (m + r)) l f) := by
  induction l generalizing f with
  | zero =>
      simp [finiteStochasticKernelNonautonomousBackwardAdjointIterate]
  | succ l ih =>
      rw [Nat.add_succ]
      simpa [finiteStochasticKernelNonautonomousBackwardAdjointIterate] using
        (ih (finiteStochasticKernelBackwardAction (K (m + l)) f))



/-- Splitting a finite nonautonomous forward evolution at an
intermediate time is exactly equivalent to evolving the initial state
through the first segment and then evolving that result through the
time-shifted second segment.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on one fixed finite state space, an arbitrary finite
probability state, and two natural-number time horizons. No
time-homogeneity, invariant state, irreducibility, or reversibility
assumption is required. -/
theorem finiteStochasticEvolutionNonautonomousIterate_split
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (m l : ℕ) (ρ : FiniteProbabilityState n) :
    finiteStochasticEvolutionNonautonomousIterate K (m + l) ρ =
      finiteStochasticEvolutionNonautonomousIterate
        (fun r => K (m + r)) l
        (finiteStochasticEvolutionNonautonomousIterate K m ρ) := by
  induction l generalizing ρ with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate]
  | succ l ih =>
      rw [Nat.add_succ]
      change
        finiteStochasticEvolution (K (m + l))
          (finiteStochasticEvolutionNonautonomousIterate K (m + l) ρ) =
        finiteStochasticEvolution (K (m + l))
          (finiteStochasticEvolutionNonautonomousIterate
            (fun r => K (m + r)) l
            (finiteStochasticEvolutionNonautonomousIterate K m ρ))
      exact congrArg
        (finiteStochasticEvolution (K (m + l))) (ih ρ)



/-- Accumulated perturbation error for a nonautonomous sequence:
each previous error is damped by the current contraction factor
before the new one-step error is added. -/
def finiteStochasticEvolutionNonautonomousWeightedPerturbationError
    (q δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
      q m * finiteStochasticEvolutionNonautonomousWeightedPerturbationError q δ m +
        δ m

/-- Finite-horizon stability with contraction-damped perturbation
errors. An error introduced at an earlier time is damped by every
subsequent reference-kernel contraction factor.

**Assumptions:** a fixed finite state space; two sequences of finite
nonnegative column-stochastic kernels K and L; coefficients q r in
[0,1]; a pairwise L¹ contraction estimate with coefficient q r for
every pair of finite probability states under K r; and nonnegative
uniform columnwise L¹ discrepancy bounds δ r between K r and L r.
No minorization, irreducibility, invariant state, reversibility, or
time-homogeneity is required. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_contraction_damped_perturbation_bound
    {n : ℕ} (K L : ℕ → FiniteStochasticKernel n)
    (q δ : ℕ → ℝ)
    (hq_nonneg : ∀ r, 0 ≤ q r)
    (hq_le_one : ∀ r, q r ≤ 1)
    (hδ : ∀ r, 0 ≤ δ r)
    (hcontract : ∀ r (ρ σ : FiniteProbabilityState n),
      (∑ i, |(finiteStochasticEvolution (K r) ρ).population i -
          (finiteStochasticEvolution (K r) σ).population i|) ≤
        q r * (∑ j, |ρ.population j - σ.population j|))
    (hcolumn : ∀ r j,
      (∑ i, |(K r).weight i j - (L r).weight i j|) ≤ δ r)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate L m σ).population i|) ≤
      (∏ r ∈ Finset.range m, q r) *
          (∑ j, |ρ.population j - σ.population j|) +
        finiteStochasticEvolutionNonautonomousWeightedPerturbationError q δ m := by
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousIterate,
        finiteStochasticEvolutionNonautonomousWeightedPerturbationError]
  | succ m ih =>
      let τ := finiteStochasticEvolutionNonautonomousIterate K m ρ
      let υ := finiteStochasticEvolutionNonautonomousIterate L m σ
      have hweighted :
          (∑ j, υ.population j *
            (∑ i, |(K m).weight i j - (L m).weight i j|)) ≤ δ m := by
        calc
          (∑ j, υ.population j *
              (∑ i, |(K m).weight i j - (L m).weight i j|)) ≤
              ∑ j, υ.population j * δ m := by
                apply Finset.sum_le_sum
                intro j hj
                exact mul_le_mul_of_nonneg_left (hcolumn m j) (υ.nonneg j)
          _ = δ m := by
                rw [← Finset.sum_mul, υ.total_one]
                ring
      have hperturb :=
        finiteStochasticEvolution_l1_perturbation_bound (K m) (L m) υ υ
      have hsecond :
          (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤ δ m := by
        calc
          (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤
              (∑ j, |υ.population j - υ.population j|) +
                ∑ j, υ.population j *
                  (∑ i, |(K m).weight i j - (L m).weight i j|) := hperturb
          _ ≤ δ m := by simpa using hweighted
      have hfirst :
          (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i|) ≤
            q m * (∑ j, |τ.population j - υ.population j|) :=
        hcontract m τ υ
      have htriangle :
          (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) ≤
            (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
              (finiteStochasticEvolution (K m) υ).population i|) +
            (∑ i, |(finiteStochasticEvolution (K m) υ).population i -
              (finiteStochasticEvolution (L m) υ).population i|) := by
        calc
          _ ≤ ∑ i,
              (|(finiteStochasticEvolution (K m) τ).population i -
                  (finiteStochasticEvolution (K m) υ).population i| +
                |(finiteStochasticEvolution (K m) υ).population i -
                  (finiteStochasticEvolution (L m) υ).population i|) := by
                apply Finset.sum_le_sum
                intro i hi
                exact abs_sub_le _ _ _
          _ = _ := Finset.sum_add_distrib
      have hscaled :
          q m *
              ((∏ r ∈ Finset.range m, q r) *
                (∑ j, |ρ.population j - σ.population j|) +
                finiteStochasticEvolutionNonautonomousWeightedPerturbationError q δ m) +
              δ m =
            (∏ r ∈ Finset.range (m + 1), q r) *
                (∑ j, |ρ.population j - σ.population j|) +
              finiteStochasticEvolutionNonautonomousWeightedPerturbationError q δ (m + 1) := by
        simp [finiteStochasticEvolutionNonautonomousWeightedPerturbationError,
          Finset.prod_range_succ]
        ring
      change
        (∑ i, |(finiteStochasticEvolution (K m) τ).population i -
            (finiteStochasticEvolution (L m) υ).population i|) ≤
          (∏ r ∈ Finset.range (m + 1), q r) *
              (∑ j, |ρ.population j - σ.population j|) +
            finiteStochasticEvolutionNonautonomousWeightedPerturbationError q δ (m + 1)
      calc
        _ ≤ q m * (∑ j, |τ.population j - υ.population j|) + δ m := by
              exact le_trans htriangle (add_le_add hfirst hsecond)
        _ ≤ q m *
              ((∏ r ∈ Finset.range m, q r) *
                (∑ j, |ρ.population j - σ.population j|) +
                finiteStochasticEvolutionNonautonomousWeightedPerturbationError q δ m) +
              δ m := by
              exact add_le_add_right (mul_le_mul_of_nonneg_left ih (hq_nonneg m)) _
        _ = _ := hscaled


/-- Uniform finite-horizon perturbation estimate obtained from the
contraction-damped error bound. If every reference step contracts
with a factor in [0,1] and every kernel discrepancy is bounded by
the same ε, then the accumulated perturbation is at most m ε.

**Assumptions:** a fixed finite state space; two sequences of finite
nonnegative column-stochastic kernels K and L; stepwise pairwise L¹
contraction estimates for K with coefficients q r in [0,1]; and a
uniform nonnegative columnwise L¹ discrepancy bound ε for K r and
L r at every time. No minorization, invariant state, reversibility,
irreducibility, or time-homogeneity is assumed. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_uniform_contraction_perturbation_bound
    {n : ℕ} (K L : ℕ → FiniteStochasticKernel n)
    (q : ℕ → ℝ) (ε : ℝ)
    (hq_nonneg : ∀ r, 0 ≤ q r)
    (hq_le_one : ∀ r, q r ≤ 1)
    (hε : 0 ≤ ε)
    (hcontract : ∀ r (ρ σ : FiniteProbabilityState n),
      (∑ i, |(finiteStochasticEvolution (K r) ρ).population i -
          (finiteStochasticEvolution (K r) σ).population i|) ≤
        q r * (∑ j, |ρ.population j - σ.population j|))
    (hcolumn : ∀ r j,
      (∑ i, |(K r).weight i j - (L r).weight i j|) ≤ ε)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate L m σ).population i|) ≤
      (∏ r ∈ Finset.range m, q r) *
          (∑ j, |ρ.population j - σ.population j|) + (m : ℝ) * ε := by
  have herror_nonneg (k : ℕ) :
      0 ≤ finiteStochasticEvolutionNonautonomousWeightedPerturbationError
        q (fun _ => ε) k := by
    induction k with
    | zero =>
        simp [finiteStochasticEvolutionNonautonomousWeightedPerturbationError]
    | succ k ih =>
        simp [finiteStochasticEvolutionNonautonomousWeightedPerturbationError]
        exact add_nonneg (mul_nonneg (hq_nonneg k) ih) hε
  have herror_bound (k : ℕ) :
      finiteStochasticEvolutionNonautonomousWeightedPerturbationError
        q (fun _ => ε) k ≤ (k : ℝ) * ε := by
    induction k with
    | zero =>
        simp [finiteStochasticEvolutionNonautonomousWeightedPerturbationError]
    | succ k ih =>
        change q k *
            finiteStochasticEvolutionNonautonomousWeightedPerturbationError
              q (fun _ => ε) k + ε ≤
          ((k + 1 : ℕ) : ℝ) * ε
        have hmul :
            q k *
                finiteStochasticEvolutionNonautonomousWeightedPerturbationError
                  q (fun _ => ε) k ≤
              1 * ((k : ℝ) * ε) :=
          mul_le_mul (hq_le_one k) ih (herror_nonneg k) (by norm_num)
        calc
          _ ≤ 1 * ((k : ℝ) * ε) + ε :=
            add_le_add_right hmul ε
          _ = ((k + 1 : ℕ) : ℝ) * ε := by
            push_cast
            ring
  have hmain :=
    finiteStochasticEvolutionNonautonomousIterate_l1_contraction_damped_perturbation_bound
      K L q (fun _ => ε) hq_nonneg hq_le_one
      (fun _ => hε) hcontract hcolumn ρ σ m
  exact le_trans hmain (add_le_add_left (herror_bound m) _)


/-- Exact composition law for the contraction-damped accumulated
perturbation error. Splitting a horizon after m steps separates the
errors accumulated in the first segment from those in the shifted
second segment; the first-segment error is multiplied by every
contraction factor in the second segment.

**Assumptions:** arbitrary real-valued contraction and error sequences
on the natural numbers, and two finite horizons. The identity is
algebraic and requires no sign or stochasticity assumptions. -/
theorem finiteStochasticEvolutionNonautonomousWeightedPerturbationError_split
    (q δ : ℕ → ℝ) (m l : ℕ) :
    finiteStochasticEvolutionNonautonomousWeightedPerturbationError
        q δ (m + l) =
      (∏ r ∈ Finset.range l, q (m + r)) *
          finiteStochasticEvolutionNonautonomousWeightedPerturbationError q δ m +
        finiteStochasticEvolutionNonautonomousWeightedPerturbationError
          (fun r => q (m + r)) (fun r => δ (m + r)) l := by
  induction l with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousWeightedPerturbationError]
  | succ l ih =>
      rw [Nat.add_succ]
      change
        q (m + l) *
            finiteStochasticEvolutionNonautonomousWeightedPerturbationError
              q δ (m + l) + δ (m + l) = _
      rw [ih]
      simp only [finiteStochasticEvolutionNonautonomousWeightedPerturbationError,
        Finset.prod_range_succ]
      ring


/-- The contraction-damped accumulated perturbation error is bounded
by the unweighted sum of the stepwise error bounds whenever every
contraction factor lies in [0,1]. This gives a variable-error
finite-horizon estimate, without requiring a uniform per-step bound.

**Assumptions:** arbitrary real sequences q and δ on ℕ, with
0 ≤ q r ≤ 1 and 0 ≤ δ r for every r, and a finite horizon m.
-/
theorem finiteStochasticEvolutionNonautonomousWeightedPerturbationError_le_sum
    (q δ : ℕ → ℝ)
    (hq_nonneg : ∀ r, 0 ≤ q r)
    (hq_le_one : ∀ r, q r ≤ 1)
    (hδ : ∀ r, 0 ≤ δ r)
    (m : ℕ) :
    finiteStochasticEvolutionNonautonomousWeightedPerturbationError
        q δ m ≤ ∑ r ∈ Finset.range m, δ r := by
  have herror_nonneg (k : ℕ) :
      0 ≤ finiteStochasticEvolutionNonautonomousWeightedPerturbationError
        q δ k := by
    induction k with
    | zero =>
        simp [finiteStochasticEvolutionNonautonomousWeightedPerturbationError]
    | succ k ih =>
        simp [finiteStochasticEvolutionNonautonomousWeightedPerturbationError]
        exact add_nonneg (mul_nonneg (hq_nonneg k) ih) (hδ k)
  induction m with
  | zero =>
      simp [finiteStochasticEvolutionNonautonomousWeightedPerturbationError]
  | succ k ih =>
      rw [Finset.sum_range_succ]
      show
        q k * finiteStochasticEvolutionNonautonomousWeightedPerturbationError
            q δ k + δ k ≤
          (∑ r ∈ Finset.range k, δ r) + δ k
      have hmul :
          q k * finiteStochasticEvolutionNonautonomousWeightedPerturbationError
              q δ k ≤
            finiteStochasticEvolutionNonautonomousWeightedPerturbationError
              q δ k := by
        calc
          _ ≤ 1 * finiteStochasticEvolutionNonautonomousWeightedPerturbationError
                q δ k :=
            mul_le_mul_of_nonneg_right (hq_le_one k) (herror_nonneg k)
          _ = _ := one_mul _
      calc
        _ ≤ finiteStochasticEvolutionNonautonomousWeightedPerturbationError
              q δ k + δ k :=
          add_le_add_right hmul _
        _ ≤ _ := add_le_add_right ih _


/-- Finite-horizon L¹ stability for nonautonomous stochastic evolutions
with time-dependent contraction factors and time-dependent kernel
perturbation bounds. The initial discrepancy is damped by the product
of the reference contractions, and each step contributes at most its
own columnwise kernel discrepancy bound.

**Assumptions:** a fixed finite state space; two sequences of finite
nonnegative column-stochastic kernels K and L; coefficients q r in
[0,1]; for every r, a pairwise L¹ contraction estimate with coefficient
q r for K r on all finite probability states; nonnegative per-step
bounds δ r on the columnwise L¹ discrepancy between K r and L r;
arbitrary initial finite probability states; and a finite horizon.
No uniform perturbation bound, minorization, invariant state,
reversibility, or time-homogeneity is assumed. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_variable_contraction_perturbation_bound
    {n : ℕ} (K L : ℕ → FiniteStochasticKernel n)
    (q δ : ℕ → ℝ)
    (hq_nonneg : ∀ r, 0 ≤ q r)
    (hq_le_one : ∀ r, q r ≤ 1)
    (hδ : ∀ r, 0 ≤ δ r)
    (hcontract : ∀ r (ρ σ : FiniteProbabilityState n),
      (∑ i, |(finiteStochasticEvolution (K r) ρ).population i -
          (finiteStochasticEvolution (K r) σ).population i|) ≤
        q r * (∑ j, |ρ.population j - σ.population j|))
    (hcolumn : ∀ r j,
      (∑ i, |(K r).weight i j - (L r).weight i j|) ≤ δ r)
    (ρ σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m ρ).population i -
        (finiteStochasticEvolutionNonautonomousIterate L m σ).population i|) ≤
      (∏ r ∈ Finset.range m, q r) *
          (∑ j, |ρ.population j - σ.population j|) +
        ∑ r ∈ Finset.range m, δ r := by
  have hmain :=
    finiteStochasticEvolutionNonautonomousIterate_l1_contraction_damped_perturbation_bound
      K L q δ hq_nonneg hq_le_one hδ hcontract hcolumn ρ σ m
  have hsum :=
    finiteStochasticEvolutionNonautonomousWeightedPerturbationError_le_sum
      q δ hq_nonneg hq_le_one hδ m
  exact le_trans hmain (add_le_add_left hsum _)


/-- The forward evolution over a concatenated nonautonomous horizon,
paired with a terminal observable, equals the pairing of the
intermediate-time state with the backward adjoint propagated only
through the shifted second segment. This is the segment-wise
forward/backward duality form of the finite-time composition law.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on one fixed finite state space; an arbitrary initial finite
probability state; an arbitrary real terminal observable; and two
finite natural-number time horizons. No invariant state,
reversibility, irreducibility, or time-homogeneity is assumed. -/
theorem finiteStochasticEvolutionNonautonomousIterate_split_adjoint_pairing
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (ρ : FiniteProbabilityState n) (f : Fin n → ℝ) (m l : ℕ) :
    (∑ i,
      (finiteStochasticEvolutionNonautonomousIterate K (m + l) ρ).population i *
        f i) =
      ∑ j,
        (finiteStochasticEvolutionNonautonomousIterate K m ρ).population j *
          finiteStochasticKernelNonautonomousBackwardAdjointIterate
            (fun r => K (m + r)) l f j := by
  rw [finiteStochasticEvolutionNonautonomousIterate_split]
  exact finiteStochasticKernelNonautonomous_forward_backward_adjoint_pairing
    (fun r => K (m + r))
    (finiteStochasticEvolutionNonautonomousIterate K m ρ) f l



/-- Geometric convergence to a common invariant probability state for
a nonautonomous finite stochastic evolution. Each time-dependent
kernel may have its own minorizing vector; the contraction factors
therefore vary with time, and their product controls convergence to
the common invariant state.

**Assumptions:** a fixed finite state space; a sequence of finite
nonnegative column-stochastic kernels; for every time r, a
nonnegative minorizing vector ν r dominated entrywise by every column
of K r, with total mass in (0, 1]; a common finite probability state
μ invariant under every K r; an arbitrary initial finite probability
state σ; and a finite horizon m. No time-homogeneity, reversibility,
or irreducibility is assumed. -/
theorem finiteStochasticEvolutionNonautonomousIterate_l1_geometric_convergence_to_common_invariant_of_time_dependent_common_minorization
    {n : ℕ} (K : ℕ → FiniteStochasticKernel n)
    (ν : ℕ → Fin n → ℝ)
    (hνnonneg : ∀ r i, 0 ≤ ν r i)
    (hminor : ∀ r i j, ν r i ≤ (K r).weight i j)
    (hνmass_pos : ∀ r, 0 < ∑ i, ν r i)
    (hνmass_le_one : ∀ r, ∑ i, ν r i ≤ 1)
    (μ : FiniteProbabilityState n)
    (hμ : ∀ r, finiteStochasticEvolution (K r) μ = μ)
    (σ : FiniteProbabilityState n) (m : ℕ) :
    (∑ i, |(finiteStochasticEvolutionNonautonomousIterate K m σ).population i -
        μ.population i|) ≤
      (∏ r ∈ Finset.range m, (1 - ∑ i, ν r i)) *
        (∑ j, |σ.population j - μ.population j|) := by
  have hfixed : ∀ k,
      finiteStochasticEvolutionNonautonomousIterate K k μ = μ := by
    intro k
    induction k with
    | zero =>
        rfl
    | succ k ih =>
        change finiteStochasticEvolution (K k)
          (finiteStochasticEvolutionNonautonomousIterate K k μ) = μ
        rw [ih, hμ k]
  have hmix :=
    finiteStochasticEvolutionNonautonomousIterate_l1_pairwise_geometric_contraction_of_time_dependent_common_minorization
      K ν hνnonneg hminor hνmass_pos hνmass_le_one σ μ m
  rw [hfixed m] at hmix
  exact hmix

end CRPCRD.Omnidirectional
