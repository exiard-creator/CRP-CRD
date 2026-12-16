import Mathlib
import CRPCRD.FiniteDensityReadout

/-!
# Finite diagonal effects and POVMs

A two-level diagonal specialization of Theorem 8.17 and Corollary
8.18 in "Complementary Relational Dynamics and Three-Dimensional
Closure".

A diagonal effect assigns a probability to a finite Hermitian
density state through its two populations. The module proves the
probability bounds, uniqueness of the diagonal effect from its
readout on all density states, normalization of a finite family of
diagonal effects, and coarse-grained event linearity and additivity
over disjoint outcome classes. General non-diagonal effects and
arbitrary finite-dimensional POVMs are not covered.
-/

namespace CRPCRD

open CRPCRD.Omnidirectional

noncomputable section

/-- A diagonal two-level effect with eigenvalues in [0,1]. -/
@[ext]
structure FiniteDiagonalEffect2 where
  e0 : ℝ
  e1 : ℝ
  e0_nonneg : 0 ≤ e0
  e1_nonneg : 0 ≤ e1
  e0_le_one : e0 ≤ 1
  e1_le_one : e1 ≤ 1

/-- Probability readout of a diagonal effect on a two-level density state. -/
def finiteDiagonalEffectProbability
    (E : FiniteDiagonalEffect2) (ρ : FiniteHermitianDensity2) : ℝ :=
  ρ.a * E.e0 + ρ.d * E.e1

/-- Every diagonal effect gives a probability in [0,1]. -/
theorem finiteDiagonalEffectProbability_mem_Icc
    (E : FiniteDiagonalEffect2) (ρ : FiniteHermitianDensity2) :
    finiteDiagonalEffectProbability E ρ ∈ Set.Icc (0 : ℝ) 1 := by
  have ha := finiteHermitianDensity_a_nonneg ρ
  have hd := finiteHermitianDensity_d_nonneg ρ
  constructor
  · exact add_nonneg (mul_nonneg ha E.e0_nonneg)
      (mul_nonneg hd E.e1_nonneg)
  · calc
      finiteDiagonalEffectProbability E ρ ≤
          ρ.a * 1 + ρ.d * 1 := by
        unfold finiteDiagonalEffectProbability
        exact add_le_add
          (mul_le_mul_of_nonneg_left E.e0_le_one ha)
          (mul_le_mul_of_nonneg_left E.e1_le_one hd)
      _ = 1 := by simpa only [mul_one] using ρ.trace_one

/-- The first computational-basis pure state. -/
def finiteDiagonalBasisState0 : FiniteHermitianDensity2 where
  a := 1
  d := 0
  re := 0
  im := 0
  trace_one := by norm_num
  positive := by norm_num

/-- The second computational-basis pure state. -/
def finiteDiagonalBasisState1 : FiniteHermitianDensity2 where
  a := 0
  d := 1
  re := 0
  im := 0
  trace_one := by norm_num
  positive := by norm_num

/-- The first basis-state readout returns the first effect eigenvalue. -/
theorem finiteDiagonalEffectProbability_basis0
    (E : FiniteDiagonalEffect2) :
    finiteDiagonalEffectProbability E finiteDiagonalBasisState0 = E.e0 := by
  simp [finiteDiagonalEffectProbability, finiteDiagonalBasisState0]

/-- The second basis-state readout returns the second effect eigenvalue. -/
theorem finiteDiagonalEffectProbability_basis1
    (E : FiniteDiagonalEffect2) :
    finiteDiagonalEffectProbability E finiteDiagonalBasisState1 = E.e1 := by
  simp [finiteDiagonalEffectProbability, finiteDiagonalBasisState1]

/-- Within the diagonal class, the probability readout uniquely
determines the effect. -/
theorem finiteDiagonalEffectProbability_unique
    (E F : FiniteDiagonalEffect2)
    (h : ∀ ρ, finiteDiagonalEffectProbability E ρ =
      finiteDiagonalEffectProbability F ρ) :
    E = F := by
  have h0 := h finiteDiagonalBasisState0
  have h1 := h finiteDiagonalBasisState1
  apply FiniteDiagonalEffect2.ext
  · exact (finiteDiagonalEffectProbability_basis0 E).symm.trans
      (h0.trans (finiteDiagonalEffectProbability_basis0 F))
  · exact (finiteDiagonalEffectProbability_basis1 E).symm.trans
      (h1.trans (finiteDiagonalEffectProbability_basis1 F))

/-- A finite family of diagonal effects normalized on both basis
populations. -/
structure FiniteDiagonalPOVM2 (N : ℕ) where
  effects : Fin N → FiniteDiagonalEffect2
  sum_e0 : ∑ k, (effects k).e0 = 1
  sum_e1 : ∑ k, (effects k).e1 = 1

/-- The outcome probability of a finite diagonal POVM. -/
def finiteDiagonalPOVMProbability
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (k : Fin N) (ρ : FiniteHermitianDensity2) : ℝ :=
  finiteDiagonalEffectProbability (M.effects k) ρ

/-- The outcome probabilities of a normalized finite diagonal POVM
sum to one on every two-level density state. -/
theorem finiteDiagonalPOVMProbability_sum
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (ρ : FiniteHermitianDensity2) :
    ∑ k, finiteDiagonalPOVMProbability M k ρ = 1 := by
  unfold finiteDiagonalPOVMProbability finiteDiagonalEffectProbability
  calc
    (∑ k, (ρ.a * (M.effects k).e0 + ρ.d * (M.effects k).e1)) =
        ρ.a * (∑ k, (M.effects k).e0) +
          ρ.d * (∑ k, (M.effects k).e1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 := by
      rw [M.sum_e0, M.sum_e1]
      simpa only [mul_one] using ρ.trace_one

/-- Every normalized diagonal POVM outcome is a valid probability. -/
theorem finiteDiagonalPOVMProbability_mem_Icc
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (k : Fin N) (ρ : FiniteHermitianDensity2) :
    finiteDiagonalPOVMProbability M k ρ ∈ Set.Icc (0 : ℝ) 1 :=
  finiteDiagonalEffectProbability_mem_Icc (M.effects k) ρ


/-- Squared norm of a complex scalar in real coordinates. -/
def finiteComplexNormSq (z : ℂ) : ℝ :=
  z.re ^ 2 + z.im ^ 2

/-- Squared norm of a two-component complex spinor. -/
def finiteSpinorNormSq (ψ : ℂ × ℂ) : ℝ :=
  finiteComplexNormSq ψ.1 + finiteComplexNormSq ψ.2

/-- Multiplication by the square root of a nonnegative real scales
complex squared norm by that real. -/
theorem finiteComplexNormSq_real_sqrt_mul
    (x : ℝ) (hx : 0 ≤ x) (z : ℂ) :
    finiteComplexNormSq ((Real.sqrt x : ℂ) * z) =
      x * finiteComplexNormSq z := by
  simp only [finiteComplexNormSq, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, mul_pow, Real.sq_sqrt hx]
  ring

/--
Finite diagonal Naimark lift. Each outcome receives an orthogonal
ancilla label and the corresponding square-root effect amplitude.
-/
def finiteDiagonalNaimarkLift
    {N : ℕ} (M : FiniteDiagonalPOVM2 N) (ψ : ℂ × ℂ) :
    Fin N → ℂ × ℂ :=
  fun k =>
    ((Real.sqrt (M.effects k).e0 : ℂ) * ψ.1,
      (Real.sqrt (M.effects k).e1 : ℂ) * ψ.2)

/-- Probability weight in the ancilla sector labelled by outcome k. -/
def finiteDiagonalNaimarkOutcomeWeight
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (ψ : ℂ × ℂ) (k : Fin N) : ℝ :=
  finiteComplexNormSq (finiteDiagonalNaimarkLift M ψ k).1 +
    finiteComplexNormSq (finiteDiagonalNaimarkLift M ψ k).2

/-- The Naimark pointer-sector weight is exactly the diagonal-effect
Born weight for the input spinor. -/
theorem finiteDiagonalNaimarkOutcomeWeight_eq
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (ψ : ℂ × ℂ) (k : Fin N) :
    finiteDiagonalNaimarkOutcomeWeight M ψ k =
      (M.effects k).e0 * finiteComplexNormSq ψ.1 +
        (M.effects k).e1 * finiteComplexNormSq ψ.2 := by
  unfold finiteDiagonalNaimarkOutcomeWeight finiteDiagonalNaimarkLift
  rw [finiteComplexNormSq_real_sqrt_mul _ (M.effects k).e0_nonneg,
    finiteComplexNormSq_real_sqrt_mul _ (M.effects k).e1_nonneg]

/-- The finite diagonal Naimark lift preserves the total spinor
squared norm; equivalently, the lifted map is an isometry. -/
theorem finiteDiagonalNaimarkLift_isometry
    {N : ℕ} (M : FiniteDiagonalPOVM2 N) (ψ : ℂ × ℂ) :
    ∑ k, finiteDiagonalNaimarkOutcomeWeight M ψ k =
      finiteSpinorNormSq ψ := by
  calc
    (∑ k, finiteDiagonalNaimarkOutcomeWeight M ψ k) =
        ∑ k, ((M.effects k).e0 * finiteComplexNormSq ψ.1 +
          (M.effects k).e1 * finiteComplexNormSq ψ.2) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact finiteDiagonalNaimarkOutcomeWeight_eq M ψ k
    _ = (∑ k, (M.effects k).e0) * finiteComplexNormSq ψ.1 +
          (∑ k, (M.effects k).e1) * finiteComplexNormSq ψ.2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = finiteSpinorNormSq ψ := by
          rw [M.sum_e0, M.sum_e1]
          simp [finiteSpinorNormSq]


/--
Probability assigned to a coarse-grained event consisting of a
finite subset of POVM outcomes.
-/
def finiteDiagonalPOVMEventProbability
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (S : Finset (Fin N)) (ρ : FiniteHermitianDensity2) : ℝ :=
  ∑ k in S, finiteDiagonalPOVMProbability M k ρ

/--
Coarse-grained outcome probability is the same linear readout with
the effect populations summed over the selected outcomes.
-/
theorem finiteDiagonalPOVMEventProbability_eq
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (S : Finset (Fin N)) (ρ : FiniteHermitianDensity2) :
    finiteDiagonalPOVMEventProbability M S ρ =
      ρ.a * (∑ k in S, (M.effects k).e0) +
        ρ.d * (∑ k in S, (M.effects k).e1) := by
  unfold finiteDiagonalPOVMEventProbability
    finiteDiagonalPOVMProbability finiteDiagonalEffectProbability
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/--
Coarse graining over two disjoint sets is additive: merging
disjoint outcome classes does not change their total probability.
-/
theorem finiteDiagonalPOVMEventProbability_union
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (S T : Finset (Fin N)) (hdisj : Disjoint S T)
    (ρ : FiniteHermitianDensity2) :
    finiteDiagonalPOVMEventProbability M (S ∪ T) ρ =
      finiteDiagonalPOVMEventProbability M S ρ +
        finiteDiagonalPOVMEventProbability M T ρ := by
  simp [finiteDiagonalPOVMEventProbability, Finset.sum_union, hdisj]


/-- The event containing every outcome has probability one. -/
theorem finiteDiagonalPOVMEventProbability_univ
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (ρ : FiniteHermitianDensity2) :
    finiteDiagonalPOVMEventProbability M Finset.univ ρ = 1 := by
  simpa [finiteDiagonalPOVMEventProbability,
    finiteDiagonalPOVMProbability] using
      finiteDiagonalPOVMProbability_sum M ρ

/--
An event and its complement have probabilities summing to one.
This is the finite coarse-grained form of outcome normalization.
-/
theorem finiteDiagonalPOVMEventProbability_compl
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (S : Finset (Fin N)) (ρ : FiniteHermitianDensity2) :
    finiteDiagonalPOVMEventProbability M S ρ +
      finiteDiagonalPOVMEventProbability M Sᶜ ρ = 1 := by
  have hdisj : Disjoint S Sᶜ := by
    simp [Finset.disjoint_left]
  have hunion : S ∪ Sᶜ = (Finset.univ : Finset (Fin N)) := by
    ext x
    simp
  have htotal :=
    finiteDiagonalPOVMEventProbability_union M S Sᶜ hdisj ρ
  rw [hunion, finiteDiagonalPOVMEventProbability_univ] at htotal
  linarith


/-! ## Conditional post-measurement states (finite diagonal instrument) -/

/--
The normalized conditional state after a scalar readout in the
specified diagonal basis. The vanishing off-diagonal components
represent information loss induced by this basis-specific readout,
rather than a general Lüders state-update rule.
The state is defined only when the outcome probability is strictly
positive. The outcome probability and the readout-conditioned state
are separate mathematical objects.
-/
def finiteDiagonalConditionalPostState
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (k : Fin N) (ρ : FiniteHermitianDensity2)
    (hp : 0 < finiteDiagonalPOVMProbability M k ρ) :
    FiniteHermitianDensity2 where
  a := ρ.a * (M.effects k).e0 /
    finiteDiagonalPOVMProbability M k ρ
  d := ρ.d * (M.effects k).e1 /
    finiteDiagonalPOVMProbability M k ρ
  re := 0
  im := 0
  trace_one := by
    unfold finiteDiagonalPOVMProbability finiteDiagonalEffectProbability at hp ⊢
    field_simp [ne_of_gt hp]
  positive := by
    have haρ := finiteHermitianDensity_a_nonneg ρ
    have hdρ := finiteHermitianDensity_d_nonneg ρ
    have he0 := (M.effects k).e0_nonneg
    have he1 := (M.effects k).e1_nonneg
    have hden : 0 < finiteDiagonalPOVMProbability M k ρ := hp
    have ha : 0 ≤
        ρ.a * (M.effects k).e0 /
          finiteDiagonalPOVMProbability M k ρ :=
      div_nonneg (mul_nonneg haρ he0) (le_of_lt hden)
    have hd : 0 ≤
        ρ.d * (M.effects k).e1 /
          finiteDiagonalPOVMProbability M k ρ :=
      div_nonneg (mul_nonneg hdρ he1) (le_of_lt hden)
    change (0 : ℝ) ^ 2 + 0 ^ 2 ≤
      (ρ.a * (M.effects k).e0 /
        finiteDiagonalPOVMProbability M k ρ) *
      (ρ.d * (M.effects k).e1 /
        finiteDiagonalPOVMProbability M k ρ)
    simpa using mul_nonneg ha hd

/-- The first conditional population is the normalized selected
first-branch contribution. -/
theorem finiteDiagonalConditionalPostState_a
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (k : Fin N) (ρ : FiniteHermitianDensity2)
    (hp : 0 < finiteDiagonalPOVMProbability M k ρ) :
    (finiteDiagonalConditionalPostState M k ρ hp).a =
      ρ.a * (M.effects k).e0 /
        finiteDiagonalPOVMProbability M k ρ := rfl

/-- The second conditional population is the normalized selected
second-branch contribution. -/
theorem finiteDiagonalConditionalPostState_d
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (k : Fin N) (ρ : FiniteHermitianDensity2)
    (hp : 0 < finiteDiagonalPOVMProbability M k ρ) :
    (finiteDiagonalConditionalPostState M k ρ hp).d =
      ρ.d * (M.effects k).e1 /
        finiteDiagonalPOVMProbability M k ρ := rfl

/--
The conditional state is trace one, while the probability of obtaining
the conditioning outcome remains the separate scalar readout.
-/
theorem finiteDiagonalConditionalPostState_trace_one
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (k : Fin N) (ρ : FiniteHermitianDensity2)
    (hp : 0 < finiteDiagonalPOVMProbability M k ρ) :
    (finiteDiagonalConditionalPostState M k ρ hp).a +
      (finiteDiagonalConditionalPostState M k ρ hp).d = 1 :=
  (finiteDiagonalConditionalPostState M k ρ hp).trace_one


/-- Multiplying the conditional first population by the outcome
probability recovers the unnormalized selective first population. -/
theorem finiteDiagonalConditionalPostState_scaled_a
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (k : Fin N) (ρ : FiniteHermitianDensity2)
    (hp : 0 < finiteDiagonalPOVMProbability M k ρ) :
    finiteDiagonalPOVMProbability M k ρ *
      (finiteDiagonalConditionalPostState M k ρ hp).a =
      ρ.a * (M.effects k).e0 := by
  rw [finiteDiagonalConditionalPostState_a]
  field_simp [ne_of_gt hp]

/-- Multiplying the conditional second population by the outcome
probability recovers the unnormalized selective second population. -/
theorem finiteDiagonalConditionalPostState_scaled_d
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (k : Fin N) (ρ : FiniteHermitianDensity2)
    (hp : 0 < finiteDiagonalPOVMProbability M k ρ) :
    finiteDiagonalPOVMProbability M k ρ *
      (finiteDiagonalConditionalPostState M k ρ hp).d =
      ρ.d * (M.effects k).e1 := by
  rw [finiteDiagonalConditionalPostState_d]
  field_simp [ne_of_gt hp]



/--
If every outcome has positive probability, the probability-weighted
conditional first populations sum back to the input first population.
This is the nonselective reconstruction identity for the diagonal
instrument.
-/
theorem finiteDiagonalConditionalPostState_weighted_sum_a
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (ρ : FiniteHermitianDensity2)
    (hpos : ∀ k, 0 < finiteDiagonalPOVMProbability M k ρ) :
    ∑ k, finiteDiagonalPOVMProbability M k ρ *
      (finiteDiagonalConditionalPostState M k ρ (hpos k)).a = ρ.a := by
  calc
    (∑ k, finiteDiagonalPOVMProbability M k ρ *
        (finiteDiagonalConditionalPostState M k ρ (hpos k)).a) =
        ∑ k, ρ.a * (M.effects k).e0 := by
          apply Finset.sum_congr rfl
          intro k hk
          exact finiteDiagonalConditionalPostState_scaled_a M k ρ (hpos k)
    _ = ρ.a := by
      rw [← Finset.mul_sum, M.sum_e0]
      ring

/--
If every outcome has positive probability, the probability-weighted
conditional second populations sum back to the input second population.
-/
theorem finiteDiagonalConditionalPostState_weighted_sum_d
    {N : ℕ} (M : FiniteDiagonalPOVM2 N)
    (ρ : FiniteHermitianDensity2)
    (hpos : ∀ k, 0 < finiteDiagonalPOVMProbability M k ρ) :
    ∑ k, finiteDiagonalPOVMProbability M k ρ *
      (finiteDiagonalConditionalPostState M k ρ (hpos k)).d = ρ.d := by
  calc
    (∑ k, finiteDiagonalPOVMProbability M k ρ *
        (finiteDiagonalConditionalPostState M k ρ (hpos k)).d) =
        ∑ k, ρ.d * (M.effects k).e1 := by
          apply Finset.sum_congr rfl
          intro k hk
          exact finiteDiagonalConditionalPostState_scaled_d M k ρ (hpos k)
    _ = ρ.d := by
      rw [← Finset.mul_sum, M.sum_e1]
      ring


end

end CRPCRD
