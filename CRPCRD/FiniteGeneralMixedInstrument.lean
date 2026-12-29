import Mathlib
import CRPCRD.FiniteGeneralQuantumMeasurement
import CRPCRD.FiniteAffineQuantumReadout

/-!
# General finite-dimensional mixed-state measurement instruments

This module formalizes the finite-dimensional mixed-state extension
of Section 8, Theorem 8.19 and Proposition 8.20. For the square-root
Kraus family of a finite POVM it defines the selective map
ρ ↦ Kₖ ρ Kₖ†, proves positivity, identifies its trace with the
outcome probability, constructs the normalized conditional density
matrix for positive-probability outcomes, and proves trace preservation
of the nonselective sum.

The module is finite-dimensional and uses matrix trace only. It does
not assert an infinite-dimensional trace-class or measure-theoretic
extension. The declarations present before the latest probability-upper-bound
addition were verified by Muse at commit `1328280`.
-/ 

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The selective, unnormalized mixed-state output for outcome k. -/
def finiteGeneralSelectiveMatrix
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) : Matrix ι ι ℂ :=
  finiteGeneralPOVMKraus M k * ρ.matrix *
    (finiteGeneralPOVMKraus M k)ᴴ

/-- Selective Kraus update preserves positive semidefiniteness. -/
theorem finiteGeneralSelectiveMatrix_posSemidef
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.PosSemidef (finiteGeneralSelectiveMatrix M k ρ) :=
  ρ.positive.mul_mul_conjTranspose_same
    (finiteGeneralPOVMKraus M k)

/-- A self-adjoint idempotent Kraus operator gives an idempotent
selective update: once the projected branch has been selected, applying
the same projective selective operation again leaves its unnormalized
output unchanged. This is the finite matrix repeatability identity. -/
theorem finiteGeneralSelectiveMatrix_projector_repeatability
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι)
    (hK : finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus M k =
          finiteGeneralPOVMKraus M k)
    (hKstar :
      (finiteGeneralPOVMKraus M k)ᴴ = finiteGeneralPOVMKraus M k) :
    finiteGeneralPOVMKraus M k *
        finiteGeneralSelectiveMatrix M k ρ *
          (finiteGeneralPOVMKraus M k)ᴴ =
      finiteGeneralSelectiveMatrix M k ρ := by
  change
    finiteGeneralPOVMKraus M k *
        (finiteGeneralPOVMKraus M k * ρ.matrix *
          (finiteGeneralPOVMKraus M k)ᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ =
      finiteGeneralPOVMKraus M k * ρ.matrix *
        (finiteGeneralPOVMKraus M k)ᴴ
  rw [hKstar]
  calc
    finiteGeneralPOVMKraus M k *
        (finiteGeneralPOVMKraus M k * ρ.matrix *
          finiteGeneralPOVMKraus M k) *
        finiteGeneralPOVMKraus M k =
      (finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus M k) * ρ.matrix *
        (finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus M k) := by
            simp only [Matrix.mul_assoc]
    _ = finiteGeneralPOVMKraus M k * ρ.matrix *
        finiteGeneralPOVMKraus M k := by rw [hK]

/-- Trace of a positive-semidefinite matrix is real. -/
theorem finiteGeneralTrace_im_eq_zero
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A) :
    (Matrix.trace A).im = 0 := by
  have htrace := Matrix.trace_conjTranspose A
  rw [hA.isHermitian.eq] at htrace
  exact Complex.conj_eq_iff_im.mp htrace.symm

/-- Trace of a positive-semidefinite matrix is nonnegative. -/
theorem finiteGeneralTrace_re_nonneg
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A) :
    0 ≤ (Matrix.trace A).re := by
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i hi
  have h := hA.re_dotProduct_nonneg (Pi.single i 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- The scalar probability of outcome k on a mixed density matrix. -/
def finiteGeneralMixedOutcomeProbability
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) : ℝ :=
  (Matrix.trace (finiteGeneralSelectiveMatrix M k ρ)).re

/-- The mixed-state outcome probability is nonnegative. -/
theorem finiteGeneralMixedOutcomeProbability_nonneg
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    0 ≤ finiteGeneralMixedOutcomeProbability M k ρ :=
  finiteGeneralTrace_re_nonneg _ (finiteGeneralSelectiveMatrix_posSemidef M k ρ)

/-- The trace of the selective output is the real probability,
embedded into ℂ. -/
theorem finiteGeneralSelectiveMatrix_trace
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralSelectiveMatrix M k ρ) =
      (finiteGeneralMixedOutcomeProbability M k ρ : ℂ) := by
  apply Complex.ext
  · rfl
  · exact finiteGeneralTrace_im_eq_zero _
      (finiteGeneralSelectiveMatrix_posSemidef M k ρ)

/-- The selective trace equals Tr(ρ Eₖ), the general mixed-state
Born rule for the corresponding POVM effect. -/
theorem finiteGeneralSelectiveMatrix_trace_eq_effect
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralSelectiveMatrix M k ρ) =
      Matrix.trace (ρ.matrix * M.effects k) := by
  unfold finiteGeneralSelectiveMatrix
  calc
    Matrix.trace
        (finiteGeneralPOVMKraus M k * ρ.matrix *
          (finiteGeneralPOVMKraus M k)ᴴ) =
      Matrix.trace
        (ρ.matrix *
          ((finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
          rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    _ = Matrix.trace (ρ.matrix * M.effects k) := by
          simp only [finiteGeneralPOVMKraus]
          rw [(M.effects_positive k).posSemidef_sqrt.isHermitian.eq,
            (M.effects_positive k).sqrt_mul_self]


/-- The scalar mixed-state outcome probability is exactly the real
part of the general Born trace Tr(ρEₖ). -/
theorem finiteGeneralMixedOutcomeProbability_eq_effectTrace
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    finiteGeneralMixedOutcomeProbability M k ρ =
      (Matrix.trace (ρ.matrix * M.effects k)).re := by
  unfold finiteGeneralMixedOutcomeProbability
  rw [← finiteGeneralSelectiveMatrix_trace_eq_effect]

/-- The nonselective mixed-state output, summing all outcomes. -/
def finiteGeneralNonselectiveMatrix
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) : Matrix ι ι ℂ :=
  ∑ k, finiteGeneralSelectiveMatrix M k ρ

/-- The nonselective map preserves positive semidefiniteness. -/
theorem finiteGeneralNonselectiveMatrix_posSemidef
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.PosSemidef (finiteGeneralNonselectiveMatrix M ρ) := by
  classical
  unfold finiteGeneralNonselectiveMatrix
  have hsum : ∀ s : Finset κ,
      Matrix.PosSemidef (∑ k in s, finiteGeneralSelectiveMatrix M k ρ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (finiteGeneralSelectiveMatrix_posSemidef M a ρ).add ih
  exact hsum Finset.univ

/-- The trace of the nonselective output equals the input trace:
the Kraus completeness relation gives trace preservation. -/
theorem finiteGeneralNonselectiveMatrix_trace
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralNonselectiveMatrix M ρ) =
      Matrix.trace ρ.matrix := by
  unfold finiteGeneralNonselectiveMatrix
  rw [Matrix.trace_sum]
  calc
    (∑ k, Matrix.trace
        (finiteGeneralPOVMKraus M k * ρ.matrix *
          (finiteGeneralPOVMKraus M k)ᴴ)) =
      ∑ k, Matrix.trace
        (ρ.matrix *
          ((finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    _ = Matrix.trace
        (ρ.matrix *
          (∑ k, (finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace ρ.matrix := by
          rw [finiteGeneralPOVMKraus_completeness, mul_one]


/-- The probabilities of all outcomes of a finite POVM sum to one.
This is the finite Born-rule normalization identity for a mixed
density state. -/
theorem finiteGeneralMixedOutcomeProbability_sum_eq_one
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k, finiteGeneralMixedOutcomeProbability M k ρ) = 1 := by
  calc
    (∑ k, finiteGeneralMixedOutcomeProbability M k ρ) =
        (Matrix.trace (finiteGeneralNonselectiveMatrix M ρ)).re := by
          simp [finiteGeneralMixedOutcomeProbability,
            finiteGeneralNonselectiveMatrix, Matrix.trace_sum,
            Complex.re_sum]
    _ = (Matrix.trace ρ.matrix).re := by
          rw [finiteGeneralNonselectiveMatrix_trace]
    _ = 1 := by
          rw [ρ.trace_one]
          norm_num

/-- Every outcome of a finite POVM has probability at most one
on a finite mixed density state. Together with
`finiteGeneralMixedOutcomeProbability_nonneg`, this gives the
full probability interval for each outcome of a general finite
mixed-state measurement. -/
theorem finiteGeneralMixedOutcomeProbability_le_one
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι) :
    finiteGeneralMixedOutcomeProbability M k ρ ≤ 1 := by
  have hle :
      finiteGeneralMixedOutcomeProbability M k ρ ≤
        ∑ j, finiteGeneralMixedOutcomeProbability M j ρ := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun j => finiteGeneralMixedOutcomeProbability M j ρ)
      (fun j _ => finiteGeneralMixedOutcomeProbability_nonneg M j ρ)
      (Finset.mem_univ k)
  rw [finiteGeneralMixedOutcomeProbability_sum_eq_one] at hle
  exact hle


/-- The nonselective output of a density matrix is again a density
matrix; this is the trace-preserving instrument theorem. -/
def finiteGeneralNonselectiveDensity
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι) : FiniteGeneralDensityState ι where
  matrix := finiteGeneralNonselectiveMatrix M ρ
  positive := finiteGeneralNonselectiveMatrix_posSemidef M ρ
  trace_one := by
    rw [finiteGeneralNonselectiveMatrix_trace]
    exact ρ.trace_one

/-- A positive real scalar multiple preserves positive
semidefiniteness of a complex matrix. -/
theorem finitePosSemidef_ofReal_smul
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A)
    (r : ℝ) (hr : 0 ≤ r) :
    Matrix.PosSemidef ((r : ℂ) • A) := by
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [Matrix.smul_apply, Complex.conj_ofReal, hA.isHermitian.apply]
  · intro ψ
    simp only [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg (by exact_mod_cast hr) (hA.2 ψ)

/-! The standalone single-effect Lüders declarations below were included
in the successful Muse build at commit `1328280`. -/

/-- The unnormalized Lüders selective output for one arbitrary
positive-semidefinite effect. No POVM complement or other outcome is
assumed; positive semidefiniteness already supplies self-adjointness
of the effect and its square root. -/
def finiteGeneralLudersSelectiveMatrix
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (ρ : FiniteGeneralDensityState ι) : Matrix ι ι ℂ :=
  hE.sqrt * ρ.matrix * hE.sqrt

/-- The single-effect Lüders selective output is positive
semidefinite. -/
theorem finiteGeneralLudersSelectiveMatrix_posSemidef
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.PosSemidef (finiteGeneralLudersSelectiveMatrix E hE ρ) := by
  have h := ρ.positive.mul_mul_conjTranspose_same hE.sqrt
  have hs : hE.sqrtᴴ = hE.sqrt :=
    hE.posSemidef_sqrt.isHermitian.eq
  simpa [finiteGeneralLudersSelectiveMatrix, hs] using h

/-- The probability of the single-effect Lüders outcome is
Re Tr(Eρ), with no POVM normalization premise. -/
def finiteGeneralLudersOutcomeProbability
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (ρ : FiniteGeneralDensityState ι) : ℝ :=
  (Matrix.trace (E * ρ.matrix)).re

/-- The trace of the single-effect selective output is the
Born trace Tr(Eρ). -/
theorem finiteGeneralLudersSelectiveMatrix_trace
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralLudersSelectiveMatrix E hE ρ) =
      Matrix.trace (E * ρ.matrix) := by
  unfold finiteGeneralLudersSelectiveMatrix
  calc
    Matrix.trace (hE.sqrt * ρ.matrix * hE.sqrt) =
        Matrix.trace (ρ.matrix * (hE.sqrt * hE.sqrt)) := by
          rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    _ = Matrix.trace (ρ.matrix * E) := by
          rw [hE.sqrt_mul_self]
    _ = Matrix.trace (E * ρ.matrix) :=
          Matrix.trace_mul_comm _ _

/-- The single-effect Lüders outcome probability is nonnegative. -/
theorem finiteGeneralLudersOutcomeProbability_nonneg
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (ρ : FiniteGeneralDensityState ι) :
    0 ≤ finiteGeneralLudersOutcomeProbability E hE ρ := by
  unfold finiteGeneralLudersOutcomeProbability
  rw [← finiteGeneralLudersSelectiveMatrix_trace]
  exact finiteGeneralTrace_re_nonneg _
    (finiteGeneralLudersSelectiveMatrix_posSemidef E hE ρ)

/-! UNVERIFIED: the following probability upper-bound theorem was added
after the successful build at commit `1328280`; Muse validation is pending. -/

/-- A single finite Lüders effect bounded above by the identity
has outcome probability at most one. The two order bounds are stated
as positive semidefiniteness of E and I - E; the input is a normalized
finite density matrix. -/
theorem finiteGeneralLudersOutcomeProbability_le_one
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (hcomp : Matrix.PosSemidef (1 - E))
    (ρ : FiniteGeneralDensityState ι) :
    finiteGeneralLudersOutcomeProbability E hE ρ ≤ 1 := by
  have hcomp_nonneg :
      0 ≤ (Matrix.trace ((1 - E) * ρ.matrix)).re := by
    rw [← finiteGeneralLudersSelectiveMatrix_trace (E := 1 - E) hcomp ρ]
    exact finiteGeneralTrace_re_nonneg _
      (finiteGeneralLudersSelectiveMatrix_posSemidef (1 - E) hcomp ρ)
  have hsum_matrix :
      E * ρ.matrix + (1 - E) * ρ.matrix = ρ.matrix := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  have hsum :
      finiteGeneralLudersOutcomeProbability E hE ρ +
        (Matrix.trace ((1 - E) * ρ.matrix)).re = 1 := by
    unfold finiteGeneralLudersOutcomeProbability
    calc
      (Matrix.trace (E * ρ.matrix)).re +
          (Matrix.trace ((1 - E) * ρ.matrix)).re =
        (Matrix.trace
          (E * ρ.matrix + (1 - E) * ρ.matrix)).re := by
            rw [Matrix.trace_add, Complex.add_re]
      _ = (Matrix.trace ρ.matrix).re := by rw [hsum_matrix]
      _ = 1 := by rw [ρ.trace_one]; norm_num
  linarith

/-- The normalized conditional density matrix for one arbitrary
positive-semidefinite effect, defined when Re Tr(Eρ) is positive. -/
def finiteGeneralLudersConditionalDensity
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralLudersOutcomeProbability E hE ρ) :
    FiniteGeneralDensityState ι where
  matrix :=
    ((1 / finiteGeneralLudersOutcomeProbability E hE ρ : ℝ) : ℂ) •
      finiteGeneralLudersSelectiveMatrix E hE ρ
  positive := finitePosSemidef_ofReal_smul _
    (finiteGeneralLudersSelectiveMatrix_posSemidef E hE ρ) _ (by positivity)
  trace_one := by
    have htrace :
        Matrix.trace (finiteGeneralLudersSelectiveMatrix E hE ρ) =
          (finiteGeneralLudersOutcomeProbability E hE ρ : ℂ) := by
      apply Complex.ext
      · simp [finiteGeneralLudersOutcomeProbability,
          finiteGeneralLudersSelectiveMatrix_trace]
      · exact finiteGeneralTrace_im_eq_zero _
          (finiteGeneralLudersSelectiveMatrix_posSemidef E hE ρ)
    rw [Matrix.trace_smul, htrace]
    push_cast
    field_simp [ne_of_gt hp]

/-- The single-effect Lüders conditional state has trace one. -/
theorem finiteGeneralLudersConditionalDensity_trace_one
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralLudersOutcomeProbability E hE ρ) :
    Matrix.trace (finiteGeneralLudersConditionalDensity E hE ρ hp).matrix = 1 :=
  (finiteGeneralLudersConditionalDensity E hE ρ hp).trace_one

/-- Multiplying the normalized single-effect conditional state by
its outcome probability recovers the unnormalized Lüders output. -/
theorem finiteGeneralLudersConditionalDensity_scaled
    (E : Matrix ι ι ℂ) (hE : Matrix.PosSemidef E)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralLudersOutcomeProbability E hE ρ) :
    (finiteGeneralLudersOutcomeProbability E hE ρ : ℂ) •
      (finiteGeneralLudersConditionalDensity E hE ρ hp).matrix =
        finiteGeneralLudersSelectiveMatrix E hE ρ := by
  change
    (finiteGeneralLudersOutcomeProbability E hE ρ : ℂ) •
      (((1 / finiteGeneralLudersOutcomeProbability E hE ρ : ℝ) : ℂ) •
        finiteGeneralLudersSelectiveMatrix E hE ρ) =
      finiteGeneralLudersSelectiveMatrix E hE ρ
  rw [smul_smul]
  have hp0 : finiteGeneralLudersOutcomeProbability E hE ρ ≠ 0 :=
    ne_of_gt hp
  have hscalar :
      (finiteGeneralLudersOutcomeProbability E hE ρ : ℂ) *
        ((1 / finiteGeneralLudersOutcomeProbability E hE ρ : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hp0]
  rw [hscalar, one_smul]

/-- Normalized conditional mixed state for a strictly positive
outcome probability. -/
def finiteGeneralConditionalDensity
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability M k ρ) :
    FiniteGeneralDensityState ι where
  matrix :=
    ((1 / finiteGeneralMixedOutcomeProbability M k ρ : ℝ) : ℂ) •
      finiteGeneralSelectiveMatrix M k ρ
  positive := finitePosSemidef_ofReal_smul _ 
    (finiteGeneralSelectiveMatrix_posSemidef M k ρ) _ (by positivity)
  trace_one := by
    rw [Matrix.trace_smul, finiteGeneralSelectiveMatrix_trace]
    field_simp [hp.ne']

/-- The conditional mixed state has trace one, while its outcome
probability remains a separate scalar readout. -/
theorem finiteGeneralConditionalDensity_trace_one
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability M k ρ) :
    Matrix.trace (finiteGeneralConditionalDensity M k ρ hp).matrix = 1 :=
  (finiteGeneralConditionalDensity M k ρ hp).trace_one

/-- Multiplying the normalized conditional state of a finite-POVM
outcome by its Born probability recovers the unnormalized selective
Kraus output. This is the exact finite ensemble-weight reconstruction
identity for each strictly positive-probability branch.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects, encoded by `FiniteGeneralPOVM`;
a finite density input; and strict positivity of the selected outcome
probability. No invertibility or full-rank assumption on the effect
or input state is required.
-/
theorem finiteGeneralConditionalDensity_scaled
    (M : FiniteGeneralPOVM ι κ) (k : κ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability M k ρ) :
    (finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
      (finiteGeneralConditionalDensity M k ρ hp).matrix =
        finiteGeneralSelectiveMatrix M k ρ := by
  change
    (finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
      (((1 / finiteGeneralMixedOutcomeProbability M k ρ : ℝ) : ℂ) •
        finiteGeneralSelectiveMatrix M k ρ) =
      finiteGeneralSelectiveMatrix M k ρ
  rw [smul_smul]
  have hp0 : finiteGeneralMixedOutcomeProbability M k ρ ≠ 0 :=
    ne_of_gt hp
  have hscalar :
      (finiteGeneralMixedOutcomeProbability M k ρ : ℂ) *
        ((1 / finiteGeneralMixedOutcomeProbability M k ρ : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hp0]
  rw [hscalar, one_smul]


/-- The finite nonselective Lüders channel associated with a family
of projectors. The adjoint is retained explicitly so the definition
also displays the usual Kraus form of a projective measurement. -/
def finiteProjectiveLudersChannel
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ k, P k * A * (P k)ᴴ



/-- Composition law for two finite self-adjoint Kraus families.
Applying the Q-channel and then the P-channel is exactly the single
channel whose Kraus operators are the ordered products P k * Q l.
The order is essential: no commutation between the two families is
assumed.

**Assumptions:** finite outcome and coordinate types; both operator
families are self-adjoint. No idempotence, within-family
orthogonality, completeness, positivity, or input-state
normalization is required. -/
theorem finiteProjectiveLudersChannel_compose_eq_product_family
    (P : κ → Matrix ι ι ℂ) (Q : κ → Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ)
    (hPself : ∀ k, (P k)ᴴ = P k)
    (hQself : ∀ l, (Q l)ᴴ = Q l) :
    finiteProjectiveLudersChannel P
        (finiteProjectiveLudersChannel Q A) =
      finiteProjectiveLudersChannel
        (fun kl : κ × κ => P kl.1 * Q kl.2) A := by
  classical
  unfold finiteProjectiveLudersChannel
  simp_rw [Matrix.conjTranspose_mul, hPself, hQself]
  calc
    (∑ k, P k * (∑ l, Q l * A * Q l) * P k) =
        ∑ k, ∑ l, (P k * Q l) * A * (Q l * P k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Matrix.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      simp only [Matrix.mul_assoc]
    _ = ∑ kl : κ × κ,
          (P kl.1 * Q kl.2) * A * (Q kl.2 * P kl.1) := by
      rw [Fintype.sum_prod_type]


/-- Composition law for arbitrary finite Kraus families.
Applying the Q-channel and then the P-channel is exactly the single
channel with ordered product Kraus operators (k,l) ↦ P k * Q l.
Unlike the self-adjoint specialization above, no adjoint-free or
self-adjointness assumption is imposed.

**Assumptions:** finite outcome and coordinate types, arbitrary complex
matrices P and Q, and an arbitrary input matrix A. No positivity,
trace normalization, completeness, or commutation assumption is needed. -/
theorem finiteProjectiveLudersChannel_compose_eq_product_family_general
    (P : κ → Matrix ι ι ℂ) (Q : κ → Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) :
    finiteProjectiveLudersChannel P
        (finiteProjectiveLudersChannel Q A) =
      finiteProjectiveLudersChannel
        (fun kl : κ × κ => P kl.1 * Q kl.2) A := by
  classical
  unfold finiteProjectiveLudersChannel
  simp_rw [Matrix.conjTranspose_mul]
  calc
    (∑ k, P k * (∑ l, Q l * A * (Q l)ᴴ) * (P k)ᴴ) =
        ∑ k, ∑ l,
          (P k * Q l) * A * ((Q l)ᴴ * (P k)ᴴ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Matrix.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      simp only [Matrix.mul_assoc]
    _ = ∑ kl : κ × κ,
          (P kl.1 * Q kl.2) * A *
            ((Q kl.2)ᴴ * (P kl.1)ᴴ) := by
      rw [Fintype.sum_prod_type]


/-- A complete finite family of projectors resolves every matrix into
its ordered sector-to-sector blocks. This is the exact finite
block-matrix expansion underlying the separation of diagonal
(pointer-preserving) terms from off-diagonal coherence terms.

**Assumptions:** finite outcome and coordinate types; and completeness
of the family, `∑ k, P k = 1`. No self-adjointness, idempotence,
mutual orthogonality, positivity, or normalization of the input
matrix is needed for this algebraic expansion. -/
theorem finiteProjectiveLudersChannel_complete_block_expansion
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hcomplete : ∑ k, P k = 1) :
    A = ∑ k, ∑ l, P k * A * P l := by
  classical
  calc
    A = (∑ k, P k) * A * (∑ l, P l) := by
      rw [hcomplete]
      simp
    _ = ∑ k, ∑ l, P k * A * P l := by
      rw [Matrix.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Matrix.mul_sum]

/-- A finite projective Lüders channel is idempotent: once all
orthogonal projective sectors have been dephased, applying the same
nonselective measurement again changes nothing.

**Assumptions:** finite outcome and coordinate types; each outcome
operator is self-adjoint and idempotent; and distinct outcomes are
orthogonal in the ordered-product sense. Completeness of the
projectors and positivity or normalization of the input matrix are
not needed. This is a finite matrix identity. -/
theorem finiteProjectiveLudersChannel_idempotent
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (horthogonal : ∀ k l, k ≠ l → P k * P l = 0) :
    finiteProjectiveLudersChannel P
        (finiteProjectiveLudersChannel P A) =
      finiteProjectiveLudersChannel P A := by
  classical
  unfold finiteProjectiveLudersChannel
  simp_rw [hself]
  calc
    (∑ k, P k * (∑ l, P l * A * P l) * P k) =
        ∑ k, ∑ l, (P k * P l) * A * (P l * P k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro l hl
          simp only [Matrix.mul_assoc]
    _ = ∑ k, P k * A * P k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_eq_single k]
          · simp only [hidempotent k, Matrix.mul_assoc]
          · intro l hl hne
            rw [horthogonal k l (Ne.symm hne)]
            simp
          · simp

/-- A finite nonselective Lüders channel removes every matrix block
between two distinct sectors of an orthogonal projector family.
Unlike the complete-family fixed-point characterization below,
this statement allows an incomplete family: no assumption that the
projectors sum to the identity is needed.

**Assumptions:** finite outcome and coordinate types; self-adjoint
idempotent projectors; and pairwise orthogonality
`P k * P l = 0` for distinct outcomes. The input matrix is arbitrary,
and no completeness, positivity, or trace normalization is assumed. -/
theorem finiteProjectiveLudersChannel_offDiagonal_block_zero
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (horthogonal : ∀ k l, k ≠ l → P k * P l = 0)
    (k l : κ) (hkl : k ≠ l) :
    P k * finiteProjectiveLudersChannel P A * P l = 0 := by
  classical
  unfold finiteProjectiveLudersChannel
  simp_rw [hself]
  rw [Matrix.mul_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hjk : j = k
  · subst j
    simp [Matrix.mul_assoc, hidempotent k, horthogonal k l hkl]
  · have hzero : P k * P j = 0 :=
      horthogonal k j (Ne.symm hjk)
    calc P k * (P j * A * P j) * P l
        = (P k * P j) * (A * P j * P l) := by
          simp [Matrix.mul_assoc]
      _ = 0 := by rw [hzero]; simp

/-- The finite projective Lüders channel is self-adjoint for the
Hilbert-Schmidt trace pairing. Thus its action on either argument of
the pairing gives the same result.

**Assumptions:** finite outcome and coordinate types and a
self-adjoint operator for each outcome. Idempotence, mutual
orthogonality, completeness, and positivity of the input matrices
are not required. This is a finite-dimensional matrix identity. -/
theorem finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint
    (P : κ → Matrix ι ι ℂ) (A B : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k) :
    Matrix.trace (Aᴴ * finiteProjectiveLudersChannel P B) =
      Matrix.trace ((finiteProjectiveLudersChannel P A)ᴴ * B) := by
  classical
  unfold finiteProjectiveLudersChannel
  have hterm (k : κ) :
      Matrix.trace (Aᴴ * (P k * B * P k)) =
        Matrix.trace ((P k * Aᴴ * P k) * B) := by
    calc
      Matrix.trace (Aᴴ * (P k * B * P k)) =
          Matrix.trace ((Aᴴ * P k * B) * P k) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.trace (P k * (Aᴴ * P k * B)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P k * Aᴴ * P k) * B) := by
            simp [Matrix.mul_assoc]
  calc
    Matrix.trace (Aᴴ * ∑ k, P k * B * (P k)ᴴ) =
        ∑ k, Matrix.trace (Aᴴ * (P k * B * (P k)ᴴ)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ∑ k, Matrix.trace ((P k * Aᴴ * P k) * B) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hself k]
          exact hterm k
    _ = Matrix.trace ((∑ k, P k * A * (P k)ᴴ)ᴴ * B) := by
          rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hself k]
          simp [Matrix.mul_assoc]


/-- The residual removed by a finite projective Lüders channel is
Hilbert--Schmidt orthogonal to every dephased observable. Equivalently,
the channel is the orthogonal projection onto its fixed-point range
for the trace pairing.

**Assumptions:** finite outcome and coordinate types; each outcome
operator is self-adjoint and idempotent; and distinct outcomes have
zero ordered product. Completeness is not required. This is a finite
matrix identity and makes no infinite-dimensional claim. -/
theorem finiteProjectiveLudersChannel_hilbertSchmidt_residual_orthogonal
    (P : κ → Matrix ι ι ℂ) (A B : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (horthogonal : ∀ k l, k ≠ l → P k * P l = 0) :
    Matrix.trace
        ((A - finiteProjectiveLudersChannel P A)ᴴ *
          finiteProjectiveLudersChannel P B) = 0 := by
  have hpair := finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint
    (P := P) (A := A) (B := B) hself
  have hpair_fixed := finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint
    (P := P) (A := finiteProjectiveLudersChannel P A) (B := B) hself
  have hfixed := finiteProjectiveLudersChannel_idempotent
    (P := P) (A := A) hself hidempotent horthogonal
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [hpair]
  rw [hfixed] at hpair_fixed
  rw [hpair_fixed]
  simp


/-- Pythagorean decomposition of the Hilbert--Schmidt square under
a finite projective Lüders channel. The dephased part and the removed
coherence residual contribute additively, with no cross term.

**Assumptions:** finite outcome and coordinate types; every outcome
operator is self-adjoint and idempotent; and distinct outcomes have
zero ordered product. Completeness is not required. The input matrix
is arbitrary; no positivity, Hermiticity, or trace normalization is
assumed. This is a finite-dimensional matrix identity. -/
theorem finiteProjectiveLudersChannel_hilbertSchmidt_pythagorean
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (horthogonal : ∀ k l, k ≠ l → P k * P l = 0) :
    Matrix.trace (Aᴴ * A) =
      Matrix.trace
          ((finiteProjectiveLudersChannel P A)ᴴ *
            finiteProjectiveLudersChannel P A) +
        Matrix.trace
          ((A - finiteProjectiveLudersChannel P A)ᴴ *
            (A - finiteProjectiveLudersChannel P A)) := by
  let Q := finiteProjectiveLudersChannel P A
  let R := A - Q
  have hcross :
      Matrix.trace (Rᴴ * Q) = 0 := by
    simpa [R, Q] using
      finiteProjectiveLudersChannel_hilbertSchmidt_residual_orthogonal
        (P := P) (A := A) (B := A) hself hidempotent horthogonal
  have hcross' : Matrix.trace (Qᴴ * R) = 0 := by
    have h := congrArg star hcross
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at h
    simpa using h
  have hdecomp : A = Q + R := by
    simp [R, Q]
  calc
    Matrix.trace (Aᴴ * A) =
        Matrix.trace ((Q + R)ᴴ * (Q + R)) := by rw [hdecomp]
    _ = Matrix.trace (Qᴴ * Q) + Matrix.trace (Qᴴ * R) +
          Matrix.trace (Rᴴ * Q) + Matrix.trace (Rᴴ * R) := by
      simp only [Matrix.conjTranspose_add, add_mul, mul_add,
        Matrix.trace_add]
      ring
    _ = Matrix.trace (Qᴴ * Q) + Matrix.trace (Rᴴ * R) := by
      rw [hcross, hcross']
      simp
    _ = Matrix.trace
          ((finiteProjectiveLudersChannel P A)ᴴ *
            finiteProjectiveLudersChannel P A) +
        Matrix.trace
          ((A - finiteProjectiveLudersChannel P A)ᴴ *
            (A - finiteProjectiveLudersChannel P A)) := by
      rfl


/-- Best-approximation identity for the finite projective Lüders
channel: among all matrices fixed by the channel, its dephased output
is the Hilbert--Schmidt orthogonal projection of the input. The
squared distance to any fixed matrix splits into the squared distance
to the dephased output and the squared coherence residual.

**Assumptions:** finite outcome and coordinate types; each outcome
operator is self-adjoint and idempotent; distinct outcome projectors
have zero ordered product; and the comparison matrix is fixed by the
channel. Completeness is not required. The input and comparison
matrices are otherwise arbitrary complex matrices. This is a finite
matrix identity only. -/
theorem finiteProjectiveLudersChannel_hilbertSchmidt_best_approximation
    (P : κ → Matrix ι ι ℂ) (A C : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (horthogonal : ∀ k l, k ≠ l → P k * P l = 0)
    (hC : finiteProjectiveLudersChannel P C = C) :
    Matrix.trace ((A - C)ᴴ * (A - C)) =
      Matrix.trace
          ((finiteProjectiveLudersChannel P A - C)ᴴ *
            (finiteProjectiveLudersChannel P A - C)) +
        Matrix.trace
          ((A - finiteProjectiveLudersChannel P A)ᴴ *
            (A - finiteProjectiveLudersChannel P A)) := by
  let Q := finiteProjectiveLudersChannel P A
  let R := A - Q
  have hQcross : Matrix.trace (Rᴴ * Q) = 0 := by
    simpa [R, Q] using
      finiteProjectiveLudersChannel_hilbertSchmidt_residual_orthogonal
        (P := P) (A := A) (B := A) hself hidempotent horthogonal
  have hCcross : Matrix.trace (Rᴴ * C) = 0 := by
    rw [← hC]
    simpa [R] using
      finiteProjectiveLudersChannel_hilbertSchmidt_residual_orthogonal
        (P := P) (A := A) (B := C) hself hidempotent horthogonal
  have hQcross' : Matrix.trace (Qᴴ * R) = 0 := by
    have h := congrArg star hQcross
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at h
    simpa using h
  have hCcross' : Matrix.trace (Cᴴ * R) = 0 := by
    have h := congrArg star hCcross
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at h
    simpa using h
  have hcross_left : Matrix.trace ((Q - C)ᴴ * R) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
    rw [hQcross', hCcross']
    simp
  have hcross_right : Matrix.trace (Rᴴ * (Q - C)) = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hQcross, hCcross]
    simp
  have hdecomp : A - C = (Q - C) + R := by
    simp [R, Q]
  calc
    Matrix.trace ((A - C)ᴴ * (A - C)) =
        Matrix.trace (((Q - C) + R)ᴴ * ((Q - C) + R)) := by
          rw [hdecomp]
    _ = Matrix.trace ((Q - C)ᴴ * (Q - C)) +
          Matrix.trace ((Q - C)ᴴ * R) +
          Matrix.trace (Rᴴ * (Q - C)) +
          Matrix.trace (Rᴴ * R) := by
        simp only [Matrix.conjTranspose_add, add_mul, mul_add,
          Matrix.trace_add]
        ring
    _ = Matrix.trace ((Q - C)ᴴ * (Q - C)) +
          Matrix.trace (Rᴴ * R) := by
        rw [hcross_left, hcross_right]
        simp
    _ = Matrix.trace
          ((finiteProjectiveLudersChannel P A - C)ᴴ *
            (finiteProjectiveLudersChannel P A - C)) +
        Matrix.trace
          ((A - finiteProjectiveLudersChannel P A)ᴴ *
            (A - finiteProjectiveLudersChannel P A)) := by
          rfl


/-- For a complete finite orthogonal projective family, the fixed
points of the nonselective Lüders channel are exactly the matrices
commuting with every projector.

**Assumptions:** finite outcome and coordinate types; every outcome
operator is self-adjoint and idempotent; distinct outcomes have zero
ordered product; and the projectors are complete
(`∑ k, P k = 1`). No positivity, Hermiticity, or trace normalization
is required of the matrix A. This is a finite-dimensional matrix
characterization only. -/
theorem finiteProjectiveLudersChannel_fixed_iff_commutes
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (horthogonal : ∀ k l, k ≠ l → P k * P l = 0)
    (hcomplete : ∑ k, P k = 1) :
    finiteProjectiveLudersChannel P A = A ↔
      ∀ k, P k * A = A * P k := by
  classical
  constructor
  · intro hfixed k
    have hleft :
        P k * finiteProjectiveLudersChannel P A =
          P k * A * P k := by
      unfold finiteProjectiveLudersChannel
      simp_rw [hself]
      rw [Matrix.mul_sum, Finset.sum_eq_single k]
      · have h : P k * (P k * A * P k) = (P k * P k) * A * P k := by
          simp [Matrix.mul_assoc]
        rw [h, hidempotent k]
      · intro j hj hjne
        have : P k * (P j * A * P j) = (P k * P j) * A * P j := by
          simp [Matrix.mul_assoc]
        rw [this, horthogonal k j (Ne.symm hjne)]
        simp
      · simp
    have hright :
        finiteProjectiveLudersChannel P A * P k =
          P k * A * P k := by
      unfold finiteProjectiveLudersChannel
      simp_rw [hself]
      rw [Matrix.sum_mul, Finset.sum_eq_single k]
      · have h : P k * A * P k * P k = P k * A * (P k * P k) := by
          rw [Matrix.mul_assoc]
        rw [h, hidempotent k]
      · intro j hj hjne
        have : P j * A * P j * P k = P j * A * (P j * P k) := by
          rw [Matrix.mul_assoc]
        rw [this, horthogonal j k hjne]
        simp
      · simp
    rw [hfixed] at hleft hright
    calc
      P k * A = P k * A * P k := hleft
      _ = A * P k := hright.symm
  · intro hcomm
    unfold finiteProjectiveLudersChannel
    simp_rw [hself]
    calc
      (∑ k, P k * A * P k) = ∑ k, P k * A := by
        apply Finset.sum_congr rfl
        intro k hk
        have h : P k * A * P k = P k * (A * P k) := by
          simp [Matrix.mul_assoc]
        rw [h, ← hcomm k]
        simp only [← Matrix.mul_assoc, hidempotent k]
      _ = (∑ k, P k) * A := by
        rw [Matrix.sum_mul]
      _ = A := by rw [hcomplete, one_mul]



/-- Finite-family Pythagorean identity for mutually orthogonal
self-adjoint projections. The sum of the projections acts as the
orthogonal projection onto the sum of their ranges, and its
Hilbert--Schmidt energy on an arbitrary matrix is the sum of the
energies of the individual branches.

**Assumptions:** finite outcome and coordinate types; every projector
is self-adjoint and idempotent; and distinct projectors have zero
ordered product. Completeness of the family is not required. The
input matrix is arbitrary; no positivity, Hermiticity, or trace
normalization is assumed. This is a finite-dimensional matrix result. -/
theorem finiteOrthogonalProjectorFamily_hilbertSchmidt_pythagorean
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (horthogonal : ∀ k l, k ≠ l → P k * P l = 0) :
    Matrix.trace (((∑ k, P k) * A)ᴴ * ((∑ k, P k) * A)) =
      ∑ k, Matrix.trace ((P k * A)ᴴ * (P k * A)) := by
  let Q : Matrix ι ι ℂ := ∑ k, P k
  have hQself : Qᴴ = Q := by
    simp [Q, Matrix.conjTranspose_sum, hself]
  have hQidempotent : Q * Q = Q := by
    calc
      Q * Q = ∑ k, P k * Q := by
        simp [Q, Matrix.sum_mul]
      _ = ∑ k, ∑ l, P k * P l := by
        simp [Q, Matrix.mul_sum]
      _ = ∑ k, P k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_eq_single k]
        · exact hidempotent k
        · intro l hl hlne
          rw [horthogonal k l (Ne.symm hlne)]
        · simp
      _ = Q := by rfl
  have hterm (k : κ) :
      Matrix.trace ((P k * A)ᴴ * (P k * A)) =
        Matrix.trace (Aᴴ * P k * A) := by
    rw [Matrix.conjTranspose_mul, hself k]
    congr 1
    calc Aᴴ * P k * (P k * A) = Aᴴ * ((P k * P k) * A) := by
          simp [Matrix.mul_assoc]
      _ = Aᴴ * P k * A := by
            rw [hidempotent k]
            simp [Matrix.mul_assoc]
  calc
    Matrix.trace ((Q * A)ᴴ * (Q * A)) =
        Matrix.trace (Aᴴ * Qᴴ * (Q * A)) := by
          rw [Matrix.conjTranspose_mul]
    _ = Matrix.trace (Aᴴ * Q * A) := by
          rw [hQself]
          congr 1
          calc
            Aᴴ * Q * (Q * A) = Aᴴ * (Q * Q) * A := by
              simp [Matrix.mul_assoc]
            _ = Aᴴ * Q * A := by rw [hQidempotent]
    _ = ∑ k, Matrix.trace (Aᴴ * P k * A) := by
          simp only [Q, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    _ = ∑ k, Matrix.trace ((P k * A)ᴴ * (P k * A)) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (hterm k).symm


/-- Trace formula for a possibly incomplete finite projective
Lüders channel. Its trace on an arbitrary input is the trace pairing
with the sum of the projectors, so the failure of trace preservation
is exactly controlled by the defect of projector completeness.

**Assumptions:** finite outcome and coordinate types; each projector
is self-adjoint and idempotent. Pairwise orthogonality and
completeness are not assumed. The input matrix is arbitrary, with no
positivity, Hermiticity, or normalization requirement. -/
theorem finiteProjectiveLudersChannel_trace_eq_total_projector_pairing
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k) :
    Matrix.trace (finiteProjectiveLudersChannel P A) =
      Matrix.trace ((∑ k, P k) * A) := by
  classical
  unfold finiteProjectiveLudersChannel
  calc
    Matrix.trace (∑ k, P k * A * (P k)ᴴ) =
        ∑ k, Matrix.trace (P k * A * P k) := by
          rw [Matrix.trace_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [hself k]
    _ = ∑ k, Matrix.trace (P k * A) := by
          apply Finset.sum_congr rfl
          intro k hk
          calc
            Matrix.trace (P k * A * P k) =
                Matrix.trace ((P k * A) * P k) := by
                  simp [Matrix.mul_assoc]
            _ = Matrix.trace (P k * (P k * A)) :=
                  Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((P k * P k) * A) := by
                  simp [Matrix.mul_assoc]
            _ = Matrix.trace (P k * A) := by
                  rw [hidempotent k]
    _ = Matrix.trace ((∑ k, P k) * A) := by
          rw [Matrix.sum_mul, Matrix.trace_sum]


/-- A complete finite family of self-adjoint projections gives a
trace-preserving nonselective Lüders channel. The input matrix need
not be positive, Hermitian, or normalized.

**Assumptions:** finite outcome and coordinate types; every outcome
operator is self-adjoint and idempotent; and the projectors are
complete (their sum is the identity). Pairwise orthogonality is not
needed as a separate premise. This is a finite-dimensional matrix
identity only. -/
theorem finiteProjectiveLudersChannel_trace_preserving
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (hcomplete : ∑ k, P k = 1) :
    Matrix.trace (finiteProjectiveLudersChannel P A) =
      Matrix.trace A := by
  classical
  unfold finiteProjectiveLudersChannel
  calc
    Matrix.trace (∑ k, P k * A * (P k)ᴴ) =
        ∑ k, Matrix.trace (P k * A * P k) := by
          rw [Matrix.trace_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [hself k]
    _ = ∑ k, Matrix.trace (P k * A) := by
          apply Finset.sum_congr rfl
          intro k hk
          calc
            Matrix.trace (P k * A * P k) =
                Matrix.trace ((P k * A) * P k) := by
                  simp [Matrix.mul_assoc]
            _ = Matrix.trace (P k * (P k * A)) :=
                  Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((P k * P k) * A) := by
                  simp [Matrix.mul_assoc]
            _ = Matrix.trace (P k * A) := by
                  rw [hidempotent k]
    _ = Matrix.trace ((∑ k, P k) * A) := by
          rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = Matrix.trace (1 * A) := by rw [hcomplete]
    _ = Matrix.trace A := by simp


/-- The finite projective Lüders channel preserves positive
semidefiniteness. This holds even without assuming that the effects
are idempotent, mutually orthogonal, or complete: each summand is a
matrix congruence of the input.

**Assumptions:** finite outcome and coordinate types, an arbitrary
family of complex matrices, and a positive-semidefinite input matrix.
No projection, orthogonality, completeness, or trace-normalization
hypothesis is needed. -/
theorem finiteProjectiveLudersChannel_posSemidef
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    Matrix.PosSemidef (finiteProjectiveLudersChannel P A) := by
  classical
  unfold finiteProjectiveLudersChannel
  have hsum : ∀ s : Finset κ,
      Matrix.PosSemidef (∑ k in s, P k * A * (P k)ᴴ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert k s hk ih =>
        rw [Finset.sum_insert hk]
        exact (hA.mul_mul_conjTranspose_same (P k)).add ih
  exact hsum Finset.univ


/-- Every output of a finite projective Lüders channel commutes with
each projector in the family, even when the family is incomplete.
Thus dephasing always lands in the commutant of the selected
projectors; completeness is needed only for the converse
characterization of all fixed matrices.

**Assumptions:** finite outcome and coordinate types; every projector
is self-adjoint and idempotent; and distinct projectors have zero
ordered product. The input matrix is arbitrary. No completeness,
positivity, Hermiticity, or trace normalization is assumed. -/
theorem finiteProjectiveLudersChannel_output_commutes_with_projectors
    (P : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (hself : ∀ k, (P k)ᴴ = P k)
    (hidempotent : ∀ k, P k * P k = P k)
    (horthogonal : ∀ k l, k ≠ l → P k * P l = 0) :
    ∀ k, P k * finiteProjectiveLudersChannel P A =
      finiteProjectiveLudersChannel P A * P k := by
  classical
  intro k
  have hleft :
      P k * finiteProjectiveLudersChannel P A =
        P k * A * P k := by
    unfold finiteProjectiveLudersChannel
    simp_rw [hself]
    rw [Matrix.mul_sum, Finset.sum_eq_single k]
    · have h : P k * (P k * A * P k) =
          (P k * P k) * A * P k := by
        simp [Matrix.mul_assoc]
      rw [h, hidempotent k]
    · intro j hj hjne
      have h : P k * (P j * A * P j) =
          (P k * P j) * A * P j := by
        simp [Matrix.mul_assoc]
      rw [h, horthogonal k j (Ne.symm hjne)]
      simp
    · simp
  have hright :
      finiteProjectiveLudersChannel P A * P k =
        P k * A * P k := by
    unfold finiteProjectiveLudersChannel
    simp_rw [hself]
    rw [Matrix.sum_mul, Finset.sum_eq_single k]
    · have h : P k * A * P k * P k =
          P k * A * (P k * P k) := by
        rw [Matrix.mul_assoc]
      rw [h, hidempotent k]
    · intro j hj hjne
      have h : P j * A * P j * P k =
          P j * A * (P j * P k) := by
        rw [Matrix.mul_assoc]
      rw [h, horthogonal j k hjne]
      simp
    · simp
  exact hleft.trans hright.symm

/-- Sequential composition of finite Lüders-form Kraus maps with
different outcome types. The first and second instruments may have
unrelated finite outcome spaces; their composite is represented by
the product-indexed family of ordered operator products.

**Assumptions:** finite outcome types κ and lam and a finite coordinate
type ι; arbitrary complex operator families P and Q and arbitrary
input matrix A. No self-adjointness, idempotence, orthogonality,
completeness, positivity, or trace-normalization assumption is needed.
-/
theorem finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    {κ lam ι : Type*} [Fintype κ] [Fintype lam] [Fintype ι]
    (P : κ → Matrix ι ι ℂ) (Q : lam → Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) :
    finiteProjectiveLudersChannel P
        (finiteProjectiveLudersChannel Q A) =
      finiteProjectiveLudersChannel
        (fun kl : κ × lam => P kl.1 * Q kl.2) A := by
  classical
  unfold finiteProjectiveLudersChannel
  simp_rw [Matrix.conjTranspose_mul]
  calc
    (∑ k, P k * (∑ l, Q l * A * (Q l)ᴴ) * (P k)ᴴ) =
        ∑ k, ∑ l,
          (P k * Q l) * A * ((Q l)ᴴ * (P k)ᴴ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Matrix.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      simp only [Matrix.mul_assoc]
    _ = ∑ kl : κ × lam,
          (P kl.1 * Q kl.2) * A *
            ((Q kl.2)ᴴ * (P kl.1)ᴴ) := by
      rw [Fintype.sum_prod_type]


/-- Flattening law for three successive finite Kraus-form Lüders
channels with independent outcome types. The rightmost channel acts
first, and the resulting single channel has Kraus operators
(k,(l,m)) ↦ P k * (Q l * R m).

**Assumptions:** finite outcome types κ, lam, and nu and a finite
coordinate type ι; arbitrary complex operator families P, Q, R and
arbitrary complex input matrix A. No self-adjointness, projection,
orthogonality, completeness, positivity, or trace-normalization
assumption is required. -/
theorem finiteProjectiveLudersChannel_three_stage_compose_eq_product_family
    {lam nu : Type*} [Fintype lam] [Fintype nu]
    (P : κ → Matrix ι ι ℂ)
    (Q : lam → Matrix ι ι ℂ)
    (R : nu → Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) :
    finiteProjectiveLudersChannel P
        (finiteProjectiveLudersChannel Q
          (finiteProjectiveLudersChannel R A)) =
      finiteProjectiveLudersChannel
        (fun k_lm : κ × (lam × nu) =>
          P k_lm.1 * (Q k_lm.2.1 * R k_lm.2.2)) A := by
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := Q) (Q := R) (A := A)]
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := P)
    (Q := fun lm : lam × nu => Q lm.1 * R lm.2)
    (A := A)]

/-- Flattening law for four successive finite Kraus-form Lüders
channels with independent finite outcome types. The rightmost channel
acts first; the combined channel is indexed by
κ × (lam × (nu × xi)) and has ordered Kraus operators
P k * (Q l * (R n * S o)).

**Assumptions:** finite outcome types κ, lam, nu, and xi, and the
finite coordinate type ι; arbitrary complex operator families and
an arbitrary complex input matrix. No self-adjointness, projection,
orthogonality, completeness, positivity, or trace-normalization
assumption is required. -/
theorem finiteProjectiveLudersChannel_four_stage_compose_eq_product_family
    {lam nu xi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    (P : κ → Matrix ι ι ℂ)
    (Q : lam → Matrix ι ι ℂ)
    (R : nu → Matrix ι ι ℂ)
    (S : xi → Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) :
    finiteProjectiveLudersChannel P
        (finiteProjectiveLudersChannel Q
          (finiteProjectiveLudersChannel R
            (finiteProjectiveLudersChannel S A))) =
      finiteProjectiveLudersChannel
        (fun k_lno : κ × (lam × (nu × xi)) =>
          P k_lno.1 *
            (Q k_lno.2.1 *
              (R k_lno.2.2.1 * S k_lno.2.2.2))) A := by
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := R) (Q := S) (A := A)]
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := Q)
    (Q := fun no : nu × xi => R no.1 * S no.2)
    (A := A)]
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := P)
    (Q := fun lno : lam × (nu × xi) =>
      Q lno.1 * (R lno.2.1 * S lno.2.2))
    (A := A)]


/-- Flattening law for five successive finite Kraus-form Lüders
channels with independent finite outcome types. The rightmost channel
acts first; the combined channel is indexed by
κ × (lam × (nu × (xi × omega))) and has ordered Kraus operators
P k * (Q l * (R n * (S o * T p))).

**Assumptions:** finite outcome types κ, lam, nu, xi, and omega,
and the finite coordinate type ι; arbitrary complex operator families
and an arbitrary complex input matrix. No self-adjointness, projection,
orthogonality, completeness, positivity, or trace-normalization
assumption is required. -/
theorem finiteProjectiveLudersChannel_five_stage_compose_eq_product_family
    {lam nu xi omega : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    (P : κ → Matrix ι ι ℂ)
    (Q : lam → Matrix ι ι ℂ)
    (R : nu → Matrix ι ι ℂ)
    (S : xi → Matrix ι ι ℂ)
    (T : omega → Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) :
    finiteProjectiveLudersChannel P
        (finiteProjectiveLudersChannel Q
          (finiteProjectiveLudersChannel R
            (finiteProjectiveLudersChannel S
              (finiteProjectiveLudersChannel T A)))) =
      finiteProjectiveLudersChannel
        (fun k_lnop : κ × (lam × (nu × (xi × omega))) =>
          P k_lnop.1 *
            (Q k_lnop.2.1 *
              (R k_lnop.2.2.1 *
                (S k_lnop.2.2.2.1 * T k_lnop.2.2.2.2)))) A := by
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := S) (Q := T) (A := A)]
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := R)
    (Q := fun op : xi × omega => S op.1 * T op.2)
    (A := A)]
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := Q)
    (Q := fun nop : nu × (xi × omega) =>
      R nop.1 * (S nop.2.1 * T nop.2.2))
    (A := A)]
  rw [finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := P)
    (Q := fun lnop : lam × (nu × (xi × omega)) =>
      Q lnop.1 * (R lnop.2.1 *
        (S lnop.2.2.1 * T lnop.2.2.2)))
    (A := A)]


/-- The nonselective Lüders channel of a finite POVM, extended from
density matrices to every complex matrix. Its Kraus operators are the
positive square roots of the POVM effects. -/
def finiteGeneralPOVMLudersChannel
    (M : FiniteGeneralPOVM ι κ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) A

/-- A finite POVM Lüders channel is simultaneously self-adjoint for
the Hilbert--Schmidt trace pairing and trace-preserving on arbitrary
complex matrices. This extends the density-state trace-preservation
identity to all matrices and identifies the channel as its own
Hilbert--Schmidt adjoint.

**Assumptions:** finite outcome and coordinate types and a finite POVM
whose effects are positive and sum to the identity, as encoded by
`FiniteGeneralPOVM`. No input positivity, Hermiticity, or
trace-normalization assumption is required. -/
theorem finiteGeneralPOVMLudersChannel_hilbertSchmidt_selfAdjoint_trace
    (M : FiniteGeneralPOVM ι κ) (A B : Matrix ι ι ℂ) :
    Matrix.trace (Aᴴ * finiteGeneralPOVMLudersChannel M B) =
        Matrix.trace ((finiteGeneralPOVMLudersChannel M A)ᴴ * B) ∧
      Matrix.trace (finiteGeneralPOVMLudersChannel M A) =
        Matrix.trace A := by
  classical
  have hself (k : κ) :
      (finiteGeneralPOVMKraus M k)ᴴ =
        finiteGeneralPOVMKraus M k := by
    simp only [finiteGeneralPOVMKraus]
    exact (M.effects_positive k).posSemidef_sqrt.isHermitian.eq
  constructor
  · change
      Matrix.trace
        (Aᴴ * finiteProjectiveLudersChannel
          (finiteGeneralPOVMKraus M) B) =
        Matrix.trace
          ((finiteProjectiveLudersChannel
            (finiteGeneralPOVMKraus M) A)ᴴ * B)
    exact finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint
      (P := finiteGeneralPOVMKraus M) A B hself
  · change
      Matrix.trace
        (finiteProjectiveLudersChannel
          (finiteGeneralPOVMKraus M) A) = Matrix.trace A
    unfold finiteProjectiveLudersChannel
    calc
      Matrix.trace
          (∑ k, finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) =
        ∑ k, Matrix.trace
          (A * ((finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
              rw [Matrix.trace_sum]
              apply Finset.sum_congr rfl
              intro k hk
              rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      _ = Matrix.trace
          (A * (∑ k, (finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
              rw [Matrix.mul_sum, Matrix.trace_sum]
      _ = Matrix.trace A := by
            rw [finiteGeneralPOVMKraus_completeness, mul_one]


/-- The finite general-POVM Lüders channel is unital: it preserves
the identity matrix as well as preserving trace. Hence this
nonselective square-root update is bistochastic at the matrix level.

**Assumptions:** finite outcome and coordinate types and a normalized
finite POVM, with positivity of each effect, as encoded by
`FiniteGeneralPOVM`. No condition on an input state is needed. -/
theorem finiteGeneralPOVMLudersChannel_unital
    (M : FiniteGeneralPOVM ι κ) :
    finiteGeneralPOVMLudersChannel M 1 = 1 := by
  classical
  have hself (k : κ) :
      (finiteGeneralPOVMKraus M k)ᴴ =
        finiteGeneralPOVMKraus M k := by
    simp only [finiteGeneralPOVMKraus]
    exact (M.effects_positive k).posSemidef_sqrt.isHermitian.eq
  change finiteProjectiveLudersChannel
    (finiteGeneralPOVMKraus M) 1 = 1
  unfold finiteProjectiveLudersChannel
  calc
    (∑ k, finiteGeneralPOVMKraus M k * 1 *
        (finiteGeneralPOVMKraus M k)ᴴ) =
      ∑ k, (finiteGeneralPOVMKraus M k)ᴴ *
        finiteGeneralPOVMKraus M k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hself k]
          simp [Matrix.mul_assoc]
    _ = 1 := finiteGeneralPOVMKraus_completeness M


/-- A finite general-POVM Lüders channel sends every positive
semidefinite input to a positive semidefinite output and preserves
its matrix trace. This is the positive, trace-preserving part of the
finite quantum-channel property on the full positive cone, without
requiring the input to have trace one.

**Assumptions:** finite outcome and coordinate types, a normalized
finite POVM with positive effects, and a positive-semidefinite input
matrix. No input trace normalization is assumed. -/
theorem finiteGeneralPOVMLudersChannel_posSemidef_trace
    (M : FiniteGeneralPOVM ι κ) (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    Matrix.PosSemidef (finiteGeneralPOVMLudersChannel M A) ∧
      Matrix.trace (finiteGeneralPOVMLudersChannel M A) =
        Matrix.trace A := by
  constructor
  · change Matrix.PosSemidef
      (finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) A)
    exact finiteProjectiveLudersChannel_posSemidef
      (P := finiteGeneralPOVMKraus M) A hA
  · exact (finiteGeneralPOVMLudersChannel_hilbertSchmidt_selfAdjoint_trace
      M A A).2


/-- Sequential composition law for two finite general-POVM Lüders
channels with independent outcome spaces. The composite channel is
the finite Kraus-sum channel whose ordered Kraus operators are the
products of the two POVM square-root operators. The product operators
need not themselves be positive or self-adjoint.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects, encoded by
`FiniteGeneralPOVM`; and an arbitrary complex input matrix. No
positivity, Hermiticity, or trace-normalization assumption is imposed
on the input. -/
theorem finiteGeneralPOVMLudersChannel_compose_eq_product_kraus
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N A) =
      finiteProjectiveLudersChannel
        (fun kl : κ × lam =>
          finiteGeneralPOVMKraus M kl.1 *
            finiteGeneralPOVMKraus N kl.2) A := by
  change finiteProjectiveLudersChannel
      (finiteGeneralPOVMKraus M)
      (finiteProjectiveLudersChannel
        (finiteGeneralPOVMKraus N) A) =
    finiteProjectiveLudersChannel
      (fun kl : κ × lam =>
        finiteGeneralPOVMKraus M kl.1 *
          finiteGeneralPOVMKraus N kl.2) A
  exact finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := finiteGeneralPOVMKraus M)
    (Q := finiteGeneralPOVMKraus N) (A := A)



/-- Three successive finite general-POVM Lüders channels with
independent outcome spaces flatten to one finite Kraus-sum channel.
The composite Kraus family is indexed by the nested product of all
three outcome types, with operator order matching the chronological
measurement order.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects, encoded by `FiniteGeneralPOVM`;
and an arbitrary complex input matrix. No positivity, Hermiticity,
or trace-normalization assumption is imposed on the input. -/
theorem finiteGeneralPOVMLudersChannel_three_stage_compose_eq_product_kraus
    {lam nu : Type*} [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P A)) =
      finiteProjectiveLudersChannel
        (fun k_lm : κ × (lam × nu) =>
          finiteGeneralPOVMKraus M k_lm.1 *
            (finiteGeneralPOVMKraus N k_lm.2.1 *
              finiteGeneralPOVMKraus P k_lm.2.2)) A := by
  change finiteProjectiveLudersChannel
      (finiteGeneralPOVMKraus M)
      (finiteProjectiveLudersChannel
        (finiteGeneralPOVMKraus N)
        (finiteProjectiveLudersChannel
          (finiteGeneralPOVMKraus P) A)) = _
  exact finiteProjectiveLudersChannel_three_stage_compose_eq_product_family
    (P := finiteGeneralPOVMKraus M)
    (Q := finiteGeneralPOVMKraus N)
    (R := finiteGeneralPOVMKraus P)
    (A := A)


/-- Four successive finite general-POVM Lüders channels with
independent outcome spaces flatten to one finite Kraus-sum channel.
The composite Kraus family is indexed by the nested product of all
four outcome types, preserving the chronological operator order.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects, encoded by `FiniteGeneralPOVM`;
and an arbitrary complex input matrix. No positivity, Hermiticity,
or trace-normalization assumption is imposed on the input. -/
theorem finiteGeneralPOVMLudersChannel_four_stage_compose_eq_product_kraus
    {lam nu xi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P
            (finiteGeneralPOVMLudersChannel Q A))) =
      finiteProjectiveLudersChannel
        (fun k_lno : κ × (lam × (nu × xi)) =>
          finiteGeneralPOVMKraus M k_lno.1 *
            (finiteGeneralPOVMKraus N k_lno.2.1 *
              (finiteGeneralPOVMKraus P k_lno.2.2.1 *
                finiteGeneralPOVMKraus Q k_lno.2.2.2))) A := by
  change finiteProjectiveLudersChannel
      (finiteGeneralPOVMKraus M)
      (finiteProjectiveLudersChannel
        (finiteGeneralPOVMKraus N)
        (finiteProjectiveLudersChannel
          (finiteGeneralPOVMKraus P)
          (finiteProjectiveLudersChannel
            (finiteGeneralPOVMKraus Q) A))) = _
  exact finiteProjectiveLudersChannel_four_stage_compose_eq_product_family
    (P := finiteGeneralPOVMKraus M)
    (Q := finiteGeneralPOVMKraus N)
    (R := finiteGeneralPOVMKraus P)
    (S := finiteGeneralPOVMKraus Q)
    (A := A)



/-- Five successive finite general-POVM Lüders channels with
independent finite outcome spaces flatten to one finite Kraus-sum
channel. The composite Kraus family is indexed by the nested product
of all five outcome types and preserves chronological operator order.

**Assumptions:** finite coordinate and five finite outcome types; five
normalized finite POVMs with positive effects, encoded by
`FiniteGeneralPOVM`; and an arbitrary complex input matrix. No
positivity, Hermiticity, or trace-normalization assumption is imposed
on the input. -/
theorem finiteGeneralPOVMLudersChannel_five_stage_compose_eq_product_kraus
    {lam nu xi omega : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P
            (finiteGeneralPOVMLudersChannel Q
              (finiteGeneralPOVMLudersChannel R A)))) =
      finiteProjectiveLudersChannel
        (fun k_lnop : κ × (lam × (nu × (xi × omega))) =>
          finiteGeneralPOVMKraus M k_lnop.1 *
            (finiteGeneralPOVMKraus N k_lnop.2.1 *
              (finiteGeneralPOVMKraus P k_lnop.2.2.1 *
                (finiteGeneralPOVMKraus Q k_lnop.2.2.2.1 *
                  finiteGeneralPOVMKraus R k_lnop.2.2.2.2)))) A := by
  change finiteProjectiveLudersChannel
      (finiteGeneralPOVMKraus M)
      (finiteProjectiveLudersChannel
        (finiteGeneralPOVMKraus N)
        (finiteProjectiveLudersChannel
          (finiteGeneralPOVMKraus P)
          (finiteProjectiveLudersChannel
            (finiteGeneralPOVMKraus Q)
            (finiteProjectiveLudersChannel
              (finiteGeneralPOVMKraus R) A)))) = _
  exact finiteProjectiveLudersChannel_five_stage_compose_eq_product_family
    (P := finiteGeneralPOVMKraus M)
    (Q := finiteGeneralPOVMKraus N)
    (R := finiteGeneralPOVMKraus P)
    (S := finiteGeneralPOVMKraus Q)
    (T := finiteGeneralPOVMKraus R)
    (A := A)



/-- Six successive finite general-POVM Lüders channels with
independent finite outcome spaces flatten to one finite Kraus-sum
channel. The combined Kraus family is indexed by the nested product
of all six outcome types and preserves chronological operator order.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects, encoded by
`FiniteGeneralPOVM`; and an arbitrary complex input matrix. No
positivity, Hermiticity, or trace-normalization assumption is imposed
on the input. -/
theorem finiteGeneralPOVMLudersChannel_six_stage_compose_eq_product_kraus
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P
            (finiteGeneralPOVMLudersChannel Q
              (finiteGeneralPOVMLudersChannel R
                (finiteGeneralPOVMLudersChannel S A))))) =
      finiteProjectiveLudersChannel
        (fun k_lnopq : κ × (lam × (nu × (xi × (omega × tau))) ) =>
          finiteGeneralPOVMKraus M k_lnopq.1 *
            (finiteGeneralPOVMKraus N k_lnopq.2.1 *
              (finiteGeneralPOVMKraus P k_lnopq.2.2.1 *
                (finiteGeneralPOVMKraus Q k_lnopq.2.2.2.1 *
                  (finiteGeneralPOVMKraus R k_lnopq.2.2.2.2.1 *
                    finiteGeneralPOVMKraus S k_lnopq.2.2.2.2.2))))) A := by
  change finiteProjectiveLudersChannel
      (finiteGeneralPOVMKraus M)
      (finiteProjectiveLudersChannel
        (finiteGeneralPOVMKraus N)
        (finiteProjectiveLudersChannel
          (finiteGeneralPOVMKraus P)
          (finiteProjectiveLudersChannel
            (finiteGeneralPOVMKraus Q)
            (finiteProjectiveLudersChannel
              (finiteGeneralPOVMKraus R)
              (finiteProjectiveLudersChannel
                (finiteGeneralPOVMKraus S) A))))) = _
  rw [finiteProjectiveLudersChannel_five_stage_compose_eq_product_family
    (P := finiteGeneralPOVMKraus N)
    (Q := finiteGeneralPOVMKraus P)
    (R := finiteGeneralPOVMKraus Q)
    (S := finiteGeneralPOVMKraus R)
    (T := finiteGeneralPOVMKraus S)
    (A := A)]
  exact finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := finiteGeneralPOVMKraus M)
    (Q := fun l_nopq : lam × (nu × (xi × (omega × tau))) =>
      finiteGeneralPOVMKraus N l_nopq.1 *
        (finiteGeneralPOVMKraus P l_nopq.2.1 *
          (finiteGeneralPOVMKraus Q l_nopq.2.2.1 *
            (finiteGeneralPOVMKraus R l_nopq.2.2.2.1 *
              finiteGeneralPOVMKraus S l_nopq.2.2.2.2))))
    (A := A)



/-- Seven successive finite general-POVM Lüders channels with
independent finite outcome spaces flatten to one finite Kraus-sum
channel. The composite Kraus family is indexed by the nested product
of all seven outcome types, preserving chronological operator order.

**Assumptions:** finite coordinate and seven finite outcome types;
seven normalized finite POVMs with positive effects, encoded by
`FiniteGeneralPOVM`; and an arbitrary complex input matrix. No
positivity, Hermiticity, or trace-normalization assumption is imposed
on the input. -/
theorem finiteGeneralPOVMLudersChannel_seven_stage_compose_eq_product_kraus
    {lam nu xi omega tau upsilon : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P
            (finiteGeneralPOVMLudersChannel Q
              (finiteGeneralPOVMLudersChannel R
                (finiteGeneralPOVMLudersChannel S
                  (finiteGeneralPOVMLudersChannel T A)))))) =
      finiteProjectiveLudersChannel
        (fun k_lnopqrs :
            κ × (lam × (nu × (xi × (omega × (tau × upsilon)))) ) =>
          finiteGeneralPOVMKraus M k_lnopqrs.1 *
            (finiteGeneralPOVMKraus N k_lnopqrs.2.1 *
              (finiteGeneralPOVMKraus P k_lnopqrs.2.2.1 *
                (finiteGeneralPOVMKraus Q k_lnopqrs.2.2.2.1 *
                  (finiteGeneralPOVMKraus R k_lnopqrs.2.2.2.2.1 *
                    (finiteGeneralPOVMKraus S k_lnopqrs.2.2.2.2.2.1 *
                      finiteGeneralPOVMKraus T k_lnopqrs.2.2.2.2.2.2)))))) A := by
  rw [finiteGeneralPOVMLudersChannel_six_stage_compose_eq_product_kraus
    (M := N) (N := P) (P := Q) (Q := R) (R := S) (S := T)
    (A := A)]
  change finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) _ = _
  exact finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := finiteGeneralPOVMKraus M)
    (Q := fun l_nopqrs :
        lam × (nu × (xi × (omega × (tau × upsilon)))) =>
      finiteGeneralPOVMKraus N l_nopqrs.1 *
        (finiteGeneralPOVMKraus P l_nopqrs.2.1 *
          (finiteGeneralPOVMKraus Q l_nopqrs.2.2.1 *
            (finiteGeneralPOVMKraus R l_nopqrs.2.2.2.1 *
              (finiteGeneralPOVMKraus S l_nopqrs.2.2.2.2.1 *
                finiteGeneralPOVMKraus T l_nopqrs.2.2.2.2.2)))))
    (A := A)


/-- Eight successive finite general-POVM Lüders channels with
independent finite outcome spaces flatten to one finite Kraus-sum
channel. The composite Kraus family is indexed by the nested product
of all eight outcome types, preserving chronological operator order.

**Assumptions:** finite coordinate and eight finite outcome types;
eight normalized finite POVMs with positive effects, encoded by
`FiniteGeneralPOVM`; and an arbitrary complex input matrix. No
positivity, Hermiticity, or trace-normalization assumption is imposed
on the input. -/
theorem finiteGeneralPOVMLudersChannel_eight_stage_compose_eq_product_kraus
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P
            (finiteGeneralPOVMLudersChannel Q
              (finiteGeneralPOVMLudersChannel R
                (finiteGeneralPOVMLudersChannel S
                  (finiteGeneralPOVMLudersChannel T
                    (finiteGeneralPOVMLudersChannel U A))))))) =
      finiteProjectiveLudersChannel
        (fun k_lnopqrsu :
            κ × (lam × (nu × (xi × (omega × (tau × (upsilon × phi)))))) =>
          finiteGeneralPOVMKraus M k_lnopqrsu.1 *
            (finiteGeneralPOVMKraus N k_lnopqrsu.2.1 *
              (finiteGeneralPOVMKraus P k_lnopqrsu.2.2.1 *
                (finiteGeneralPOVMKraus Q k_lnopqrsu.2.2.2.1 *
                  (finiteGeneralPOVMKraus R k_lnopqrsu.2.2.2.2.1 *
                    (finiteGeneralPOVMKraus S k_lnopqrsu.2.2.2.2.2.1 *
                      (finiteGeneralPOVMKraus T k_lnopqrsu.2.2.2.2.2.2.1 *
                        finiteGeneralPOVMKraus U k_lnopqrsu.2.2.2.2.2.2.2))))))) A := by
  rw [finiteGeneralPOVMLudersChannel_seven_stage_compose_eq_product_kraus
    (M := N) (N := P) (P := Q) (Q := R) (R := S) (S := T) (T := U)
    (A := A)]
  change finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) _ = _
  exact finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := finiteGeneralPOVMKraus M)
    (Q := fun l_nopqrsu :
        lam × (nu × (xi × (omega × (tau × (upsilon × phi)))) ) =>
      finiteGeneralPOVMKraus N l_nopqrsu.1 *
        (finiteGeneralPOVMKraus P l_nopqrsu.2.1 *
          (finiteGeneralPOVMKraus Q l_nopqrsu.2.2.1 *
            (finiteGeneralPOVMKraus R l_nopqrsu.2.2.2.1 *
              (finiteGeneralPOVMKraus S l_nopqrsu.2.2.2.2.1 *
                (finiteGeneralPOVMKraus T l_nopqrsu.2.2.2.2.2.1 *
                  finiteGeneralPOVMKraus U l_nopqrsu.2.2.2.2.2.2))))))
    (A := A)


/-- Nine successive finite general-POVM Lüders channels with
independent finite outcome spaces flatten to one finite Kraus-sum
channel. The composite Kraus family is indexed by the nested product
of all nine outcome types, preserving chronological operator order.

**Assumptions:** finite coordinate and nine finite outcome types;
nine normalized finite POVMs with positive effects, encoded by
`FiniteGeneralPOVM`; and an arbitrary complex input matrix. No
positivity, Hermiticity, or trace-normalization assumption is imposed
on the input. -/
theorem finiteGeneralPOVMLudersChannel_nine_stage_compose_eq_product_kraus
    {lam nu xi omega tau upsilon phi chi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P
            (finiteGeneralPOVMLudersChannel Q
              (finiteGeneralPOVMLudersChannel R
                (finiteGeneralPOVMLudersChannel S
                  (finiteGeneralPOVMLudersChannel T
                    (finiteGeneralPOVMLudersChannel U
                      (finiteGeneralPOVMLudersChannel V A)))))))) =
      finiteProjectiveLudersChannel
        (fun k_lnopqrstuv :
            κ × (lam × (nu × (xi × (omega × (tau × (upsilon × (phi × chi))))))) =>
          finiteGeneralPOVMKraus M k_lnopqrstuv.1 *
            (finiteGeneralPOVMKraus N k_lnopqrstuv.2.1 *
              (finiteGeneralPOVMKraus P k_lnopqrstuv.2.2.1 *
                (finiteGeneralPOVMKraus Q k_lnopqrstuv.2.2.2.1 *
                  (finiteGeneralPOVMKraus R k_lnopqrstuv.2.2.2.2.1 *
                    (finiteGeneralPOVMKraus S k_lnopqrstuv.2.2.2.2.2.1 *
                      (finiteGeneralPOVMKraus T k_lnopqrstuv.2.2.2.2.2.2.1 *
                        (finiteGeneralPOVMKraus U k_lnopqrstuv.2.2.2.2.2.2.2.1 *
                          finiteGeneralPOVMKraus V k_lnopqrstuv.2.2.2.2.2.2.2.2)))))))) A := by
  rw [finiteGeneralPOVMLudersChannel_eight_stage_compose_eq_product_kraus
    (M := N) (N := P) (P := Q) (Q := R) (R := S) (S := T) (T := U) (U := V)
    (A := A)]
  change finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) _ = _
  exact finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := finiteGeneralPOVMKraus M)
    (Q := fun l_nopqrstuv :
        lam × (nu × (xi × (omega × (tau × (upsilon × (phi × chi)))))) =>
      finiteGeneralPOVMKraus N l_nopqrstuv.1 *
        (finiteGeneralPOVMKraus P l_nopqrstuv.2.1 *
          (finiteGeneralPOVMKraus Q l_nopqrstuv.2.2.1 *
            (finiteGeneralPOVMKraus R l_nopqrstuv.2.2.2.1 *
              (finiteGeneralPOVMKraus S l_nopqrstuv.2.2.2.2.1 *
                (finiteGeneralPOVMKraus T l_nopqrstuv.2.2.2.2.2.1 *
                  (finiteGeneralPOVMKraus U l_nopqrstuv.2.2.2.2.2.2.1 *
                    finiteGeneralPOVMKraus V l_nopqrstuv.2.2.2.2.2.2.2)))))))
    (A := A)



/-- Ten successive finite general-POVM Lüders channels with
independent finite outcome spaces flatten to one finite Kraus-sum
channel. The composite Kraus family is indexed by the nested product
of all ten outcome types, preserving chronological operator order.

**Assumptions:** finite coordinate type and ten finite outcome types;
ten normalized finite POVMs with positive effects, encoded by
`FiniteGeneralPOVM`; and an arbitrary complex input matrix. No
positivity, Hermiticity, or trace-normalization assumption is imposed
on the input.
-/
theorem finiteGeneralPOVMLudersChannel_ten_stage_compose_eq_product_kraus
    {lam nu xi omega tau upsilon phi chi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P
            (finiteGeneralPOVMLudersChannel Q
              (finiteGeneralPOVMLudersChannel R
                (finiteGeneralPOVMLudersChannel S
                  (finiteGeneralPOVMLudersChannel T
                    (finiteGeneralPOVMLudersChannel U
                      (finiteGeneralPOVMLudersChannel V
                        (finiteGeneralPOVMLudersChannel W A))))))))) =
      finiteProjectiveLudersChannel
        (fun k_lnopqrstuvw :
            κ × (lam × (nu × (xi × (omega × (tau × (upsilon × (phi × (chi × psi)))))))) =>
          finiteGeneralPOVMKraus M k_lnopqrstuvw.1 *
            (finiteGeneralPOVMKraus N k_lnopqrstuvw.2.1 *
              (finiteGeneralPOVMKraus P k_lnopqrstuvw.2.2.1 *
                (finiteGeneralPOVMKraus Q k_lnopqrstuvw.2.2.2.1 *
                  (finiteGeneralPOVMKraus R k_lnopqrstuvw.2.2.2.2.1 *
                    (finiteGeneralPOVMKraus S k_lnopqrstuvw.2.2.2.2.2.1 *
                      (finiteGeneralPOVMKraus T k_lnopqrstuvw.2.2.2.2.2.2.1 *
                        (finiteGeneralPOVMKraus U k_lnopqrstuvw.2.2.2.2.2.2.2.1 *
                          (finiteGeneralPOVMKraus V k_lnopqrstuvw.2.2.2.2.2.2.2.2.1 *
                            finiteGeneralPOVMKraus W k_lnopqrstuvw.2.2.2.2.2.2.2.2.2))))))))) A := by
  rw [finiteGeneralPOVMLudersChannel_nine_stage_compose_eq_product_kraus
    (M := N) (N := P) (P := Q) (Q := R) (R := S) (S := T) (T := U)
    (U := V) (V := W) (A := A)]
  change finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) _ = _
  exact finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := finiteGeneralPOVMKraus M)
    (Q := fun l_nopqrstuvw :
        lam × (nu × (xi × (omega × (tau × (upsilon × (phi × (chi × psi))))))) =>
      finiteGeneralPOVMKraus N l_nopqrstuvw.1 *
        (finiteGeneralPOVMKraus P l_nopqrstuvw.2.1 *
          (finiteGeneralPOVMKraus Q l_nopqrstuvw.2.2.1 *
            (finiteGeneralPOVMKraus R l_nopqrstuvw.2.2.2.1 *
              (finiteGeneralPOVMKraus S l_nopqrstuvw.2.2.2.2.1 *
                (finiteGeneralPOVMKraus T l_nopqrstuvw.2.2.2.2.2.1 *
                  (finiteGeneralPOVMKraus U l_nopqrstuvw.2.2.2.2.2.2.1 *
                    (finiteGeneralPOVMKraus V l_nopqrstuvw.2.2.2.2.2.2.2.1 *
                      finiteGeneralPOVMKraus W l_nopqrstuvw.2.2.2.2.2.2.2.2))))))))
    (A := A)


/-- Eleven successive finite general-POVM Lüders channels with
independent finite outcome spaces flatten to one finite Kraus-sum
channel. The composite Kraus family is indexed by the nested product
of all eleven outcome types, preserving chronological operator order.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects, encoded by
`FiniteGeneralPOVM`; and an arbitrary complex input matrix. No
positivity, Hermiticity, or trace-normalization assumption is imposed
on the input.
-/
theorem finiteGeneralPOVMLudersChannel_eleven_stage_compose_eq_product_kraus
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N
          (finiteGeneralPOVMLudersChannel P
            (finiteGeneralPOVMLudersChannel Q
              (finiteGeneralPOVMLudersChannel R
                (finiteGeneralPOVMLudersChannel S
                  (finiteGeneralPOVMLudersChannel T
                    (finiteGeneralPOVMLudersChannel U
                      (finiteGeneralPOVMLudersChannel V
                        (finiteGeneralPOVMLudersChannel W
                          (finiteGeneralPOVMLudersChannel X A)))))))))) =
      finiteProjectiveLudersChannel
        (fun k_lnopqrstuvw :
            κ × (lam × (nu × (xi × (omega × (tau × (upsilon × (phi × (chi × (psi × rho))))))))) =>
          finiteGeneralPOVMKraus M k_lnopqrstuvw.1 *
            (finiteGeneralPOVMKraus N k_lnopqrstuvw.2.1 *
              (finiteGeneralPOVMKraus P k_lnopqrstuvw.2.2.1 *
                (finiteGeneralPOVMKraus Q k_lnopqrstuvw.2.2.2.1 *
                  (finiteGeneralPOVMKraus R k_lnopqrstuvw.2.2.2.2.1 *
                    (finiteGeneralPOVMKraus S k_lnopqrstuvw.2.2.2.2.2.1 *
                      (finiteGeneralPOVMKraus T k_lnopqrstuvw.2.2.2.2.2.2.1 *
                        (finiteGeneralPOVMKraus U k_lnopqrstuvw.2.2.2.2.2.2.2.1 *
                          (finiteGeneralPOVMKraus V k_lnopqrstuvw.2.2.2.2.2.2.2.2.1 *
                            (finiteGeneralPOVMKraus W k_lnopqrstuvw.2.2.2.2.2.2.2.2.2.1 *
                              finiteGeneralPOVMKraus X k_lnopqrstuvw.2.2.2.2.2.2.2.2.2.2)))))))))) A := by
  rw [finiteGeneralPOVMLudersChannel_ten_stage_compose_eq_product_kraus
    (M := N) (N := P) (P := Q) (Q := R) (R := S) (S := T) (T := U)
    (U := V) (V := W) (W := X) (A := A)]
  change finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) _ = _
  exact finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices
    (P := finiteGeneralPOVMKraus M)
    (Q := fun l_nopqrstuvw :
        lam × (nu × (xi × (omega × (tau × (upsilon × (phi × (chi × (psi × rho)))))))) =>
      finiteGeneralPOVMKraus N l_nopqrstuvw.1 *
        (finiteGeneralPOVMKraus P l_nopqrstuvw.2.1 *
          (finiteGeneralPOVMKraus Q l_nopqrstuvw.2.2.1 *
            (finiteGeneralPOVMKraus R l_nopqrstuvw.2.2.2.1 *
              (finiteGeneralPOVMKraus S l_nopqrstuvw.2.2.2.2.1 *
                (finiteGeneralPOVMKraus T l_nopqrstuvw.2.2.2.2.2.1 *
                  (finiteGeneralPOVMKraus U l_nopqrstuvw.2.2.2.2.2.2.1 *
                    (finiteGeneralPOVMKraus V l_nopqrstuvw.2.2.2.2.2.2.2.1 *
                      (finiteGeneralPOVMKraus W l_nopqrstuvw.2.2.2.2.2.2.2.2.1 *
                        finiteGeneralPOVMKraus X l_nopqrstuvw.2.2.2.2.2.2.2.2.2)))))))))
    (A := A)


/-- Summing the unnormalized selective matrices over the eleventh
outcome of an eleven-stage finite general-POVM experiment applies the
final POVM's nonselective Kraus channel after the retained ten-stage
selected Kraus prefix. The identity is at matrix level and preserves
the disturbance of the unobserved final measurement.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eleven_stage_eleventh_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon) (r : phi)
    (s : chi) (t : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t));
    (∑ u,
      ((A * finiteGeneralPOVMKraus X u) * ρ.matrix) *
        (A * finiteGeneralPOVMKraus X u)ᴴ) =
      A *
        (∑ u,
          finiteGeneralPOVMKraus X u * ρ.matrix *
            (finiteGeneralPOVMKraus X u)ᴴ) *
        Aᴴ := by
  classical
  let A := ((((((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t))
  calc
    (∑ u,
      ((A * finiteGeneralPOVMKraus X u) * ρ.matrix) *
        (A * finiteGeneralPOVMKraus X u)ᴴ) =
      ∑ u, A *
        (finiteGeneralPOVMKraus X u * ρ.matrix *
          (finiteGeneralPOVMKraus X u)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [Matrix.conjTranspose_mul]
            simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ u, finiteGeneralPOVMKraus X u * ρ.matrix *
          (finiteGeneralPOVMKraus X u)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]




/-- For an arbitrary complex input matrix, summing the unnormalized
selective outputs over the eleventh outcome applies the final POVM's
nonselective Kraus channel after the retained ten-stage Kraus prefix.
This is the arbitrary-matrix extension of the eleven-stage density-state
marginal identity.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects; and an arbitrary
complex input matrix. No positivity, Hermiticity, trace normalization,
commutativity, invertibility, or full-rank assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eleven_stage_eleventh_outcome_marginal_arbitrary_matrix
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon) (r : phi)
    (s : chi) (t : psi)
    (Y : Matrix ι ι ℂ) :
    let A := ((((((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t));
    (∑ u,
      ((A * finiteGeneralPOVMKraus X u) * Y) *
        (A * finiteGeneralPOVMKraus X u)ᴴ) =
      A *
        (∑ u,
          finiteGeneralPOVMKraus X u * Y *
            (finiteGeneralPOVMKraus X u)ᴴ) *
        Aᴴ := by
  classical
  let A := ((((((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t))
  calc
    (∑ u,
      ((A * finiteGeneralPOVMKraus X u) * Y) *
        (A * finiteGeneralPOVMKraus X u)ᴴ) =
      ∑ u, A *
        (finiteGeneralPOVMKraus X u * Y *
          (finiteGeneralPOVMKraus X u)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [Matrix.conjTranspose_mul]
            simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ u, finiteGeneralPOVMKraus X u * Y *
          (finiteGeneralPOVMKraus X u)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for the eleventh outcome of an
eleven-stage finite general-POVM experiment. Summing the joint
probabilities over all eleventh-stage results gives the real trace
probability obtained by retaining the first ten selected outcomes and
inserting the eleventh POVM's nonselective Kraus channel.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eleven_stage_eleventh_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon) (r : phi)
    (s : chi) (t : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t));
    (∑ u,
      (Matrix.trace
        ((A * finiteGeneralPOVMKraus X u) * ρ.matrix *
          (A * finiteGeneralPOVMKraus X u)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ u,
            finiteGeneralPOVMKraus X u * ρ.matrix *
              (finiteGeneralPOVMKraus X u)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := ((((((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t))
  calc
    (∑ u,
      (Matrix.trace
        ((A * finiteGeneralPOVMKraus X u) * ρ.matrix *
          (A * finiteGeneralPOVMKraus X u)ᴴ)).re) =
      (Matrix.trace
        (∑ u,
          (A * finiteGeneralPOVMKraus X u) * ρ.matrix *
            (A * finiteGeneralPOVMKraus X u)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ u,
            finiteGeneralPOVMKraus X u * ρ.matrix *
              (finiteGeneralPOVMKraus X u)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eleven_stage_eleventh_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V) (W := W) (X := X)
              (k := k) (l := l) (m := m) (n := n)
              (o := o) (p := p) (q := q) (r := r)
              (s := s) (t := t) (ρ := ρ)
          have htrace := congrArg
            (fun Y : Matrix ι ι ℂ => (Matrix.trace Y).re) h
          simpa [A] using htrace


/-- The eleven-stage finite general-POVM selective-matrix marginal
obtained by forgetting the first (leftmost) measurement outcome while
retaining the other ten selected outcomes. Summing over the first
Kraus operators leaves their nonselective action on the branch formed
by the ten retained Kraus operators.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eleven_stage_first_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (l : lam) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (ρ : FiniteGeneralDensityState ι) :
    let B := (((((((((finiteGeneralPOVMKraus N l *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u);
    (∑ k,
      ((finiteGeneralPOVMKraus M k * B) * ρ.matrix) *
        (finiteGeneralPOVMKraus M k * B)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (B * ρ.matrix * Bᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  let B := (((((((((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u)
  calc
    (∑ k,
      ((finiteGeneralPOVMKraus M k * B) * ρ.matrix) *
        (finiteGeneralPOVMKraus M k * B)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (B * ρ.matrix * Bᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.conjTranspose_mul]
          simp [B, Matrix.mul_assoc, Matrix.conjTranspose_mul]



/-- For an arbitrary complex input matrix, summing over the first
(leftmost) measurement outcome leaves the first POVM's nonselective
Kraus action on the branch formed by the ten retained later Kraus
operators. This extends the eleven-stage density-state first-outcome
marginal to arbitrary matrices.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite general POVMs with positive effects; fixed
outcomes at the later ten stages; and an arbitrary complex input matrix.
No positivity, Hermiticity, trace normalization, commutativity,
invertibility, or full-rank assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eleven_stage_first_outcome_marginal_arbitrary_matrix
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (l : lam) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (Y : Matrix ι ι ℂ) :
    let B := (((((((((finiteGeneralPOVMKraus N l *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u);
    (∑ k,
      ((finiteGeneralPOVMKraus M k * B) * Y) *
        (finiteGeneralPOVMKraus M k * B)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (B * Y * Bᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  let B := (((((((((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u)
  calc
    (∑ k,
      ((finiteGeneralPOVMKraus M k * B) * Y) *
        (finiteGeneralPOVMKraus M k * B)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (B * Y * Bᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.conjTranspose_mul]
          simp [B, Matrix.mul_assoc, Matrix.conjTranspose_mul]


/-- The scalar-probability marginal obtained by forgetting the first
outcome of an eleven-stage finite general-POVM experiment. Summing
the joint branch probabilities over the first result equals the
real trace of the first POVM's nonselective Kraus action on the
unnormalized branch formed by the ten retained later outcomes.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eleven_stage_first_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (l : lam) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (ρ : FiniteGeneralDensityState ι) :
    let B := (((((((((finiteGeneralPOVMKraus N l *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u);
    (∑ k,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * B) * ρ.matrix *
          (finiteGeneralPOVMKraus M k * B)ᴴ)).re) =
      (Matrix.trace
        (∑ k, finiteGeneralPOVMKraus M k *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ)).re := by
  classical
  let B := (((((((((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u)
  calc
    (∑ k,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * B) * ρ.matrix *
          (finiteGeneralPOVMKraus M k * B)ᴴ)).re) =
      (Matrix.trace
        (∑ k,
          (finiteGeneralPOVMKraus M k * B) * ρ.matrix *
            (finiteGeneralPOVMKraus M k * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (∑ k, finiteGeneralPOVMKraus M k *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eleven_stage_first_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V) (W := W) (X := X)
              (l := l) (m := m) (n := n) (o := o)
              (p := p) (q := q) (r := r) (s := s)
              (t := t) (u := u) (ρ := ρ)
          have htrace := congrArg
            (fun Z : Matrix ι ι ℂ => (Matrix.trace Z).re) h
          simpa [B] using htrace


/-- The six-stage finite general-POVM selective-matrix marginal
obtained by forgetting the sixth (last) measurement outcome.
Summing over the final Kraus operators replaces that selected
operation by the sixth measurement's nonselective channel on the
unnormalized branch produced by the first five selected outcomes.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_six_stage_last_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (l : lam) (m : nu) (n : xi) (o : omega)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ p,
      (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
          finiteGeneralPOVMKraus S p) * ρ.matrix *
        (((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p)ᴴ) =
      (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
        finiteGeneralNonselectiveMatrix S ρ *
        (((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o)ᴴ)) := by
  classical
  let A := ((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o)
  calc
    (∑ p,
        (A * finiteGeneralPOVMKraus S p) * ρ.matrix *
          (A * finiteGeneralPOVMKraus S p)ᴴ) =
        ∑ p, A *
          (finiteGeneralPOVMKraus S p * ρ.matrix *
            (finiteGeneralPOVMKraus S p)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ p,
          finiteGeneralPOVMKraus S p * ρ.matrix *
            (finiteGeneralPOVMKraus S p)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = A * finiteGeneralNonselectiveMatrix S ρ * Aᴴ := by
          rfl
    _ = (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
        finiteGeneralNonselectiveMatrix S ρ *
        (((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o)ᴴ)) := by
          rfl


/-- The eleven-stage finite general-POVM selective-matrix marginal
obtained by forgetting the second measurement outcome. Summing over
the second result inserts its nonselective Kraus channel between the
retained first-stage operation and the selected nine-stage suffix.
The equality is at the unnormalized matrix level and preserves the
disturbance caused by the unobserved second measurement.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eleven_stage_second_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k;
    let B := ((((((((finiteGeneralPOVMKraus P m *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u);
    (∑ l,
      (((A * finiteGeneralPOVMKraus N l) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)) =
      A *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) *
        Aᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k
  let B := ((((((((finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u)
  calc
    (∑ l,
        ((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ) =
      ∑ l, A *
        (finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ l, finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for the second outcome
of an eleven-stage finite general-POVM experiment. Summing the joint
probabilities over the second outcome inserts the second measurement's
nonselective Kraus channel between the retained first-stage operation
and the selected nine-stage suffix. This is the scalar counterpart
of the eleven-stage selective-matrix marginal and preserves the
unnormalized state disturbance.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eleven_stage_second_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k;
    let B := ((((((((finiteGeneralPOVMKraus P m *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u);
    (∑ l,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := finiteGeneralPOVMKraus M k
  let B := ((((((((finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u)
  calc
    (∑ l,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ l,
          ((A * finiteGeneralPOVMKraus N l) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eleven_stage_second_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V) (W := W) (X := X)
              (k := k) (m := m) (n := n) (o := o)
              (p := p) (q := q) (r := r) (s := s)
              (t := t) (u := u) (ρ := ρ)
          have htrace := congrArg
            (fun Z : Matrix ι ι ℂ => (Matrix.trace Z).re) h
          simpa [A, B] using htrace


/-- Summing over the third outcome in an eleven-stage finite
general-POVM experiment inserts the third measurement's nonselective
Kraus channel between the retained two-stage prefix and the selected
eight-stage suffix. The identity is at the unnormalized matrix level,
so the disturbance of the unobserved third measurement is retained.

**Assumptions:** finite coordinate type and eleven finite outcome types;
eleven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eleven_stage_third_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l;
    let B := ((((((((finiteGeneralPOVMKraus Q n *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u));
    (∑ m,
      (((A * finiteGeneralPOVMKraus P m) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)) =
      A *
        (∑ m,
          finiteGeneralPOVMKraus P m *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus P m)ᴴ) *
        Aᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l
  let B := ((((((((finiteGeneralPOVMKraus Q n *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u))
  calc
    (∑ m,
      (((A * finiteGeneralPOVMKraus P m) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)) =
      ∑ m, A *
        (finiteGeneralPOVMKraus P m *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ m, finiteGeneralPOVMKraus P m *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The eleven-stage third-outcome selective-matrix marginal holds
for every complex input matrix. Summing over the third outcome inserts
the third POVM's nonselective Kraus channel between the fixed two-stage
prefix and eight-stage suffix.

**Assumptions:** the eleven finite general POVMs and their finite
outcome instances in the surrounding section, fixed outcomes at stages
1--2 and 4--11, and an arbitrary matrix `A₀ : Matrix ι ι ℂ`.
No positivity, Hermiticity, trace normalization, commutativity,
invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_eleven_stage_third_outcome_marginal_arbitrary_matrix
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (A₀ : Matrix ι ι ℂ) :
    let A := finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l;
    let B := ((((((((finiteGeneralPOVMKraus Q n *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u));
    (∑ m,
      (((A * finiteGeneralPOVMKraus P m) * B) *
        A₀ * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)) =
      A *
        (∑ m,
          finiteGeneralPOVMKraus P m *
            (B * A₀ * Bᴴ) *
            (finiteGeneralPOVMKraus P m)ᴴ) *
        Aᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l
  let B := ((((((((finiteGeneralPOVMKraus Q n *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u))
  calc
    (∑ m,
      (((A * finiteGeneralPOVMKraus P m) * B) *
        A₀ * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)) =
      ∑ m, A *
        (finiteGeneralPOVMKraus P m *
          (B * A₀ * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ m, finiteGeneralPOVMKraus P m *
          (B * A₀ * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The eleven-stage scalar Born-probability marginal obtained by
summing over the third measurement outcome while retaining the first,
second, and fourth through eleventh outcomes. The sum of joint branch
probabilities equals the real trace of the retained two-stage Kraus
prefix surrounding the third POVM's nonselective Kraus channel and
the selected eight-stage suffix.

**Assumptions:** finite coordinate type and eleven finite outcome
types; eleven normalized finite POVMs with positive effects; and an
arbitrary finite density input. No commutation, invertibility,
full-rank, conditional-state normalization, or positive-probability
assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eleven_stage_third_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l;
    let B := ((((((((finiteGeneralPOVMKraus Q n *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u));
    (∑ m,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus P m) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ m,
            finiteGeneralPOVMKraus P m *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus P m)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l
  let B := ((((((((finiteGeneralPOVMKraus Q n *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u))
  calc
    (∑ m,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus P m) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ m,
          (((A * finiteGeneralPOVMKraus P m) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ))).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (A *
            (∑ m,
              finiteGeneralPOVMKraus P m *
                (B * ρ.matrix * Bᴴ) *
                (finiteGeneralPOVMKraus P m)ᴴ) *
            Aᴴ)).re := by
              exact congrArg
                (fun Z : Matrix ι ι ℂ => (Matrix.trace Z).re)
                (finiteGeneralSelectiveMatrix_eleven_stage_third_outcome_marginal
                  M N P Q R S T U V W X k l n o p q r s t u ρ)


/-- The eleven-stage selective-matrix marginal obtained by summing
over the fourth measurement outcome while retaining the first three
and the fifth through eleventh outcomes. The fourth POVM's
nonselective Kraus channel is inserted between the retained
three-stage prefix and the selected seven-stage suffix.

**Assumptions:** finite coordinate type and eleven finite outcome
types; eleven normalized finite POVMs with positive effects; and
an arbitrary finite density input. No commutation, invertibility,
full-rank, conditional-state normalization, or positive-probability
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eleven_stage_fourth_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (m : nu) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (ρ : FiniteGeneralDensityState ι) :
    let A := (finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m;
    let B := (((((((finiteGeneralPOVMKraus R o *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u));
    (∑ n,
      (((A * finiteGeneralPOVMKraus Q n) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)) =
      A *
        (∑ n,
          finiteGeneralPOVMKraus Q n *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus Q n)ᴴ) *
        Aᴴ := by
  classical
  let A := (finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m
  let B := (((((((finiteGeneralPOVMKraus R o *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u))
  calc
    (∑ n,
      (((A * finiteGeneralPOVMKraus Q n) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)) =
      ∑ n, A *
        (finiteGeneralPOVMKraus Q n *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ n, finiteGeneralPOVMKraus Q n *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The eleven-stage fourth-outcome marginal holds for every complex input
matrix, not only density matrices. Summing over the fourth outcome
inserts the fourth POVM's nonselective Kraus channel between the fixed
three-stage prefix and seven-stage suffix.

**Assumptions:** the eleven finite general POVMs and finite outcome
instances already present in the surrounding section, fixed outcomes
at stages 1--3 and 5--11, and an arbitrary matrix `A₀ : Matrix ι ι ℂ`.
No positivity, Hermiticity, trace normalization, commutativity,
invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_eleven_stage_fourth_outcome_marginal_arbitrary_matrix
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (m : nu) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (A₀ : Matrix ι ι ℂ) :
    let A := (finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m;
    let B := (((((((finiteGeneralPOVMKraus R o *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u));
    (∑ n,
      (((A * finiteGeneralPOVMKraus Q n) * B) *
        A₀ * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)) =
      A *
        (∑ n,
          finiteGeneralPOVMKraus Q n *
            (B * A₀ * Bᴴ) *
            (finiteGeneralPOVMKraus Q n)ᴴ) *
        Aᴴ := by
  classical
  let A := (finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m
  let B := (((((((finiteGeneralPOVMKraus R o *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u))
  calc
    (∑ n,
      (((A * finiteGeneralPOVMKraus Q n) * B) *
        A₀ * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)) =
      ∑ n, A *
        (finiteGeneralPOVMKraus Q n *
          (B * A₀ * Bᴴ) *
          (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ n, finiteGeneralPOVMKraus Q n *
          (B * A₀ * Bᴴ) *
          (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal obtained by summing over
the fourth outcome of an eleven-stage finite general-POVM experiment.
The real trace probability retains the first three and fifth through
eleventh selected outcomes, with the fourth POVM's nonselective Kraus
channel inserted between the three-stage prefix and seven-stage suffix.

**Assumptions:** finite coordinate type and eleven finite outcome
types; eleven normalized finite POVMs with positive effects; and an
arbitrary finite density input. No commutation, invertibility,
full-rank, conditional-state normalization, or positive-probability
assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eleven_stage_fourth_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (X : FiniteGeneralPOVM ι rho)
    (k : κ) (l : lam) (m : nu) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : chi)
    (t : psi) (u : rho)
    (ρ : FiniteGeneralDensityState ι) :
    let A := (finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m;
    let B := (((((((finiteGeneralPOVMKraus R o *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s) *
      finiteGeneralPOVMKraus W t) *
      finiteGeneralPOVMKraus X u));
    (∑ n,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus Q n) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ n,
            finiteGeneralPOVMKraus Q n *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus Q n)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := (finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m
  let B := (((((((finiteGeneralPOVMKraus R o *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s) *
    finiteGeneralPOVMKraus W t) *
    finiteGeneralPOVMKraus X u))
  calc
    (∑ n,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus Q n) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ n,
          (((A * finiteGeneralPOVMKraus Q n) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ))).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ n,
            finiteGeneralPOVMKraus Q n *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus Q n)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eleven_stage_fourth_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V)
              (W := W) (X := X)
              (k := k) (l := l) (m := m) (o := o)
              (p := p) (q := q) (r := r) (s := s)
              (t := t) (u := u) (ρ := ρ)
          have htrace := congrArg
            (fun Z : Matrix ι ι ℂ => (Matrix.trace Z).re) h
          simpa [A, B] using htrace


/-- The scalar Born-probability marginal for a six-stage finite
general-POVM experiment obtained by forgetting the final outcome.
Summing the sixth-stage joint probabilities gives the probability
of the first five retained outcomes with the sixth measurement
replaced by its nonselective Lüders channel.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_six_stage_last_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (l : lam) (m : nu) (n : xi) (o : omega)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ p,
      (Matrix.trace
        ((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p) * ρ.matrix *
          ((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
              finiteGeneralPOVMKraus S p)ᴴ))).re) =
      (Matrix.trace
        (((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
          finiteGeneralNonselectiveMatrix S ρ *
          (((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o)ᴴ))).re := by
  calc
    (∑ p,
        (Matrix.trace
          ((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
              finiteGeneralPOVMKraus S p) * ρ.matrix *
            ((((((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p)ᴴ))).re) =
        (Matrix.trace
          (∑ p,
            ((((((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p) * ρ.matrix *
              ((((((finiteGeneralPOVMKraus M k *
                  finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus S p)ᴴ)))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
            finiteGeneralNonselectiveMatrix S ρ *
            (((((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o)ᴴ))).re := by
          rw [finiteGeneralSelectiveMatrix_six_stage_last_outcome_marginal]

/-- The six-stage finite general-POVM selective-matrix marginal
obtained by forgetting the first (leftmost) measurement outcome while
retaining the other five selected outcomes. Summing the first-stage
Kraus operators leaves their nonselective action on the branch formed
by the five retained Kraus operators.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_six_stage_first_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (l : lam) (m : nu) (n : xi) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k, ((finiteGeneralPOVMKraus M k * ((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)) * ρ.matrix *
        (finiteGeneralPOVMKraus M k * ((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p))ᴴ)) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * ρ.matrix * ((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)ᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  let A := ((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)
  calc
    (∑ k, ((finiteGeneralPOVMKraus M k * A) * ρ.matrix *
        (finiteGeneralPOVMKraus M k * A)ᴴ)) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (A * ρ.matrix * Aᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = ∑ k, finiteGeneralPOVMKraus M k *
          (((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * ρ.matrix * ((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
          rfl


/-- The six-stage finite general-POVM selective-matrix marginal
obtained by forgetting the third measurement outcome while retaining
the first, second, fourth, fifth, and sixth selected outcomes. Summing
the third-stage Kraus operators inserts that measurement's
nonselective operation between the retained two-stage prefix and
three-stage suffix.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_six_stage_third_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (l : lam) (n : xi) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ m,
      (((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          ((finiteGeneralPOVMKraus Q n *
              finiteGeneralPOVMKraus R o) *
              finiteGeneralPOVMKraus S p)) *
        ρ.matrix *
        (((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
              ((finiteGeneralPOVMKraus Q n *
                  finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus S p)))ᴴ)) =
      (finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
        (∑ m,
          finiteGeneralPOVMKraus P m *
            (((finiteGeneralPOVMKraus Q n *
                finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p) *
              ρ.matrix *
              (((finiteGeneralPOVMKraus Q n *
                  finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus S p)ᴴ)) *
            (finiteGeneralPOVMKraus P m)ᴴ) *
        (finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l)ᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l
  let B := (finiteGeneralPOVMKraus Q n *
    finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p
  calc
    (∑ m,
        ((A * finiteGeneralPOVMKraus P m) * B) * ρ.matrix *
          ((A * finiteGeneralPOVMKraus P m) * B)ᴴ) =
      ∑ m, A *
        (finiteGeneralPOVMKraus P m *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ m,
          finiteGeneralPOVMKraus P m *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = (finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
        (∑ m,
          finiteGeneralPOVMKraus P m *
            (((finiteGeneralPOVMKraus Q n *
                finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p) *
              ρ.matrix *
              (((finiteGeneralPOVMKraus Q n *
                  finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus S p)ᴴ)) *
            (finiteGeneralPOVMKraus P m)ᴴ) *
        (finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l)ᴴ := by
            rfl



/-- The scalar Born-probability marginal for a six-stage finite
general-POVM experiment obtained by forgetting the third outcome while
retaining the first, second, fourth, fifth, and sixth selected outcomes.
Summing the joint probabilities over the third-stage outcomes gives
the trace probability of the retained branch with the third
measurement's nonselective Kraus channel inserted between the retained
two-stage prefix and two-stage suffix. This is the scalar counterpart
of `finiteGeneralSelectiveMatrix_six_stage_third_outcome_marginal`.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary finite
density input. No commutation, invertibility, full-rank, conditional-state
normalization, or positive-probability assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_six_stage_third_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (l : lam) (n : xi) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ m,
      (Matrix.trace
        ((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p)) * ρ.matrix *
          (((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
              ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p)))ᴴ))).re) =
      (Matrix.trace
        (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          (∑ m,
            finiteGeneralPOVMKraus P m *
              (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p) * ρ.matrix *
                (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus S p)ᴴ)) *
              (finiteGeneralPOVMKraus P m)ᴴ) *
          (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ))).re := by
  classical
  let A := finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l
  let B := (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p
  calc
    (∑ m,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus P m) * B) * ρ.matrix *
          ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re) =
        (Matrix.trace
          (∑ m,
            ((A * finiteGeneralPOVMKraus P m) * B) * ρ.matrix *
              ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re := by
                rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (A *
            (∑ m,
              finiteGeneralPOVMKraus P m * (B * ρ.matrix * Bᴴ) *
                (finiteGeneralPOVMKraus P m)ᴴ) *
            Aᴴ)).re := by
                have h :=
                  finiteGeneralSelectiveMatrix_six_stage_third_outcome_marginal
                    (M := M) (N := N) (P := P) (Q := Q) (R := R) (S := S)
                    (k := k) (l := l) (n := n) (o := o) (p := p) (ρ := ρ)
                have htrace := congrArg
                  (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
                simpa [A, B] using htrace
    _ = (Matrix.trace
          (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            (∑ m,
              finiteGeneralPOVMKraus P m *
                (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus S p) * ρ.matrix *
                  (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus S p)ᴴ)) *
                (finiteGeneralPOVMKraus P m)ᴴ) *
            (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ))).re := by
                rfl



/-- The six-stage finite general-POVM selective-matrix marginal
obtained by forgetting the fourth measurement outcome while retaining
the first three and the final two selected outcomes. Summing over the
fourth-stage Kraus operators inserts that measurement's nonselective
operation between the retained three-stage prefix and two-stage suffix.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_six_stage_fourth_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (l : lam) (m : nu) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ n,
      (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          (finiteGeneralPOVMKraus R o *
            finiteGeneralPOVMKraus S p)) *
        ρ.matrix *
        ((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            (finiteGeneralPOVMKraus R o *
              finiteGeneralPOVMKraus S p)))ᴴ))) =
      ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
        (∑ n,
          finiteGeneralPOVMKraus Q n *
            ((finiteGeneralPOVMKraus R o *
                finiteGeneralPOVMKraus S p) *
              ρ.matrix *
              (finiteGeneralPOVMKraus R o *
                finiteGeneralPOVMKraus S p)ᴴ) *
            (finiteGeneralPOVMKraus Q n)ᴴ) *
        (((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m)ᴴ) := by
  classical
  let A := (finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m
  let B := finiteGeneralPOVMKraus R o * finiteGeneralPOVMKraus S p
  calc
    (∑ n,
        ((A * finiteGeneralPOVMKraus Q n) * B) * ρ.matrix *
          ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ) =
      ∑ n, A *
        (finiteGeneralPOVMKraus Q n * (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ n,
          finiteGeneralPOVMKraus Q n * (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
        (∑ n,
          finiteGeneralPOVMKraus Q n *
            ((finiteGeneralPOVMKraus R o *
                finiteGeneralPOVMKraus S p) *
              ρ.matrix *
              (finiteGeneralPOVMKraus R o *
                finiteGeneralPOVMKraus S p)ᴴ) *
            (finiteGeneralPOVMKraus Q n)ᴴ) *
        (((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m)ᴴ) := by
            rfl


/-- The six-stage scalar Born-probability marginal obtained by
forgetting the fourth measurement outcome while retaining the first
three and the final two selected outcomes. The unobserved fourth
measurement remains as its nonselective Kraus operation between the
retained prefix and suffix. -/
theorem finiteGeneralMixedOutcomeProbability_six_stage_fourth_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (l : lam) (m : nu) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ n,
      (Matrix.trace
        (((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            (finiteGeneralPOVMKraus R o *
              finiteGeneralPOVMKraus S p)) *
          ρ.matrix *
          (((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
              (finiteGeneralPOVMKraus R o *
                finiteGeneralPOVMKraus S p)))ᴴ)).re) =
      (Matrix.trace
        ((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
          (∑ n,
            finiteGeneralPOVMKraus Q n *
              ((finiteGeneralPOVMKraus R o *
                  finiteGeneralPOVMKraus S p) *
                ρ.matrix *
                (finiteGeneralPOVMKraus R o *
                  finiteGeneralPOVMKraus S p)ᴴ) *
              (finiteGeneralPOVMKraus Q n)ᴴ)) *
          (((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m)ᴴ))).re := by
  classical
  let A := (finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m
  let B := finiteGeneralPOVMKraus R o * finiteGeneralPOVMKraus S p
  calc
    (∑ n,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus Q n) * B) *
          ρ.matrix *
          ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ n,
          ((A * finiteGeneralPOVMKraus Q n) * B) *
            ρ.matrix *
            ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ n,
            finiteGeneralPOVMKraus Q n *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus Q n)ᴴ) *
          Aᴴ)).re := by
            have h :=
              finiteGeneralSelectiveMatrix_six_stage_fourth_outcome_marginal
                (M := M) (N := N) (P := P) (Q := Q) (R := R) (S := S)
                (k := k) (l := l) (m := m) (o := o) (p := p) (ρ := ρ)
            have htrace := congrArg
              (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
            simpa [A, B] using htrace
    _ = (Matrix.trace
        ((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
          (∑ n,
            finiteGeneralPOVMKraus Q n *
              ((finiteGeneralPOVMKraus R o *
                  finiteGeneralPOVMKraus S p) *
                ρ.matrix *
                (finiteGeneralPOVMKraus R o *
                  finiteGeneralPOVMKraus S p)ᴴ) *
              (finiteGeneralPOVMKraus Q n)ᴴ)) *
          (((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m)ᴴ))).re := by
                rfl


/-- The six-stage finite general-POVM selective-matrix marginal
obtained by forgetting the fifth measurement outcome while retaining
the first four and the final selected outcome. Summing the fifth-stage
Kraus operators inserts its nonselective operation between the
four-stage prefix and the retained final operation. -/
theorem finiteGeneralSelectiveMatrix_six_stage_fifth_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (l : lam) (m : nu) (n : xi) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ o,
      (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
          finiteGeneralPOVMKraus S p) *
        ρ.matrix *
        ((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p)ᴴ) =
      (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
        (∑ o,
          finiteGeneralPOVMKraus R o *
            (finiteGeneralPOVMKraus S p * ρ.matrix *
              (finiteGeneralPOVMKraus S p)ᴴ) *
            (finiteGeneralPOVMKraus R o)ᴴ)) *
        (((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n)ᴴ)))) := by
  classical
  let A := ((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n))
  let B := finiteGeneralPOVMKraus S p
  calc
    (∑ o,
        ((A * finiteGeneralPOVMKraus R o) * B) * ρ.matrix *
          ((A * finiteGeneralPOVMKraus R o) * B)ᴴ) =
      ∑ o, A *
        (finiteGeneralPOVMKraus R o * (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus R o)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro o ho
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ o,
          finiteGeneralPOVMKraus R o *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus R o)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
        (∑ o,
          finiteGeneralPOVMKraus R o *
            (finiteGeneralPOVMKraus S p * ρ.matrix *
              (finiteGeneralPOVMKraus S p)ᴴ) *
            (finiteGeneralPOVMKraus R o)ᴴ)) *
        (((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n)ᴴ))) := by
            rfl



/-- The six-stage scalar Born-probability marginal obtained by
forgetting the fifth measurement outcome while retaining the first
four and the final selected outcome. Summing the joint probabilities
over the fifth outcome inserts its nonselective Kraus operation
between the four-stage prefix and the retained final operation. This
is the scalar counterpart of
`finiteGeneralSelectiveMatrix_six_stage_fifth_outcome_marginal`.

**Assumptions:** finite coordinate type and six finite outcome types;
six normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_six_stage_fifth_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (l : lam) (m : nu) (n : xi) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ o, (Matrix.trace
        ((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) *
          ρ.matrix *
          ((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)ᴴ))).re) =
      (Matrix.trace
        ((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
          (∑ o, finiteGeneralPOVMKraus R o *
            (finiteGeneralPOVMKraus S p * ρ.matrix *
              (finiteGeneralPOVMKraus S p)ᴴ) *
            (finiteGeneralPOVMKraus R o)ᴴ) *
          (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n)ᴴ)).re := by
  classical
  let A := (((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n)
  let B := finiteGeneralPOVMKraus S p
  calc
    (∑ o,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus R o) * B) *
          ρ.matrix *
          ((A * finiteGeneralPOVMKraus R o) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ o,
          ((A * finiteGeneralPOVMKraus R o) * B) *
            ρ.matrix *
            ((A * finiteGeneralPOVMKraus R o) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ o,
            finiteGeneralPOVMKraus R o *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus R o)ᴴ) *
          Aᴴ)).re := by
            have h :=
              finiteGeneralSelectiveMatrix_six_stage_fifth_outcome_marginal
                (M := M) (N := N) (P := P) (Q := Q) (R := R) (S := S)
                (k := k) (l := l) (m := m) (n := n) (p := p) (ρ := ρ)
            have htrace := congrArg
              (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
            simpa [A, B] using htrace
    _ = (Matrix.trace
        ((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
          (∑ o, finiteGeneralPOVMKraus R o *
            (finiteGeneralPOVMKraus S p * ρ.matrix *
              (finiteGeneralPOVMKraus S p)ᴴ) *
            (finiteGeneralPOVMKraus R o)ᴴ) *
          (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n)ᴴ)).re := by
                rfl


/-- The six-stage finite general-POVM selective-matrix marginal
obtained by forgetting the second measurement outcome while retaining
the first, third, fourth, fifth, and sixth selected outcomes. Summing
the second-stage Kraus operators inserts that measurement's
nonselective operation between the retained first-stage operation and
the branch formed by the final four selected operators.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_six_stage_second_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (m : nu) (n : xi) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ l, (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)) * ρ.matrix *
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p))ᴴ)) =
      finiteGeneralPOVMKraus M k *
        (∑ l, finiteGeneralPOVMKraus N l *
            ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * ρ.matrix * (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k
  let B := (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)
  calc
    (∑ l, (((A * finiteGeneralPOVMKraus N l) * B) * ρ.matrix *
          ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)) =
      ∑ l, A * (finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A * (∑ l, finiteGeneralPOVMKraus N l *
            (B * ρ.matrix * Bᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = finiteGeneralPOVMKraus M k *
          (∑ l, finiteGeneralPOVMKraus N l *
              ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * ρ.matrix * (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
            rfl


/-- The scalar Born-probability marginal for a six-stage finite
general-POVM experiment obtained by forgetting the first outcome.
Summing the joint probabilities over the first measurement's
outcomes equals the trace probability of the retained five-stage
branch after applying the first measurement's nonselective Kraus
operation. This is the scalar counterpart of
`finiteGeneralSelectiveMatrix_six_stage_first_outcome_marginal`.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_six_stage_first_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (l : lam) (m : nu) (n : xi) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k *
          ((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
              finiteGeneralPOVMKraus S p)) * ρ.matrix *
          (finiteGeneralPOVMKraus M k *
            ((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p))ᴴ)).re) =
      (Matrix.trace
        (∑ k,
          finiteGeneralPOVMKraus M k *
            (((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p) * ρ.matrix *
              ((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus S p)ᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ)).re := by
  classical
  let A := ((((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)
  calc
    (∑ k,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * A) * ρ.matrix *
          (finiteGeneralPOVMKraus M k * A)ᴴ)).re) =
      (Matrix.trace
        (∑ k,
          (finiteGeneralPOVMKraus M k * A) * ρ.matrix *
            (finiteGeneralPOVMKraus M k * A)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (∑ k,
          finiteGeneralPOVMKraus M k *
            (A * ρ.matrix * Aᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ)).re := by
              have h :=
                finiteGeneralSelectiveMatrix_six_stage_first_outcome_marginal
                  (M := M) (N := N) (P := P) (Q := Q) (R := R) (S := S)
                  (l := l) (m := m) (n := n) (o := o) (p := p) (ρ := ρ)
              have htrace := congrArg
                (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
              simpa [A] using htrace


/-- The scalar Born-probability marginal for a six-stage finite
general-POVM experiment obtained by forgetting the second outcome.
Summing the joint probabilities over the second measurement's
outcomes equals the trace probability of the retained first, third,
fourth, fifth, and sixth outcomes with the second measurement's
nonselective Kraus operation inserted between the first selected
operator and the retained suffix. This is the scalar counterpart of
`finiteGeneralSelectiveMatrix_six_stage_second_outcome_marginal`.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; and an arbitrary
finite density input. No conditional-state normalization,
positive-probability, commutation, invertibility, or full-rank
assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_six_stage_second_outcome_marginal
    {lam nu xi omega tau : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (k : κ) (m : nu) (n : xi) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ l,
      (Matrix.trace
        (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
              finiteGeneralPOVMKraus S p)) * ρ.matrix *
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus S p))ᴴ)).re) =
      (Matrix.trace
        (finiteGeneralPOVMKraus M k *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus S p) * ρ.matrix *
                ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus S p)ᴴ))) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ)).re := by
  classical
  let B := (((finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p)
  calc
    (∑ l,
      (Matrix.trace
        (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ l,
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * B) *
            ρ.matrix *
            ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (finiteGeneralPOVMKraus M k *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ)).re := by
              have h :=
                finiteGeneralSelectiveMatrix_six_stage_second_outcome_marginal
                  (M := M) (N := N) (P := P) (Q := Q) (R := R) (S := S)
                  (k := k) (m := m) (n := n) (o := o) (p := p) (ρ := ρ)
              have htrace := congrArg
                (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
              simpa [B] using htrace


theorem finiteGeneralPOVMLudersChannel_commute_of_kraus_commute
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (A : Matrix ι ι ℂ)
    (hcomm : ∀ i j,
      finiteGeneralPOVMKraus M i * finiteGeneralPOVMKraus N j =
        finiteGeneralPOVMKraus N j * finiteGeneralPOVMKraus M i) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel N A) =
      finiteGeneralPOVMLudersChannel N
        (finiteGeneralPOVMLudersChannel M A) := by
  rw [finiteGeneralPOVMLudersChannel_compose_eq_product_kraus
    (M := M) (N := N) (A := A)]
  rw [finiteGeneralPOVMLudersChannel_compose_eq_product_kraus
    (M := N) (N := M) (A := A)]
  change
    (∑ ij : κ × lam,
      (finiteGeneralPOVMKraus M ij.1 *
        finiteGeneralPOVMKraus N ij.2) * A *
        ((finiteGeneralPOVMKraus M ij.1 *
          finiteGeneralPOVMKraus N ij.2)ᴴ)) =
    ∑ ji : lam × κ,
      (finiteGeneralPOVMKraus N ji.1 *
        finiteGeneralPOVMKraus M ji.2) * A *
        ((finiteGeneralPOVMKraus N ji.1 *
          finiteGeneralPOVMKraus M ji.2)ᴴ)
  simp_rw [Matrix.conjTranspose_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h := hcomm j i
  have hstar := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul] at hstar
  rw [h, hstar]


/-- The output of a finite general-POVM Lüders channel commutes with
each square-root Kraus operator when the input commutes with the whole
Kraus family and the family is pairwise commuting.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects, encoded by `FiniteGeneralPOVM`;
an arbitrary complex input matrix commuting with every Kraus operator;
and pairwise commutation of all Kraus operators. No positivity,
Hermiticity, or trace-normalization assumption is imposed on the input.
-/ 
theorem finiteGeneralPOVMLudersChannel_output_commutes_with_kraus_of_commuting_input
    (M : FiniteGeneralPOVM ι κ) (A : Matrix ι ι ℂ)
    (hinput : ∀ i,
      finiteGeneralPOVMKraus M i * A = A * finiteGeneralPOVMKraus M i)
    (hcomm : ∀ i j,
      finiteGeneralPOVMKraus M i * finiteGeneralPOVMKraus M j =
        finiteGeneralPOVMKraus M j * finiteGeneralPOVMKraus M i) :
    ∀ i,
      finiteGeneralPOVMKraus M i *
        finiteGeneralPOVMLudersChannel M A =
      finiteGeneralPOVMLudersChannel M A *
        finiteGeneralPOVMKraus M i := by
  classical
  intro i
  have hself (j : κ) :
      (finiteGeneralPOVMKraus M j)ᴴ =
        finiteGeneralPOVMKraus M j := by
    simp only [finiteGeneralPOVMKraus]
    exact (M.effects_positive j).posSemidef_sqrt.isHermitian.eq
  change
    finiteGeneralPOVMKraus M i *
        (∑ j, finiteGeneralPOVMKraus M j * A *
          (finiteGeneralPOVMKraus M j)ᴴ) =
      (∑ j, finiteGeneralPOVMKraus M j * A *
        (finiteGeneralPOVMKraus M j)ᴴ) *
          finiteGeneralPOVMKraus M i
  calc
    finiteGeneralPOVMKraus M i *
        (∑ j, finiteGeneralPOVMKraus M j * A *
          (finiteGeneralPOVMKraus M j)ᴴ) =
      ∑ j, finiteGeneralPOVMKraus M i *
        (finiteGeneralPOVMKraus M j * A *
          (finiteGeneralPOVMKraus M j)ᴴ) := by
            rw [Matrix.mul_sum]
    _ = ∑ j,
        (finiteGeneralPOVMKraus M j * A *
          (finiteGeneralPOVMKraus M j)ᴴ) *
            finiteGeneralPOVMKraus M i := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hself j]
          calc
            finiteGeneralPOVMKraus M i *
                (finiteGeneralPOVMKraus M j * A *
                  finiteGeneralPOVMKraus M j) =
              (finiteGeneralPOVMKraus M i *
                finiteGeneralPOVMKraus M j) * A *
                  finiteGeneralPOVMKraus M j := by
                    simp [Matrix.mul_assoc]
            _ = (finiteGeneralPOVMKraus M j *
                finiteGeneralPOVMKraus M i) * A *
                  finiteGeneralPOVMKraus M j := by
                    rw [hcomm i j]
            _ = finiteGeneralPOVMKraus M j *
                (finiteGeneralPOVMKraus M i * A) *
                  finiteGeneralPOVMKraus M j := by
                    simp [Matrix.mul_assoc]
            _ = finiteGeneralPOVMKraus M j *
                (A * finiteGeneralPOVMKraus M i) *
                  finiteGeneralPOVMKraus M j := by
                    rw [hinput i]
            _ = finiteGeneralPOVMKraus M j * A *
                (finiteGeneralPOVMKraus M i *
                  finiteGeneralPOVMKraus M j) := by
                    simp [Matrix.mul_assoc]
            _ = finiteGeneralPOVMKraus M j * A *
                (finiteGeneralPOVMKraus M j *
                  finiteGeneralPOVMKraus M i) := by
                    rw [hcomm i j]
            _ = (finiteGeneralPOVMKraus M j * A *
                finiteGeneralPOVMKraus M j) *
                  finiteGeneralPOVMKraus M i := by
                    simp [Matrix.mul_assoc]
    _ = (∑ j, finiteGeneralPOVMKraus M j * A *
        (finiteGeneralPOVMKraus M j)ᴴ) *
          finiteGeneralPOVMKraus M i := by
            rw [Matrix.sum_mul]


/-- The finite general-POVM Lüders channel is a bimodule map over
the common commutant of its square-root Kraus family: left and right
multiplication by operators commuting with every Kraus operator can
be moved outside the channel.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects, encoded by `FiniteGeneralPOVM`;
arbitrary complex matrices A, L, and R; and the explicit commutation
relations of L and R with every square-root Kraus operator. No
positivity, Hermiticity, invertibility, or unitarity assumption is
imposed on A, L, or R.
-/
theorem finiteGeneralPOVMLudersChannel_bimodule_of_commuting_factors
    (M : FiniteGeneralPOVM ι κ)
    (A L R : Matrix ι ι ℂ)
    (hleft : ∀ i,
      finiteGeneralPOVMKraus M i * L =
        L * finiteGeneralPOVMKraus M i)
    (hright : ∀ i,
      finiteGeneralPOVMKraus M i * R =
        R * finiteGeneralPOVMKraus M i) :
    finiteGeneralPOVMLudersChannel M (L * A * R) =
      L * finiteGeneralPOVMLudersChannel M A * R := by
  classical
  have hself (i : κ) :
      (finiteGeneralPOVMKraus M i)ᴴ =
        finiteGeneralPOVMKraus M i := by
    simp only [finiteGeneralPOVMKraus]
    exact (M.effects_positive i).posSemidef_sqrt.isHermitian.eq
  change
    (∑ i, finiteGeneralPOVMKraus M i *
      (L * A * R) * (finiteGeneralPOVMKraus M i)ᴴ) =
    L * (∑ i, finiteGeneralPOVMKraus M i * A *
      (finiteGeneralPOVMKraus M i)ᴴ) * R
  simp_rw [hself]
  calc
    (∑ i, finiteGeneralPOVMKraus M i *
      (L * A * R) * finiteGeneralPOVMKraus M i) =
    ∑ i, L * (finiteGeneralPOVMKraus M i * A *
      finiteGeneralPOVMKraus M i) * R := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          finiteGeneralPOVMKraus M i *
              (L * A * R) * finiteGeneralPOVMKraus M i =
            (finiteGeneralPOVMKraus M i * L) * A *
              (R * finiteGeneralPOVMKraus M i) := by
                simp [Matrix.mul_assoc]
          _ = (L * finiteGeneralPOVMKraus M i) * A *
              (finiteGeneralPOVMKraus M i * R) := by
                rw [hleft i, (hright i).symm]
          _ = L * (finiteGeneralPOVMKraus M i * A *
              finiteGeneralPOVMKraus M i) * R := by
                simp [Matrix.mul_assoc]
    _ = L * (∑ i, finiteGeneralPOVMKraus M i * A *
        finiteGeneralPOVMKraus M i) * R := by
          rw [Matrix.mul_sum, Matrix.sum_mul]


/-- A finite general-POVM Lüders channel is idempotent when its
square-root Kraus operators form an orthogonal family of projections.
Thus the general-POVM channel reduces to a projective dephasing map
under these explicit spectral conditions.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects, encoded by `FiniteGeneralPOVM`;
and each square-root Kraus operator is idempotent and pairwise
orthogonal for distinct outcomes. Self-adjointness of the Kraus
operators follows from positivity of the POVM effects. The input is
an arbitrary complex matrix; no positivity, Hermiticity, or
trace-normalization premise is imposed.
-/
theorem finiteGeneralPOVMLudersChannel_idempotent_of_orthogonal_projector_kraus
    (M : FiniteGeneralPOVM ι κ) (A : Matrix ι ι ℂ)
    (hidempotent : ∀ k,
      finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus M k =
        finiteGeneralPOVMKraus M k)
    (horthogonal : ∀ k l, k ≠ l →
      finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus M l = 0) :
    finiteGeneralPOVMLudersChannel M
        (finiteGeneralPOVMLudersChannel M A) =
      finiteGeneralPOVMLudersChannel M A := by
  have hself : ∀ k,
      (finiteGeneralPOVMKraus M k)ᴴ =
        finiteGeneralPOVMKraus M k := by
    intro k
    simp only [finiteGeneralPOVMKraus]
    exact (M.effects_positive k).posSemidef_sqrt.isHermitian.eq
  change
    finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M)
      (finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) A) =
    finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) A
  exact finiteProjectiveLudersChannel_idempotent
    (P := finiteGeneralPOVMKraus M) (A := A)
    hself hidempotent horthogonal

/-- Fixed points of a finite general-POVM Lüders channel whose
square-root Kraus operators are orthogonal projections are exactly
the matrices commuting with every such Kraus operator.

This transfers the complete-family fixed-point characterization for
projective Lüders channels to the square-root representation of a
finite general POVM under the explicit projection and orthogonality
hypotheses.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects, encoded by `FiniteGeneralPOVM`;
idempotence of every square-root Kraus operator; and pairwise
orthogonality of distinct Kraus operators. Self-adjointness follows
from positivity, and completeness follows from the POVM Kraus
completeness identity together with idempotence. The matrix input is
arbitrary, with no positivity, Hermiticity, or trace-one assumption.
-/
theorem finiteGeneralPOVMLudersChannel_fixed_iff_commutes_of_orthogonal_projector_kraus
    (M : FiniteGeneralPOVM ι κ) (A : Matrix ι ι ℂ)
    (hidempotent : ∀ k,
      finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus M k =
        finiteGeneralPOVMKraus M k)
    (horthogonal : ∀ k l, k ≠ l →
      finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus M l = 0) :
    finiteGeneralPOVMLudersChannel M A = A ↔
      ∀ k, finiteGeneralPOVMKraus M k * A =
        A * finiteGeneralPOVMKraus M k := by
  have hself : ∀ k,
      (finiteGeneralPOVMKraus M k)ᴴ =
        finiteGeneralPOVMKraus M k := by
    intro k
    simp only [finiteGeneralPOVMKraus]
    exact (M.effects_positive k).posSemidef_sqrt.isHermitian.eq
  have hcomplete :
      (∑ k, finiteGeneralPOVMKraus M k) = 1 := by
    calc
      (∑ k, finiteGeneralPOVMKraus M k) =
          ∑ k, (finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [hself k, hidempotent k]
      _ = 1 := finiteGeneralPOVMKraus_completeness M
  change
    finiteProjectiveLudersChannel (finiteGeneralPOVMKraus M) A = A ↔
      ∀ k, finiteGeneralPOVMKraus M k * A =
        A * finiteGeneralPOVMKraus M k
  exact finiteProjectiveLudersChannel_fixed_iff_commutes
    (P := finiteGeneralPOVMKraus M) (A := A)
    hself hidempotent horthogonal hcomplete


/-- The unnormalized branch obtained by first selecting outcome l of
N and then outcome k of M is represented by the single ordered Kraus
operator K_M(k) * K_N(l). This is the selective, outcome-resolved
counterpart of the nonselective product-Kraus channel composition
law; no commutation or self-adjointness of the product is assumed.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs M and N with positive effects; and an arbitrary complex
input matrix. No positivity, Hermiticity, or trace normalization of
the input is required.
-/
theorem finiteGeneralSelectiveMatrix_two_stage_compose_eq_product_kraus
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (k : κ) (l : lam) (A : Matrix ι ι ℂ) :
    finiteGeneralPOVMKraus M k *
        (finiteGeneralPOVMKraus N l * A *
          (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ =
      (finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) * A *
        ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l)ᴴ) := by
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- Weighting the second selective branch, evaluated on the normalized
post-measurement state of the first outcome, by the first outcome's
probability reconstructs the joint unnormalized two-stage branch.
This is the sequential finite Born-update identity: normalization
between measurements introduces no extra factor in the joint branch.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; a finite density input; and
strict positivity of the first selected outcome probability. No
full-rank or invertibility assumption is imposed on either effect or
the input state.
-/
theorem finiteGeneralSelectiveMatrix_conditional_two_stage_scaled
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (k : κ) (l : lam) (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability N l ρ) :
    (finiteGeneralMixedOutcomeProbability N l ρ : ℂ) •
      finiteGeneralSelectiveMatrix M k
        (finiteGeneralConditionalDensity N l ρ hp) =
      (finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) * ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ) := by
  change
    (finiteGeneralMixedOutcomeProbability N l ρ : ℂ) •
      (finiteGeneralPOVMKraus M k *
        (((1 / finiteGeneralMixedOutcomeProbability N l ρ : ℝ) : ℂ) •
          (finiteGeneralPOVMKraus N l * ρ.matrix *
            (finiteGeneralPOVMKraus N l)ᴴ)) *
        (finiteGeneralPOVMKraus M k)ᴴ) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hp0 : finiteGeneralMixedOutcomeProbability N l ρ ≠ 0 :=
    ne_of_gt hp
  have hscalar :
      (finiteGeneralMixedOutcomeProbability N l ρ : ℂ) *
        ((1 / finiteGeneralMixedOutcomeProbability N l ρ : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hp0]
  rw [hscalar, one_smul]
  exact finiteGeneralSelectiveMatrix_two_stage_compose_eq_product_kraus
    (M := M) (N := N) (k := k) (l := l) (A := ρ.matrix)



/-- The sequential Born rule for two finite general-POVM measurements:
the probability of the first selected outcome multiplied by the
conditional probability of the second selected outcome equals the
joint probability of the ordered two-stage Kraus branch.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; a finite density input; and
strict positivity of the first selected outcome probability, so its
conditional state is defined. No invertibility or full-rank
assumption is imposed on either effect or the input state.
-/
theorem finiteGeneralMixedOutcomeProbability_two_stage_chain_rule
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (k : κ) (l : lam) (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability N l ρ) :
    finiteGeneralMixedOutcomeProbability N l ρ *
      finiteGeneralMixedOutcomeProbability M k
        (finiteGeneralConditionalDensity N l ρ hp) =
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ))).re := by
  have htrace := congrArg Matrix.trace
    (finiteGeneralSelectiveMatrix_conditional_two_stage_scaled
      (M := M) (N := N) (k := k) (l := l) (ρ := ρ) hp)
  rw [Matrix.trace_smul, finiteGeneralSelectiveMatrix_trace] at htrace
  have hreal := congrArg Complex.re htrace
  simpa [Complex.mul_re] using hreal


/-- Marginalizing the second outcome of a sequential pair of finite
general-POVM measurements recovers the probability of the first
selected outcome. Equivalently, the joint Born probabilities of all
second-stage outcomes form a normalized conditional distribution
weighted by the first-stage probability.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; a finite density input; and
strict positivity of the first selected outcome probability, needed
to form the intermediate conditional state. No invertibility or
full-rank assumption is imposed on either effect or the input state.
-/
theorem finiteGeneralMixedOutcomeProbability_two_stage_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (l : lam) (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability N l ρ) :
    (∑ k, (Matrix.trace
      ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        ρ.matrix *
        ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l)ᴴ))).re) =
      finiteGeneralMixedOutcomeProbability N l ρ := by
  calc
    (∑ k, (Matrix.trace
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ))).re) =
        ∑ k, finiteGeneralMixedOutcomeProbability N l ρ *
          finiteGeneralMixedOutcomeProbability M k
            (finiteGeneralConditionalDensity N l ρ hp) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (finiteGeneralMixedOutcomeProbability_two_stage_chain_rule
            (M := M) (N := N) (k := k) (l := l) (ρ := ρ) hp).symm
    _ = finiteGeneralMixedOutcomeProbability N l ρ := by
          rw [← Finset.mul_sum,
            finiteGeneralMixedOutcomeProbability_sum_eq_one]
          simp


/-- Summing over every outcome of the second finite general-POVM
measurement turns the sequential selective branches into the
probability-weighted nonselective output of that second measurement
on the normalized conditional state produced by the first outcome.
This is the matrix-valued marginalization law: unlike scalar
probability marginalization, it retains the post-measurement state
change caused by the second measurement.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; a finite density input; and
strict positivity of the selected first-stage outcome probability,
needed to define its conditional state. No invertibility or
full-rank assumption is imposed on either effect or the input state.
-/
theorem finiteGeneralSelectiveMatrix_two_stage_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (l : lam) (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < finiteGeneralMixedOutcomeProbability N l ρ) :
    (∑ k,
      (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        ρ.matrix *
        ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l)ᴴ)) =
      (finiteGeneralMixedOutcomeProbability N l ρ : ℂ) •
        finiteGeneralNonselectiveMatrix M
          (finiteGeneralConditionalDensity N l ρ hp) := by
  calc
    (∑ k,
        (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ)) =
        ∑ k, (finiteGeneralMixedOutcomeProbability N l ρ : ℂ) •
          finiteGeneralSelectiveMatrix M k
            (finiteGeneralConditionalDensity N l ρ hp) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact (finiteGeneralSelectiveMatrix_conditional_two_stage_scaled
                (M := M) (N := N) (k := k) (l := l) (ρ := ρ) hp).symm
    _ = (finiteGeneralMixedOutcomeProbability N l ρ : ℂ) •
        finiteGeneralNonselectiveMatrix M
          (finiteGeneralConditionalDensity N l ρ hp) := by
            rw [← Finset.smul_sum]
            rfl


/-- Marginalizing the second measurement outcome in a sequential
finite general-POVM experiment leaves the first selected branch
followed by the nonselective state change of the second measurement.
This is the complementary matrix-valued marginal to
`finiteGeneralSelectiveMatrix_two_stage_marginal`: it sums over the
second outcome while retaining the disturbance caused by that
measurement, rather than replacing it by the identity channel.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No positive-probability condition is needed because the
statement uses unnormalized selective branches, and no invertibility,
full-rank, or commutation assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_two_stage_second_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (k : κ) (ρ : FiniteGeneralDensityState ι) :
    (∑ l,
      (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        ρ.matrix *
        ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l)ᴴ)) =
      finiteGeneralPOVMKraus M k * finiteGeneralNonselectiveMatrix N ρ *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  calc
    (∑ l,
        (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ)) =
        ∑ l, finiteGeneralPOVMKraus M k *
          (finiteGeneralPOVMKraus N l * ρ.matrix *
            (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Matrix.conjTranspose_mul]
            simp [Matrix.mul_assoc]
    _ = finiteGeneralPOVMKraus M k *
        (∑ l, finiteGeneralPOVMKraus N l * ρ.matrix *
          (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = finiteGeneralPOVMKraus M k * finiteGeneralNonselectiveMatrix N ρ *
        (finiteGeneralPOVMKraus M k)ᴴ := by
          rfl


/-- Summing the joint Born probabilities over every outcome of the
second measurement gives the probability of the first selected
outcome evaluated after the second measurement's nonselective state
change. In general this need not equal the first-outcome probability
before the second measurement: the identity makes the disturbance
visible at the scalar probability level.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, or positive-probability
assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_two_stage_second_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (k : κ) (ρ : FiniteGeneralDensityState ι) :
    (∑ l,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ))).re) =
      (Matrix.trace
        (finiteGeneralPOVMKraus M k *
          finiteGeneralNonselectiveMatrix N ρ *
          (finiteGeneralPOVMKraus M k)ᴴ)).re := by
  calc
    (∑ l,
        (Matrix.trace
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            ρ.matrix *
            ((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l)ᴴ))).re) =
        (Matrix.trace
          (∑ l,
            (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              ρ.matrix *
              ((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l)ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (finiteGeneralPOVMKraus M k *
            finiteGeneralNonselectiveMatrix N ρ *
            (finiteGeneralPOVMKraus M k)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_two_stage_second_outcome_marginal]


/-- In a three-stage finite general-POVM experiment, summing the
unnormalized selective matrices over every outcome of the last
measurement leaves the ordered product of the first two selected
Kraus operators on both sides of the last measurement's
nonselective output. Thus the last measurement's disturbance is
retained while its classical outcome is forgotten.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state positivity, commutation, invertibility,
or full-rank assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_three_stage_last_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (k : κ) (l : lam) (ρ : FiniteGeneralDensityState ι) :
    (∑ m,
      ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus P m) * ρ.matrix *
        (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m)ᴴ)) =
      (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        finiteGeneralNonselectiveMatrix P ρ *
        (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ := by
  classical
  calc
    (∑ m,
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) * ρ.matrix *
          (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m)ᴴ)) =
        ∑ m, (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          (finiteGeneralPOVMKraus P m * ρ.matrix *
            (finiteGeneralPOVMKraus P m)ᴴ) *
          (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [Matrix.conjTranspose_mul]
            simp [Matrix.mul_assoc]
    _ = (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        (∑ m, finiteGeneralPOVMKraus P m * ρ.matrix *
          (finiteGeneralPOVMKraus P m)ᴴ) *
        (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        finiteGeneralNonselectiveMatrix P ρ *
        (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ := by
          rfl


/-- The three-stage sequential Born rule for finite general-POVM
measurements. The product of the first outcome probability and the
two successive conditional outcome probabilities equals the joint
probability of the ordered three-Kraus branch. The intermediate
conditional states are normalized after each selected outcome, while
the identity reconstructs the unnormalized joint branch exactly.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; a finite density input; strict
positivity of the selected first outcome probability; and strict
positivity of the selected second outcome probability evaluated on
the first conditional state. No invertibility, full-rank, or
commutation assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_three_stage_chain_rule
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (i : κ) (l : lam) (m : mu)
    (ρ : FiniteGeneralDensityState ι)
    (hp₁ : 0 < finiteGeneralMixedOutcomeProbability M i ρ)
    (hp₂ : 0 < finiteGeneralMixedOutcomeProbability N l
      (finiteGeneralConditionalDensity M i ρ hp₁)) :
    finiteGeneralMixedOutcomeProbability M i ρ *
      finiteGeneralMixedOutcomeProbability N l
        (finiteGeneralConditionalDensity M i ρ hp₁) *
      finiteGeneralMixedOutcomeProbability P m
        (finiteGeneralConditionalDensity N l
          (finiteGeneralConditionalDensity M i ρ hp₁) hp₂) =
    (Matrix.trace
      (((finiteGeneralPOVMKraus P m *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M i) * ρ.matrix *
        (((finiteGeneralPOVMKraus P m *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M i)ᴴ))).re := by
  let ρ₁ := finiteGeneralConditionalDensity M i ρ hp₁
  let p₁ := finiteGeneralMixedOutcomeProbability M i ρ
  let p₂ := finiteGeneralMixedOutcomeProbability N l ρ₁
  let X := finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l
  have h23 :=
    finiteGeneralMixedOutcomeProbability_two_stage_chain_rule
      (M := P) (N := N) (k := m) (l := l) (ρ := ρ₁) hp₂
  have hscale :=
    finiteGeneralConditionalDensity_scaled
      (M := M) (k := i) (ρ := ρ) hp₁
  have hmatrix :
      (p₁ : ℂ) • (X * ρ₁.matrix * Xᴴ) =
        (X * finiteGeneralPOVMKraus M i) * ρ.matrix *
          (X * finiteGeneralPOVMKraus M i)ᴴ := by
    calc
      (p₁ : ℂ) • (X * ρ₁.matrix * Xᴴ) =
          X * ((p₁ : ℂ) • ρ₁.matrix) * Xᴴ := by
            simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = X * finiteGeneralSelectiveMatrix M i ρ * Xᴴ := by
            rw [hscale]
      _ = (X * finiteGeneralPOVMKraus M i) * ρ.matrix *
            (X * finiteGeneralPOVMKraus M i)ᴴ := by
              rw [Matrix.conjTranspose_mul]
              simp [X, finiteGeneralSelectiveMatrix, Matrix.mul_assoc, Matrix.conjTranspose_mul]
  have htrace := congrArg Matrix.trace hmatrix
  rw [Matrix.trace_smul] at htrace
  have hreal := congrArg Complex.re htrace
  have hweighted :
      p₁ * (Matrix.trace (X * ρ₁.matrix * Xᴴ)).re =
        (Matrix.trace
          ((X * finiteGeneralPOVMKraus M i) * ρ.matrix *
            (X * finiteGeneralPOVMKraus M i)ᴴ)).re := by
    simpa [Complex.mul_re] using hreal
  calc
    (p₁ * p₂) *
        finiteGeneralMixedOutcomeProbability P m
          (finiteGeneralConditionalDensity N l ρ₁ hp₂) =
      p₁ * (p₂ *
        finiteGeneralMixedOutcomeProbability P m
          (finiteGeneralConditionalDensity N l ρ₁ hp₂)) := by ring
    _ = p₁ * (Matrix.trace (X * ρ₁.matrix * Xᴴ)).re := by
          rw [h23]
    _ = (Matrix.trace
          ((X * finiteGeneralPOVMKraus M i) * ρ.matrix *
            (X * finiteGeneralPOVMKraus M i)ᴴ)).re := hweighted


/-- The four-stage sequential Born rule for finite general-POVM
measurements. The product of the first outcome probability and the
three successive conditional outcome probabilities equals the joint
probability of the ordered four-Kraus branch. Each intermediate state
is normalized after its selected outcome, while the product of the
four probabilities reconstructs the unnormalized branch exactly.

**Assumptions:** finite coordinate and four finite outcome types; four
normalized finite POVMs with positive effects; a finite density input;
and strict positivity of the first, second, and third selected outcome
probabilities at their respective conditional states. No invertibility,
full-rank, or commutation assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_four_stage_chain_rule
    {lam mu nu : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (i : κ) (l : lam) (m : mu) (n : nu)
    (ρ : FiniteGeneralDensityState ι)
    (hp₁ : 0 < finiteGeneralMixedOutcomeProbability M i ρ)
    (hp₂ : 0 < finiteGeneralMixedOutcomeProbability N l
      (finiteGeneralConditionalDensity M i ρ hp₁))
    (hp₃ : 0 < finiteGeneralMixedOutcomeProbability P m
      (finiteGeneralConditionalDensity N l
        (finiteGeneralConditionalDensity M i ρ hp₁) hp₂)) :
    finiteGeneralMixedOutcomeProbability M i ρ *
      finiteGeneralMixedOutcomeProbability N l
        (finiteGeneralConditionalDensity M i ρ hp₁) *
      finiteGeneralMixedOutcomeProbability P m
        (finiteGeneralConditionalDensity N l
          (finiteGeneralConditionalDensity M i ρ hp₁) hp₂) *
      finiteGeneralMixedOutcomeProbability Q n
        (finiteGeneralConditionalDensity P m
          (finiteGeneralConditionalDensity N l
            (finiteGeneralConditionalDensity M i ρ hp₁) hp₂) hp₃) =
    (Matrix.trace
      (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
          (finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M i)) *
          ρ.matrix *
        (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
          (finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M i))ᴴ))).re := by
  let ρ₁ := finiteGeneralConditionalDensity M i ρ hp₁
  let ρ₂ := finiteGeneralConditionalDensity N l ρ₁ hp₂
  let p₁ := finiteGeneralMixedOutcomeProbability M i ρ
  let p₂ := finiteGeneralMixedOutcomeProbability N l ρ₁
  let X := finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m
  let Y := finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M i
  have h34 :=
    finiteGeneralMixedOutcomeProbability_two_stage_chain_rule
      (M := Q) (N := P) (k := n) (l := m) (ρ := ρ₂) hp₃
  have hscale₁ :=
    finiteGeneralConditionalDensity_scaled
      (M := M) (k := i) (ρ := ρ) hp₁
  have hscale₂ :=
    finiteGeneralConditionalDensity_scaled
      (M := N) (k := l) (ρ := ρ₁) hp₂
  have hscale₁₂ :
      ((p₁ * p₂ : ℝ) : ℂ) • ρ₂.matrix =
        Y * ρ.matrix * Yᴴ := by
    calc
      ((p₁ * p₂ : ℝ) : ℂ) • ρ₂.matrix =
          (p₁ : ℂ) • ((p₂ : ℂ) • ρ₂.matrix) := by
            simp only [Complex.ofReal_mul, ← smul_smul]
      _ = (p₁ : ℂ) • finiteGeneralSelectiveMatrix N l ρ₁ := by
            rw [hscale₂]
      _ = finiteGeneralPOVMKraus N l *
            ((p₁ : ℂ) • ρ₁.matrix) *
            (finiteGeneralPOVMKraus N l)ᴴ := by
            simp [finiteGeneralSelectiveMatrix, Matrix.mul_smul,
              Matrix.smul_mul]
      _ = finiteGeneralPOVMKraus N l *
            finiteGeneralSelectiveMatrix M i ρ *
            (finiteGeneralPOVMKraus N l)ᴴ := by
            rw [hscale₁]
      _ = Y * ρ.matrix * Yᴴ := by
            simp [Y, finiteGeneralSelectiveMatrix, Matrix.mul_assoc,
              Matrix.conjTranspose_mul]
  have hmatrix :
      ((p₁ * p₂ : ℝ) : ℂ) •
          (X * ρ₂.matrix * Xᴴ) =
        (X * Y) * ρ.matrix * (X * Y)ᴴ := by
    calc
      ((p₁ * p₂ : ℝ) : ℂ) •
          (X * ρ₂.matrix * Xᴴ) =
        X * (((p₁ * p₂ : ℝ) : ℂ) • ρ₂.matrix) * Xᴴ := by
          simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = X * (Y * ρ.matrix * Yᴴ) * Xᴴ := by
          rw [hscale₁₂]
      _ = (X * Y) * ρ.matrix * (X * Y)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htrace := congrArg Matrix.trace hmatrix
  rw [Matrix.trace_smul] at htrace
  have hreal := congrArg Complex.re htrace
  have hweighted :
      (p₁ * p₂) * (Matrix.trace (X * ρ₂.matrix * Xᴴ)).re =
        (Matrix.trace
          ((X * Y) * ρ.matrix * (X * Y)ᴴ)).re := by
    simpa [Complex.mul_re] using hreal
  calc
    p₁ * p₂ *
        finiteGeneralMixedOutcomeProbability P m ρ₂ *
        finiteGeneralMixedOutcomeProbability Q n
          (finiteGeneralConditionalDensity P m ρ₂ hp₃) =
      (p₁ * p₂) *
        (finiteGeneralMixedOutcomeProbability P m ρ₂ *
          finiteGeneralMixedOutcomeProbability Q n
            (finiteGeneralConditionalDensity P m ρ₂ hp₃)) := by
              ring
    _ = (p₁ * p₂) * (Matrix.trace
          (X * ρ₂.matrix * Xᴴ)).re := by
          rw [h34]
    _ = (Matrix.trace
          ((X * Y) * ρ.matrix * (X * Y)ᴴ)).re := hweighted


/-- In a three-stage finite general-POVM experiment, forgetting the
outcome of the first measurement while retaining the selected outcomes
of the second and third measurements is equivalent to applying the
first measurement's nonselective channel before those two selected
Kraus operators. This is the first-outcome counterpart of the
three-stage last-outcome marginal and preserves the disturbance of
the unobserved first measurement.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state positivity, commutation, invertibility,
full-rank, or positive-probability assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_three_stage_first_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (l : lam) (m : mu) (ρ : FiniteGeneralDensityState ι) :
    (∑ i,
      ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus M i) * ρ.matrix *
        (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M i)ᴴ)) =
      (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
        finiteGeneralNonselectiveMatrix M ρ *
        (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ := by
  classical
  let X := finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l
  calc
    (∑ i,
        (X * finiteGeneralPOVMKraus M i) * ρ.matrix *
          (X * finiteGeneralPOVMKraus M i)ᴴ) =
        ∑ i, X *
          (finiteGeneralPOVMKraus M i * ρ.matrix *
            (finiteGeneralPOVMKraus M i)ᴴ) * Xᴴ := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Matrix.conjTranspose_mul]
          simp [Matrix.mul_assoc]
    _ = X *
        (∑ i, finiteGeneralPOVMKraus M i * ρ.matrix *
          (finiteGeneralPOVMKraus M i)ᴴ) * Xᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = X * finiteGeneralNonselectiveMatrix M ρ * Xᴴ := by
          rfl

/-- The scalar Born-probability marginal corresponding to
`finiteGeneralSelectiveMatrix_three_stage_first_outcome_marginal`.
Summing over the first measurement's outcomes gives the probability
of the two retained later outcomes evaluated after the first
measurement's nonselective channel. Thus the identity records, at the
classical probability level, the disturbance caused by an
unobserved first measurement.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state positivity, commutation, invertibility,
full-rank, or positive-probability assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_three_stage_first_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (l : lam) (m : mu) (ρ : FiniteGeneralDensityState ι) :
    (∑ i,
      (Matrix.trace
        (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M i) * ρ.matrix *
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M i)ᴴ))).re) =
      (Matrix.trace
        ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralNonselectiveMatrix M ρ *
          (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ)).re := by
  calc
    (∑ i,
        (Matrix.trace
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M i) * ρ.matrix *
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M i)ᴴ))).re) =
        (Matrix.trace
          (∑ i,
            ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M i) * ρ.matrix *
              (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M i)ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralNonselectiveMatrix M ρ *
            (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_three_stage_first_outcome_marginal]



/-- In a three-stage finite general-POVM experiment, summing over
the outcomes of the middle measurement while retaining the selected
first and last outcomes is equivalent to applying the middle
measurement's nonselective Kraus sum to the unnormalized first-stage
branch, then applying the selected last Kraus operator. This identifies
the middle-outcome marginal without introducing a normalized
conditional state, and retains the middle measurement's disturbance.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state positivity, commutation, invertibility,
full-rank, or positive-probability assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_three_stage_middle_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (k : κ) (m : mu) (ρ : FiniteGeneralDensityState ι) :
    (∑ l,
      ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus M k) * ρ.matrix *
        (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k)ᴴ)) =
      finiteGeneralPOVMKraus P m *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            (finiteGeneralPOVMKraus M k * ρ.matrix *
              (finiteGeneralPOVMKraus M k)ᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus P m)ᴴ := by
  classical
  let A := finiteGeneralPOVMKraus P m
  let B := finiteGeneralPOVMKraus M k
  calc
    (∑ l,
        ((A * finiteGeneralPOVMKraus N l) * B) * ρ.matrix *
          ((A * finiteGeneralPOVMKraus N l) * B)ᴴ) =
        ∑ l, A *
          (finiteGeneralPOVMKraus N l *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Matrix.conjTranspose_mul]
          simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for a three-stage finite
general-POVM experiment obtained by forgetting the middle outcome.
Summing the joint probabilities over all middle outcomes equals the
Born probability of the retained first and last outcomes with the
middle instrument replaced by its nonselective Kraus sum. This is the
probability-level form of the middle-outcome matrix marginal and
retains the middle measurement's disturbance.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state positivity, commutation, invertibility,
full-rank, or positive-probability assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_three_stage_middle_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (k : κ) (m : mu) (ρ : FiniteGeneralDensityState ι) :
    (∑ l,
      (Matrix.trace
        (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * ρ.matrix *
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k)ᴴ))).re) =
      (Matrix.trace
        (finiteGeneralPOVMKraus P m *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (finiteGeneralPOVMKraus M k * ρ.matrix *
                (finiteGeneralPOVMKraus M k)ᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ)).re := by
  calc
    (∑ l,
        (Matrix.trace
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * ρ.matrix *
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k)ᴴ))).re) =
        (Matrix.trace
          (∑ l,
            ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) * ρ.matrix *
              (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (finiteGeneralPOVMKraus P m *
            (∑ l,
              finiteGeneralPOVMKraus N l *
                (finiteGeneralPOVMKraus M k * ρ.matrix *
                  (finiteGeneralPOVMKraus M k)ᴴ) *
                (finiteGeneralPOVMKraus N l)ᴴ) *
            (finiteGeneralPOVMKraus P m)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_three_stage_middle_outcome_marginal]


/-- The scalar Born-probability marginal for a three-stage finite
general-POVM experiment obtained by forgetting the last outcome.
Summing the joint probabilities over all last-stage outcomes equals
the Born probability of the retained first and middle outcomes after
the last measurement's nonselective Kraus channel. This is the
probability-level counterpart of
`finiteGeneralSelectiveMatrix_three_stage_last_outcome_marginal`
and retains the last measurement's state disturbance.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state positivity, commutation, invertibility,
full-rank, or positive-probability assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_three_stage_last_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (k : κ) (l : lam) (ρ : FiniteGeneralDensityState ι) :
    (∑ m,
      (Matrix.trace
        (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) * ρ.matrix *
          (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m)ᴴ))).re) =
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          finiteGeneralNonselectiveMatrix P ρ *
          (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ)).re := by
  calc
    (∑ m,
        (Matrix.trace
          (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * ρ.matrix *
            (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m)ᴴ))).re) =
        (Matrix.trace
          (∑ m,
            ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) * ρ.matrix *
              (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m)ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralNonselectiveMatrix P ρ *
            (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_three_stage_last_outcome_marginal]


/-- The four-stage finite general-POVM selective-matrix marginal
obtained by forgetting the last measurement outcome. Summing over
the fourth outcome is equivalent to applying the fourth measurement's
nonselective Kraus channel to the input of the selected three-stage
branch. The first three outcomes remain selected, and the disturbance
of the unobserved fourth measurement is retained.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state positivity, commutation, invertibility,
full-rank, or positive-probability assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_four_stage_last_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (k : κ) (l : lam) (m : mu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ n,
      ((((finiteGeneralPOVMKraus P m *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) *
          finiteGeneralPOVMKraus Q n) * ρ.matrix *
        (((((finiteGeneralPOVMKraus P m *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
            finiteGeneralPOVMKraus Q n)ᴴ)))) =
      ((finiteGeneralPOVMKraus P m *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) *
        finiteGeneralNonselectiveMatrix Q ρ *
        (((finiteGeneralPOVMKraus P m *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k)ᴴ) := by
  classical
  let A := (finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus M k
  calc
    (∑ n,
        (A * finiteGeneralPOVMKraus Q n) * ρ.matrix *
          (A * finiteGeneralPOVMKraus Q n)ᴴ) =
        ∑ n, A *
          (finiteGeneralPOVMKraus Q n * ρ.matrix *
            (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ n,
          finiteGeneralPOVMKraus Q n * ρ.matrix *
            (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = A * finiteGeneralNonselectiveMatrix Q ρ * Aᴴ := by
          rfl



/-- The scalar Born-probability marginal for a four-stage finite
general-POVM experiment obtained by forgetting the last outcome.
Summing the joint probabilities over every fourth-measurement outcome
equals the Born probability of the retained first three outcomes after
the fourth measurement is replaced by its nonselective Kraus channel.
This is the scalar counterpart of
`finiteGeneralSelectiveMatrix_four_stage_last_outcome_marginal`
and retains the disturbance of the unobserved fourth measurement.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state positivity, commutation, invertibility,
full-rank, or positive-probability assumption is imposed.
-/

theorem finiteGeneralMixedOutcomeProbability_four_stage_last_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (k : κ) (l : lam) (m : mu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ n, (Matrix.trace
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) * ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re) =
      (Matrix.trace
        (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
          finiteGeneralNonselectiveMatrix Q ρ *
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k)ᴴ))).re := by
  calc
    (∑ n, (Matrix.trace
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) * ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re) =
        (Matrix.trace
          (∑ n,
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) * ρ.matrix *
              ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) *
            finiteGeneralNonselectiveMatrix Q ρ *
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re := by
          rw [finiteGeneralSelectiveMatrix_four_stage_last_outcome_marginal]


/-- The four-stage finite general-POVM selective-matrix marginal
obtained by forgetting the second measurement outcome while retaining
the first, third, and fourth selected outcomes. Summing over the
second-stage Kraus operators inserts that measurement's nonselective
channel between the retained outer operations. The formula keeps the
unnormalized branch throughout, so it requires no conditional-state
normalization or positive-probability premise.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, or positive-probability
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_four_stage_second_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (k : κ) (m : mu) (n : nu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ l,
      (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ)) =
      finiteGeneralPOVMKraus P m *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
              ρ.matrix *
              (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n)ᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus P m)ᴴ := by
  classical
  let A := finiteGeneralPOVMKraus P m
  let B := finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n
  calc
    (∑ l,
        (((A * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus M k) *
          finiteGeneralPOVMKraus Q n) * ρ.matrix *
          (((A * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus M k) *
            finiteGeneralPOVMKraus Q n)ᴴ) =
        ∑ l, A *
          (finiteGeneralPOVMKraus N l * (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Matrix.conjTranspose_mul]
          simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ l,
          finiteGeneralPOVMKraus N l * (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = finiteGeneralPOVMKraus P m *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
              ρ.matrix *
              (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n)ᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus P m)ᴴ := by
          rfl


/-- The four-stage finite general-POVM selective-matrix marginal
obtained by forgetting the third measurement outcome while retaining
the first, second, and fourth selected outcomes. Summing over the
third-stage Kraus operators inserts that measurement's nonselective
channel between the retained first-two-stage branch and the selected
fourth-stage operation.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, or positive-probability
assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_four_stage_third_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (m : mu) (l : lam) (n : nu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k,
      (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ)) =
      (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
        (∑ k,
          finiteGeneralPOVMKraus M k *
            (finiteGeneralPOVMKraus Q n * ρ.matrix *
              (finiteGeneralPOVMKraus Q n)ᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ) *
        (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ := by
  classical
  let A := finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l
  let B := finiteGeneralPOVMKraus Q n
  calc
    (∑ k,
        ((A * finiteGeneralPOVMKraus M k) * B) * ρ.matrix *
          ((A * finiteGeneralPOVMKraus M k) * B)ᴴ) =
        ∑ k, A *
          (finiteGeneralPOVMKraus M k * (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.conjTranspose_mul]
          simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ k,
          finiteGeneralPOVMKraus M k * (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
        (∑ k,
          finiteGeneralPOVMKraus M k *
            (finiteGeneralPOVMKraus Q n * ρ.matrix *
              (finiteGeneralPOVMKraus Q n)ᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ) *
        (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ := by
          rfl

/-- The scalar Born-probability marginal for a four-stage finite
general-POVM experiment obtained by forgetting the third outcome while
retaining the first, second, and fourth selected outcomes. Summing the
joint probabilities over the third-stage outcomes inserts the third
measurement's nonselective Kraus channel between the retained
two-stage prefix and the final selected operation.

**Assumptions:** finite coordinate and four finite outcome types;
four normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_four_stage_third_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (m : mu) (l : lam) (n : nu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k, (Matrix.trace
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re) =
      (Matrix.trace
        ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          (∑ k,
            finiteGeneralPOVMKraus M k *
              (finiteGeneralPOVMKraus Q n * ρ.matrix *
                (finiteGeneralPOVMKraus Q n)ᴴ) *
              (finiteGeneralPOVMKraus M k)ᴴ) *
          (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ)).re := by
  calc
    (∑ k, (Matrix.trace
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re) =
        (Matrix.trace
          (∑ k,
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
              ρ.matrix *
              ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            (∑ k,
              finiteGeneralPOVMKraus M k *
                (finiteGeneralPOVMKraus Q n * ρ.matrix *
                  (finiteGeneralPOVMKraus Q n)ᴴ) *
                (finiteGeneralPOVMKraus M k)ᴴ) *
            (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_four_stage_third_outcome_marginal]



/-- The four-stage finite general-POVM selective-matrix marginal
obtained by forgetting the first outcome (the leftmost Kraus factor
in the displayed product) while retaining the other three outcomes.
The sum over the first measurement's Kraus operators is kept explicit,
so the disturbance of that unobserved measurement acts on the
unnormalized branch produced by the remaining three selected factors.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, conditional-state
normalization, or positive-probability assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_four_stage_first_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (l : lam) (k : κ) (n : nu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ m,
      (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ)) =
      ∑ m,
        finiteGeneralPOVMKraus P m *
          (((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
              finiteGeneralPOVMKraus Q n) * ρ.matrix *
            (((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
                finiteGeneralPOVMKraus Q n)ᴴ)) *
          (finiteGeneralPOVMKraus P m)ᴴ := by
  classical
  let A := (finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
    finiteGeneralPOVMKraus Q n
  calc
    (∑ m,
      (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ)) =
      ∑ m, finiteGeneralPOVMKraus P m *
        (A * ρ.matrix * Aᴴ) *
        (finiteGeneralPOVMKraus P m)ᴴ := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = ∑ m,
        finiteGeneralPOVMKraus P m *
          (((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
              finiteGeneralPOVMKraus Q n) * ρ.matrix *
            (((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
                finiteGeneralPOVMKraus Q n)ᴴ)) *
          (finiteGeneralPOVMKraus P m)ᴴ := by
          rfl

/-- The scalar Born-probability marginal for a four-stage finite
general-POVM experiment obtained by forgetting the first outcome.
Summing the joint probabilities over every first-measurement outcome
equals the probability of the retained last three outcomes evaluated
on the unnormalized branch after the first measurement's
nonselective Kraus channel. This is the scalar counterpart of
`finiteGeneralSelectiveMatrix_four_stage_first_outcome_marginal`.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, conditional-state
normalization, or positive-probability assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_four_stage_first_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (l : lam) (k : κ) (n : nu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ m, (Matrix.trace
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re) =
      (Matrix.trace
        (∑ m,
          finiteGeneralPOVMKraus P m *
            (((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
                finiteGeneralPOVMKraus Q n) * ρ.matrix *
              (((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
                  finiteGeneralPOVMKraus Q n)ᴴ)) *
            (finiteGeneralPOVMKraus P m)ᴴ)).re := by
  calc
    (∑ m, (Matrix.trace
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re) =
        (Matrix.trace
          (∑ m,
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
              ρ.matrix *
              ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (∑ m,
            finiteGeneralPOVMKraus P m *
              (((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
                  finiteGeneralPOVMKraus Q n) * ρ.matrix *
                (((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus M k) *
                    finiteGeneralPOVMKraus Q n)ᴴ)) *
              (finiteGeneralPOVMKraus P m)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_four_stage_first_outcome_marginal]


/-- The scalar Born-probability marginal for a four-stage finite
general-POVM experiment obtained by forgetting the second outcome
while retaining the first, third, and fourth selected outcomes.
Summing over the second-stage outcomes gives the probability
computed from the first selected Kraus operator surrounding the
second measurement's nonselective action on the branch formed by
the retained third and fourth operators.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, conditional-state
normalization, or positive-probability assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_four_stage_second_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (k : κ) (m : mu) (n : nu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ l, (Matrix.trace
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re) =
      (Matrix.trace
        (finiteGeneralPOVMKraus P m *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                ρ.matrix *
                (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n)ᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ)).re := by
  calc
    (∑ l, (Matrix.trace
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re) =
        (Matrix.trace
          (∑ l,
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
              ρ.matrix *
              ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n)ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (finiteGeneralPOVMKraus P m *
            (∑ l,
              finiteGeneralPOVMKraus N l *
                ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                  ρ.matrix *
                  (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n)ᴴ) *
                (finiteGeneralPOVMKraus N l)ᴴ) *
            (finiteGeneralPOVMKraus P m)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_four_stage_second_outcome_marginal]


/-- The five-stage finite general-POVM selective-matrix marginal
obtained by forgetting the fifth (last) measurement outcome.
Summing over the fifth-stage Kraus operators replaces that final
selective operation by its nonselective Kraus channel, acting on the
unnormalized branch produced by the four retained selected outcomes.

**Assumptions:** finite coordinate and outcome types; five normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state normalization, positive-probability,
commutation, invertibility, or full-rank assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_five_stage_last_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    {xi : Type*} [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (k : κ) (l : lam) (m : mu) (n : nu)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ o,
      (((((finiteGeneralPOVMKraus P m *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) * ρ.matrix *
        (((((finiteGeneralPOVMKraus P m *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o)ᴴ))) =
      (((finiteGeneralPOVMKraus P m *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) *
          finiteGeneralPOVMKraus Q n) *
        finiteGeneralNonselectiveMatrix R ρ *
        ((((finiteGeneralPOVMKraus P m *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
            finiteGeneralPOVMKraus Q n)ᴴ) := by
  classical
  let A := (((finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus M k) *
    finiteGeneralPOVMKraus Q n)
  calc
    (∑ o,
        (A * finiteGeneralPOVMKraus R o) * ρ.matrix *
          (A * finiteGeneralPOVMKraus R o)ᴴ) =
        ∑ o, A *
          (finiteGeneralPOVMKraus R o * ρ.matrix *
            (finiteGeneralPOVMKraus R o)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro o ho
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ o,
          finiteGeneralPOVMKraus R o * ρ.matrix *
            (finiteGeneralPOVMKraus R o)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = A * finiteGeneralNonselectiveMatrix R ρ * Aᴴ := by
          rfl
    _ = (((finiteGeneralPOVMKraus P m *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) *
          finiteGeneralPOVMKraus Q n) *
        finiteGeneralNonselectiveMatrix R ρ *
        ((((finiteGeneralPOVMKraus P m *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
            finiteGeneralPOVMKraus Q n)ᴴ) := by
          rfl

/-- The five-stage finite general-POVM selective-matrix marginal
obtained by forgetting the first measurement outcome while retaining
the four later selected outcomes. Summing over the first-stage Kraus
operators leaves their nonselective action on the unnormalized branch
formed by the four retained Kraus operators.

**Assumptions:** finite coordinate and outcome types; five normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No conditional-state normalization, positive-probability,
commutation, invertibility, or full-rank assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_five_stage_first_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    {xi : Type*} [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (l : lam) (k : κ) (n : nu) (o : xi)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ m,
      ((finiteGeneralPOVMKraus P m *
          (((finiteGeneralPOVMKraus N l *
              finiteGeneralPOVMKraus M k) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o)) * ρ.matrix *
        (finiteGeneralPOVMKraus P m *
          (((finiteGeneralPOVMKraus N l *
              finiteGeneralPOVMKraus M k) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o))ᴴ)) =
      ∑ m,
        finiteGeneralPOVMKraus P m *
          ((((finiteGeneralPOVMKraus N l *
              finiteGeneralPOVMKraus M k) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) * ρ.matrix *
            ((((finiteGeneralPOVMKraus N l *
                finiteGeneralPOVMKraus M k) *
                finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o)ᴴ)) *
          (finiteGeneralPOVMKraus P m)ᴴ := by
  classical
  let A := (((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus M k) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o)
  calc
    (∑ m,
      ((finiteGeneralPOVMKraus P m * A) * ρ.matrix *
        (finiteGeneralPOVMKraus P m * A)ᴴ)) =
      ∑ m, finiteGeneralPOVMKraus P m *
        (A * ρ.matrix * Aᴴ) *
        (finiteGeneralPOVMKraus P m)ᴴ := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = ∑ m,
        finiteGeneralPOVMKraus P m *
          ((((finiteGeneralPOVMKraus N l *
              finiteGeneralPOVMKraus M k) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) * ρ.matrix *
            ((((finiteGeneralPOVMKraus N l *
                finiteGeneralPOVMKraus M k) *
                finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o)ᴴ)) *
          (finiteGeneralPOVMKraus P m)ᴴ := by
          rfl


/-- The five-stage finite general-POVM selective-matrix marginal
obtained by forgetting the second measurement outcome while retaining
the first, third, fourth, and fifth selected outcomes. Summing the
second-stage Kraus operators inserts that measurement's nonselective
channel between the retained first-stage operation and the branch
formed by the last three selected operators.

**Assumptions:** finite coordinate and outcome types; five normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, conditional-state
normalization, or positive-probability assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_five_stage_second_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    {xi : Type*} [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (k : κ) (m : mu) (n : nu) (o : xi)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ l,
      ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) * ρ.matrix *
        (((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o)ᴴ)) =
      finiteGeneralPOVMKraus P m *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            ((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) * ρ.matrix *
              (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o)ᴴ))) *
            (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus P m)ᴴ := by
  classical
  let A := finiteGeneralPOVMKraus P m
  let B := (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o
  calc
    (∑ l,
        ((((A * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) * ρ.matrix *
          (((((A * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) *
              finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o)ᴴ)) =
        ∑ l, A *
          (finiteGeneralPOVMKraus N l * (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Matrix.conjTranspose_mul]
          simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ l,
          finiteGeneralPOVMKraus N l * (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = finiteGeneralPOVMKraus P m *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            ((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) * ρ.matrix *
              (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o)ᴴ))) *
            (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus P m)ᴴ := by
          rfl


/-- The five-stage finite general-POVM selective-matrix marginal
obtained by forgetting the third measurement outcome while retaining
the first, second, fourth, and fifth selected outcomes. Summing the
third-stage Kraus operators inserts that measurement's nonselective
channel between the retained two-stage prefix and the retained
two-stage suffix.

**Assumptions:** finite coordinate and outcome types; five normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, conditional-state
normalization, or positive-probability assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_five_stage_third_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    {xi : Type*} [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (m : mu) (l : lam) (n : nu) (o : xi)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k,
      (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) *
          (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o)) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
            (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o))ᴴ)) =
      (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
        (∑ k,
          finiteGeneralPOVMKraus M k *
            ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
              ρ.matrix *
              (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o)ᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ) *
        (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ := by
  classical
  let A := finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l
  let B := finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o
  calc
    (∑ k,
        ((A * finiteGeneralPOVMKraus M k) * B) * ρ.matrix *
          ((A * finiteGeneralPOVMKraus M k) * B)ᴴ) =
      ∑ k, A *
        (finiteGeneralPOVMKraus M k * (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.conjTranspose_mul]
          simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ k,
          finiteGeneralPOVMKraus M k * (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
        (∑ k,
          finiteGeneralPOVMKraus M k *
            ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
              ρ.matrix *
              (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o)ᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ) *
        (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ := by
          rfl


/-- The scalar Born-probability marginal for a five-stage finite
general-POVM experiment obtained by forgetting the third outcome while
retaining the first, second, fourth, and fifth selected outcomes.
Summing the joint probabilities over the third-stage outcomes inserts
the third measurement's nonselective Kraus channel between the retained
two-stage prefix and the retained two-stage suffix. This is the scalar
counterpart of
`finiteGeneralSelectiveMatrix_five_stage_third_outcome_marginal`.

**Assumptions:** finite coordinate and five finite outcome types;
five normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_five_stage_third_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    {xi : Type*} [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (m : mu) (l : lam) (n : nu) (o : xi)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k, (Matrix.trace
      (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) *
          (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
            (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o))ᴴ))).re) =
      (Matrix.trace
        ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          (∑ k,
            finiteGeneralPOVMKraus M k *
              ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
                ρ.matrix *
                (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o)ᴴ) *
              (finiteGeneralPOVMKraus M k)ᴴ) *
          (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ)).re := by
  calc
    (∑ k, (Matrix.trace
      (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) *
          (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
        ρ.matrix *
        ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) *
            (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o))ᴴ))).re) =
        (Matrix.trace
          (∑ k,
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) *
                (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o)) *
              ρ.matrix *
              ((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k) *
                  (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o))ᴴ))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            (∑ k,
              finiteGeneralPOVMKraus M k *
                ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o) *
                  ρ.matrix *
                  (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus R o)ᴴ) *
                (finiteGeneralPOVMKraus M k)ᴴ) *
            (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_five_stage_third_outcome_marginal]



/-- The scalar Born-probability marginal for a five-stage finite
general-POVM experiment obtained by forgetting the second outcome
while retaining the first, third, fourth, and fifth selected outcomes.
Summing the joint probabilities over the second-stage outcomes gives
the trace probability of the retained branch with the second
measurement's nonselective Kraus channel inserted between the
surrounding selected operations. This is the scalar counterpart of
`finiteGeneralSelectiveMatrix_five_stage_second_outcome_marginal`.

**Assumptions:** finite coordinate and outcome types; five normalized
finite POVMs with positive effects; and an arbitrary finite density
input. No commutation, invertibility, full-rank, conditional-state
normalization, or positive-probability assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_five_stage_second_outcome_marginal
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    {mu : Type*} [Fintype mu] [DecidableEq mu]
    {nu : Type*} [Fintype nu] [DecidableEq nu]
    {xi : Type*} [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (k : κ) (m : mu) (n : nu) (o : xi)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ l, (Matrix.trace
      (((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) * ρ.matrix *
        (((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o)ᴴ))).re) =
      (Matrix.trace
        (finiteGeneralPOVMKraus P m *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              ((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) * ρ.matrix *
                (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o)ᴴ))) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ)).re := by
  calc
    (∑ l, (Matrix.trace
      (((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) * ρ.matrix *
        (((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o)ᴴ))).re) =
        (Matrix.trace
          (∑ l,
            (((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) * ρ.matrix *
              (((((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k) * finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o)ᴴ)))).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (finiteGeneralPOVMKraus P m *
            (∑ l,
              finiteGeneralPOVMKraus N l *
                ((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) * ρ.matrix *
                  (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus Q n) *
                      finiteGeneralPOVMKraus R o)ᴴ))) *
                (finiteGeneralPOVMKraus N l)ᴴ) *
            (finiteGeneralPOVMKraus P m)ᴴ)).re := by
          rw [finiteGeneralSelectiveMatrix_five_stage_second_outcome_marginal]


/-- Forgetting the seventh outcome in a seven-stage finite general-POVM
experiment replaces the final selected operation by the seventh
measurement's nonselective Lüders channel. The first six outcomes remain
selected, and the nonselective operation acts on the input branch after
those six selected Kraus operators.

**Assumptions:** finite coordinate type and seven finite outcome types;
seven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_seven_stage_last_outcome_marginal
    {lam nu xi omega tau upsilon : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (k : κ) (l : lam) (m : nu) (n : xi) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ q,
      ((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
          finiteGeneralPOVMKraus S p) *
          finiteGeneralPOVMKraus T q) * ρ.matrix *
        (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p) *
            finiteGeneralPOVMKraus T q)ᴴ)) =
      ((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
          finiteGeneralPOVMKraus S p) *
        finiteGeneralNonselectiveMatrix T ρ *
        ((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p)ᴴ)) := by
  classical
  let A := (((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p)
  calc
    (∑ q,
        (A * finiteGeneralPOVMKraus T q) * ρ.matrix *
          (A * finiteGeneralPOVMKraus T q)ᴴ) =
      ∑ q, A *
        (finiteGeneralPOVMKraus T q * ρ.matrix *
          (finiteGeneralPOVMKraus T q)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ q,
          finiteGeneralPOVMKraus T q * ρ.matrix *
            (finiteGeneralPOVMKraus T q)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = A * finiteGeneralNonselectiveMatrix T ρ * Aᴴ := by
          rfl
    _ = ((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
          finiteGeneralPOVMKraus S p) *
        finiteGeneralNonselectiveMatrix T ρ *
        ((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p)ᴴ)) := by
          rfl


/-- The scalar Born-probability marginal obtained by forgetting the
seventh outcome of a seven-stage finite general-POVM experiment. It is
the trace-real part of the six retained Kraus operators surrounding
the seventh measurement's nonselective Lüders output.

**Assumptions:** finite coordinate type and seven finite outcome types;
seven normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_seven_stage_last_outcome_marginal
    {lam nu xi omega tau upsilon : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (k : κ) (l : lam) (m : nu) (n : xi) (o : omega) (p : tau)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ q, (Matrix.trace
        (((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) *
            finiteGeneralPOVMKraus T q) * ρ.matrix *
          (((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) *
              finiteGeneralPOVMKraus T q)ᴴ))).re) =
      (Matrix.trace
        ((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) *
          finiteGeneralNonselectiveMatrix T ρ *
          ((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p)ᴴ))).re := by
  classical
  let A := (((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p)
  change
    (∑ q, (Matrix.trace
      ((A * finiteGeneralPOVMKraus T q) * ρ.matrix *
        (A * finiteGeneralPOVMKraus T q)ᴴ)).re) =
      (Matrix.trace
        (A * finiteGeneralNonselectiveMatrix T ρ * Aᴴ)).re
  calc
    (∑ q, (Matrix.trace
      ((A * finiteGeneralPOVMKraus T q) * ρ.matrix *
        (A * finiteGeneralPOVMKraus T q)ᴴ)).re) =
      (Matrix.trace
        (∑ q,
          (A * finiteGeneralPOVMKraus T q) * ρ.matrix *
            (A * finiteGeneralPOVMKraus T q)ᴴ)).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (A * finiteGeneralNonselectiveMatrix T ρ * Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_seven_stage_last_outcome_marginal
              M N P Q R S T k l m n o p ρ
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          rw [Matrix.trace_sum, Complex.re_sum]
          simpa [A] using htrace


/-- Forgetting the eighth outcome in an eight-stage finite general-POVM
experiment replaces the final selected operation by the eighth
measurement's nonselective Lüders channel. The first seven outcomes
remain selected, and the nonselective operation acts on the branch
produced by those seven selected Kraus operators.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_last_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi) (o : omega) (p : tau)
    (q : upsilon) (ρ : FiniteGeneralDensityState ι) :
    (∑ r,
      (((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
          finiteGeneralPOVMKraus S p) *
          finiteGeneralPOVMKraus T q) *
          finiteGeneralPOVMKraus U r) * ρ.matrix *
        ((((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p) *
            finiteGeneralPOVMKraus T q) *
            finiteGeneralPOVMKraus U r)ᴴ)) =
      (((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
          finiteGeneralPOVMKraus S p) *
          finiteGeneralPOVMKraus T q) *
        finiteGeneralNonselectiveMatrix U ρ *
        (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p) *
            finiteGeneralPOVMKraus T q)ᴴ)) := by
  classical
  let A := ((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q)
  calc
    (∑ r,
        (A * finiteGeneralPOVMKraus U r) * ρ.matrix *
          (A * finiteGeneralPOVMKraus U r)ᴴ) =
      ∑ r, A *
        (finiteGeneralPOVMKraus U r * ρ.matrix *
          (finiteGeneralPOVMKraus U r)ᴴ) * Aᴴ := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ r,
          finiteGeneralPOVMKraus U r * ρ.matrix *
            (finiteGeneralPOVMKraus U r)ᴴ) * Aᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = A * finiteGeneralNonselectiveMatrix U ρ * Aᴴ := by
          rfl
    _ = (((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) *
          finiteGeneralPOVMKraus S p) *
          finiteGeneralPOVMKraus T q) *
        finiteGeneralNonselectiveMatrix U ρ *
        (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
            finiteGeneralPOVMKraus S p) *
            finiteGeneralPOVMKraus T q)ᴴ)) := by
          rfl

/-- The scalar Born-probability marginal obtained by forgetting the
eighth outcome of an eight-stage finite general-POVM experiment. Summing
the joint probabilities over the last outcome equals the real trace
probability obtained by replacing the eighth selected operation with
the eighth measurement's nonselective Lüders channel.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eight_stage_last_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi) (o : omega) (p : tau)
    (q : upsilon) (ρ : FiniteGeneralDensityState ι) :
    (∑ r, (Matrix.trace
        ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) *
            finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r) *
          ρ.matrix *
          ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) *
              finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r)ᴴ))).re) =
      (Matrix.trace
        (((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) *
            finiteGeneralPOVMKraus T q) *
          finiteGeneralNonselectiveMatrix U ρ *
          (((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) *
              finiteGeneralPOVMKraus T q)ᴴ))).re := by
  classical
  let A := ((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q)
  change
    (∑ r, (Matrix.trace
      ((A * finiteGeneralPOVMKraus U r) * ρ.matrix *
        (A * finiteGeneralPOVMKraus U r)ᴴ)).re) =
      (Matrix.trace
        (A * finiteGeneralNonselectiveMatrix U ρ * Aᴴ)).re
  calc
    (∑ r, (Matrix.trace
      ((A * finiteGeneralPOVMKraus U r) * ρ.matrix *
        (A * finiteGeneralPOVMKraus U r)ᴴ)).re) =
      (Matrix.trace
        (∑ r,
          (A * finiteGeneralPOVMKraus U r) * ρ.matrix *
            (A * finiteGeneralPOVMKraus U r)ᴴ)).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
          (A * finiteGeneralNonselectiveMatrix U ρ * Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eight_stage_last_outcome_marginal
              M N P Q R S T U k l m n o p q ρ
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          rw [Matrix.trace_sum, Complex.re_sum]
          simpa [A] using htrace



/-- Forgetting the first outcome in an eight-stage finite general-POVM
experiment retains the first measurement's nonselective Kraus operation
on the outside of the branch formed by the seven selected later
operations. This is the unnormalized matrix marginal for the initial
measurement, preserving its state disturbance.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_first_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (l : lam) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k, ((finiteGeneralPOVMKraus M k * ((((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r)) * ρ.matrix *
        (finiteGeneralPOVMKraus M k * ((((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r))ᴴ)) =
      ∑ k, finiteGeneralPOVMKraus M k * (((((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r) * ρ.matrix * ((((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r)ᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  let A := ((((((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r)
  calc
    (∑ k, ((finiteGeneralPOVMKraus M k * A) * ρ.matrix *
        (finiteGeneralPOVMKraus M k * A)ᴴ)) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (A * ρ.matrix * Aᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = ∑ k, finiteGeneralPOVMKraus M k * (((((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r) * ρ.matrix * ((((((finiteGeneralPOVMKraus N l * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
          rfl


/-- The scalar Born-probability marginal for an eight-stage finite
general-POVM experiment obtained by forgetting the first outcome.
Summing the joint probabilities over the initial measurement outcomes
equals the real trace of the retained seven-stage branch with the
first measurement's nonselective Kraus operation surrounding it. The
unobserved first measurement's state disturbance is therefore retained.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eight_stage_first_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (l : lam) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((finiteGeneralPOVMKraus N l *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r);
    (∑ k,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * A) * ρ.matrix *
          (finiteGeneralPOVMKraus M k * A)ᴴ)).re) =
      (Matrix.trace
        (∑ k,
          finiteGeneralPOVMKraus M k *
            (A * ρ.matrix * Aᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ)).re := by
  classical
  let A := ((((((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r)
  calc
    (∑ k,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * A) * ρ.matrix *
          (finiteGeneralPOVMKraus M k * A)ᴴ)).re) =
      (Matrix.trace
        (∑ k,
          (finiteGeneralPOVMKraus M k * A) * ρ.matrix *
            (finiteGeneralPOVMKraus M k * A)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (∑ k,
          finiteGeneralPOVMKraus M k *
            (A * ρ.matrix * Aᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eight_stage_first_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U)
              (l := l) (m := m) (n := n) (o := o)
              (p := p) (q := q) (r := r) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A] using htrace


/-- The selective-matrix marginal for the second outcome of an
eight-stage finite general-POVM experiment. Forgetting the second
outcome inserts the second measurement's nonselective Kraus channel
between the retained first-stage operation and the selected six-stage
suffix. The identity preserves the unnormalized branch and the
disturbance caused by the unobserved second measurement.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_second_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k;
    let B := ((((((finiteGeneralPOVMKraus P m *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r));
    (∑ l,
      (((A * finiteGeneralPOVMKraus N l) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)) =
      A *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) *
        Aᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k
  let B := ((((((finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r))
  calc
    (∑ l,
        ((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ) =
      ∑ l, A *
        (finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ l, finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]



/-- The scalar Born-probability marginal for an eight-stage finite
general-POVM experiment obtained by forgetting the second outcome.
Summing the joint probabilities over the second measurement outcomes
equals the real trace of the retained first-stage operation surrounding
the second measurement's nonselective Kraus channel and the selected
six-stage suffix. This retains the unnormalized state disturbance.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eight_stage_second_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k;
    let B := ((((((finiteGeneralPOVMKraus P m *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r));
    (∑ l,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := finiteGeneralPOVMKraus M k
  let B := ((((((finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r))
  calc
    (∑ l,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ l,
          ((A * finiteGeneralPOVMKraus N l) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eight_stage_second_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U)
              (k := k) (m := m) (n := n) (o := o)
              (p := p) (q := q) (r := r) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A, B] using htrace


/-- The selective-matrix marginal for the third outcome of an
eight-stage finite general-POVM experiment. Forgetting the third
outcome inserts the third measurement's nonselective Kraus channel
between the retained two-stage prefix and the selected five-stage
suffix. The identity preserves the unnormalized branch and the
disturbance caused by the unobserved third measurement.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_third_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l;
    let B := (((((finiteGeneralPOVMKraus Q n *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r));
    (∑ m,
      (((A * finiteGeneralPOVMKraus P m) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)) =
      A *
        (∑ m,
          finiteGeneralPOVMKraus P m *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus P m)ᴴ) *
        Aᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l
  let B := (((((finiteGeneralPOVMKraus Q n *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r))
  calc
    (∑ m,
        ((A * finiteGeneralPOVMKraus P m) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ) =
      ∑ m, A *
        (finiteGeneralPOVMKraus P m *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ m, finiteGeneralPOVMKraus P m *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]

/-- The scalar Born-probability marginal for the third outcome of an
eight-stage finite general-POVM experiment. Summing the joint
probabilities over the third outcome inserts the third measurement's
nonselective Kraus channel between the retained two-stage prefix and
the selected five-stage suffix. This is the scalar probability
counterpart of the selective-matrix marginal.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eight_stage_third_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l;
    let B := (((((finiteGeneralPOVMKraus Q n *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r));
    (∑ m,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus P m) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ m,
            finiteGeneralPOVMKraus P m *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus P m)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l
  let B := (((((finiteGeneralPOVMKraus Q n *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r))
  calc
    (∑ m,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus P m) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ m,
          ((A * finiteGeneralPOVMKraus P m) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ m,
            finiteGeneralPOVMKraus P m *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus P m)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eight_stage_third_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U)
              (k := k) (l := l) (n := n) (o := o)
              (p := p) (q := q) (r := r) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A, B] using htrace


/-- The selective-matrix marginal for the fourth outcome of an
eight-stage finite general-POVM experiment. Forgetting the fourth
outcome inserts the fourth measurement's nonselective Kraus channel
between the retained three-stage prefix and the selected four-stage
suffix, preserving the unnormalized branch and the disturbance of the
unobserved measurement.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_fourth_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (o : omega)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m);
    let B := (((finiteGeneralPOVMKraus R o *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r);
    (∑ n,
      (((A * finiteGeneralPOVMKraus Q n) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)) =
      A *
        (∑ n,
          finiteGeneralPOVMKraus Q n *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus Q n)ᴴ) *
        Aᴴ := by
  classical
  let A := (finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m
  let B := ((finiteGeneralPOVMKraus R o *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r
  calc
    (∑ n,
        ((A * finiteGeneralPOVMKraus Q n) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ) =
      ∑ n, A *
        (finiteGeneralPOVMKraus Q n *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ n, finiteGeneralPOVMKraus Q n *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus Q n)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for the fourth outcome of an
eight-stage finite general-POVM experiment. Summing the joint
probabilities over the fourth outcome inserts the fourth measurement's
nonselective Kraus channel between the retained three-stage prefix and
the selected four-stage suffix. This is the scalar probability
counterpart of the selective-matrix marginal.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eight_stage_fourth_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (o : omega)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m);
    let B := (((finiteGeneralPOVMKraus R o *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r);
    (∑ n,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus Q n) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ n,
            finiteGeneralPOVMKraus Q n *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus Q n)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := (finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m
  let B := ((finiteGeneralPOVMKraus R o *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r
  calc
    (∑ n,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus Q n) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ n,
          ((A * finiteGeneralPOVMKraus Q n) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus Q n) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ n,
            finiteGeneralPOVMKraus Q n *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus Q n)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eight_stage_fourth_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U)
              (k := k) (l := l) (m := m) (o := o)
              (p := p) (q := q) (r := r) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A, B] using htrace


/-- The selective-matrix marginal for the fifth outcome of an
eight-stage finite general-POVM experiment. Summing over the fifth
outcome inserts the fifth measurement's nonselective Kraus channel
between the retained four-stage prefix and the selected three-stage
suffix, preserving the unnormalized branch and the disturbance of the
unobserved measurement.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_fifth_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := (((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n);
    let B := (finiteGeneralPOVMKraus S p *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r;
    (∑ o,
      (((A * finiteGeneralPOVMKraus R o) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus R o) * B)ᴴ)) =
      A *
        (∑ o,
          finiteGeneralPOVMKraus R o *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus R o)ᴴ) *
        Aᴴ := by
  classical
  let A := (((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n)
  let B := (finiteGeneralPOVMKraus S p *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r
  calc
    (∑ o,
        ((A * finiteGeneralPOVMKraus R o) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus R o) * B)ᴴ) =
      ∑ o, A *
        (finiteGeneralPOVMKraus R o *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus R o)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro o ho
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ o, finiteGeneralPOVMKraus R o *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus R o)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for the fifth outcome of an
eight-stage finite general-POVM experiment. Summing the joint
probabilities over the fifth outcome inserts the fifth measurement's
nonselective Kraus channel between the retained four-stage prefix and
the selected three-stage suffix. This is the scalar probability
counterpart of the selective-matrix marginal.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eight_stage_fifth_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := (((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n);
    let B := (finiteGeneralPOVMKraus S p *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r;
    (∑ o,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus R o) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus R o) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ o,
            finiteGeneralPOVMKraus R o *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus R o)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := (((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n)
  let B := (finiteGeneralPOVMKraus S p *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r
  calc
    (∑ o,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus R o) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus R o) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ o,
          ((A * finiteGeneralPOVMKraus R o) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus R o) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ o,
            finiteGeneralPOVMKraus R o *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus R o)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eight_stage_fifth_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U)
              (k := k) (l := l) (m := m) (n := n)
              (p := p) (q := q) (r := r) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A, B] using htrace



/-- Summing the unnormalized eight-stage selective matrices over the
sixth outcome inserts the sixth POVM's nonselective Kraus channel
between the retained five-stage prefix and the selected two-stage
suffix. This preserves the unnormalized branch and the disturbance
caused by the unobserved sixth measurement.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_sixth_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi) (o : omega)
    (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o);
    let B := finiteGeneralPOVMKraus T q *
      finiteGeneralPOVMKraus U r;
    (∑ p,
      (((A * finiteGeneralPOVMKraus S p) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus S p) * B)ᴴ)) =
      A *
        (∑ p,
          finiteGeneralPOVMKraus S p *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus S p)ᴴ) *
        Aᴴ := by
  classical
  let A := ((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o)
  let B := finiteGeneralPOVMKraus T q *
    finiteGeneralPOVMKraus U r
  calc
    (∑ p,
        ((A * finiteGeneralPOVMKraus S p) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus S p) * B)ᴴ) =
      ∑ p, A *
        (finiteGeneralPOVMKraus S p *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus S p)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ p, finiteGeneralPOVMKraus S p *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus S p)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]



/-- Summing the unnormalized eight-stage selective matrices over the
seventh outcome inserts the seventh POVM's nonselective Kraus channel
between the retained six-stage prefix and the selected final-stage
suffix. The resulting identity preserves the full unnormalized
post-measurement state, including the disturbance of the unobserved
seventh measurement.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_seventh_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := (((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p);
    let B := finiteGeneralPOVMKraus U r;
    (∑ q,
      (((A * finiteGeneralPOVMKraus T q) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus T q) * B)ᴴ)) =
      A *
        (∑ q,
          finiteGeneralPOVMKraus T q *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus T q)ᴴ) *
        Aᴴ := by
  classical
  let A := (((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p)
  let B := finiteGeneralPOVMKraus U r
  calc
    (∑ q,
        ((A * finiteGeneralPOVMKraus T q) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus T q) * B)ᴴ) =
      ∑ q, A *
        (finiteGeneralPOVMKraus T q *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus T q)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ q, finiteGeneralPOVMKraus T q *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus T q)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for the seventh outcome of an
eight-stage finite general-POVM experiment. Summing the joint
probabilities over the seventh outcome inserts the seventh measurement's
nonselective Kraus channel between the retained six-stage prefix and
the selected final-stage operation. This is the scalar probability
counterpart of the seventh-outcome selective-matrix marginal.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eight_stage_seventh_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := (((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p);
    let B := finiteGeneralPOVMKraus U r;
    (∑ q,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus T q) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus T q) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ q,
            finiteGeneralPOVMKraus T q *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus T q)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := (((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p)
  let B := finiteGeneralPOVMKraus U r
  calc
    (∑ q,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus T q) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus T q) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ q,
          ((A * finiteGeneralPOVMKraus T q) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus T q) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ q,
            finiteGeneralPOVMKraus T q *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus T q)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eight_stage_seventh_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U)
              (k := k) (l := l) (m := m) (n := n)
              (o := o) (p := p) (r := r) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A, B] using htrace


/-- Summing the unnormalized eight-stage selective matrices over the
eighth outcome gives the nonselective eighth POVM channel applied to
the input state, surrounded by the retained seven-stage Kraus prefix.
Unlike a selective branch identity, this includes every possible
eighth-stage result and preserves the full unnormalized output matrix.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_eight_stage_eighth_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q);
    (∑ r,
      ((A * finiteGeneralPOVMKraus U r) * ρ.matrix) *
        (A * finiteGeneralPOVMKraus U r)ᴴ) =
      A *
        (∑ r,
          finiteGeneralPOVMKraus U r * ρ.matrix *
            (finiteGeneralPOVMKraus U r)ᴴ) *
        Aᴴ := by
  classical
  let A := ((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q)
  calc
    (∑ r,
      ((A * finiteGeneralPOVMKraus U r) * ρ.matrix) *
        (A * finiteGeneralPOVMKraus U r)ᴴ) =
      ∑ r, A *
        (finiteGeneralPOVMKraus U r * ρ.matrix *
          (finiteGeneralPOVMKraus U r)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Matrix.conjTranspose_mul]
            simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ r, finiteGeneralPOVMKraus U r * ρ.matrix *
          (finiteGeneralPOVMKraus U r)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for the eighth outcome of an
eight-stage finite general-POVM experiment. Summing the joint
probabilities over every eighth-stage result gives the real trace of
the retained seven-stage Kraus prefix surrounding the eighth POVM's
nonselective Kraus channel.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_eight_stage_eighth_outcome_marginal
    {lam nu xi omega tau upsilon phi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q);
    (∑ r,
      (Matrix.trace
        ((A * finiteGeneralPOVMKraus U r) * ρ.matrix *
          (A * finiteGeneralPOVMKraus U r)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ r,
            finiteGeneralPOVMKraus U r * ρ.matrix *
              (finiteGeneralPOVMKraus U r)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := ((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q)
  calc
    (∑ r,
      (Matrix.trace
        ((A * finiteGeneralPOVMKraus U r) * ρ.matrix *
          (A * finiteGeneralPOVMKraus U r)ᴴ)).re) =
      (Matrix.trace
        (∑ r,
          (A * finiteGeneralPOVMKraus U r) * ρ.matrix *
            (A * finiteGeneralPOVMKraus U r)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ r,
            finiteGeneralPOVMKraus U r * ρ.matrix *
              (finiteGeneralPOVMKraus U r)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_eight_stage_eighth_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U)
              (k := k) (l := l) (m := m) (n := n)
              (o := o) (p := p) (q := q) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A] using htrace



/-- Forgetting the first outcome in a nine-stage finite general-POVM
experiment retains the first measurement's nonselective Kraus operation
around the branch formed by the eight selected later operations. This
is an equality of unnormalized selective matrices and preserves the
disturbance caused by the unobserved initial measurement.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_nine_stage_first_outcome_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (l : lam) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((((finiteGeneralPOVMKraus N l *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s));
    (∑ k,
      ((finiteGeneralPOVMKraus M k * A) * ρ.matrix) *
        (finiteGeneralPOVMKraus M k * A)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (A * ρ.matrix * Aᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  let A := ((((((((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s))
  calc
    (∑ k,
      ((finiteGeneralPOVMKraus M k * A) * ρ.matrix) *
        (finiteGeneralPOVMKraus M k * A)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (A * ρ.matrix * Aᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.conjTranspose_mul]
          simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]


/-- The scalar Born-probability marginal obtained by summing over
the first outcome of a nine-stage finite general-POVM experiment.
The sum of real joint probabilities equals the real trace of the
first POVM's nonselective Kraus action on the branch formed by the
eight retained later operations.

**Assumptions:** finite coordinate type and nine finite outcome
types; nine normalized finite POVMs with positive effects; and an
arbitrary finite density input. No commutation, invertibility,
full-rank, conditional-state normalization, or positive-probability
assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_nine_stage_first_outcome_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (l : lam) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((((finiteGeneralPOVMKraus N l *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s));
    (∑ k,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * A) * ρ.matrix *
          (finiteGeneralPOVMKraus M k * A)ᴴ)).re) =
      (Matrix.trace
        (∑ k, finiteGeneralPOVMKraus M k *
          (A * ρ.matrix * Aᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ)).re := by
  classical
  let A := ((((((((finiteGeneralPOVMKraus N l *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s))
  calc
    (∑ k,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * A) * ρ.matrix *
          (finiteGeneralPOVMKraus M k * A)ᴴ)).re) =
      (Matrix.trace
        (∑ k,
          (finiteGeneralPOVMKraus M k * A) * ρ.matrix *
            (finiteGeneralPOVMKraus M k * A)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (∑ k, finiteGeneralPOVMKraus M k *
          (A * ρ.matrix * Aᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_nine_stage_first_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V)
              (l := l) (m := m) (n := n) (o := o)
              (p := p) (q := q) (r := r) (s := s) (ρ := ρ)
          have htrace := congrArg
            (fun Z : Matrix ι ι ℂ => (Matrix.trace Z).re) h
          simpa [A] using htrace




/-- The nine-stage finite general-POVM selective-matrix marginal
obtained by forgetting the second measurement outcome. Summing over
the second result inserts its nonselective Kraus channel between the
retained first-stage operation and the selected seven-stage suffix.
The equality is at the unnormalized matrix level and preserves the
disturbance caused by the unobserved second measurement.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_nine_stage_second_outcome_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (k : κ) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k;
    let B := ((((((
      finiteGeneralPOVMKraus P m *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s);
    (∑ l,
      (((A * finiteGeneralPOVMKraus N l) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)) =
      A *
        (∑ l,
          finiteGeneralPOVMKraus N l *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus N l)ᴴ) *
        Aᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k
  let B := ((((((
    finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s)
  calc
    (∑ l,
        ((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ) =
      ∑ l, A *
        (finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ l, finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus N l)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]




/-- The scalar Born-probability marginal for the second outcome
of a nine-stage finite general-POVM experiment. Summing the joint
probabilities over the second outcome inserts the second measurement's
nonselective Kraus channel between the retained first-stage operation
and the selected seven-stage suffix. This is the scalar counterpart
of the nine-stage selective-matrix marginal.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_nine_stage_second_outcome_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (k : κ) (m : nu) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k;
    let B := ((((((
      finiteGeneralPOVMKraus P m *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s);
    (∑ l,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := finiteGeneralPOVMKraus M k
  let B := ((((((
    finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s)
  calc
    (∑ l,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ l,
          ((A * finiteGeneralPOVMKraus N l) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus N l) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ l,
            finiteGeneralPOVMKraus N l *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_nine_stage_second_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V)
              (k := k) (m := m) (n := n) (o := o)
              (p := p) (q := q) (r := r) (s := s) (ρ := ρ)
          have htrace := congrArg
            (fun Z : Matrix ι ι ℂ => (Matrix.trace Z).re) h
          simpa [A, B] using htrace



/-- The nine-stage finite general-POVM selective-matrix marginal
obtained by forgetting the third measurement outcome. Summing over
the third result inserts its nonselective Kraus channel between the
retained two-stage prefix and the selected six-stage suffix. The
identity is at the unnormalized matrix level and retains the
disturbance caused by the unobserved third measurement.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_nine_stage_third_outcome_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (k : κ) (l : lam) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l;
    let B := ((((((
      finiteGeneralPOVMKraus Q n *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s));
    (∑ m,
      (((A * finiteGeneralPOVMKraus P m) * B) *
        ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)) =
      A *
        (∑ m,
          finiteGeneralPOVMKraus P m *
            (B * ρ.matrix * Bᴴ) *
            (finiteGeneralPOVMKraus P m)ᴴ) *
        Aᴴ := by
  classical
  let A := finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l
  let B := ((((((
    finiteGeneralPOVMKraus Q n *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s))
  calc
    (∑ m,
        ((A * finiteGeneralPOVMKraus P m) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ) =
      ∑ m, A *
        (finiteGeneralPOVMKraus P m *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [Matrix.conjTranspose_mul]
            simp [A, B, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ m, finiteGeneralPOVMKraus P m *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus P m)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for the third outcome of a
nine-stage finite general-POVM experiment. Summing the joint
probabilities over the third-stage result gives the real trace of the
retained two-stage Kraus prefix surrounding the third POVM's
nonselective Kraus channel and the selected six-stage suffix. This is
the scalar counterpart of the third-outcome selective-matrix marginal.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_nine_stage_third_outcome_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (k : κ) (l : lam) (n : xi) (o : omega)
    (p : tau) (q : upsilon) (r : phi) (s : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l;
    let B := ((((((
      finiteGeneralPOVMKraus Q n *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s));
    (∑ m,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus P m) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ m,
            finiteGeneralPOVMKraus P m *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus P m)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l
  let B := ((((((
    finiteGeneralPOVMKraus Q n *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s))
  calc
    (∑ m,
      (Matrix.trace
        (((A * finiteGeneralPOVMKraus P m) * B) *
          ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re) =
      (Matrix.trace
        (∑ m,
          ((A * finiteGeneralPOVMKraus P m) * B) *
            ρ.matrix * ((A * finiteGeneralPOVMKraus P m) * B)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ m,
            finiteGeneralPOVMKraus P m *
              (B * ρ.matrix * Bᴴ) *
              (finiteGeneralPOVMKraus P m)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_nine_stage_third_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V)
              (k := k) (l := l) (n := n) (o := o)
              (p := p) (q := q) (r := r) (s := s) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A, B] using htrace


/-- Summing the unnormalized selective matrices over the ninth outcome
of a nine-stage finite general-POVM experiment applies the final POVM's
nonselective Kraus channel to the input, surrounded by the retained
eight-stage Kraus prefix. The identity is at matrix level and therefore
retains the disturbance of the unobserved final measurement.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_nine_stage_ninth_outcome_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r));
    (∑ s,
      ((A * finiteGeneralPOVMKraus V s) * ρ.matrix) *
        (A * finiteGeneralPOVMKraus V s)ᴴ) =
      A *
        (∑ s,
          finiteGeneralPOVMKraus V s * ρ.matrix *
            (finiteGeneralPOVMKraus V s)ᴴ) *
        Aᴴ := by
  classical
  let A := ((((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r))
  calc
    (∑ s,
      ((A * finiteGeneralPOVMKraus V s) * ρ.matrix) *
        (A * finiteGeneralPOVMKraus V s)ᴴ) =
      ∑ s, A *
        (finiteGeneralPOVMKraus V s * ρ.matrix *
          (finiteGeneralPOVMKraus V s)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [Matrix.conjTranspose_mul]
            simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ s, finiteGeneralPOVMKraus V s * ρ.matrix *
          (finiteGeneralPOVMKraus V s)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]



/-- The scalar Born-probability marginal for the ninth outcome of a
nine-stage finite general-POVM experiment. Summing the joint
probabilities over every ninth-stage result gives the real trace of
the retained eight-stage Kraus prefix surrounding the ninth POVM's
nonselective Kraus channel.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_nine_stage_ninth_outcome_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon) (r : phi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r));
    (∑ s,
      (Matrix.trace
        ((A * finiteGeneralPOVMKraus V s) * ρ.matrix *
          (A * finiteGeneralPOVMKraus V s)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ s,
            finiteGeneralPOVMKraus V s * ρ.matrix *
              (finiteGeneralPOVMKraus V s)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := ((((((((finiteGeneralPOVMKraus M k *
    finiteGeneralPOVMKraus N l) *
    finiteGeneralPOVMKraus P m) *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r))
  calc
    (∑ s,
      (Matrix.trace
        ((A * finiteGeneralPOVMKraus V s) * ρ.matrix *
          (A * finiteGeneralPOVMKraus V s)ᴴ)).re) =
      (Matrix.trace
        (∑ s,
          (A * finiteGeneralPOVMKraus V s) * ρ.matrix *
            (A * finiteGeneralPOVMKraus V s)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ s,
            finiteGeneralPOVMKraus V s * ρ.matrix *
              (finiteGeneralPOVMKraus V s)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_nine_stage_ninth_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V)
              (k := k) (l := l) (m := m) (n := n)
              (o := o) (p := p) (q := q) (r := r) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A] using htrace


/-- Summing the unnormalized selective matrices over the tenth outcome
of a ten-stage finite general-POVM experiment applies the final POVM's
nonselective Kraus channel to the input, surrounded by the retained
nine-stage Kraus prefix. This preserves the disturbance of the unobserved
final measurement at matrix level.

**Assumptions:** finite coordinate type and ten finite outcome types;
ten normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_ten_stage_tenth_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon) (r : phi) (s : chi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r) * finiteGeneralPOVMKraus V s);
    (∑ t,
      ((A * finiteGeneralPOVMKraus W t) * ρ.matrix) *
        (A * finiteGeneralPOVMKraus W t)ᴴ) =
      A *
        (∑ t,
          finiteGeneralPOVMKraus W t * ρ.matrix *
            (finiteGeneralPOVMKraus W t)ᴴ) *
        Aᴴ := by
  classical
  let A := ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r) * finiteGeneralPOVMKraus V s)
  calc
    (∑ t,
      ((A * finiteGeneralPOVMKraus W t) * ρ.matrix) *
        (A * finiteGeneralPOVMKraus W t)ᴴ) =
      ∑ t, A *
        (finiteGeneralPOVMKraus W t * ρ.matrix *
          (finiteGeneralPOVMKraus W t)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Matrix.conjTranspose_mul]
            simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ t, finiteGeneralPOVMKraus W t * ρ.matrix *
          (finiteGeneralPOVMKraus W t)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- For any complex input matrix, summing the ten-stage selective Kraus
outputs over the tenth outcome applies the final POVM's nonselective
Kraus channel, surrounded by the retained nine-stage Kraus prefix.
This is the arbitrary-input-matrix extension of the density-state
marginal identity.

**Assumptions:** finite coordinate type and ten finite outcome types;
ten normalized finite POVMs with positive effects; and an arbitrary
complex input matrix. No positivity, Hermiticity, trace normalization,
commutation, invertibility, or full-rank assumption is imposed.
-/
theorem finiteGeneralSelectiveMatrix_ten_stage_tenth_outcome_marginal_arbitrary_matrix
    {lam nu xi omega tau upsilon phi chi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon) (r : phi) (s : chi)
    (X : Matrix ι ι ℂ) :
    let A := ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r) * finiteGeneralPOVMKraus V s);
    (∑ t,
      ((A * finiteGeneralPOVMKraus W t) * X) *
        (A * finiteGeneralPOVMKraus W t)ᴴ) =
      A *
        (∑ t,
          finiteGeneralPOVMKraus W t * X *
            (finiteGeneralPOVMKraus W t)ᴴ) *
        Aᴴ := by
  classical
  let A := ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r) * finiteGeneralPOVMKraus V s)
  calc
    (∑ t,
      ((A * finiteGeneralPOVMKraus W t) * X) *
        (A * finiteGeneralPOVMKraus W t)ᴴ) =
      ∑ t, A *
        (finiteGeneralPOVMKraus W t * X *
          (finiteGeneralPOVMKraus W t)ᴴ) * Aᴴ := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Matrix.conjTranspose_mul]
            simp [A, Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = A *
        (∑ t, finiteGeneralPOVMKraus W t * X *
          (finiteGeneralPOVMKraus W t)ᴴ) * Aᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]


/-- The scalar Born-probability marginal for the tenth outcome of a
ten-stage finite general-POVM experiment. Summing the joint probabilities
over all tenth-stage results gives the real trace probability obtained by
retaining the first nine selected outcomes and inserting the tenth POVM's
nonselective Kraus channel.

**Assumptions:** finite coordinate type and ten finite outcome types;
ten normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_ten_stage_tenth_outcome_marginal
    {lam nu xi omega tau upsilon phi chi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι chi)
    (W : FiniteGeneralPOVM ι psi)
    (k : κ) (l : lam) (m : nu) (n : xi)
    (o : omega) (p : tau) (q : upsilon) (r : phi) (s : chi)
    (ρ : FiniteGeneralDensityState ι) :
    let A := (((((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
      finiteGeneralPOVMKraus P m) *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s));
    (∑ t,
      (Matrix.trace
        ((A * finiteGeneralPOVMKraus W t) * ρ.matrix *
          (A * finiteGeneralPOVMKraus W t)ᴴ)).re) =
      (Matrix.trace
        (A *
          (∑ t,
            finiteGeneralPOVMKraus W t * ρ.matrix *
              (finiteGeneralPOVMKraus W t)ᴴ) *
          Aᴴ)).re := by
  classical
  let A := (((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus S p) * finiteGeneralPOVMKraus T q) * finiteGeneralPOVMKraus U r) * finiteGeneralPOVMKraus V s))
  calc
    (∑ t,
      (Matrix.trace
        ((A * finiteGeneralPOVMKraus W t) * ρ.matrix *
          (A * finiteGeneralPOVMKraus W t)ᴴ)).re) =
      (Matrix.trace
        (∑ t,
          (A * finiteGeneralPOVMKraus W t) * ρ.matrix *
            (A * finiteGeneralPOVMKraus W t)ᴴ)).re := by
              rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace
        (A *
          (∑ t,
            finiteGeneralPOVMKraus W t * ρ.matrix *
              (finiteGeneralPOVMKraus W t)ᴴ) *
          Aᴴ)).re := by
          have h :=
            finiteGeneralSelectiveMatrix_ten_stage_tenth_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V) (W := W)
              (k := k) (l := l) (m := m) (n := n)
              (o := o) (p := p) (q := q) (r := r) (s := s) (ρ := ρ)
          have htrace := congrArg
            (fun X : Matrix ι ι ℂ => (Matrix.trace X).re) h
          simpa [A] using htrace


/-- Jointly forgetting the first two outcomes of a nine-stage finite
general-POVM experiment composes the first two nonselective Kraus
channels in chronological order. The remaining seven outcomes stay
selective, and the identity is stated for unnormalized output matrices.
Thus the two discarded outcomes are marginalized jointly without
discarding the state disturbance caused by either measurement.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralSelectiveMatrix_nine_stage_first_two_outcomes_joint_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (m : nu) (n : xi) (o : omega) (p : tau)
    (q : upsilon) (r : phi) (s : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let B := ((((((finiteGeneralPOVMKraus P m *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s);
    (∑ k, ∑ l,
      (((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) * B) *
        ρ.matrix) *
        ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) * B)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (∑ l, finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  let B := ((((((finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s)
  calc
    (∑ k, ∑ l,
      (((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) * B) *
        ρ.matrix) *
        ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) * B)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k *
        (∑ l, finiteGeneralPOVMKraus N l *
          (B * ρ.matrix * Bᴴ) *
          (finiteGeneralPOVMKraus N l)ᴴ) *
        (finiteGeneralPOVMKraus M k)ᴴ := by
          apply Finset.sum_congr rfl
          intro k hk
          have h :=
            finiteGeneralSelectiveMatrix_nine_stage_second_outcome_marginal
              (M := M) (N := N) (P := P) (Q := Q) (R := R)
              (S := S) (T := T) (U := U) (V := V)
              (k := k) (m := m) (n := n) (o := o)
              (p := p) (q := q) (r := r) (s := s) (ρ := ρ)
          simpa [B] using h


/-- The scalar Born-probability counterpart of the joint first-two-outcome
marginal. Summing the nine-stage joint probabilities over both initial
outcomes equals the sum over the first outcome of the real trace obtained
by applying the second POVM's nonselective Kraus channel to the retained
seven-stage branch. This records the chronological composition of the
two discarded measurements at the probability level.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite POVMs with positive effects; and an arbitrary
finite density input. No commutation, invertibility, full-rank,
conditional-state normalization, or positive-probability assumption
is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_nine_stage_first_two_outcomes_joint_marginal
    {lam nu xi omega tau upsilon phi psi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype omega] [DecidableEq omega]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype phi] [DecidableEq phi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι nu)
    (Q : FiniteGeneralPOVM ι xi)
    (R : FiniteGeneralPOVM ι omega)
    (S : FiniteGeneralPOVM ι tau)
    (T : FiniteGeneralPOVM ι upsilon)
    (U : FiniteGeneralPOVM ι phi)
    (V : FiniteGeneralPOVM ι psi)
    (m : nu) (n : xi) (o : omega) (p : tau)
    (q : upsilon) (r : phi) (s : psi)
    (ρ : FiniteGeneralDensityState ι) :
    let B := ((((((finiteGeneralPOVMKraus P m *
      finiteGeneralPOVMKraus Q n) *
      finiteGeneralPOVMKraus R o) *
      finiteGeneralPOVMKraus S p) *
      finiteGeneralPOVMKraus T q) *
      finiteGeneralPOVMKraus U r) *
      finiteGeneralPOVMKraus V s);
    (∑ k, ∑ l,
      (Matrix.trace
        (((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) * B) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) * B)ᴴ)).re) =
      ∑ k,
        (Matrix.trace
          (finiteGeneralPOVMKraus M k *
            (∑ l,
              finiteGeneralPOVMKraus N l *
                (B * ρ.matrix * Bᴴ) *
                (finiteGeneralPOVMKraus N l)ᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ)).re := by
  classical
  let B := ((((((finiteGeneralPOVMKraus P m *
    finiteGeneralPOVMKraus Q n) *
    finiteGeneralPOVMKraus R o) *
    finiteGeneralPOVMKraus S p) *
    finiteGeneralPOVMKraus T q) *
    finiteGeneralPOVMKraus U r) *
    finiteGeneralPOVMKraus V s)
  apply Finset.sum_congr rfl
  intro k hk
  have h :=
    finiteGeneralMixedOutcomeProbability_nine_stage_second_outcome_marginal
      (M := M) (N := N) (P := P) (Q := Q) (R := R)
      (S := S) (T := T) (U := U) (V := V)
      (k := k) (m := m) (n := n) (o := o)
      (p := p) (q := q) (r := r) (s := s) (ρ := ρ)
  simpa [B] using h


/-- The probability of an arbitrary finite event of POVM outcomes is
the Born trace of the sum of its effects. This is the finite
coarse-graining law: a subset of mutually exclusive outcomes can be
treated as one event without normalizing any conditional state.

**Assumptions:** a finite coordinate type, a finite outcome type, a
normalized finite POVM with positive effects (encoded by
`FiniteGeneralPOVM`), an arbitrary finite density input, and an
arbitrary subset of outcomes. No commutation, invertibility,
full-rank, or positive-probability assumption is imposed.
-/
theorem finiteGeneralMixedOutcomeProbability_sum_eq_effectTrace
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (S : Finset κ) :
    (∑ k ∈ S, finiteGeneralMixedOutcomeProbability M k ρ) =
      (Matrix.trace (ρ.matrix * (∑ k ∈ S, M.effects k))).re := by
  classical
  calc
    (∑ k ∈ S, finiteGeneralMixedOutcomeProbability M k ρ) =
        ∑ k ∈ S, (Matrix.trace (ρ.matrix * M.effects k)).re := by
          apply Finset.sum_congr rfl
          intro k hk
          exact finiteGeneralMixedOutcomeProbability_eq_effectTrace M k ρ
    _ = (Matrix.trace (∑ k ∈ S, ρ.matrix * M.effects k)).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace (ρ.matrix * (∑ k ∈ S, M.effects k))).re := by
          rw [Matrix.mul_sum]


/-- The probability of any selected finite event in a normalized
finite general POVM is at most one. Unlike the single-outcome bound,
this controls the sum over an arbitrary set of mutually exclusive
outcomes, so it is a genuine coarse-grained event bound.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects; an arbitrary finite density input;
and an arbitrary finite subset of outcomes. No commutation,
invertibility, full-rank, or positive-probability assumption is needed.
-/
theorem finiteGeneralMixedOutcomeProbability_event_le_one
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (S : Finset κ) :
    (∑ k ∈ S, finiteGeneralMixedOutcomeProbability M k ρ) ≤ 1 := by
  calc
    (∑ k ∈ S, finiteGeneralMixedOutcomeProbability M k ρ) ≤
        ∑ k, finiteGeneralMixedOutcomeProbability M k ρ := by
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ S)
            (by
              intro k hk hnot
              exact finiteGeneralMixedOutcomeProbability_nonneg M k ρ)
    _ = 1 := finiteGeneralMixedOutcomeProbability_sum_eq_one M ρ

/-- The effect obtained by coarse-graining any finite event of a
normalized finite general POVM is positive semidefinite. Thus every
finite subset of outcomes defines a legitimate positive event effect,
not merely a scalar probability.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM whose individual effects are positive semidefinite,
encoded by `FiniteGeneralPOVM`; and an arbitrary finite subset of
outcomes. No commutation, invertibility, full-rank, or positive-probability
assumption is required.
-/
theorem finiteGeneralPOVM_eventEffect_posSemidef
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ) :
    Matrix.PosSemidef (∑ k in S, M.effects k) := by
  classical
  have hsumPos : ∀ s : Finset κ,
      Matrix.PosSemidef (∑ k in s, M.effects k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (M.effects_positive a).add ih
  exact hsumPos S

/-- Every finite-event effect of a normalized finite POVM is bounded
above by the identity in the positive-semidefinite order: the
difference between the identity and the event effect is itself
positive semidefinite. The proof identifies that difference with
the effect of the complementary event.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; and an arbitrary finite
outcome event. No input state, commutativity, invertibility,
full-rank, or nonzero-event-probability assumption is required. -/
theorem finiteGeneralPOVM_eventEffect_compl_posSemidef
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ) :
    Matrix.PosSemidef
      (1 - ∑ k in S, M.effects k) := by
  classical
  have hdisj : Disjoint S Sᶜ := by
    simp [Finset.disjoint_left]
  have hunion : S ∪ Sᶜ = (Finset.univ : Finset κ) := by
    ext k
    simp
  have hsum :
      (∑ k in S, M.effects k) +
        (∑ k in Sᶜ, M.effects k) = 1 := by
    rw [← Finset.sum_union hdisj, hunion]
    exact M.normalized
  have hcompl :
      1 - (∑ k in S, M.effects k) =
        ∑ k in Sᶜ, M.effects k := by
    rw [← hsum]
    abel
  rw [hcompl]
  exact finiteGeneralPOVM_eventEffect_posSemidef M Sᶜ

/-- The coarse-grained effect of the complementary event is exactly
the identity minus the effect of the event. This identifies the
complement operation at the operator level, not only through its
positive-semidefinite remainder.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; and an arbitrary finite
outcome event. No state, probability, commutativity, invertibility,
or full-rank assumption is required. -/
theorem finiteGeneralPOVM_eventEffect_compl
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ) :
    (∑ k in Sᶜ, M.effects k) =
      1 - (∑ k in S, M.effects k) := by
  classical
  have hdisj : Disjoint S Sᶜ := by
    simp [Finset.disjoint_left]
  have hunion : S ∪ Sᶜ = (Finset.univ : Finset κ) := by
    ext k
    simp
  have hsum :
      (∑ k in S, M.effects k) +
        (∑ k in Sᶜ, M.effects k) = 1 := by
    rw [← Finset.sum_union hdisj, hunion]
    exact M.normalized
  rw [← hsum]
  abel





/-- The unnormalized mixed-state output associated with a finite event
is the sum of the selective outputs of all outcomes in that event. -/
def finiteGeneralEventSelectiveMatrix
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (ρ : FiniteGeneralDensityState ι) : Matrix ι ι ℂ :=
  ∑ k in S, finiteGeneralSelectiveMatrix M k ρ

/-- Coarse-graining a finite event preserves positive semidefiniteness
of its unnormalized mixed-state output. -/
theorem finiteGeneralEventSelectiveMatrix_posSemidef
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.PosSemidef (finiteGeneralEventSelectiveMatrix M S ρ) := by
  classical
  have hsumPos : ∀ s : Finset κ,
      Matrix.PosSemidef
        (∑ k in s, finiteGeneralSelectiveMatrix M k ρ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (finiteGeneralSelectiveMatrix_posSemidef M a ρ).add ih
  exact hsumPos S

/-- A finite-event selective map of a finite general POVM preserves
positive semidefiniteness for every positive-semidefinite input matrix,
not only for trace-one density matrices. This is positivity on the full
positive cone for each coarse-grained outcome event.

**Assumptions:** finite coordinate and outcome types; a finite general
POVM with positive effects; an arbitrary finite outcome event; and an
arbitrary complex input matrix assumed positive semidefinite. No
trace-one normalization, strict positivity, invertibility, or
full-rank assumption is imposed. -/
theorem finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    Matrix.PosSemidef
      (∑ k in S, finiteGeneralPOVMKraus M k * A *
        (finiteGeneralPOVMKraus M k)ᴴ) := by
  classical
  have hsumPos : ∀ s : Finset κ,
      Matrix.PosSemidef
        (∑ k in s, finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hA.mul_mul_conjTranspose_same
          (finiteGeneralPOVMKraus M a)).add ih
  exact hsumPos S

/-- The trace of the coarse-grained selective output is the event
probability, embedded as a real scalar in ℂ. -/
theorem finiteGeneralEventSelectiveMatrix_trace
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralEventSelectiveMatrix M S ρ) =
      (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ : ℝ) := by
  apply Complex.ext
  · simp [finiteGeneralEventSelectiveMatrix,
      finiteGeneralMixedOutcomeProbability, Matrix.trace_sum, Complex.re_sum]
  · rw [finiteGeneralEventSelectiveMatrix, Matrix.trace_sum, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro k hk
    exact finiteGeneralTrace_im_eq_zero _
      (finiteGeneralSelectiveMatrix_posSemidef M k ρ)

/-- The normalized conditional density matrix for a finite event of
POVM outcomes. Its unnormalized branch is the sum of the selective
mixed-state outputs in the event, divided by the total event
probability. The event may contain any finite subset of outcomes.

**Assumptions:** a finite coordinate type and finite outcome type;
a normalized finite POVM with positive effects, encoded by
`FiniteGeneralPOVM`; an arbitrary finite density input; an arbitrary
event `S : Finset κ`; and strict positivity of the event probability.
No commutativity, invertibility, or full-rank assumption is imposed. -/
def finiteGeneralEventConditionalDensity
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < ∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) :
    FiniteGeneralDensityState ι where
  matrix :=
    ((1 / (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) : ℝ) : ℂ) •
      finiteGeneralEventSelectiveMatrix M S ρ
  positive := finitePosSemidef_ofReal_smul _
    (finiteGeneralEventSelectiveMatrix_posSemidef M S ρ) _ (by positivity)
  trace_one := by
    rw [Matrix.trace_smul, finiteGeneralEventSelectiveMatrix_trace]
    push_cast
    field_simp [hp.ne']
    exact div_self (by exact_mod_cast hp.ne')

/-- Weighting the normalized conditional state of a finite event by
its total Born probability recovers the sum of its unnormalized
selective branches. This is the finite coarse-grained ensemble
reconstruction law, valid even when the event contains noncommuting
POVM outcomes.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects; an arbitrary finite density input;
an arbitrary finite event; and strictly positive total event
probability. No commutativity, invertibility, or full-rank assumption
is imposed. -/
theorem finiteGeneralEventConditionalDensity_scaled
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hp : 0 < ∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) :
    (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
      (finiteGeneralEventConditionalDensity M S ρ hp).matrix =
        finiteGeneralEventSelectiveMatrix M S ρ := by
  change
    (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
      (((1 / (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) : ℝ) : ℂ) •
        finiteGeneralEventSelectiveMatrix M S ρ) =
      finiteGeneralEventSelectiveMatrix M S ρ
  rw [smul_smul]
  have hp0 : (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) ≠ 0 :=
    ne_of_gt hp
  have hscalar :
      (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) *
        ((1 / (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hp0]
    exact div_self (by exact_mod_cast hp0)
  rw [hscalar, one_smul]


/-- For two disjoint finite outcome events, the unnormalized branch
of their union is the sum of the two event branches. Consequently,
when both event probabilities are positive, the conditional state
of the union is the probability-weighted mixture of the two event
conditional states.

**Assumptions:** finite coordinate and outcome types; one normalized
finite POVM with positive effects; an arbitrary finite density input;
disjoint finite events; and strictly positive probability for each
event. No commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralEventConditionalDensity_disjoint_union
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ) (ρ : FiniteGeneralDensityState ι)
    (hST : Disjoint S T)
    (hpS : 0 < ∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ)
    (hpT : 0 < ∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ) :
    (∑ k in S ∪ T, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (S ∪ T) ρ (by
          rw [Finset.sum_union hST]
          exact add_pos hpS hpT)).matrix =
      (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M S ρ hpS).matrix +
        (∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M T ρ hpT).matrix := by
  classical
  have hpU : 0 < ∑ k in S ∪ T, finiteGeneralMixedOutcomeProbability M k ρ := by
    rw [Finset.sum_union hST]
    exact add_pos hpS hpT
  rw [finiteGeneralEventConditionalDensity_scaled M (S ∪ T) ρ hpU,
    finiteGeneralEventConditionalDensity_scaled M S ρ hpS,
    finiteGeneralEventConditionalDensity_scaled M T ρ hpT]
  unfold finiteGeneralEventSelectiveMatrix
  rw [Finset.sum_union hST]


/-- Conditioning on a larger finite event is the probability-weighted
mixture of conditioning on a contained event and on the outcomes newly
added by the larger event. This is the nested-event form of the
law of total conditional state, obtained by splitting the larger event
into the contained event and its set difference.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects; a finite density input; finite
events S ⊆ T; and strictly positive probabilities for S and T \ S.
The probability of T is then positive by disjoint additivity. No
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralEventConditionalDensity_nested_event_mixture
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hST : S ⊆ T)
    (hpS : 0 < ∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ)
    (hpDiff : 0 < ∑ k in T \ S, finiteGeneralMixedOutcomeProbability M k ρ) :
    (∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M T ρ (by
          have hdisj : Disjoint S (T \ S) := by
            rw [Finset.disjoint_left]
            intro a haS haDiff
            exact (Finset.mem_sdiff.mp haDiff).2 haS
          rw [← Finset.union_sdiff_of_subset hST, Finset.sum_union hdisj]
          exact add_pos hpS hpDiff)).matrix =
      (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M S ρ hpS).matrix +
        (∑ k in T \ S, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (T \ S) ρ hpDiff).matrix := by
  classical
  have hdisj : Disjoint S (T \ S) := by
    rw [Finset.disjoint_left]
    intro a haS haDiff
    exact (Finset.mem_sdiff.mp haDiff).2 haS
  have hunion : S ∪ (T \ S) = T :=
    Finset.union_sdiff_of_subset hST
  have hmix :=
    finiteGeneralEventConditionalDensity_disjoint_union
      M S (T \ S) ρ hdisj hpS hpDiff
  simpa [hunion] using hmix


/-- A finite pairwise-disjoint family of outcome events has a
conditional state equal to the probability-weighted mixture of the
conditional states of its members. The union event is understood as
`F.biUnion E`; this is the finite-partition composition law extending
the two-event mixture identity.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects; an arbitrary finite density input;
a finite index set of events that are pairwise disjoint; positive
probability for each indexed event and for their union. No
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralEventConditionalDensity_finite_disjoint_union
    {α : Type*} [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hp : ∀ a ∈ F,
      0 < ∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ)
    (hpUnion : 0 < ∑ k in F.biUnion E,
      finiteGeneralMixedOutcomeProbability M k ρ) :
    (∑ k in F.biUnion E, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (F.biUnion E) ρ hpUnion).matrix =
      ∑ a in F.attach,
        (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (E a.1) ρ (hp a.1 a.2)).matrix := by
  classical
  rw [finiteGeneralEventConditionalDensity_scaled M (F.biUnion E) ρ hpUnion]
  calc
    finiteGeneralEventSelectiveMatrix M (F.biUnion E) ρ =
        ∑ a in F, finiteGeneralEventSelectiveMatrix M (E a) ρ := by
          change
            (∑ k in F.biUnion E, finiteGeneralSelectiveMatrix M k ρ) =
              ∑ a in F, ∑ k in E a, finiteGeneralSelectiveMatrix M k ρ
          rw [Finset.sum_biUnion hdisj]
    _ = ∑ a in F.attach,
        finiteGeneralEventSelectiveMatrix M (E a.1) ρ := by
          exact (Finset.sum_attach F
            (fun a => finiteGeneralEventSelectiveMatrix M (E a) ρ)).symm
    _ = ∑ a in F.attach,
        (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (E a.1) ρ (hp a.1 a.2)).matrix := by
          apply Finset.sum_congr rfl
          intro a ha
          exact (finiteGeneralEventConditionalDensity_scaled M (E a.1) ρ
            (hp a.1 a.2)).symm


/-- A finite nonempty pairwise-disjoint family of outcome events has
a conditional state equal to the probability-weighted mixture of the
conditional states of its members. Strict positivity of every cell
already implies strict positivity of the union, so no separate
positive-union-probability premise is needed.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects; a finite density input; a finite
nonempty index set of pairwise-disjoint events; and strictly positive
probability for each indexed event. No separate union-positivity,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralEventConditionalDensity_finite_disjoint_union_of_nonempty
    {α : Type*} [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hF : F.Nonempty)
    (hp : ∀ a ∈ F,
      0 < ∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ) :
    (∑ k in F.biUnion E, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (F.biUnion E) ρ (by
          classical
          obtain ⟨a, ha⟩ := hF
          have hle :
              (∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ) ≤
                ∑ b in F, ∑ k in E b,
                  finiteGeneralMixedOutcomeProbability M k ρ :=
            Finset.single_le_sum
              (fun b hb =>
                Finset.sum_nonneg
                  (fun k hk => finiteGeneralMixedOutcomeProbability_nonneg M k ρ))
              ha
          have hsum :
              0 < ∑ b in F, ∑ k in E b,
                finiteGeneralMixedOutcomeProbability M k ρ :=
            lt_of_lt_of_le (hp a ha) hle
          rw [Finset.sum_biUnion hdisj]
          exact hsum)).matrix =
      ∑ a in F.attach,
        (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (E a.1) ρ (hp a.1 a.2)).matrix := by
  classical
  obtain ⟨a, ha⟩ := hF
  have hle :
      (∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ) ≤
        ∑ b in F, ∑ k in E b,
          finiteGeneralMixedOutcomeProbability M k ρ :=
    Finset.single_le_sum
      (fun b hb =>
        Finset.sum_nonneg
          (fun k hk => finiteGeneralMixedOutcomeProbability_nonneg M k ρ))
      ha
  have hsum :
      0 < ∑ b in F, ∑ k in E b,
        finiteGeneralMixedOutcomeProbability M k ρ :=
    lt_of_lt_of_le (hp a ha) hle
  have hpUnion :
      0 < ∑ k in F.biUnion E,
        finiteGeneralMixedOutcomeProbability M k ρ := by
    rw [Finset.sum_biUnion hdisj]
    exact hsum
  exact finiteGeneralEventConditionalDensity_finite_disjoint_union
    M F E ρ hdisj hp hpUnion


/-- A partition of all measurement outcomes into two disjoint finite
events decomposes the nonselective post-measurement output into the
probability-weighted conditional states of the two events. This is the
ensemble reconstruction law for a complete two-cell coarse-graining.

**Assumptions:** finite coordinate and outcome types; a normalized
finite POVM with positive effects; an arbitrary finite density input;
two disjoint finite events whose union is the full outcome type; and
strictly positive probability for each event. No commutativity,
invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralEventConditionalDensity_partition_reconstruct_nonselective
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hST : Disjoint S T)
    (hcover : S ∪ T = Finset.univ)
    (hpS : 0 < ∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ)
    (hpT : 0 < ∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ) :
    (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M S ρ hpS).matrix +
      (∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M T ρ hpT).matrix =
      finiteGeneralNonselectiveMatrix M ρ := by
  rw [finiteGeneralEventConditionalDensity_scaled M S ρ hpS,
    finiteGeneralEventConditionalDensity_scaled M T ρ hpT]
  unfold finiteGeneralEventSelectiveMatrix finiteGeneralNonselectiveMatrix
  rw [← hcover, Finset.sum_union hST]



/-- A finite pairwise-disjoint partition of all outcomes reconstructs
the nonselective post-measurement output as the probability-weighted
sum of the conditional states of every cell. This is the finite
multi-cell ensemble decomposition law.

**Assumptions:** finite coordinate and outcome types; one normalized
finite POVM with positive effects; an arbitrary finite density input;
a finite index set of events that are pairwise disjoint and whose union
is the full outcome type; strictly positive probability for each cell
and for the union. No commutativity, invertibility, or full-rank
assumption is imposed. -/
theorem finiteGeneralEventConditionalDensity_finite_partition_reconstruct_nonselective
    {α : Type*} [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hcover : F.biUnion E = Finset.univ)
    (hp : ∀ a ∈ F,
      0 < ∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ)
    (hpUnion : 0 < ∑ k in F.biUnion E,
      finiteGeneralMixedOutcomeProbability M k ρ) :
    ∑ a in F.attach,
      (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (E a.1) ρ (hp a.1 a.2)).matrix =
      finiteGeneralNonselectiveMatrix M ρ := by
  classical
  have hmix :=
    finiteGeneralEventConditionalDensity_finite_disjoint_union
      M F E ρ hdisj hp hpUnion
  calc
    (∑ a in F.attach,
        (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (E a.1) ρ
            (hp a.1 a.2)).matrix) =
        (∑ k in F.biUnion E,
          finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (F.biUnion E) ρ
            hpUnion).matrix := hmix.symm
    _ = finiteGeneralEventSelectiveMatrix M (F.biUnion E) ρ :=
      finiteGeneralEventConditionalDensity_scaled M (F.biUnion E) ρ hpUnion
    _ = finiteGeneralNonselectiveMatrix M ρ := by
      rw [hcover]
      simp [finiteGeneralEventSelectiveMatrix, finiteGeneralNonselectiveMatrix]



/-- Coarse-graining both stages of a sequential pair of finite
general-POVM measurements over arbitrary finite events composes the
second-stage event operation inside each retained first-stage branch.
The identity preserves the ordered Kraus disturbance and does not
replace either selected event by a nonselective measurement over all
outcomes.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; an arbitrary complex input matrix;
and arbitrary finite subsets of outcomes at both stages. No
positivity, Hermiticity, trace normalization, commutation,
invertibility, or full-rank assumption on the input is required. -/
theorem finiteGeneralSelectiveMatrix_two_stage_finite_event_compose
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (S : Finset κ) (T : Finset lam) (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T,
      (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        A *
        ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l)ᴴ)) =
      ∑ k in S,
        finiteGeneralPOVMKraus M k *
          (∑ l in T,
            finiteGeneralPOVMKraus N l * A *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- The trace of the unnormalized selective output for a finite event
is the complex Born trace against the sum of the event's POVM effects.
This is the matrix-trace form of finite-event coarse graining and
connects the instrument-level branch directly to its event effect.

**Assumptions:** finite coordinate and outcome types; one normalized
finite POVM with positive effects, encoded by `FiniteGeneralPOVM`;
an arbitrary finite density input; and an arbitrary finite event.
No commutation, invertibility, full-rank, or positive-probability
assumption is imposed.
-/
theorem finiteGeneralEventSelectiveMatrix_trace_eq_effect
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace (finiteGeneralEventSelectiveMatrix M S ρ) =
      Matrix.trace (ρ.matrix * (∑ k in S, M.effects k)) := by
  classical
  unfold finiteGeneralEventSelectiveMatrix
  rw [Matrix.trace_sum]
  calc
    (∑ k in S, Matrix.trace (finiteGeneralSelectiveMatrix M k ρ)) =
        ∑ k in S, Matrix.trace (ρ.matrix * M.effects k) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact finiteGeneralSelectiveMatrix_trace_eq_effect M k ρ
    _ = Matrix.trace (∑ k in S, ρ.matrix * M.effects k) := by
          rw [← Matrix.trace_sum]
    _ = Matrix.trace (ρ.matrix * (∑ k in S, M.effects k)) := by
          rw [Matrix.mul_sum]


/-- The finite-event Kraus map is trace-dual to its coarse-grained
POVM effect for every complex input matrix, not only normalized density
states. This is the finite-event Heisenberg-picture Born identity.

**Assumptions:** finite coordinate and outcome types; one normalized
finite POVM with positive effects, encoded by `FiniteGeneralPOVM`;
an arbitrary finite event `S : Finset κ`; and an arbitrary complex
matrix input. No positivity, Hermiticity, trace normalization,
commutativity, invertibility, full-rank, or positive-event-probability
assumption is imposed.
-/
theorem finiteGeneralEventSelectiveMatrix_trace_eq_effect_arbitrary_matrix
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) =
      Matrix.trace (A * (∑ k in S, M.effects k)) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    Matrix.trace
        (finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) =
      Matrix.trace
        (A *
          ((finiteGeneralPOVMKraus M k)ᴴ *
            finiteGeneralPOVMKraus M k)) := by
              rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    _ = Matrix.trace (A * M.effects k) := by
          simp only [finiteGeneralPOVMKraus]
          rw [(M.effects_positive k).posSemidef_sqrt.isHermitian.eq,
            (M.effects_positive k).sqrt_mul_self]


/-- The selective map associated with any finite event is trace
non-increasing on the positive-semidefinite cone. Its output trace
cannot exceed the input trace, even when the input is not normalized
to trace one. This is the finite-dimensional instrument form of
probabilistic trace decrease for a selected measurement event.

**Assumptions:** finite coordinate and outcome types (from the enclosing
section); a normalized finite general POVM with positive effects; an
arbitrary finite event; and an arbitrary complex input matrix assumed
positive semidefinite. No trace-one normalization, commutativity,
invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralEventSelectiveMatrix_trace_le_input_trace
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    (Matrix.trace
      (∑ k in S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ)).re ≤
      (Matrix.trace A).re := by
  classical
  have htotal :
      Matrix.trace
        (∑ k,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) =
        Matrix.trace A := by
    calc
      Matrix.trace
          (∑ k,
            finiteGeneralPOVMKraus M k * A *
              (finiteGeneralPOVMKraus M k)ᴴ) =
          Matrix.trace (A * (∑ k, M.effects k)) :=
        finiteGeneralEventSelectiveMatrix_trace_eq_effect_arbitrary_matrix
          M Finset.univ A
      _ = Matrix.trace A := by
        rw [M.normalized, Matrix.mul_one]
  calc
    (Matrix.trace
        (∑ k in S,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ)).re =
        ∑ k in S,
          (Matrix.trace
            (finiteGeneralPOVMKraus M k * A *
              (finiteGeneralPOVMKraus M k)ᴴ)).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ ≤
        ∑ k,
          (Matrix.trace
            (finiteGeneralPOVMKraus M k * A *
              (finiteGeneralPOVMKraus M k)ᴴ)).re := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro k hk hnot
          exact finiteGeneralTrace_re_nonneg _
            (hA.mul_mul_conjTranspose_same (finiteGeneralPOVMKraus M k))
    _ =
        (Matrix.trace
          (∑ k,
            finiteGeneralPOVMKraus M k * A *
              (finiteGeneralPOVMKraus M k)ᴴ)).re := by
          rw [Matrix.trace_sum, Complex.re_sum]
    _ = (Matrix.trace A).re := congrArg Complex.re htotal


/-- The traces of the selective outputs for a finite event and its
complement conserve the input trace exactly, even for an arbitrary
complex input matrix. This is stronger than a trace-nonincreasing
bound: the trace deficit of either branch is exactly accounted for
by the complementary branch.

**Assumptions:** finite coordinate and outcome types (from the enclosing
section); a normalized finite general POVM with positive effects; an
arbitrary finite event; and an arbitrary complex input matrix. No
positivity, Hermiticity, trace-one normalization, commutativity,
invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralEventSelectiveMatrix_trace_compl_conservation_arbitrary_matrix
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
        (∑ k in S,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) +
      Matrix.trace
        (∑ k in Sᶜ,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) =
      Matrix.trace A := by
  classical
  have heffects :
      (∑ k in S, M.effects k) +
        (∑ k in Sᶜ, M.effects k) =
          ∑ k, M.effects k := by
    have hdisj : Disjoint S Sᶜ := disjoint_compl_right
    have hunion : S ∪ Sᶜ = (Finset.univ : Finset κ) := by
      ext k
      simp
    calc
      (∑ k in S, M.effects k) +
          (∑ k in Sᶜ, M.effects k) =
        ∑ k in S ∪ Sᶜ, M.effects k := by
          rw [Finset.sum_union hdisj]
      _ = ∑ k, M.effects k := by
          rw [hunion]
  calc
    Matrix.trace
        (∑ k in S,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) +
      Matrix.trace
        (∑ k in Sᶜ,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) =
      Matrix.trace (A * (∑ k in S, M.effects k)) +
        Matrix.trace (A * (∑ k in Sᶜ, M.effects k)) := by
          rw [finiteGeneralEventSelectiveMatrix_trace_eq_effect_arbitrary_matrix,
            finiteGeneralEventSelectiveMatrix_trace_eq_effect_arbitrary_matrix]
    _ = Matrix.trace
        (A * ((∑ k in S, M.effects k) +
          (∑ k in Sᶜ, M.effects k))) := by
          rw [← Matrix.trace_add, ← Matrix.mul_add]
    _ = Matrix.trace (A * (∑ k, M.effects k)) := by
          rw [heffects]
    _ = Matrix.trace A := by
          rw [M.normalized, Matrix.mul_one]


/-- The unnormalized selective outputs of any finite event and its
complement add exactly to the nonselective measurement output. This is
the operator-level completeness law for coarse-grained instrument
branches; unlike a decomposition into normalized conditional states,
it requires no positive-probability assumption for either branch.

**Assumptions:** finite coordinate and outcome types; one normalized
finite POVM with positive effects; an arbitrary finite density input;
and an arbitrary finite event. No commutation, invertibility,
full-rank, or nonzero-event-probability assumption is imposed.
-/
theorem finiteGeneralEventSelectiveMatrix_compl_sum_eq_nonselective
    (M : FiniteGeneralPOVM ι κ)
    (S : Finset κ)
    (ρ : FiniteGeneralDensityState ι) :
    finiteGeneralEventSelectiveMatrix M S ρ +
      finiteGeneralEventSelectiveMatrix M Sᶜ ρ =
        finiteGeneralNonselectiveMatrix M ρ := by
  classical
  unfold finiteGeneralEventSelectiveMatrix finiteGeneralNonselectiveMatrix
  have hdisj : Disjoint S Sᶜ := by
    simp [Finset.disjoint_left]
  have hunion : S ∪ Sᶜ = (Finset.univ : Finset κ) := by
    ext k
    simp
  rw [← hunion, Finset.sum_union hdisj]


/-- The unnormalized selective outputs of a finite measurable partition
of the outcome space sum to the full nonselective instrument output.
This extends the two-cell event/complement completeness identity to
an arbitrary finite family of pairwise-disjoint cells and arbitrary
complex matrix inputs.

**Assumptions:** a finite coordinate type and finite outcome type;
one normalized finite general POVM with positive effects, encoded by
`FiniteGeneralPOVM`; a finite index type with a finite family of
outcome events; pairwise disjointness of those events; their union
covers every outcome; and an arbitrary complex input matrix. No
positivity, Hermiticity, trace normalization, commutativity,
invertibility, full-rank, or nonzero-cell-probability assumption is
imposed. -/
theorem finiteGeneralEventSelectiveMatrix_finite_partition_sum_eq_nonselective_arbitrary_matrix
    {α : Type*} [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (A : Matrix ι ι ℂ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hcover : F.biUnion E = Finset.univ) :
    (∑ a in F, ∑ k in E a,
      finiteGeneralPOVMKraus M k * A *
        (finiteGeneralPOVMKraus M k)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k * A *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  rw [← Finset.sum_biUnion hdisj, hcover]
 

/-- The complex trace of a finite partition's selectively retained
outputs, summed over all cells, equals the input trace. This is the
scalar trace-conservation law for arbitrary finite outcome partitions,
obtained without normalizing any individual branch.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; a finite index family of
pairwise-disjoint outcome events covering the full outcome space; and
an arbitrary complex input matrix. No positivity, Hermiticity,
trace-one normalization, commutativity, invertibility, full-rank,
or nonzero-cell-probability assumption is imposed. -/
theorem finiteGeneralEventSelectiveMatrix_finite_partition_trace_conservation_arbitrary_matrix
    {α : Type*} [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (A : Matrix ι ι ℂ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hcover : F.biUnion E = Finset.univ) :
    (∑ a in F, Matrix.trace
      (∑ k in E a,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ)) =
      Matrix.trace A := by
  classical
  have hpartition :=
    finiteGeneralEventSelectiveMatrix_finite_partition_sum_eq_nonselective_arbitrary_matrix
      (M := M) (F := F) (E := E) (A := A) hdisj hcover
  calc
    (∑ a in F, Matrix.trace
      (∑ k in E a,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ)) =
        Matrix.trace
          (∑ a in F, ∑ k in E a,
            finiteGeneralPOVMKraus M k * A *
              (finiteGeneralPOVMKraus M k)ᴴ) := by
          rw [Matrix.trace_sum]
    _ = Matrix.trace
        (∑ k, finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) :=
          congrArg Matrix.trace hpartition
    _ = Matrix.trace A := by
          rw [finiteGeneralEventSelectiveMatrix_trace_eq_effect_arbitrary_matrix
                (M := M) (S := Finset.univ) (A := A),
              M.normalized, Matrix.mul_one]

/-- Coarse-graining a finite POVM along any finite partition of
its outcome space produces a normalized finite family of event
effects: the sum of the effects of all partition cells is the
identity. This is the Heisenberg-effect completeness law dual to
the partitioned selective-instrument completeness theorem.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; a finite index family of
outcome events; pairwise disjointness of the cells; and coverage of
every outcome. No condition on an input state or on cell
probabilities is required. -/
theorem finiteGeneralPOVM_finite_partition_effects_sum
    {α : Type*} [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hcover : F.biUnion E = Finset.univ) :
    (∑ a in F, ∑ k in E a, M.effects k) = 1 := by
  classical
  rw [← Finset.sum_biUnion hdisj, hcover, M.normalized]

/-- Summing the effects of any selected subfamily of a finite
pairwise-disjoint event family is exactly the effect of the union
of those selected cells. This is the finite coarse-graining
consistency law: restricting a partition to a subfamily and then
coarse-graining gives the same effect as first taking the union.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; a finite family of
pairwise-disjoint outcome events; and a selected subfamily contained
in that family. No coverage of the full outcome space, input state,
or positive-probability condition is required. -/
theorem finiteGeneralPOVM_finite_subpartition_effect_sum
    {α : Type*} [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F G : Finset α) (E : α → Finset κ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hsubset : G ⊆ F) :
    (∑ a in G, ∑ k in E a, M.effects k) =
      ∑ k in G.biUnion E, M.effects k := by
  classical
  have hdisjG : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → Disjoint (E a) (E b) := by
    intro a ha b hb hab
    exact hdisj a (hsubset ha) b (hsubset hb) hab
  rw [← Finset.sum_biUnion hdisjG]






/-- The joint probability of two sequential finite measurement events
is unchanged when the second event's Kraus branches are first
coarse-grained inside each retained first-event branch. This is the
scalar probability law corresponding to the operator-valued
two-stage finite-event composition identity.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; an arbitrary finite density input;
and arbitrary finite outcome events at both stages. No positivity of
the event probabilities, commutativity, invertibility, or full-rank
assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_two_stage_finite_event_compose
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (S : Finset κ) (T : Finset lam)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k in S, ∑ l in T,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l)ᴴ))).re) =
      (Matrix.trace
        (∑ k in S,
          finiteGeneralPOVMKraus M k *
            (∑ l in T,
              finiteGeneralPOVMKraus N l * ρ.matrix *
                (finiteGeneralPOVMKraus N l)ᴴ) *
            (finiteGeneralPOVMKraus M k)ᴴ)).re := by
  have hmatrix :=
    finiteGeneralSelectiveMatrix_two_stage_finite_event_compose
      (M := M) (N := N) (S := S) (T := T) (A := ρ.matrix)
  have htrace := congrArg Matrix.trace hmatrix
  have hreal := congrArg Complex.re htrace
  simpa only [Matrix.trace_sum, Complex.re_sum] using hreal


/-- The sequential Born rule for two arbitrary finite coarse-grained
events: the probability of the first-stage event, multiplied by the
conditional probability of the second-stage event after the first
event's normalized state update, equals the joint two-stage probability.
This extends the single-outcome chain rule to finite events at both
stages without requiring positivity of the second-stage event.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; a finite density input; arbitrary
finite first- and second-stage events; and strictly positive
probability of the first-stage event so its conditional state exists.
No positive-probability assumption on the second-stage event,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralMixedOutcomeProbability_two_stage_finite_event_chain_rule
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (S : Finset lam) (T : Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hpS : 0 < ∑ l in S, finiteGeneralMixedOutcomeProbability N l ρ) :
    (∑ k in T, ∑ l in S,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ))).re) =
      (∑ l in S, finiteGeneralMixedOutcomeProbability N l ρ) *
        (∑ k in T,
          finiteGeneralMixedOutcomeProbability M k
            (finiteGeneralEventConditionalDensity N S ρ hpS)) := by
  classical
  let ρS := finiteGeneralEventConditionalDensity N S ρ hpS
  let pS := ∑ l in S, finiteGeneralMixedOutcomeProbability N l ρ
  let B : Matrix ι ι ℂ :=
    ∑ l in S,
      finiteGeneralPOVMKraus N l * ρ.matrix *
        (finiteGeneralPOVMKraus N l)ᴴ
  have hscale :
      (pS : ℂ) • ρS.matrix = B := by
    simpa [ρS, pS, B, finiteGeneralEventSelectiveMatrix,
      finiteGeneralSelectiveMatrix] using
      (finiteGeneralEventConditionalDensity_scaled N S ρ hpS)
  have hmatrix :
      (pS : ℂ) • finiteGeneralEventSelectiveMatrix M T ρS =
        ∑ k in T,
          finiteGeneralPOVMKraus M k * B *
            (finiteGeneralPOVMKraus M k)ᴴ := by
    change (pS : ℂ) •
        (∑ k in T,
          finiteGeneralPOVMKraus M k * ρS.matrix *
            (finiteGeneralPOVMKraus M k)ᴴ) = _
    calc
      (pS : ℂ) •
          (∑ k in T,
            finiteGeneralPOVMKraus M k * ρS.matrix *
              (finiteGeneralPOVMKraus M k)ᴴ) =
        ∑ k in T, (pS : ℂ) •
          (finiteGeneralPOVMKraus M k * ρS.matrix *
            (finiteGeneralPOVMKraus M k)ᴴ) := by
              rw [← Finset.smul_sum]
      _ = ∑ k in T,
          finiteGeneralPOVMKraus M k *
            ((pS : ℂ) • ρS.matrix) *
            (finiteGeneralPOVMKraus M k)ᴴ := by
              apply Finset.sum_congr rfl
              intro k hk
              simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = ∑ k in T,
          finiteGeneralPOVMKraus M k * B *
            (finiteGeneralPOVMKraus M k)ᴴ := by
              rw [hscale]
  have htrace := congrArg Matrix.trace hmatrix
  rw [Matrix.trace_smul, finiteGeneralEventSelectiveMatrix_trace] at htrace
  have hweighted :
      pS * (∑ k in T,
        finiteGeneralMixedOutcomeProbability M k ρS) =
        (Matrix.trace
          (∑ k in T,
            finiteGeneralPOVMKraus M k * B *
              (finiteGeneralPOVMKraus M k)ᴴ)).re := by
    have hreal := congrArg Complex.re htrace
    simpa [Matrix.trace_sum, Complex.re_sum, Complex.mul_re] using hreal
  have hcompose :=
    finiteGeneralMixedOutcomeProbability_two_stage_finite_event_compose
      (M := M) (N := N) (S := T) (T := S) (ρ := ρ)
  calc
    (∑ k in T, ∑ l in S,
        (Matrix.trace
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            ρ.matrix *
            ((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l)ᴴ))).re) =
        (Matrix.trace
          (∑ k in T,
            finiteGeneralPOVMKraus M k * B *
              (finiteGeneralPOVMKraus M k)ᴴ)).re := by
                simpa [B] using hcompose
    _ = pS * (∑ k in T,
          finiteGeneralMixedOutcomeProbability M k ρS) :=
            hweighted.symm
    _ = (∑ l in S, finiteGeneralMixedOutcomeProbability N l ρ) *
          (∑ k in T,
            finiteGeneralMixedOutcomeProbability M k
              (finiteGeneralEventConditionalDensity N S ρ hpS)) := by
                rfl


/-- The three-stage sequential Born rule for arbitrary finite
coarse-grained events. The joint probability summed over the selected
outcomes at all three stages equals the probability of the first event
times the probability of the second event after conditioning on the
first, times the probability of the third event after conditioning on
the second. This extends the single-outcome three-stage chain rule to
finite events at every stage.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; a finite density input; and
strictly positive probabilities for the first event and for the second
event evaluated on the first event's conditional state. The third event
may have zero probability. No commutativity, invertibility, or
full-rank assumption is imposed. -/
theorem finiteGeneralMixedOutcomeProbability_three_stage_finite_event_chain_rule
    {lam mu : Type*} [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (R : Finset κ) (S : Finset lam) (T : Finset mu)
    (ρ : FiniteGeneralDensityState ι)
    (hp₁ : 0 < ∑ k in R, finiteGeneralMixedOutcomeProbability M k ρ)
    (hp₂ : 0 < ∑ l in S,
      finiteGeneralMixedOutcomeProbability N l
        (finiteGeneralEventConditionalDensity M R ρ hp₁)) :
    (∑ k in R, ∑ l in S, ∑ m in T,
      (Matrix.trace
        (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k) * ρ.matrix *
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k)ᴴ))).re) =
      (∑ k in R, finiteGeneralMixedOutcomeProbability M k ρ) *
        (∑ l in S,
          finiteGeneralMixedOutcomeProbability N l
            (finiteGeneralEventConditionalDensity M R ρ hp₁)) *
        (∑ m in T,
          finiteGeneralMixedOutcomeProbability P m
            (finiteGeneralEventConditionalDensity N S
              (finiteGeneralEventConditionalDensity M R ρ hp₁) hp₂)) := by
  classical
  let ρ₁ := finiteGeneralEventConditionalDensity M R ρ hp₁
  let ρ₂ := finiteGeneralEventConditionalDensity N S ρ₁ hp₂
  let p₁ := ∑ k in R, finiteGeneralMixedOutcomeProbability M k ρ
  let p₂ := ∑ l in S, finiteGeneralMixedOutcomeProbability N l ρ₁
  have hscale :
      (p₁ : ℂ) • ρ₁.matrix =
        finiteGeneralEventSelectiveMatrix M R ρ := by
    simpa [ρ₁, p₁] using
      (finiteGeneralEventConditionalDensity_scaled M R ρ hp₁)
  have hmatrix :
      (p₁ : ℂ) •
        (∑ m in T, ∑ l in S,
          (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            ρ₁.matrix *
            (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ) =
      ∑ m in T, ∑ l in S, ∑ k in R,
        ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k) * ρ.matrix *
        (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus M k)ᴴ) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    let X := finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l
    calc
      (p₁ : ℂ) • (X * ρ₁.matrix * Xᴴ) =
          X * ((p₁ : ℂ) • ρ₁.matrix) * Xᴴ := by
            simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = X * finiteGeneralEventSelectiveMatrix M R ρ * Xᴴ := by
            rw [hscale]
      _ = ∑ k in R,
          (X * finiteGeneralPOVMKraus M k) * ρ.matrix *
            (X * finiteGeneralPOVMKraus M k)ᴴ := by
            change X * (∑ k in R,
                finiteGeneralPOVMKraus M k * ρ.matrix *
                  (finiteGeneralPOVMKraus M k)ᴴ) * Xᴴ = _
            rw [Matrix.mul_sum, Matrix.sum_mul]
            apply Finset.sum_congr rfl
            intro k hk
            rw [Matrix.conjTranspose_mul]
            simp [X, Matrix.mul_assoc]
  have hreal := congrArg (fun A => (Matrix.trace A).re) hmatrix
  have hweighted :
      p₁ * (∑ m in T, ∑ l in S,
        (Matrix.trace
          ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
            ρ₁.matrix *
            (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ)).re) =
      ∑ m in T, ∑ l in S, ∑ k in R,
        (Matrix.trace
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) * ρ.matrix *
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k)ᴴ))).re := by
    simpa [Matrix.trace_smul, Matrix.trace_sum, Complex.re_sum, Complex.mul_re,
      Finset.mul_sum] using hreal
  have hcompose :=
    finiteGeneralMixedOutcomeProbability_two_stage_finite_event_chain_rule
      (M := P) (N := N) (S := S) (T := T) (ρ := ρ₁) hp₂
  calc
    (∑ k in R, ∑ l in S, ∑ m in T,
        (Matrix.trace
          (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) * ρ.matrix *
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k)ᴴ))).re) =
        (∑ l in S, ∑ k in R, ∑ m in T,
          (Matrix.trace
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re) := by
            rw [Finset.sum_comm]
    _ = ∑ l in S, ∑ m in T, ∑ k in R,
          (Matrix.trace
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Finset.sum_comm]
    _ = ∑ m in T, ∑ l in S, ∑ k in R,
          (Matrix.trace
            (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              (((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re := by
            rw [Finset.sum_comm]
    _ = p₁ * (∑ m in T, ∑ l in S,
          (Matrix.trace
            ((finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l) *
              ρ₁.matrix *
              (finiteGeneralPOVMKraus P m * finiteGeneralPOVMKraus N l)ᴴ)).re) := by
            exact hweighted.symm
    _ = p₁ * (p₂ *
          (∑ m in T,
            finiteGeneralMixedOutcomeProbability P m ρ₂)) := by
            rw [hcompose]
    _ = p₁ * p₂ *
          (∑ m in T, finiteGeneralMixedOutcomeProbability P m ρ₂) := by
            ring



/-- Four-stage sequential Born chain rule for arbitrary finite
coarse-grained events. The joint probability of the four ordered
finite-event outcomes factors into the first event probability and
the successive event probabilities evaluated on the normalized
conditional states produced by the preceding events.

**Assumptions:** finite coordinate and four finite outcome types;
four normalized finite general POVMs with positive effects; a finite
density input; and strictly positive probabilities for the first,
second (on the first conditional state), and third (on the twice
conditioned state) events. The fourth event may have zero probability.
No commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralMixedOutcomeProbability_four_stage_finite_event_chain_rule
    {lam mu nu : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : Finset κ) (S : Finset lam)
    (T : Finset mu) (U : Finset nu)
    (ρ : FiniteGeneralDensityState ι)
    (hp₁ : 0 < ∑ k in R, finiteGeneralMixedOutcomeProbability M k ρ)
    (hp₂ : 0 < ∑ l in S,
      finiteGeneralMixedOutcomeProbability N l
        (finiteGeneralEventConditionalDensity M R ρ hp₁))
    (hp₃ : 0 < ∑ m in T,
      finiteGeneralMixedOutcomeProbability P m
        (finiteGeneralEventConditionalDensity N S
          (finiteGeneralEventConditionalDensity M R ρ hp₁) hp₂)) :
    (∑ k in R, ∑ l in S, ∑ m in T, ∑ n in U,
      (Matrix.trace
        (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus M k * ρ.matrix *
          ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k)ᴴ))).re) =
      (∑ k in R, finiteGeneralMixedOutcomeProbability M k ρ) *
        (∑ l in S,
          finiteGeneralMixedOutcomeProbability N l
            (finiteGeneralEventConditionalDensity M R ρ hp₁)) *
        (∑ m in T,
          finiteGeneralMixedOutcomeProbability P m
            (finiteGeneralEventConditionalDensity N S
              (finiteGeneralEventConditionalDensity M R ρ hp₁) hp₂)) *
        (∑ n in U,
          finiteGeneralMixedOutcomeProbability Q n
            (finiteGeneralEventConditionalDensity P T
              (finiteGeneralEventConditionalDensity N S
                (finiteGeneralEventConditionalDensity M R ρ hp₁) hp₂) hp₃)) := by
  classical
  let ρ₁ := finiteGeneralEventConditionalDensity M R ρ hp₁
  let p₁ := ∑ k in R, finiteGeneralMixedOutcomeProbability M k ρ
  have hscale :
      (p₁ : ℂ) • ρ₁.matrix =
        finiteGeneralEventSelectiveMatrix M R ρ := by
    simpa [ρ₁, p₁] using
      (finiteGeneralEventConditionalDensity_scaled M R ρ hp₁)
  have hmatrix :
      (p₁ : ℂ) •
        (∑ n in U, ∑ m in T, ∑ l in S,
          ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) * ρ₁.matrix *
            ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l)ᴴ) =
      ∑ n in U, ∑ m in T, ∑ l in S, ∑ k in R,
        ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) * ρ.matrix *
          ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k)ᴴ)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    let X :=
      (finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
        finiteGeneralPOVMKraus N l
    calc
      (p₁ : ℂ) • (X * ρ₁.matrix * Xᴴ) =
          X * ((p₁ : ℂ) • ρ₁.matrix) * Xᴴ := by
            simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = X * finiteGeneralEventSelectiveMatrix M R ρ * Xᴴ := by
            rw [hscale]
      _ = ∑ k in R,
          (X * finiteGeneralPOVMKraus M k) * ρ.matrix *
            (X * finiteGeneralPOVMKraus M k)ᴴ := by
            change X * (∑ k in R,
                finiteGeneralPOVMKraus M k * ρ.matrix *
                  (finiteGeneralPOVMKraus M k)ᴴ) * Xᴴ = _
            rw [Matrix.mul_sum, Matrix.sum_mul]
            apply Finset.sum_congr rfl
            intro k hk
            rw [Matrix.conjTranspose_mul]
            simp [X, Matrix.mul_assoc]
  have hreal := congrArg (fun A => (Matrix.trace A).re) hmatrix
  have hweighted :
      p₁ * (∑ n in U, ∑ m in T, ∑ l in S,
        (Matrix.trace
          (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) * ρ₁.matrix *
            ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l)ᴴ)).re) =
      ∑ n in U, ∑ m in T, ∑ l in S, ∑ k in R,
        (Matrix.trace
          ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) * ρ.matrix *
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re := by
    simpa [Matrix.trace_smul, Matrix.trace_sum, Complex.re_sum, Complex.mul_re,
      Finset.mul_sum] using hreal
  have hcompose :=
    finiteGeneralMixedOutcomeProbability_three_stage_finite_event_chain_rule
      (M := N) (N := P) (P := Q)
      (R := S) (S := T) (T := U) (ρ := ρ₁) hp₂ hp₃
  have horder :
      (∑ k in R, ∑ l in S, ∑ m in T, ∑ n in U,
        (Matrix.trace
          ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) * ρ.matrix *
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re) =
      ∑ n in U, ∑ m in T, ∑ l in S, ∑ k in R,
        (Matrix.trace
          ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) * ρ.matrix *
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re := by
    calc
      _ = ∑ l in S, ∑ k in R, ∑ m in T, ∑ n in U,
          (Matrix.trace
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k)ᴴ))).re := by
            rw [Finset.sum_comm]
      _ = ∑ l in S, ∑ m in T, ∑ k in R, ∑ n in U,
          (Matrix.trace
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k)ᴴ))).re := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [Finset.sum_comm]
      _ = ∑ l in S, ∑ m in T, ∑ n in U, ∑ k in R,
          (Matrix.trace
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k)ᴴ))).re := by
            apply Finset.sum_congr rfl
            intro l hl
            apply Finset.sum_congr rfl
            intro m hm
            rw [Finset.sum_comm]
      _ = ∑ m in T, ∑ l in S, ∑ n in U, ∑ k in R,
          (Matrix.trace
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k)ᴴ))).re := by
            rw [Finset.sum_comm]
      _ = ∑ m in T, ∑ n in U, ∑ l in S, ∑ k in R,
          (Matrix.trace
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k)ᴴ))).re := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [Finset.sum_comm]
      _ = ∑ n in U, ∑ m in T, ∑ l in S, ∑ k in R,
          (Matrix.trace
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k)ᴴ))).re := by
            rw [Finset.sum_comm]
  calc
    (∑ k in R, ∑ l in S, ∑ m in T, ∑ n in U,
        (Matrix.trace
          ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus M k) * ρ.matrix *
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k)ᴴ))).re) =
        (∑ n in U, ∑ m in T, ∑ l in S, ∑ k in R,
          (Matrix.trace
            ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus M k) * ρ.matrix *
              ((((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus M k)ᴴ))).re) := horder
    _ = p₁ * (∑ n in U, ∑ m in T, ∑ l in S,
          (Matrix.trace
            (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l) * ρ₁.matrix *
              ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus N l)ᴴ)).re) := by
          exact hweighted.symm
    _ = p₁ *
          ((∑ l in S, finiteGeneralMixedOutcomeProbability N l ρ₁) *
            (∑ m in T,
              finiteGeneralMixedOutcomeProbability P m
                (finiteGeneralEventConditionalDensity N S ρ₁ hp₂)) *
            (∑ n in U,
              finiteGeneralMixedOutcomeProbability Q n
                (finiteGeneralEventConditionalDensity P T
                  (finiteGeneralEventConditionalDensity N S ρ₁ hp₂) hp₃))) := by
          congr 1
          calc
            _ = ∑ m in T, ∑ n in U, ∑ l in S, (Matrix.trace
              (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) * ρ₁.matrix *
                ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l)ᴴ)).re := by
                  rw [Finset.sum_comm]
            _ = ∑ m in T, ∑ l in S, ∑ n in U, (Matrix.trace
              (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) * ρ₁.matrix *
                ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l)ᴴ)).re := by
                  apply Finset.sum_congr rfl
                  intro m hm
                  rw [Finset.sum_comm]
            _ = ∑ l in S, ∑ m in T, ∑ n in U, (Matrix.trace
              (((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l) * ρ₁.matrix *
                ((finiteGeneralPOVMKraus Q n * finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus N l)ᴴ)).re := by
                  rw [Finset.sum_comm]
            _ = _ := hcompose
    _ = (∑ k in R, finiteGeneralMixedOutcomeProbability M k ρ) *
          (∑ l in S,
            finiteGeneralMixedOutcomeProbability N l ρ₁) *
          (∑ m in T,
            finiteGeneralMixedOutcomeProbability P m
              (finiteGeneralEventConditionalDensity N S ρ₁ hp₂)) *
          (∑ n in U,
            finiteGeneralMixedOutcomeProbability Q n
              (finiteGeneralEventConditionalDensity P T
                (finiteGeneralEventConditionalDensity N S ρ₁ hp₂) hp₃)) := by
          simp only [p₁]
          ring


/-- Finite additivity of the mixed-state Born probability over an
arbitrary finite pairwise-disjoint family of outcome events. The
probability of the union is the sum of the probabilities of its cells,
including empty or zero-probability cells. This is the unconditional
event-measure law underlying the conditional-state mixture theorem.

**Assumptions:** finite coordinate and outcome types; one normalized
finite general POVM with positive effects; an arbitrary finite density
input; a finite index set of events; and pairwise disjointness of the
events. No positive-probability, commutativity, invertibility, or
full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_finite_disjoint_union
    {α : Type*} [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b)) :
    (∑ k in F.biUnion E, finiteGeneralMixedOutcomeProbability M k ρ) =
      ∑ a in F, ∑ k in E a,
        finiteGeneralMixedOutcomeProbability M k ρ := by
  classical
  rw [Finset.sum_biUnion hdisj]


/-- Marginalizing every outcome of the first stage of a sequential
finite general-POVM measurement recovers the Born probability of any
finite event at the second stage. This is the event-level marginal
law: it removes the positive-probability premise needed by the
single-outcome conditional-state chain rule and remains valid for
empty or zero-probability events.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; and an arbitrary finite density
input. The second-stage event is any finite subset of outcomes. No
positive-probability, commutation, invertibility, or full-rank
assumption is required.
-/
theorem finiteGeneralMixedOutcomeProbability_two_stage_first_marginal_finite_event
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (T : Finset lam) (ρ : FiniteGeneralDensityState ι) :
    (∑ k, ∑ l in T,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ))).re) =
      ∑ l in T, finiteGeneralMixedOutcomeProbability N l ρ := by
  classical
  let B : Matrix ι ι ℂ :=
    ∑ l in T,
      finiteGeneralPOVMKraus N l * ρ.matrix *
        (finiteGeneralPOVMKraus N l)ᴴ
  have htrace :
      Matrix.trace
        (∑ k,
          finiteGeneralPOVMKraus M k * B *
            (finiteGeneralPOVMKraus M k)ᴴ) =
        Matrix.trace B := by
    rw [Matrix.trace_sum]
    calc
      (∑ k, Matrix.trace
          (finiteGeneralPOVMKraus M k * B *
            (finiteGeneralPOVMKraus M k)ᴴ)) =
          ∑ k, Matrix.trace
            (B *
              ((finiteGeneralPOVMKraus M k)ᴴ *
                finiteGeneralPOVMKraus M k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      _ = Matrix.trace
          (B *
            (∑ k, (finiteGeneralPOVMKraus M k)ᴴ *
              finiteGeneralPOVMKraus M k)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
      _ = Matrix.trace B := by
          rw [finiteGeneralPOVMKraus_completeness, mul_one]
  have hjoint :=
    finiteGeneralMixedOutcomeProbability_two_stage_finite_event_compose
      (M := M) (N := N) (S := Finset.univ) (T := T) (ρ := ρ)
  change
      (∑ k, ∑ l in T,
        (Matrix.trace
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            ρ.matrix *
            ((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l)ᴴ))).re) =
      (Matrix.trace
        (∑ k,
          finiteGeneralPOVMKraus M k * B *
            (finiteGeneralPOVMKraus M k)ᴴ)).re at hjoint
  rw [htrace] at hjoint
  have hB :
      (Matrix.trace B).re =
        ∑ l in T, finiteGeneralMixedOutcomeProbability N l ρ := by
    simp [B, finiteGeneralMixedOutcomeProbability,
      finiteGeneralSelectiveMatrix, Matrix.trace_sum, Complex.re_sum]
  rw [hB] at hjoint
  exact hjoint


/-- Summing over every outcome of the second measurement in a
sequential finite general-POVM experiment gives the probability of
the retained first-stage event evaluated on the nonselective output
of the second measurement. Thus the unobserved second measurement's
state disturbance is retained, rather than incorrectly identifying
the result with the first-stage probability on the original input.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; an arbitrary finite density input;
and an arbitrary finite subset of first-stage outcomes. No
positive-probability, commutation, invertibility, or full-rank
assumption is required.
-/
theorem finiteGeneralMixedOutcomeProbability_two_stage_second_marginal_finite_event
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (S : Finset κ) (ρ : FiniteGeneralDensityState ι) :
    (∑ k in S, ∑ l,
      (Matrix.trace
        ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ))).re) =
      ∑ k in S,
        finiteGeneralMixedOutcomeProbability M k
          (finiteGeneralNonselectiveDensity N ρ) := by
  classical
  have hjoint :=
    finiteGeneralMixedOutcomeProbability_two_stage_finite_event_compose
      (M := M) (N := N) (S := S) (T := Finset.univ) (ρ := ρ)
  have hmatrix :
      (∑ k in S, ∑ l,
        (Matrix.trace
          ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
            ρ.matrix *
            ((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l)ᴴ))).re) =
        (Matrix.trace
          (finiteGeneralEventSelectiveMatrix M S
            (finiteGeneralNonselectiveDensity N ρ))).re := by
    simpa [finiteGeneralEventSelectiveMatrix,
      finiteGeneralNonselectiveDensity, finiteGeneralNonselectiveMatrix,
      finiteGeneralSelectiveMatrix] using hjoint
  rw [finiteGeneralEventSelectiveMatrix_trace] at hmatrix
  simpa using hmatrix



/-- The complex trace of a two-stage finite-event selective output is
the Born trace against the corresponding composed Heisenberg effect.
The effect is the finite sum of the adjoint products
\((K_M(k)K_N(l))^*(K_M(k)K_N(l))\), so the theorem gives the
operator-side dual of the ordered two-stage Kraus instrument.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; an arbitrary finite density input;
and arbitrary finite event subsets at both stages. No event probability
is required to be positive, and no commutativity, invertibility, or
full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_two_stage_finite_event_effect_trace
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (S : Finset κ) (T : Finset lam)
    (ρ : FiniteGeneralDensityState ι) :
    Matrix.trace
      (∑ k in S, ∑ l in T,
        (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          ρ.matrix *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ)) =
      Matrix.trace
        (ρ.matrix *
          (∑ k in S, ∑ l in T,
            (finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l)ᴴ *
            (finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]


/-- The two-stage finite-event Kraus map and its composed Heisenberg
effect have equal trace pairings for every complex input matrix, not
only normalized density matrices. Thus the duality is an algebraic
identity independent of positivity, Hermiticity, and trace normalization.

**Assumptions:** finite coordinate and outcome types; two normalized
finite POVMs with positive effects; arbitrary finite event subsets at
both stages; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace normalization, positive event probability,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_two_stage_finite_event_effect_trace_arbitrary_matrix
    {lam : Type*} [Fintype lam] [DecidableEq lam]
    (M : FiniteGeneralPOVM ι κ) (N : FiniteGeneralPOVM ι lam)
    (S : Finset κ) (T : Finset lam)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T,
        (finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          A *
          ((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l)ᴴ)) =
      Matrix.trace
        (A *
          (∑ k in S, ∑ l in T,
            (finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l)ᴴ *
            (finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]


/-- The three-stage finite-event Kraus map is trace-dual to its
composed Heisenberg effect for every complex input matrix. Each of the
three measurements may be restricted to an arbitrary finite event,
and the chronological product order is preserved.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; arbitrary finite event subsets at
all three stages; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace normalization, positive event probability,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_three_stage_finite_event_effect_trace_arbitrary_matrix
    {lam mu : Type*} [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (S : Finset κ) (T : Finset lam) (U : Finset mu)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U,
        ((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) * A *
        (((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m)ᴴ)) =
      Matrix.trace
        (A *
          (∑ k in S, ∑ l in T, ∑ m in U,
            (((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m)ᴴ) *
            ((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]


/-- The three-stage selective Kraus map over arbitrary finite events
equals the nested composition of the three coarse-grained instrument
maps. This preserves the chronological order of the three instruments
and is the operator-level extension of the two-stage finite-event
composition law.

**Assumptions:** finite coordinate and outcome types; three normalized
finite POVMs with positive effects; arbitrary finite event subsets at
each stage; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace normalization, positive event probability,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_three_stage_finite_event_compose
    {lam mu : Type*} [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (S : Finset κ) (T : Finset lam) (U : Finset mu)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U,
      ((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus P m) * A *
        (((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m)ᴴ)) =
      ∑ k in S,
        finiteGeneralPOVMKraus M k *
          (∑ l in T,
            finiteGeneralPOVMKraus N l *
              (∑ m in U,
                finiteGeneralPOVMKraus P m * A *
                  (finiteGeneralPOVMKraus P m)ᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- The four-stage selective Kraus sum over arbitrary finite events
equals the nested composition of the four coarse-grained instrument
maps. The ordered product of Kraus operators is preserved at every
stage, extending the finite-event composition law to four instruments.

**Assumptions:** finite coordinate and outcome types; four normalized
finite POVMs with positive effects; arbitrary finite event subsets at
each stage; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace normalization, positive event probability,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_four_stage_finite_event_compose
    {lam mu nu : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
      (((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) * A *
      ((((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n)ᴴ)) =
      ∑ k in S,
        finiteGeneralPOVMKraus M k *
          (∑ l in T,
            finiteGeneralPOVMKraus N l *
              (∑ m in U,
                finiteGeneralPOVMKraus P m *
                  (∑ n in V,
                    finiteGeneralPOVMKraus Q n * A *
                      (finiteGeneralPOVMKraus Q n)ᴴ) *
                  (finiteGeneralPOVMKraus P m)ᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- The five-stage selective Kraus sum over arbitrary finite events
equals the nested composition of the five coarse-grained instrument
maps. It preserves chronological operator order and extends the
finite-event composition law to five sequential measurements.

**Assumptions:** finite coordinate and outcome types; five normalized
finite POVMs with positive effects; arbitrary finite event subsets at
each stage; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace normalization, positive event probability,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_five_stage_finite_event_compose
    {lam mu nu xi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu) (W : Finset xi)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W,
      ((((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) * A *
      (((((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o)ᴴ)) =
      ∑ k in S,
        finiteGeneralPOVMKraus M k *
          (∑ l in T,
            finiteGeneralPOVMKraus N l *
              (∑ m in U,
                finiteGeneralPOVMKraus P m *
                  (∑ n in V,
                    finiteGeneralPOVMKraus Q n *
                      (∑ o in W,
                        finiteGeneralPOVMKraus R o * A *
                          (finiteGeneralPOVMKraus R o)ᴴ) *
                      (finiteGeneralPOVMKraus Q n)ᴴ) *
                  (finiteGeneralPOVMKraus P m)ᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- Five successive finite-event selective instruments preserve the
positive cone for every positive-semidefinite input matrix. This is
complete positivity of the composed finite-event branch map at the
level of positive inputs, extending the one-stage arbitrary-matrix
positivity theorem to five chronological measurement stages.

**Assumptions:** finite coordinate and five finite outcome types; five
normalized finite general POVMs with positive effects; arbitrary finite
event subsets at all five stages; and an arbitrary complex input matrix
assumed positive semidefinite. No trace-one normalization, positive
event probability, commutativity, invertibility, or full-rank
assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_five_stage_finite_event_posSemidef_arbitrary_matrix
    {lam mu nu xi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu) (W : Finset xi)
    (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    Matrix.PosSemidef
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W,
        ((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) * A *
        (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o)ᴴ)) := by
  classical
  let A₁ : Matrix ι ι ℂ :=
    ∑ o in W, finiteGeneralPOVMKraus R o * A *
      (finiteGeneralPOVMKraus R o)ᴴ
  let A₂ : Matrix ι ι ℂ :=
    ∑ n in V, finiteGeneralPOVMKraus Q n * A₁ *
      (finiteGeneralPOVMKraus Q n)ᴴ
  let A₃ : Matrix ι ι ℂ :=
    ∑ m in U, finiteGeneralPOVMKraus P m * A₂ *
      (finiteGeneralPOVMKraus P m)ᴴ
  let A₄ : Matrix ι ι ℂ :=
    ∑ l in T, finiteGeneralPOVMKraus N l * A₃ *
      (finiteGeneralPOVMKraus N l)ᴴ
  have h₁ : Matrix.PosSemidef A₁ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      R W A hA
  have h₂ : Matrix.PosSemidef A₂ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      Q V A₁ h₁
  have h₃ : Matrix.PosSemidef A₃ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      P U A₂ h₂
  have h₄ : Matrix.PosSemidef A₄ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      N T A₃ h₃
  have h₅ : Matrix.PosSemidef
      (∑ k in S, finiteGeneralPOVMKraus M k * A₄ *
        (finiteGeneralPOVMKraus M k)ᴴ) := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      M S A₄ h₄
  rw [finiteGeneralSelectiveMatrix_five_stage_finite_event_compose]
  simpa [A₁, A₂, A₃, A₄] using h₅


/-- The five-stage finite-event selective Kraus map is trace-dual to
its composed Heisenberg effect for every complex input matrix. The
effect is the finite sum of adjoint-products of the ordered five-Kraus
branches, so the identity does not depend on the input being a density
matrix.

**Assumptions:** finite coordinate and five finite outcome types; five
normalized finite POVMs with positive effects; arbitrary finite event
subsets at all five stages; and an arbitrary complex input matrix. No
positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_five_stage_finite_event_effect_trace_arbitrary_matrix
    {lam mu nu xi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu) (W : Finset xi)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W,
        ((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) * A *
        (((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o)ᴴ)) =
      Matrix.trace
        (A *
          (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W,
            (((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o)ᴴ) *
            ((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]


/-- The five-stage finite-event Born probability is the trace pairing
of the input density matrix with the composed Heisenberg-picture event
effect. This gives the state-specific probability formula from the
arbitrary-matrix five-stage trace-duality identity.

**Assumptions:** finite coordinate type and five finite outcome types;
five normalized finite general POVMs with positive effects; a finite
density input; and arbitrary finite event subsets at all five stages.
No positive-probability, disjointness, commutativity, invertibility, or
full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_five_stage_finite_event_effect_trace
    {ι κ lam mu nu xi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu) (W : Finset xi)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W,
      (Matrix.trace
        (((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) * ρ.matrix *
          (((((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus P m) *
                    finiteGeneralPOVMKraus Q n) *
                      finiteGeneralPOVMKraus R o)ᴴ))).re) =
      (Matrix.trace
        (ρ.matrix *
          (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W,
            (((((finiteGeneralPOVMKraus M k *
                  finiteGeneralPOVMKraus N l) *
                    finiteGeneralPOVMKraus P m) *
                      finiteGeneralPOVMKraus Q n) *
                        finiteGeneralPOVMKraus R o)ᴴ *
              ((((finiteGeneralPOVMKraus M k *
                  finiteGeneralPOVMKraus N l) *
                    finiteGeneralPOVMKraus P m) *
                      finiteGeneralPOVMKraus Q n) *
                        finiteGeneralPOVMKraus R o))))).re := by
  have htrace :=
    finiteGeneralSelectiveMatrix_five_stage_finite_event_effect_trace_arbitrary_matrix
      M N P Q R S T U V W ρ.matrix
  have hreal := congrArg Complex.re htrace
  simpa [Matrix.trace_sum, Complex.re_sum] using hreal


/-- The joint Born weight of five sequential finite-event measurements
is nonnegative. Each ordered five-Kraus branch is a congruence of the
input density matrix, hence positive semidefinite; taking its trace and
summing over arbitrary finite event sets preserves nonnegativity.

**Assumptions:** finite coordinate and five finite outcome types; five
normalized finite general POVMs with positive effects; a finite density
input; and arbitrary finite event subsets at all five stages. No
positive-probability, disjointness, commutativity, invertibility, or
full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_five_stage_finite_event_nonneg
    {lam mu nu xi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu) (W : Finset xi)
    (ρ : FiniteGeneralDensityState ι) :
    0 ≤ ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W,
      (Matrix.trace
        (((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) * ρ.matrix *
          (((((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus P m) *
                    finiteGeneralPOVMKraus Q n) *
                      finiteGeneralPOVMKraus R o)ᴴ))).re := by
  classical
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro l hl
  apply Finset.sum_nonneg
  intro m hm
  apply Finset.sum_nonneg
  intro n hn
  apply Finset.sum_nonneg
  intro o ho
  let B :=
    ((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o)
  have hB : Matrix.PosSemidef (B * ρ.matrix * Bᴴ) :=
    ρ.positive.mul_mul_conjTranspose_same B
  simpa [B, Matrix.mul_assoc] using
    finiteGeneralTrace_re_nonneg (B * ρ.matrix * Bᴴ) hB



/-- The six-stage selective Kraus sum over arbitrary finite events
equals the nested composition of the six coarse-grained instrument
maps. The chronological product order is preserved, and the result
extends the finite-event composition law to six sequential
measurements.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; arbitrary finite event
subsets at all six stages; and an arbitrary complex input matrix. No
positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_six_stage_finite_event_compose
    {lam mu nu xi om : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X,
      ((((((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus L p) * A *
      ((((((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus L p)ᴴ))) =
      ∑ k in S,
        finiteGeneralPOVMKraus M k *
          (∑ l in T,
            finiteGeneralPOVMKraus N l *
              (∑ m in U,
                finiteGeneralPOVMKraus P m *
                  (∑ n in V,
                    finiteGeneralPOVMKraus Q n *
                      (∑ o in W,
                        finiteGeneralPOVMKraus R o *
                          (∑ p in X,
                            finiteGeneralPOVMKraus L p * A *
                              (finiteGeneralPOVMKraus L p)ᴴ) *
                          (finiteGeneralPOVMKraus R o)ᴴ) *
                      (finiteGeneralPOVMKraus Q n)ᴴ) *
                  (finiteGeneralPOVMKraus P m)ᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]



/-- The seven-stage selective Kraus sum over arbitrary finite events
equals the nested composition of the seven coarse-grained instrument
maps. The chronological product order is preserved, and the result
extends the finite-event composition law to seven sequential
measurements.

**Assumptions:** finite coordinate and seven finite outcome types; seven
normalized finite POVMs with positive effects; arbitrary finite event
subsets at all seven stages; and an arbitrary complex input matrix. No
positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_seven_stage_finite_event_compose
    {lam mu nu xi om pi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om) (Y : Finset pi)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y,
      ((((((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus L p) *
                  finiteGeneralPOVMKraus O q) * A *
      (((((((finiteGeneralPOVMKraus M k *
        finiteGeneralPOVMKraus N l) *
          finiteGeneralPOVMKraus P m) *
            finiteGeneralPOVMKraus Q n) *
              finiteGeneralPOVMKraus R o) *
                finiteGeneralPOVMKraus L p) *
                  finiteGeneralPOVMKraus O q)ᴴ)) =
      ∑ k in S,
        finiteGeneralPOVMKraus M k *
          (∑ l in T,
            finiteGeneralPOVMKraus N l *
              (∑ m in U,
                finiteGeneralPOVMKraus P m *
                  (∑ n in V,
                    finiteGeneralPOVMKraus Q n *
                      (∑ o in W,
                        finiteGeneralPOVMKraus R o *
                          (∑ p in X,
                            finiteGeneralPOVMKraus L p *
                              (∑ q in Y,
                                finiteGeneralPOVMKraus O q * A *
                                  (finiteGeneralPOVMKraus O q)ᴴ) *
                              (finiteGeneralPOVMKraus L p)ᴴ) *
                          (finiteGeneralPOVMKraus R o)ᴴ) *
                      (finiteGeneralPOVMKraus Q n)ᴴ) *
                  (finiteGeneralPOVMKraus P m)ᴴ) *
              (finiteGeneralPOVMKraus N l)ᴴ) *
          (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- Seven successive finite-event selective instruments preserve the
positive cone for every positive-semidefinite input matrix. The result
extends the finite-event positive-cone preservation law from five
chronological stages to seven, using the seven-stage Kraus composition
identity.

**Assumptions:** finite coordinate and seven finite outcome types; seven
normalized finite general POVMs with positive effects; arbitrary finite
event subsets at all seven stages; and an arbitrary complex input matrix
assumed positive semidefinite. No trace-one normalization, positive
event probability, commutativity, invertibility, or full-rank
assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_seven_stage_finite_event_posSemidef_arbitrary_matrix
    {lam mu nu xi om pi : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om) (Y : Finset pi)
    (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    Matrix.PosSemidef
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
        ∑ o in W, ∑ p in X, ∑ q in Y,
          ((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) * A *
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q)ᴴ)) := by
  classical
  let A₁ : Matrix ι ι ℂ :=
    ∑ q in Y, finiteGeneralPOVMKraus O q * A *
      (finiteGeneralPOVMKraus O q)ᴴ
  let A₂ : Matrix ι ι ℂ :=
    ∑ p in X, finiteGeneralPOVMKraus L p * A₁ *
      (finiteGeneralPOVMKraus L p)ᴴ
  let A₃ : Matrix ι ι ℂ :=
    ∑ o in W, finiteGeneralPOVMKraus R o * A₂ *
      (finiteGeneralPOVMKraus R o)ᴴ
  let A₄ : Matrix ι ι ℂ :=
    ∑ n in V, finiteGeneralPOVMKraus Q n * A₃ *
      (finiteGeneralPOVMKraus Q n)ᴴ
  let A₅ : Matrix ι ι ℂ :=
    ∑ m in U, finiteGeneralPOVMKraus P m * A₄ *
      (finiteGeneralPOVMKraus P m)ᴴ
  let A₆ : Matrix ι ι ℂ :=
    ∑ l in T, finiteGeneralPOVMKraus N l * A₅ *
      (finiteGeneralPOVMKraus N l)ᴴ
  have h₁ : Matrix.PosSemidef A₁ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      O Y A hA
  have h₂ : Matrix.PosSemidef A₂ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      L X A₁ h₁
  have h₃ : Matrix.PosSemidef A₃ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      R W A₂ h₂
  have h₄ : Matrix.PosSemidef A₄ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      Q V A₃ h₃
  have h₅ : Matrix.PosSemidef A₅ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      P U A₄ h₄
  have h₆ : Matrix.PosSemidef A₆ := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      N T A₅ h₅
  have h₇ : Matrix.PosSemidef
      (∑ k in S, finiteGeneralPOVMKraus M k * A₆ *
        (finiteGeneralPOVMKraus M k)ᴴ) := by
    exact finiteGeneralEventSelectiveMatrix_posSemidef_arbitrary_matrix
      M S A₆ h₆
  rw [finiteGeneralSelectiveMatrix_seven_stage_finite_event_compose]
  simpa [A₁, A₂, A₃, A₄, A₅, A₆] using h₇



/-- The trace of a six-stage finite-event selective Kraus output equals
the trace pairing of the arbitrary input matrix with the composed
Heisenberg-picture event effect.

**Assumptions:** finite coordinate and six finite outcome types; six
normalized finite POVMs with positive effects; arbitrary finite event
subsets at all six stages; and an arbitrary complex input matrix. No
positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_six_stage_finite_event_effect_trace_arbitrary_matrix
    {lam mu nu xi om : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X,
        ((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus L p) * A *
        ((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus L p)ᴴ))) =
      Matrix.trace
        (A *
          (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X,
            ((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p)ᴴ) *
            ((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p)))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]


/-- Coarse-grained effects are monotone under inclusion of finite
outcome events: enlarging an event adds a positive-semidefinite effect.

**Assumptions:** finite coordinate and outcome types; a normalized finite
general POVM with positive effects; and finite events S ⊆ T. No input
state, commutativity, invertibility, full-rank, or probability condition
is required. -/
theorem finiteGeneralPOVM_eventEffect_mono
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ) (hST : S ⊆ T) :
    Matrix.PosSemidef
      ((∑ k in T, M.effects k) - (∑ k in S, M.effects k)) := by
  classical
  have hdisj : Disjoint S (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkDiff
    exact (Finset.mem_sdiff.mp hkDiff).2 hkS
  have hunion : S ∪ (T \ S) = T :=
    Finset.union_sdiff_of_subset hST
  have hsum :
      (∑ k in S, M.effects k) +
        (∑ k in T \ S, M.effects k) =
          ∑ k in T, M.effects k := by
    calc
      (∑ k in S, M.effects k) +
          (∑ k in T \ S, M.effects k) =
        ∑ k in S ∪ (T \ S), M.effects k := by
          rw [Finset.sum_union hdisj]
      _ = ∑ k in T, M.effects k := by rw [hunion]
  have hdiff :
      (∑ k in T, M.effects k) -
          (∑ k in S, M.effects k) =
        ∑ k in T \ S, M.effects k := by
    rw [← hsum]
    abel
  rw [hdiff]
  exact finiteGeneralPOVM_eventEffect_posSemidef M (T \ S)


/-- The coarse-grained effect of a union and that of the intersection
satisfy the finite inclusion-exclusion identity. Unlike disjoint-union
additivity, this law applies to arbitrary overlapping outcome events.

**Assumptions:** finite coordinate and outcome types; one normalized
finite general POVM with positive effects; and arbitrary finite events
S and T. No disjointness, state, probability, commutativity,
invertibility, or full-rank assumption is required. -/
theorem finiteGeneralPOVM_eventEffect_inclusion_exclusion
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ) :
    (∑ k in S ∪ T, M.effects k) +
        (∑ k in S ∩ T, M.effects k) =
      (∑ k in S, M.effects k) +
        (∑ k in T, M.effects k) := by
  classical
  simpa using
    (Finset.sum_union_inter (f := M.effects))


/-- For nested finite outcome events, the difference of their
coarse-grained effects is exactly the effect of the set-theoretic
difference. This gives an operator identity underlying the
positive-semidefinite monotonicity theorem, rather than only its order
consequence.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; and finite events S ⊆ T.
No input state, probability, commutativity, invertibility, or full-rank
assumption is required. -/
theorem finiteGeneralPOVM_eventEffect_sdiff_eq
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ) (hST : S ⊆ T) :
    (∑ k in T, M.effects k) - (∑ k in S, M.effects k) =
      ∑ k in T \ S, M.effects k := by
  classical
  have hdisj : Disjoint S (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkDiff
    exact (Finset.mem_sdiff.mp hkDiff).2 hkS
  have hunion : S ∪ (T \ S) = T :=
    Finset.union_sdiff_of_subset hST
  have hsum :
      (∑ k in S, M.effects k) +
        (∑ k in T \ S, M.effects k) =
          ∑ k in T, M.effects k := by
    calc
      (∑ k in S, M.effects k) +
          (∑ k in T \ S, M.effects k) =
        ∑ k in S ∪ (T \ S), M.effects k := by
          rw [Finset.sum_union hdisj]
      _ = ∑ k in T, M.effects k := by rw [hunion]
  rw [← hsum]
  abel


/-- The probabilities of a finite outcome event and its complement
sum to one. This is the event-level complement law for a normalized
finite general POVM, including events of zero probability.

**Assumptions:** finite coordinate and outcome types; one normalized
finite general POVM with positive effects; a finite density input;
and an arbitrary finite outcome event. No positive-probability,
commutativity, invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_compl
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (S : Finset κ) :
    (∑ k in Sᶜ, finiteGeneralMixedOutcomeProbability M k ρ) =
      1 - (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) := by
  classical
  have hdisj : Disjoint S Sᶜ := by
    simp [Finset.disjoint_left]
  have hunion : S ∪ Sᶜ = (Finset.univ : Finset κ) := by
    ext k
    simp
  have hsum :
      (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) +
        (∑ k in Sᶜ, finiteGeneralMixedOutcomeProbability M k ρ) = 1 := by
    rw [← Finset.sum_union hdisj, hunion]
    exact finiteGeneralMixedOutcomeProbability_sum_eq_one M ρ
  linarith


/-- Coarse-grained selective Kraus outputs obey finite
inclusion-exclusion for arbitrary, possibly overlapping outcome
events and arbitrary complex matrix inputs. Thus the operator-valued
instrument map is finitely additive with the overlap counted exactly
once, without requiring the input to be a density matrix.

**Assumptions:** finite coordinate and outcome types; one normalized
finite general POVM with positive effects; arbitrary finite outcome
events S and T; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace normalization, disjointness, commutativity,
invertibility, full-rank, or positive-probability assumption is
required. -/
theorem finiteGeneralSelectiveMatrix_event_inclusion_exclusion_arbitrary_matrix
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ)
    (A : Matrix ι ι ℂ) :
    (∑ k in S ∪ T,
      finiteGeneralPOVMKraus M k * A *
        (finiteGeneralPOVMKraus M k)ᴴ) +
      (∑ k in S ∩ T,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) =
      (∑ k in S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) +
      (∑ k in T,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) := by
  classical
  simpa using
    (Finset.sum_union_inter
      (f := fun k =>
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ))


/-- Mixed-state Born probabilities of arbitrary finite outcome events
obey inclusion-exclusion, including when the events overlap. The
probability assigned to their union plus that assigned to their
intersection equals the sum of the two event probabilities.

**Assumptions:** finite coordinate and outcome types; one normalized
finite general POVM with positive effects, encoded by
`FiniteGeneralPOVM`; a finite density input; and arbitrary finite
outcome events S and T. No disjointness, positive-probability,
commutativity, invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_event_inclusion_exclusion
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (S T : Finset κ) :
    (∑ k in S ∪ T, finiteGeneralMixedOutcomeProbability M k ρ) +
      (∑ k in S ∩ T, finiteGeneralMixedOutcomeProbability M k ρ) =
    (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) +
      (∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ) := by
  classical
  simpa using
    (Finset.sum_union_inter
      (f := fun k => finiteGeneralMixedOutcomeProbability M k ρ))


/-- The mixed-state Born probability is monotone under inclusion
of finite outcome events. Enlarging an event cannot decrease its
probability, including when the added outcomes have zero probability.

**Assumptions:** finite coordinate and outcome types; one normalized
finite general POVM with positive effects; a finite density input; and
finite events S and T with S contained in T. No strict positivity of
either event probability, commutativity, invertibility, or full-rank
assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_mono
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (S T : Finset κ) (hST : S ⊆ T) :
    (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) ≤
      ∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg hST
    (by
      intro k hkS hkT
      exact finiteGeneralMixedOutcomeProbability_nonneg M k ρ)


/-- The eight-stage selective Kraus sum over arbitrary finite events
equals the nested composition of the eight coarse-grained instrument
maps. The chronological product order is preserved, extending the
finite-event composition law to eight sequential measurements.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite POVMs with positive effects; arbitrary finite
event subsets at all eight stages; and an arbitrary complex input
matrix. No positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_eight_stage_finite_event_compose
    {lam mu nu xi om pi rho : Type*}
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (Y : Finset pi) (Z : Finset rho)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r)) * A * ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r))ᴴ) =
      ∑ k in S, finiteGeneralPOVMKraus M k * (∑ l in T, finiteGeneralPOVMKraus N l * (∑ m in U, finiteGeneralPOVMKraus P m * (∑ n in V, finiteGeneralPOVMKraus Q n * (∑ o in W, finiteGeneralPOVMKraus R o * (∑ p in X, finiteGeneralPOVMKraus L p * (∑ q in Y, finiteGeneralPOVMKraus O q * (∑ r in Z, finiteGeneralPOVMKraus B r * A * (finiteGeneralPOVMKraus B r)ᴴ) * (finiteGeneralPOVMKraus O q)ᴴ) * (finiteGeneralPOVMKraus L p)ᴴ) * (finiteGeneralPOVMKraus R o)ᴴ) * (finiteGeneralPOVMKraus Q n)ᴴ) * (finiteGeneralPOVMKraus P m)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- The nine-stage selective Kraus sum over arbitrary finite events
is equal to the nested composition of the nine coarse-grained finite
instrument maps, with chronological Kraus-product order preserved.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite general POVMs with positive effects; arbitrary
finite event subsets at all nine stages; and an arbitrary complex input
matrix. No positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_nine_stage_finite_event_compose
    {lam : Type*}
    [Fintype lam] [DecidableEq lam]
    {mu : Type*}
    [Fintype mu] [DecidableEq mu]
    {nu : Type*}
    [Fintype nu] [DecidableEq nu]
    {xi : Type*}
    [Fintype xi] [DecidableEq xi]
    {om : Type*}
    [Fintype om] [DecidableEq om]
    {pi : Type*}
    [Fintype pi] [DecidableEq pi]
    {rho : Type*}
    [Fintype rho] [DecidableEq rho]
    {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * A * (((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s))ᴴ) =
      ∑ k in S, finiteGeneralPOVMKraus M k * (∑ l in T, finiteGeneralPOVMKraus N l * (∑ m in U, finiteGeneralPOVMKraus P m * (∑ n in V, finiteGeneralPOVMKraus Q n * (∑ o in W, finiteGeneralPOVMKraus R o * (∑ p in X, finiteGeneralPOVMKraus L p * (∑ q in Y, finiteGeneralPOVMKraus O q * (∑ r in Z, finiteGeneralPOVMKraus B r * (∑ s in H, finiteGeneralPOVMKraus C s * A * (finiteGeneralPOVMKraus C s)ᴴ) * (finiteGeneralPOVMKraus B r)ᴴ) * (finiteGeneralPOVMKraus O q)ᴴ) * (finiteGeneralPOVMKraus L p)ᴴ) * (finiteGeneralPOVMKraus R o)ᴴ) * (finiteGeneralPOVMKraus Q n)ᴴ) * (finiteGeneralPOVMKraus P m)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- The ten-stage selective Kraus sum over arbitrary finite events
is equal to the nested composition of the ten coarse-grained finite
instrument maps, preserving chronological Kraus-product order.

**Assumptions:** a finite coordinate type and ten finite outcome types;
ten normalized finite general POVMs with positive effects; arbitrary
finite event subsets at all ten stages; and an arbitrary complex input
matrix. No positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_ten_stage_finite_event_compose
    {lam : Type*}
    [Fintype lam] [DecidableEq lam]
    {mu : Type*}
    [Fintype mu] [DecidableEq mu]
    {nu : Type*}
    [Fintype nu] [DecidableEq nu]
    {xi : Type*}
    [Fintype xi] [DecidableEq xi]
    {om : Type*}
    [Fintype om] [DecidableEq om]
    {pi : Type*}
    [Fintype pi] [DecidableEq pi]
    {rho : Type*}
    [Fintype rho] [DecidableEq rho]
    {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {tau : Type*}
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (J : Finset tau)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in J,
      (((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * A * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t))ᴴ) =
      ∑ k in S, finiteGeneralPOVMKraus M k * (∑ l in T, finiteGeneralPOVMKraus N l * (∑ m in U, finiteGeneralPOVMKraus P m * (∑ n in V, finiteGeneralPOVMKraus Q n * (∑ o in W, finiteGeneralPOVMKraus R o * (∑ p in X, finiteGeneralPOVMKraus L p * (∑ q in Y, finiteGeneralPOVMKraus O q * (∑ r in Z, finiteGeneralPOVMKraus B r * (∑ s in H, finiteGeneralPOVMKraus C s * (∑ t in J, finiteGeneralPOVMKraus D t * A * (finiteGeneralPOVMKraus D t)ᴴ) * (finiteGeneralPOVMKraus C s)ᴴ) * (finiteGeneralPOVMKraus B r)ᴴ) * (finiteGeneralPOVMKraus O q)ᴴ) * (finiteGeneralPOVMKraus L p)ᴴ) * (finiteGeneralPOVMKraus R o)ᴴ) * (finiteGeneralPOVMKraus Q n)ᴴ) * (finiteGeneralPOVMKraus P m)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- The eleven-stage selective Kraus sum over arbitrary finite events
is equal to the nested composition of the eleven coarse-grained finite
instrument maps, preserving chronological Kraus-product order.

**Assumptions:** a finite coordinate type and eleven finite outcome types;
eleven normalized finite general POVMs with positive effects; arbitrary
finite event subsets at all eleven stages; and an arbitrary complex input
matrix. No positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_eleven_stage_finite_event_compose
    {lam : Type*}
    [Fintype lam] [DecidableEq lam]
    {mu : Type*}
    [Fintype mu] [DecidableEq mu]
    {nu : Type*}
    [Fintype nu] [DecidableEq nu]
    {xi : Type*}
    [Fintype xi] [DecidableEq xi]
    {om : Type*}
    [Fintype om] [DecidableEq om]
    {pi : Type*}
    [Fintype pi] [DecidableEq pi]
    {rho : Type*}
    [Fintype rho] [DecidableEq rho]
    {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {tau : Type*}
    [Fintype tau] [DecidableEq tau]
    {upsilon : Type*}
    [Fintype upsilon] [DecidableEq upsilon]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (J : Finset tau)
    (K : Finset upsilon)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in J, ∑ u in K,
      ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u) * A * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u)ᴴ) =
      ∑ k in S, finiteGeneralPOVMKraus M k * (∑ l in T, finiteGeneralPOVMKraus N l * (∑ m in U, finiteGeneralPOVMKraus P m * (∑ n in V, finiteGeneralPOVMKraus Q n * (∑ o in W, finiteGeneralPOVMKraus R o * (∑ p in X, finiteGeneralPOVMKraus L p * (∑ q in Y, finiteGeneralPOVMKraus O q * (∑ r in Z, finiteGeneralPOVMKraus B r * (∑ s in H, finiteGeneralPOVMKraus C s * (∑ t in J, finiteGeneralPOVMKraus D t * (∑ u in K, finiteGeneralPOVMKraus E u * A * (finiteGeneralPOVMKraus E u)ᴴ) * (finiteGeneralPOVMKraus D t)ᴴ) * (finiteGeneralPOVMKraus C s)ᴴ) * (finiteGeneralPOVMKraus B r)ᴴ) * (finiteGeneralPOVMKraus O q)ᴴ) * (finiteGeneralPOVMKraus L p)ᴴ) * (finiteGeneralPOVMKraus R o)ᴴ) * (finiteGeneralPOVMKraus Q n)ᴴ) * (finiteGeneralPOVMKraus P m)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

end




/-- The trace of a seven-stage finite-event selective Kraus output
equals the trace pairing of the arbitrary input matrix with the
composed Heisenberg-picture event effect. This extends the six-stage
trace-duality identity to seven sequential finite instruments.

**Assumptions:** finite coordinate and seven finite outcome types;
seven normalized finite POVMs with positive effects; arbitrary finite
event subsets at all seven stages; and an arbitrary complex input
matrix. No positivity, Hermiticity, trace normalization, positive
event probability, commutativity, invertibility, or full-rank
assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_seven_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om) (Y : Finset pi)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
        ∑ o in W, ∑ p in X, ∑ q in Y,
          ((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) * A *
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q)ᴴ)) =
      Matrix.trace
        (A *
          (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
            ∑ o in W, ∑ p in X, ∑ q in Y,
              (((((((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus P m) *
                    finiteGeneralPOVMKraus Q n) *
                      finiteGeneralPOVMKraus R o) *
                        finiteGeneralPOVMKraus L p) *
                          finiteGeneralPOVMKraus O q)ᴴ) *
              ((((((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus P m) *
                    finiteGeneralPOVMKraus Q n) *
                      finiteGeneralPOVMKraus R o) *
                        finiteGeneralPOVMKraus L p) *
                          finiteGeneralPOVMKraus O q))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]


/-- The seven-stage finite-event Born probability of a density input
is the real trace pairing of that input with the composed
Heisenberg-picture event effect. This is the density-state
specialization of the arbitrary-matrix seven-stage trace-duality law.

**Assumptions:** finite coordinate type and seven finite outcome
types; seven normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all seven stages; and a finite
density state (positive semidefinite with trace one). No
positive-event-probability, commutativity, invertibility, or
full-rank assumption is imposed. -/
theorem finiteGeneralMixedOutcomeProbability_seven_stage_finite_event_effect_trace
    {ι κ lam mu nu xi om pi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om) (Y : Finset pi)
    (ρ : FiniteGeneralDensityState ι) :
    (Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
        ∑ o in W, ∑ p in X, ∑ q in Y,
          ((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) * ρ.matrix *
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q)ᴴ))).re =
    (Matrix.trace
      (ρ.matrix *
        (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
          ∑ o in W, ∑ p in X, ∑ q in Y,
            (((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q)ᴴ) *
            ((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q)))).re := by
  have htrace :=
    finiteGeneralSelectiveMatrix_seven_stage_finite_event_effect_trace_arbitrary_matrix
      M N P Q R L O S T U V W X Y ρ.matrix
  exact congrArg Complex.re htrace



/-- The trace of an eight-stage finite-event selective Kraus output
is the trace pairing of the arbitrary input matrix with the composed
eight-stage Heisenberg-picture event effect. This extends the
seven-stage trace-duality identity to eight sequential finite
instruments.

**Assumptions:** finite coordinate type and eight finite outcome
types; eight normalized finite POVMs with positive effects; arbitrary
finite event subsets at all eight stages; and an arbitrary complex
matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. Since this declaration is outside the ambient
section, all finite-type instances are explicit. -/
theorem finiteGeneralSelectiveMatrix_eight_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, (((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * A * ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r))ᴴ * (((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]



/-- The trace of a nine-stage finite-event selective Kraus output
is the trace pairing of an arbitrary input matrix with the composed
nine-stage Heisenberg-picture event effect. This extends the
corresponding eight-stage trace-duality identity.

**Assumptions:** finite coordinate type and nine finite outcome
types; nine normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all nine stages; and an arbitrary
complex matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. All finite-type instances are explicit because
the declaration is outside the ambient section. -/
theorem finiteGeneralSelectiveMatrix_nine_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * A * (((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, (((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s))ᴴ * ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]


/-- The trace of a ten-stage finite-event selective Kraus output
is the trace pairing of an arbitrary input matrix with the composed
ten-stage Heisenberg-picture event effect. This extends the
corresponding nine-stage trace-duality identity.

**Assumptions:** finite coordinate type and ten finite outcome
types; ten normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all ten stages; and an arbitrary
complex matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. All finite-type instances are explicit because
the declaration is outside the ambient section. -/
theorem finiteGeneralSelectiveMatrix_ten_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma tau : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    [Fintype tau] [DecidableEq tau]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (I : Finset tau)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s * finiteGeneralPOVMKraus D t) * A * (((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s * finiteGeneralPOVMKraus D t))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, (((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s * finiteGeneralPOVMKraus D t))ᴴ * ((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s * finiteGeneralPOVMKraus D t))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]



/-- The trace of a eleven-stage finite-event selective Kraus output
is the trace pairing of an arbitrary input matrix with the composed
eleven-stage Heisenberg-picture event effect. This extends the
corresponding nine-stage trace-duality identity.

**Assumptions:** finite coordinate type and ten finite outcome
types; ten normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all eleven stages; and an arbitrary
complex matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. All finite-type instances are explicit because
the declaration is outside the ambient section. -/
theorem finiteGeneralSelectiveMatrix_eleven_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma tau upsilon : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (I : Finset tau)
    (K : Finset upsilon)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u) * A * (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u))ᴴ * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]



/-- The trace of a twelve-stage finite-event selective Kraus output
is the trace pairing of an arbitrary input matrix with the composed
twelve-stage Heisenberg-picture event effect. This extends the
corresponding eleven-stage trace-duality identity.

**Assumptions:** finite coordinate type and twelve finite outcome
types; twelve normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all eleven stages; and an arbitrary
complex matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. All finite-type instances are explicit because
the declaration is outside the ambient section. -/
theorem finiteGeneralSelectiveMatrix_twelve_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma tau upsilon chi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype chi] [DecidableEq chi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (F : FiniteGeneralPOVM ι chi)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (I : Finset tau)
    (K : Finset upsilon)
    (J : Finset chi)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v) * A * (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v))ᴴ * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]




/-- The trace of a thirteen-stage finite-event selective Kraus output
is the trace pairing of an arbitrary input matrix with the composed
thirteen-stage Heisenberg-picture event effect. This extends the
corresponding twelve-stage trace-duality identity.

**Assumptions:** finite coordinate type and thirteen finite outcome
types; thirteen normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all thirteen stages; and an arbitrary
complex matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. All finite-type instances are explicit because
the declaration is outside the ambient section. -/
theorem finiteGeneralSelectiveMatrix_thirteen_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma tau upsilon chi psi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (F : FiniteGeneralPOVM ι chi)
    (G : FiniteGeneralPOVM ι psi)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (I : Finset tau)
    (K : Finset upsilon)
    (J : Finset chi)
    (J13 : Finset psi)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ∑ w in J13, ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w) * A * (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ∑ w in J13, (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w))ᴴ * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]



/-- The trace of a fourteen-stage finite-event selective Kraus output
is the trace pairing of an arbitrary input matrix with the composed
fourteen-stage Heisenberg-picture event effect. This extends the
corresponding thirteen-stage trace-duality identity.

**Assumptions:** finite coordinate type and fourteen finite outcome
types; fourteen normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all fourteen stages; and an arbitrary
complex matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. All finite-type instances are explicit because
the declaration is outside the ambient section. -/
theorem finiteGeneralSelectiveMatrix_fourteen_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma tau upsilon chi psi omegaType : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype omegaType] [DecidableEq omegaType]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (F : FiniteGeneralPOVM ι chi)
    (G : FiniteGeneralPOVM ι psi)
    (H14 : FiniteGeneralPOVM ι omegaType)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (I : Finset tau)
    (K : Finset upsilon)
    (J : Finset chi)
    (J13 : Finset psi)
    (J14 : Finset omegaType)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ∑ w in J13, ∑ x in J14, ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x) * A * (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ∑ w in J13, ∑ x in J14, (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x))ᴴ * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

/-- The trace of a fifteen-stage finite-event selective Kraus output
is the trace pairing of an arbitrary input matrix with the composed
fifteen-stage Heisenberg-picture event effect. This extends the
corresponding fourteen-stage trace-duality identity.

**Assumptions:** finite coordinate type and fifteen finite outcome
types; fifteen normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all fifteen stages; and an arbitrary
complex matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. All finite-type instances are explicit because
the declaration is outside the ambient section. -/
theorem finiteGeneralSelectiveMatrix_fifteen_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma tau upsilon chi psi omegaType zetaType : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype omegaType] [DecidableEq omegaType]
    [Fintype zetaType] [DecidableEq zetaType]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (F : FiniteGeneralPOVM ι chi)
    (G : FiniteGeneralPOVM ι psi)
    (H14 : FiniteGeneralPOVM ι omegaType)
    (I15 : FiniteGeneralPOVM ι zetaType)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (I : Finset tau)
    (K : Finset upsilon)
    (J : Finset chi)
    (J13 : Finset psi)
    (J14 : Finset omegaType)
    (J15 : Finset zetaType)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ∑ w in J13, ∑ x in J14, ∑ y in J15, ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x * finiteGeneralPOVMKraus I15 y) * A * (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x * finiteGeneralPOVMKraus I15 y))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ∑ w in J13, ∑ x in J14, ∑ y in J15, (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x * finiteGeneralPOVMKraus I15 y))ᴴ * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x * finiteGeneralPOVMKraus I15 y))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

/-- The trace of a sixteen-stage finite-event selective Kraus output
is the trace pairing of an arbitrary input matrix with the composed
sixteen-stage Heisenberg-picture event effect. This extends the
corresponding fifteen-stage trace-duality identity.

**Assumptions:** finite coordinate type and sixteen finite outcome
types; sixteen normalized finite general POVMs with positive effects;
arbitrary finite event subsets at all sixteen stages; and an arbitrary
complex matrix input. No positivity, Hermiticity, trace normalization,
positive event probability, commutativity, invertibility, or full-rank
assumption is imposed. All finite-type instances are explicit because
the declaration is outside the ambient section. -/
theorem finiteGeneralSelectiveMatrix_sixteen_stage_finite_event_effect_trace_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma tau upsilon chi psi omegaType zetaType etaType : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    [Fintype tau] [DecidableEq tau]
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype omegaType] [DecidableEq omegaType]
    [Fintype zetaType] [DecidableEq zetaType]
    [Fintype etaType] [DecidableEq etaType]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (F : FiniteGeneralPOVM ι chi)
    (G : FiniteGeneralPOVM ι psi)
    (H14 : FiniteGeneralPOVM ι omegaType)
    (I15 : FiniteGeneralPOVM ι zetaType)
    (K16 : FiniteGeneralPOVM ι etaType)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (I : Finset tau)
    (K : Finset upsilon)
    (J : Finset chi)
    (J13 : Finset psi)
    (J14 : Finset omegaType)
    (J15 : Finset zetaType)
    (J16 : Finset etaType)
    (A : Matrix ι ι ℂ) :
    Matrix.trace
      (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ∑ w in J13, ∑ x in J14, ∑ y in J15, ∑ z in J16, ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x * finiteGeneralPOVMKraus I15 y * finiteGeneralPOVMKraus K16 z) * A * (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x * finiteGeneralPOVMKraus I15 y * finiteGeneralPOVMKraus K16 z))ᴴ) =
      Matrix.trace
        (A * (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in I, ∑ u in K, ∑ v in J, ∑ w in J13, ∑ x in J14, ∑ y in J15, ∑ z in J16, (((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x * finiteGeneralPOVMKraus I15 y * finiteGeneralPOVMKraus K16 z))ᴴ * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x * finiteGeneralPOVMKraus I15 y * finiteGeneralPOVMKraus K16 z))) := by
  classical
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

/-- The twelve-stage selective Kraus sum over arbitrary finite events
is equal to the nested composition of the twelve coarse-grained finite
instrument maps, preserving chronological Kraus-product order.

**Assumptions:** a finite coordinate type and twelve finite outcome types;
twelve normalized finite general POVMs with positive effects; arbitrary
finite event subsets at all twelve stages; and an arbitrary complex input
matrix. No positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/


theorem finiteGeneralSelectiveMatrix_twelve_stage_finite_event_compose
    {ι κ lam : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    {mu : Type*}
    [Fintype mu] [DecidableEq mu]
    {nu : Type*}
    [Fintype nu] [DecidableEq nu]
    {xi : Type*}
    [Fintype xi] [DecidableEq xi]
    {om : Type*}
    [Fintype om] [DecidableEq om]
    {pi : Type*}
    [Fintype pi] [DecidableEq pi]
    {rho : Type*}
    [Fintype rho] [DecidableEq rho]
    {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {tau : Type*}
    [Fintype tau] [DecidableEq tau]
    {upsilon chi : Type*}
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype chi] [DecidableEq chi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (F : FiniteGeneralPOVM ι chi)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (J : Finset tau)
    (K : Finset upsilon)
    (I : Finset chi)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in J, ∑ u in K, ∑ v in I,
      ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v) * A * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v)ᴴ) =
      ∑ k in S, finiteGeneralPOVMKraus M k * (∑ l in T, finiteGeneralPOVMKraus N l * (∑ m in U, finiteGeneralPOVMKraus P m * (∑ n in V, finiteGeneralPOVMKraus Q n * (∑ o in W, finiteGeneralPOVMKraus R o * (∑ p in X, finiteGeneralPOVMKraus L p * (∑ q in Y, finiteGeneralPOVMKraus O q * (∑ r in Z, finiteGeneralPOVMKraus B r * (∑ s in H, finiteGeneralPOVMKraus C s * (∑ t in J, finiteGeneralPOVMKraus D t * (∑ u in K, finiteGeneralPOVMKraus E u *
          (∑ v in I, finiteGeneralPOVMKraus F v * A *
            (finiteGeneralPOVMKraus F v)ᴴ) *
          (finiteGeneralPOVMKraus E u)ᴴ) * (finiteGeneralPOVMKraus D t)ᴴ) * (finiteGeneralPOVMKraus C s)ᴴ) * (finiteGeneralPOVMKraus B r)ᴴ) * (finiteGeneralPOVMKraus O q)ᴴ) * (finiteGeneralPOVMKraus L p)ᴴ) * (finiteGeneralPOVMKraus R o)ᴴ) * (finiteGeneralPOVMKraus Q n)ᴴ) * (finiteGeneralPOVMKraus P m)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- The thirteen-stage selective Kraus sum over arbitrary finite events
is equal to the nested composition of the thirteen coarse-grained finite
instrument maps, preserving chronological Kraus-product order.

**Assumptions:** a finite coordinate type and thirteen finite outcome types;
thirteen normalized finite general POVMs with positive effects; arbitrary
finite event subsets at all thirteen stages; and an arbitrary complex input
matrix. No positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_thirteen_stage_finite_event_compose
    {ι κ lam : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    {mu : Type*}
    [Fintype mu] [DecidableEq mu]
    {nu : Type*}
    [Fintype nu] [DecidableEq nu]
    {xi : Type*}
    [Fintype xi] [DecidableEq xi]
    {om : Type*}
    [Fintype om] [DecidableEq om]
    {pi : Type*}
    [Fintype pi] [DecidableEq pi]
    {rho : Type*}
    [Fintype rho] [DecidableEq rho]
    {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {tau : Type*}
    [Fintype tau] [DecidableEq tau]
    {upsilon chi psi : Type*}
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (F : FiniteGeneralPOVM ι chi)
    (G : FiniteGeneralPOVM ι psi)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (J : Finset tau)
    (K : Finset upsilon)
    (I : Finset chi)
    (J13 : Finset psi)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in J, ∑ u in K, ∑ v in I, ∑ w in J13,
      ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w) * A * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w)ᴴ) =
      ∑ k in S, finiteGeneralPOVMKraus M k * (∑ l in T, finiteGeneralPOVMKraus N l * (∑ m in U, finiteGeneralPOVMKraus P m * (∑ n in V, finiteGeneralPOVMKraus Q n * (∑ o in W, finiteGeneralPOVMKraus R o * (∑ p in X, finiteGeneralPOVMKraus L p * (∑ q in Y, finiteGeneralPOVMKraus O q * (∑ r in Z, finiteGeneralPOVMKraus B r * (∑ s in H, finiteGeneralPOVMKraus C s * (∑ t in J, finiteGeneralPOVMKraus D t * (∑ u in K, finiteGeneralPOVMKraus E u *
          (∑ v in I, finiteGeneralPOVMKraus F v *
            (∑ w in J13, finiteGeneralPOVMKraus G w * A *
              (finiteGeneralPOVMKraus G w)ᴴ) *
            (finiteGeneralPOVMKraus F v)ᴴ) *
          (finiteGeneralPOVMKraus E u)ᴴ) * (finiteGeneralPOVMKraus D t)ᴴ) * (finiteGeneralPOVMKraus C s)ᴴ) * (finiteGeneralPOVMKraus B r)ᴴ) * (finiteGeneralPOVMKraus O q)ᴴ) * (finiteGeneralPOVMKraus L p)ᴴ) * (finiteGeneralPOVMKraus R o)ᴴ) * (finiteGeneralPOVMKraus Q n)ᴴ) * (finiteGeneralPOVMKraus P m)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

/-- The fourteen-stage selective Kraus sum over arbitrary finite events
is equal to the nested composition of the fourteen coarse-grained finite
instrument maps, preserving chronological Kraus-product order.

**Assumptions:** a finite coordinate type and fourteen finite outcome types;
fourteen normalized finite general POVMs with positive effects; arbitrary
finite event subsets at all fourteen stages; and an arbitrary complex input
matrix. No positivity, Hermiticity, trace normalization, positive event
probability, commutativity, invertibility, or full-rank assumption is
imposed. -/
theorem finiteGeneralSelectiveMatrix_fourteen_stage_finite_event_compose
    {ι κ lam : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    {mu : Type*}
    [Fintype mu] [DecidableEq mu]
    {nu : Type*}
    [Fintype nu] [DecidableEq nu]
    {xi : Type*}
    [Fintype xi] [DecidableEq xi]
    {om : Type*}
    [Fintype om] [DecidableEq om]
    {pi : Type*}
    [Fintype pi] [DecidableEq pi]
    {rho : Type*}
    [Fintype rho] [DecidableEq rho]
    {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {tau : Type*}
    [Fintype tau] [DecidableEq tau]
    {upsilon chi psi omegaType : Type*}
    [Fintype upsilon] [DecidableEq upsilon]
    [Fintype chi] [DecidableEq chi]
    [Fintype psi] [DecidableEq psi]
    [Fintype omegaType] [DecidableEq omegaType]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (D : FiniteGeneralPOVM ι tau)
    (E : FiniteGeneralPOVM ι upsilon)
    (F : FiniteGeneralPOVM ι chi)
    (G : FiniteGeneralPOVM ι psi)
    (H14 : FiniteGeneralPOVM ι omegaType)
    (S : Finset κ)
    (T : Finset lam)
    (U : Finset mu)
    (V : Finset nu)
    (W : Finset xi)
    (X : Finset om)
    (Y : Finset pi)
    (Z : Finset rho)
    (H : Finset sigma)
    (J : Finset tau)
    (K : Finset upsilon)
    (I : Finset chi)
    (J13 : Finset psi)
    (J14 : Finset omegaType)
    (A : Matrix ι ι ℂ) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z, ∑ s in H, ∑ t in J, ∑ u in K, ∑ v in I, ∑ w in J13, ∑ x in J14,
      ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x) * A * ((((((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) * finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) * finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) * finiteGeneralPOVMKraus O q) * finiteGeneralPOVMKraus B r) * finiteGeneralPOVMKraus C s) * finiteGeneralPOVMKraus D t) * finiteGeneralPOVMKraus E u * finiteGeneralPOVMKraus F v * finiteGeneralPOVMKraus G w * finiteGeneralPOVMKraus H14 x)ᴴ) =
      ∑ k in S, finiteGeneralPOVMKraus M k * (∑ l in T, finiteGeneralPOVMKraus N l * (∑ m in U, finiteGeneralPOVMKraus P m * (∑ n in V, finiteGeneralPOVMKraus Q n * (∑ o in W, finiteGeneralPOVMKraus R o * (∑ p in X, finiteGeneralPOVMKraus L p * (∑ q in Y, finiteGeneralPOVMKraus O q * (∑ r in Z, finiteGeneralPOVMKraus B r * (∑ s in H, finiteGeneralPOVMKraus C s * (∑ t in J, finiteGeneralPOVMKraus D t * (∑ u in K, finiteGeneralPOVMKraus E u *
          (∑ v in I, finiteGeneralPOVMKraus F v *
            (∑ w in J13, finiteGeneralPOVMKraus G w *
              (∑ x in J14, finiteGeneralPOVMKraus H14 x * A *
                (finiteGeneralPOVMKraus H14 x)ᴴ) *
              (finiteGeneralPOVMKraus G w)ᴴ) *
            (finiteGeneralPOVMKraus F v)ᴴ) *
          (finiteGeneralPOVMKraus E u)ᴴ) * (finiteGeneralPOVMKraus D t)ᴴ) * (finiteGeneralPOVMKraus C s)ᴴ) * (finiteGeneralPOVMKraus B r)ᴴ) * (finiteGeneralPOVMKraus O q)ᴴ) * (finiteGeneralPOVMKraus L p)ᴴ) * (finiteGeneralPOVMKraus R o)ᴴ) * (finiteGeneralPOVMKraus Q n)ᴴ) * (finiteGeneralPOVMKraus P m)ᴴ) * (finiteGeneralPOVMKraus N l)ᴴ) * (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- A finite pairwise-disjoint family of selected outcome events can be
coarse-grained either before or after summing its selective Kraus outputs.
The identity holds for arbitrary complex input matrices and does not
require the family to cover the full outcome space.

**Assumptions:** finite coordinate and outcome types, a finite index type
with decidable equality, a finite general POVM, a finite family of events,
and pairwise disjointness of distinct indexed events. The input matrix is
arbitrary; no positivity, Hermiticity, trace normalization, coverage,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_finite_disjoint_subpartition_sum_arbitrary_matrix
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α)
    (E : α → Finset κ)
    (A : Matrix ι ι ℂ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b)) :
    (∑ k in F.biUnion E,
      finiteGeneralPOVMKraus M k * A *
        (finiteGeneralPOVMKraus M k)ᴴ) =
      ∑ a in F, ∑ k in E a,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  rw [Finset.sum_biUnion hdisj]


/-- The selective outputs of a finite pairwise-disjoint family of
outcome events, together with the selective output of the residual
complement event, reconstruct the full nonselective instrument output.
This gives an arbitrary-matrix completeness decomposition even when
the selected family itself does not cover all outcomes.

**Assumptions:** finite coordinate and outcome types; a finite index
type with decidable equality; a finite general POVM; a finite family
of pairwise-disjoint outcome events; and an arbitrary complex input
matrix. No coverage assumption on the selected family, positivity,
Hermiticity, trace normalization, commutativity, invertibility, or
full-rank assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_finite_disjoint_subpartition_with_complement_arbitrary_matrix
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α)
    (E : α → Finset κ)
    (A : Matrix ι ι ℂ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b)) :
    (∑ a in F, ∑ k in E a,
      finiteGeneralPOVMKraus M k * A *
        (finiteGeneralPOVMKraus M k)ᴴ) +
      (∑ k in (F.biUnion E)ᶜ,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) =
      ∑ k, finiteGeneralPOVMKraus M k * A *
        (finiteGeneralPOVMKraus M k)ᴴ := by
  classical
  rw [← finiteGeneralSelectiveMatrix_finite_disjoint_subpartition_sum_arbitrary_matrix
    M F E A hdisj]
  have hdisjUnion : Disjoint (F.biUnion E) (F.biUnion E)ᶜ :=
    disjoint_compl_right
  have hunion : F.biUnion E ∪ (F.biUnion E)ᶜ = (Finset.univ : Finset κ) := by
    ext k
    simp
  rw [← Finset.sum_union hdisjUnion, hunion]


/-- The traces of the selectively retained outputs for a finite
pairwise-disjoint family of outcome events, together with the trace of
the residual complement output, sum exactly to the input trace. Unlike
the finite-partition trace law, the selected family need not cover the
outcome space: the omitted outcomes are represented by one residual
branch.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; a finite index family of
pairwise-disjoint outcome events; and an arbitrary complex input
matrix. No coverage, positivity, Hermiticity, trace-one normalization,
commutativity, invertibility, full-rank, or nonzero-cell-probability
assumption is imposed. -/
theorem finiteGeneralSelectiveMatrix_finite_disjoint_subpartition_trace_conservation_arbitrary_matrix
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (A : Matrix ι ι ℂ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b)) :
    (∑ a in F, Matrix.trace
      (∑ k in E a,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ)) +
      Matrix.trace
        (∑ k in (F.biUnion E)ᶜ,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) =
      Matrix.trace A := by
  classical
  have hcomplete :=
    finiteGeneralSelectiveMatrix_finite_disjoint_subpartition_with_complement_arbitrary_matrix
      M F E A hdisj
  calc
    (∑ a in F, Matrix.trace
      (∑ k in E a,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ)) +
        Matrix.trace
          (∑ k in (F.biUnion E)ᶜ,
            finiteGeneralPOVMKraus M k * A *
              (finiteGeneralPOVMKraus M k)ᴴ) =
        Matrix.trace
          ((∑ a in F, ∑ k in E a,
              finiteGeneralPOVMKraus M k * A *
                (finiteGeneralPOVMKraus M k)ᴴ) +
            (∑ k in (F.biUnion E)ᶜ,
              finiteGeneralPOVMKraus M k * A *
                (finiteGeneralPOVMKraus M k)ᴴ)) := by
          rw [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_sum]
    _ = Matrix.trace
        (∑ k, finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) :=
          congrArg Matrix.trace hcomplete
    _ = Matrix.trace A := by
          rw [finiteGeneralEventSelectiveMatrix_trace_eq_effect_arbitrary_matrix
                (M := M) (S := Finset.univ) (A := A),
              M.normalized, Matrix.mul_one]


/-- The total Born probability of a selected finite subfamily of
pairwise-disjoint outcome events is the trace pairing of the input
density matrix with the sum of the selected event effects. This
connects the scalar probability measure directly to its Heisenberg
effect representation, and the selected subfamily need not cover the
full outcome space.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; a finite density input;
finite event-index sets G and F with G contained in F; and pairwise
disjointness of distinct events indexed by F. No coverage,
commutativity, invertibility, full-rank, or positive-probability
assumption is imposed. -/
theorem finiteGeneralMixedOutcomeProbability_finite_subpartition_effect_trace
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (F G : Finset α)
    (E : α → Finset κ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hsubset : G ⊆ F) :
    (∑ a in G, ∑ k in E a,
      finiteGeneralMixedOutcomeProbability M k ρ) =
      (Matrix.trace
        (ρ.matrix * (∑ a in G, ∑ k in E a, M.effects k))).re := by
  classical
  have hdisjG : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → Disjoint (E a) (E b) := by
    intro a ha b hb hab
    exact hdisj a (hsubset ha) b (hsubset hb) hab
  calc
    (∑ a in G, ∑ k in E a,
        finiteGeneralMixedOutcomeProbability M k ρ) =
        ∑ k in G.biUnion E, finiteGeneralMixedOutcomeProbability M k ρ := by
          exact (finiteGeneralMixedOutcomeProbability_finite_disjoint_union
            M G E ρ hdisjG).symm
    _ = (Matrix.trace
        (ρ.matrix * (∑ k in G.biUnion E, M.effects k))).re :=
          finiteGeneralMixedOutcomeProbability_sum_eq_effectTrace M ρ
            (G.biUnion E)
    _ = (Matrix.trace
        (ρ.matrix * (∑ a in G, ∑ k in E a, M.effects k))).re := by
          rw [← finiteGeneralPOVM_finite_subpartition_effect_sum
            M F G E hdisj hsubset]


/-- For nested finite outcome events, the selective Kraus output of the
larger event decomposes as the sum of the output for the smaller event
and the output for the set-theoretic difference. This is the
operator-valued difference law for coarse-grained instruments and
holds for arbitrary complex input matrices.

**Assumptions:** finite coordinate and outcome types; a finite general
POVM with positive effects; finite events S and T with S contained in
T; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace normalization, commutativity, invertibility,
full-rank, or positive-probability assumption is imposed. -/
theorem finiteGeneralEventSelectiveMatrix_sdiff_decomposition_arbitrary_matrix
    {ι κ : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ) (A : Matrix ι ι ℂ)
    (hST : S ⊆ T) :
    (∑ k in T,
      finiteGeneralPOVMKraus M k * A *
        (finiteGeneralPOVMKraus M k)ᴴ) =
      (∑ k in S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) +
      (∑ k in T \ S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) := by
  classical
  have hdisj : Disjoint S (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkDiff
    exact (Finset.mem_sdiff.mp hkDiff).2 hkS
  have hunion : S ∪ (T \ S) = T :=
    Finset.union_sdiff_of_subset hST
  have hsum :
      (∑ k in S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) +
      (∑ k in T \ S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) =
        ∑ k in T,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ := by
    calc
      (∑ k in S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) +
      (∑ k in T \ S,
        finiteGeneralPOVMKraus M k * A *
          (finiteGeneralPOVMKraus M k)ᴴ) =
        ∑ k in S ∪ (T \ S),
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ := by
              rw [Finset.sum_union hdisj]
      _ = ∑ k in T,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ := by rw [hunion]
  exact hsum.symm


/-- For nested finite outcome events, the trace lost by removing the
smaller event from the larger selective output is exactly the trace
pairing with the POVM effect of the set difference. This is the
increment form of finite-event trace duality and holds for arbitrary
complex input matrices, not only density states.

**Assumptions:** finite coordinate and outcome types; a finite general
POVM with positive effects; finite events S and T with S contained in
T; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace normalization, commutativity, invertibility,
full-rank, or positive-probability assumption is imposed. -/
theorem finiteGeneralEventSelectiveMatrix_trace_sdiff_effect_arbitrary_matrix
    {ι κ : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ)
    (S T : Finset κ) (A : Matrix ι ι ℂ)
    (hST : S ⊆ T) :
    Matrix.trace
        (∑ k in T,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) -
      Matrix.trace
        (∑ k in S,
          finiteGeneralPOVMKraus M k * A *
            (finiteGeneralPOVMKraus M k)ᴴ) =
      Matrix.trace
        (A * (∑ k in T \ S, M.effects k)) := by
  rw [finiteGeneralEventSelectiveMatrix_trace_eq_effect_arbitrary_matrix
      (M := M) (S := T) (A := A)]
  rw [finiteGeneralEventSelectiveMatrix_trace_eq_effect_arbitrary_matrix
      (M := M) (S := S) (A := A)]
  rw [← Matrix.trace_sub, ← Matrix.mul_sub,
    finiteGeneralPOVM_eventEffect_sdiff_eq M S T hST]


/-- Born probabilities are additive across the difference of nested
finite outcome events: the probability of the larger event is the
probability of the smaller event plus the probability of the newly
added outcomes. This is an exact finite-event increment law, including
zero-probability branches.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; a finite density input;
and finite events S and T with S contained in T. No strict
positivity of event probabilities, commutativity, invertibility,
or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_sdiff_additivity
        {ι κ : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
(M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (S T : Finset κ) (hST : S ⊆ T) :
    (∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ) =
      (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) +
      (∑ k in T \ S, finiteGeneralMixedOutcomeProbability M k ρ) := by
  classical
  have hdisj : Disjoint S (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkDiff
    exact (Finset.mem_sdiff.mp hkDiff).2 hkS
  have hunion : S ∪ (T \ S) = T :=
    Finset.union_sdiff_of_subset hST
  rw [← Finset.sum_union hdisj, hunion]


/-- The Born probability of the union of an arbitrary finite family of
outcome events is bounded by the sum of the probabilities of the
individual events. Unlike finite additivity for disjoint subfamilies,
this union bound permits arbitrary overlaps; outcomes appearing in
several events are counted only once on the left and with their
multiplicity on the right.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; a finite index set and an
arbitrary event assigned to each index; and a finite density input.
No pairwise-disjointness, strict positivity of branch probabilities,
commutativity, invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_finite_family_subadditivity
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (F : Finset α) (E : α → Finset κ) :
    (∑ k in F.biUnion E, finiteGeneralMixedOutcomeProbability M k ρ) ≤
      ∑ a in F, ∑ k in E a,
        finiteGeneralMixedOutcomeProbability M k ρ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simp
  | @insert a F ha ih =>
      have hUnion : (insert a F).biUnion E = (F.biUnion E) ∪ E a := by
        simp [Finset.biUnion_insert, Finset.union_comm]
      rw [hUnion, Finset.sum_insert ha]
      have hinc :=
        finiteGeneralMixedOutcomeProbability_event_inclusion_exclusion
          M ρ (F.biUnion E) (E a)
      have hnonneg :
          0 ≤ ∑ k in (F.biUnion E) ∩ E a,
            finiteGeneralMixedOutcomeProbability M k ρ :=
        Finset.sum_nonneg
          (fun k _ => finiteGeneralMixedOutcomeProbability_nonneg M k ρ)
      calc
        (∑ k in (F.biUnion E) ∪ E a,
            finiteGeneralMixedOutcomeProbability M k ρ) ≤
            (∑ k in F.biUnion E,
              finiteGeneralMixedOutcomeProbability M k ρ) +
              (∑ k in E a,
                finiteGeneralMixedOutcomeProbability M k ρ) := by
          linarith [hinc, hnonneg]
        _ ≤
            (∑ b in F, ∑ k in E b,
              finiteGeneralMixedOutcomeProbability M k ρ) +
              (∑ k in E a,
                finiteGeneralMixedOutcomeProbability M k ρ) := by
          exact add_le_add_right ih _
        _ =
            (∑ k in E a,
              finiteGeneralMixedOutcomeProbability M k ρ) +
              (∑ b in F, ∑ k in E b,
                finiteGeneralMixedOutcomeProbability M k ρ) := by
          ac_rfl



/-- The probability that none of a finite family of outcome events
occurs is bounded below by one minus the sum of the individual event
probabilities. This is the finite union-bound guarantee for the
complement event and remains valid when the events overlap.

**Assumptions:** finite coordinate, outcome, and event-index types;
a normalized finite general POVM with positive effects; a finite
density input; and an arbitrary finite family of finite outcome
events. No pairwise-disjointness, positive-probability,
commutativity, invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_finite_family_complement_lower_bound
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (F : Finset α) (E : α → Finset κ) :
    1 - (∑ a in F, ∑ k in E a,
      finiteGeneralMixedOutcomeProbability M k ρ) ≤
      ∑ k in (F.biUnion E)ᶜ,
        finiteGeneralMixedOutcomeProbability M k ρ := by
  have hsub :=
    finiteGeneralMixedOutcomeProbability_finite_family_subadditivity
      (M := M) (ρ := ρ) (F := F) (E := E)
  have hcompl :=
    finiteGeneralMixedOutcomeProbability_compl
      (M := M) (ρ := ρ) (S := F.biUnion E)
  rw [hcompl]
  linarith


/-- The probability of the intersection of two finite outcome events
is bounded below by the sum of their probabilities minus one. This is
the two-event Bonferroni lower bound and quantifies the unavoidable
overlap even when the events are not disjoint.

**Assumptions:** finite coordinate and outcome types; a normalized
finite general POVM with positive effects; a finite density input; and
two arbitrary finite outcome events. No disjointness, positive-
probability, commutativity, invertibility, or full-rank assumption is
required. -/
theorem finiteGeneralMixedOutcomeProbability_intersection_bonferroni_lower_bound
    {ι κ : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (S T : Finset κ) :
    (∑ k in S, finiteGeneralMixedOutcomeProbability M k ρ) +
        (∑ k in T, finiteGeneralMixedOutcomeProbability M k ρ) - 1 ≤
      ∑ k in S ∩ T, finiteGeneralMixedOutcomeProbability M k ρ := by
  have hUnion :=
    finiteGeneralMixedOutcomeProbability_event_le_one M ρ (S ∪ T)
  have hIE :=
    finiteGeneralMixedOutcomeProbability_event_inclusion_exclusion
      M ρ S T
  linarith


/-- The Born probability of the intersection of an arbitrary finite
family of outcome events is bounded below by the sum of their
individual probabilities minus the number of excess events. This is
the finite-family Bonferroni lower bound; unlike the two-event version,
it applies to any finite number of possibly overlapping events.

**Assumptions:** finite coordinate, outcome, and event-index types;
a normalized finite general POVM with positive effects; a finite
density input; and an arbitrary finite family of finite outcome
events. No pairwise-disjointness, positive-probability,
commutativity, invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_finite_family_intersection_lower_bound
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (F : Finset α) (E : α → Finset κ) :
    (∑ a in F, ∑ k in E a,
      finiteGeneralMixedOutcomeProbability M k ρ) -
        ((F.card : ℝ) - 1) ≤
      ∑ k in (Finset.univ.filter (fun k => ∀ a ∈ F, k ∈ E a)), finiteGeneralMixedOutcomeProbability M k ρ := by
  classical
  have hDeMorgan :
      ((Finset.univ.filter (fun k => ∀ a ∈ F, k ∈ E a)))ᶜ = F.biUnion (fun a => (E a)ᶜ) := by
    ext k
    simp
  have hUnion :=
    finiteGeneralMixedOutcomeProbability_finite_family_subadditivity
      (M := M) (ρ := ρ) (F := F) (E := fun a => (E a)ᶜ)
  rw [← hDeMorgan] at hUnion
  have hComplementSum :
      (∑ a in F, ∑ k in (E a)ᶜ,
        finiteGeneralMixedOutcomeProbability M k ρ) =
      (F.card : ℝ) -
        ∑ a in F, ∑ k in E a,
          finiteGeneralMixedOutcomeProbability M k ρ := by
    calc
      (∑ a in F, ∑ k in (E a)ᶜ,
          finiteGeneralMixedOutcomeProbability M k ρ) =
        ∑ a in F,
          (1 - ∑ k in E a,
            finiteGeneralMixedOutcomeProbability M k ρ) := by
              apply Finset.sum_congr rfl
              intro a ha
              exact finiteGeneralMixedOutcomeProbability_compl M ρ (E a)
      _ = (∑ a in F, (1 : ℝ)) -
          ∑ a in F, ∑ k in E a,
            finiteGeneralMixedOutcomeProbability M k ρ := by
              rw [Finset.sum_sub_distrib]
      _ = (F.card : ℝ) -
          ∑ a in F, ∑ k in E a,
            finiteGeneralMixedOutcomeProbability M k ρ := by
              simp
  have hIntersectionComplement :=
    finiteGeneralMixedOutcomeProbability_compl
      M ρ ((Finset.univ.filter (fun k => ∀ a ∈ F, k ∈ E a)))
  rw [hComplementSum] at hUnion
  rw [hIntersectionComplement] at hUnion
  linarith


/-! UNVERIFIED: finite-family intersection upper bound; Muse validation pending. -/

/-- The probability of the common intersection of a finite family of
outcome events is bounded above by the probability of every member
event. This is the finite-family counterpart to the intersection
lower bound: the common event is contained in each constituent event.

**Assumptions:** finite coordinate, outcome, and event-index types;
a normalized finite general POVM with positive effects; a finite
density input; and an arbitrary finite family of finite outcome
events. No nonemptiness, pairwise-disjointness, positive-probability,
commutativity, invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_finite_family_intersection_upper_bound
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (ρ : FiniteGeneralDensityState ι)
    (F : Finset α) (E : α → Finset κ) :
    ∀ a ∈ F,
      (∑ k in (Finset.univ.filter (fun k => ∀ b ∈ F, k ∈ E b)),
        finiteGeneralMixedOutcomeProbability M k ρ) ≤
      ∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ := by
  classical
  intro a ha
  apply finiteGeneralMixedOutcomeProbability_mono M ρ _ (E a)
  intro k hk
  exact (Finset.mem_filter.mp hk).2 a ha


/-! UNVERIFIED: exact complement formula for a finite pairwise-disjoint
family of events; Muse validation pending. -/

/-- For a finite pairwise-disjoint family of outcome events, the
probability that none of the events occurs is exactly one minus the
sum of their probabilities. This strengthens the general finite-family
complement lower bound to equality when the events are pairwise
disjoint, by combining finite disjoint additivity with normalization.

**Assumptions:** finite coordinate, outcome, and event-index types;
a normalized finite general POVM with positive effects; a finite
density input; and pairwise-disjoint finite outcome events. No
nonzero-probability, commutativity, invertibility, or full-rank
assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_finite_disjoint_family_complement_eq_one_sub_sum
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b)) :
    (∑ k in (F.biUnion E)ᶜ, finiteGeneralMixedOutcomeProbability M k ρ) =
      1 - (∑ a in F, ∑ k in E a,
        finiteGeneralMixedOutcomeProbability M k ρ) := by
  rw [finiteGeneralMixedOutcomeProbability_compl]
  rw [finiteGeneralMixedOutcomeProbability_finite_disjoint_union
    (M := M) (F := F) (E := E) (ρ := ρ) hdisj]


/-- A finite pairwise-disjoint family of outcome events, together with
its residual complement event, reconstructs the nonselective
post-measurement output as the probability-weighted sum of all
conditional density states. The selected family need not cover the
outcome space: its omitted outcomes are retained as one final
conditional branch.

**Assumptions:** finite coordinate, outcome, and event-index types;
a normalized finite POVM with positive effects; a finite density
input; pairwise-disjoint finite outcome events; and strictly positive
probability for the selected union, every selected cell, and the
residual complement. No coverage, commutativity, invertibility, or
full-rank assumption is imposed. -/
theorem finiteGeneralEventConditionalDensity_finite_subpartition_reconstruct_nonselective
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hp : ∀ a ∈ F,
      0 < ∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ)
    (hpUnion : 0 < ∑ k in F.biUnion E,
      finiteGeneralMixedOutcomeProbability M k ρ)
    (hpComplement : 0 < ∑ k in (F.biUnion E)ᶜ,
      finiteGeneralMixedOutcomeProbability M k ρ) :
    (∑ a in F.attach,
      (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (E a.1) ρ
          (hp a.1 a.2)).matrix) +
      (∑ k in (F.biUnion E)ᶜ,
        finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (F.biUnion E)ᶜ ρ
          hpComplement).matrix =
      finiteGeneralNonselectiveMatrix M ρ := by
  classical
  have hcells :
      (∑ a in F.attach,
        (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (E a.1) ρ
            (hp a.1 a.2)).matrix) =
      ∑ a in F, finiteGeneralEventSelectiveMatrix M (E a) ρ := by
    calc
      (∑ a in F.attach,
        (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (E a.1) ρ
            (hp a.1 a.2)).matrix) =
        ∑ a in F.attach, finiteGeneralEventSelectiveMatrix M (E a.1) ρ := by
          apply Finset.sum_congr rfl
          intro a ha
          exact finiteGeneralEventConditionalDensity_scaled M (E a.1) ρ
            (hp a.1 a.2)
      _ = ∑ a in F, finiteGeneralEventSelectiveMatrix M (E a) ρ := by
          exact Finset.sum_attach F
            (fun a => finiteGeneralEventSelectiveMatrix M (E a) ρ)
  have hcomplete :=
    finiteGeneralSelectiveMatrix_finite_disjoint_subpartition_with_complement_arbitrary_matrix
      M F E ρ.matrix hdisj
  calc
    (∑ a in F.attach,
        (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
          (finiteGeneralEventConditionalDensity M (E a.1) ρ
            (hp a.1 a.2)).matrix) +
      (∑ k in (F.biUnion E)ᶜ,
        finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (F.biUnion E)ᶜ ρ
          hpComplement).matrix =
      (∑ a in F, finiteGeneralEventSelectiveMatrix M (E a) ρ) +
        finiteGeneralEventSelectiveMatrix M (F.biUnion E)ᶜ ρ := by
          rw [hcells, finiteGeneralEventConditionalDensity_scaled]
    _ = finiteGeneralNonselectiveMatrix M ρ := by
          simpa [finiteGeneralEventSelectiveMatrix,
            finiteGeneralNonselectiveMatrix, finiteGeneralSelectiveMatrix] using hcomplete


/-- A nonempty finite pairwise-disjoint subpartition, together with its
residual complement, reconstructs the nonselective post-measurement
output from the probability-weighted conditional states of every cell
and the residual branch. Unlike the general subpartition reconstruction
law, positivity of the selected union is derived from nonemptiness and
strict positivity of each cell probability, rather than assumed
separately.

**Assumptions:** finite coordinate, outcome, and event-index types;
a normalized finite POVM with positive effects; a finite density input;
a nonempty finite index set; pairwise-disjoint finite outcome events;
strictly positive probability for each selected cell and for the
residual complement. No separate selected-union positivity, coverage,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralEventConditionalDensity_finite_subpartition_reconstruct_nonselective_of_nonempty
    {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [DecidableEq α]
    (M : FiniteGeneralPOVM ι κ)
    (F : Finset α) (E : α → Finset κ)
    (ρ : FiniteGeneralDensityState ι)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (E a) (E b))
    (hF : F.Nonempty)
    (hp : ∀ a ∈ F,
      0 < ∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ)
    (hpComplement : 0 < ∑ k in (F.biUnion E)ᶜ,
      finiteGeneralMixedOutcomeProbability M k ρ) :
    (∑ a in F.attach,
      (∑ k in E a.1, finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (E a.1) ρ
          (hp a.1 a.2)).matrix) +
      (∑ k in (F.biUnion E)ᶜ,
        finiteGeneralMixedOutcomeProbability M k ρ : ℂ) •
        (finiteGeneralEventConditionalDensity M (F.biUnion E)ᶜ ρ
          hpComplement).matrix =
      finiteGeneralNonselectiveMatrix M ρ := by
  classical
  obtain ⟨a, ha⟩ := hF
  have hle :
      (∑ k in E a, finiteGeneralMixedOutcomeProbability M k ρ) ≤
        ∑ b in F, ∑ k in E b,
          finiteGeneralMixedOutcomeProbability M k ρ :=
    Finset.single_le_sum
      (fun b hb =>
        Finset.sum_nonneg
          (fun k hk => finiteGeneralMixedOutcomeProbability_nonneg M k ρ))
      ha
  have hsum :
      0 < ∑ b in F, ∑ k in E b,
        finiteGeneralMixedOutcomeProbability M k ρ :=
    lt_of_lt_of_le (hp a ha) hle
  have hpUnion :
      0 < ∑ k in F.biUnion E,
        finiteGeneralMixedOutcomeProbability M k ρ := by
    rw [Finset.sum_biUnion hdisj]
    exact hsum
  exact finiteGeneralEventConditionalDensity_finite_subpartition_reconstruct_nonselective
    M F E ρ hdisj hp hpUnion hpComplement


/-- The joint Born weight of six sequential finite-event measurements
is the real trace pairing of the input density matrix with the composed
six-stage Heisenberg-picture event effect. This is the six-stage
state-specific Born formula corresponding to the arbitrary-matrix
six-stage trace-duality theorem.

**Assumptions:** finite coordinate type and six finite outcome types;
six normalized finite general POVMs with positive effects; a finite
density input; and arbitrary finite event subsets at all six stages.
No positive-probability, disjointness, commutativity, invertibility, or
full-rank assumption is required. All finite-type instances are explicit. -/
theorem finiteGeneralMixedOutcomeProbability_six_stage_finite_event_effect_trace
    {ι κ lam mu nu xi om : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (ρ : FiniteGeneralDensityState ι) :
    (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X,
      (Matrix.trace
        ((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus L p) * ρ.matrix *
        ((((((finiteGeneralPOVMKraus M k *
          finiteGeneralPOVMKraus N l) *
            finiteGeneralPOVMKraus P m) *
              finiteGeneralPOVMKraus Q n) *
                finiteGeneralPOVMKraus R o) *
                  finiteGeneralPOVMKraus L p)ᴴ))).re) =
      (Matrix.trace
        (ρ.matrix *
          (∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X,
            ((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p)ᴴ *
            ((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p)))))).re := by
  have htrace :=
    finiteGeneralSelectiveMatrix_six_stage_finite_event_effect_trace_arbitrary_matrix
      M N P Q R L S T U V W X ρ.matrix
  have hreal := congrArg Complex.re htrace
  simpa [Matrix.trace_sum, Complex.re_sum] using hreal


/-- The joint Born weight of six sequential finite-event measurements
is nonnegative. Each ordered six-Kraus branch is a congruence of the
input density matrix, hence positive semidefinite; taking its trace and
summing over arbitrary finite event sets preserves nonnegativity.

**Assumptions:** finite coordinate type and six finite outcome types;
six normalized finite general POVMs with positive effects; a finite
density input; and arbitrary finite event subsets at all six stages.
No positive-probability, disjointness, commutativity, invertibility, or
full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_six_stage_finite_event_nonneg
    {ι κ lam mu nu xi om : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (ρ : FiniteGeneralDensityState ι) :
    0 ≤ ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V, ∑ o in W, ∑ p in X,
      (Matrix.trace
        ((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) * ρ.matrix *
          ((((((finiteGeneralPOVMKraus M k *
                finiteGeneralPOVMKraus N l) *
                  finiteGeneralPOVMKraus P m) *
                    finiteGeneralPOVMKraus Q n) *
                      finiteGeneralPOVMKraus R o) *
                        finiteGeneralPOVMKraus L p)ᴴ))).re := by
  classical
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro l hl
  apply Finset.sum_nonneg
  intro m hm
  apply Finset.sum_nonneg
  intro n hn
  apply Finset.sum_nonneg
  intro o ho
  apply Finset.sum_nonneg
  intro p hp
  let B :=
    (((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p)
  have hB : Matrix.PosSemidef (B * ρ.matrix * Bᴴ) :=
    ρ.positive.mul_mul_conjTranspose_same B
  simpa [B, Matrix.mul_assoc] using
    finiteGeneralTrace_re_nonneg (B * ρ.matrix * Bᴴ) hB



/-- The joint Born weight of seven sequential finite-event measurements
is nonnegative. Every ordered seven-Kraus branch is a congruence of
the positive-semidefinite input density matrix, so its trace is
nonnegative; iterated finite sums preserve the bound.

**Assumptions:** finite coordinate type and seven finite outcome types;
seven normalized finite general POVMs with positive effects; a finite
density input; and arbitrary finite event subsets at all seven stages.
No positive-event-probability, disjointness, commutativity,
invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeProbability_seven_stage_finite_event_nonneg
    {ι κ lam mu nu xi om pi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om) (Y : Finset pi)
    (ρ : FiniteGeneralDensityState ι) :
    0 ≤ ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
      ∑ o in W, ∑ p in X, ∑ q in Y,
        (Matrix.trace
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) * ρ.matrix *
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q)ᴴ))).re := by
  classical
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro l hl
  apply Finset.sum_nonneg
  intro m hm
  apply Finset.sum_nonneg
  intro n hn
  apply Finset.sum_nonneg
  intro o ho
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  let B :=
    ((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) *
            finiteGeneralPOVMKraus O q)
  have hB : Matrix.PosSemidef (B * ρ.matrix * Bᴴ) :=
    ρ.positive.mul_mul_conjTranspose_same B
  simpa [B, Matrix.mul_assoc] using
    finiteGeneralTrace_re_nonneg (B * ρ.matrix * Bᴴ) hB

/-- The seven-stage finite-event Born weight is nonnegative for every
positive-semidefinite input matrix, without requiring trace-one
normalization. This extends the density-state nonnegativity theorem to
the full positive cone: each seven-Kraus branch is a congruence of the
input matrix, and its trace is nonnegative.

**Assumptions:** finite coordinate type and seven finite outcome types;
seven normalized finite general POVMs with positive effects; arbitrary
finite event subsets at all seven stages; and an arbitrary complex
input matrix satisfying positive semidefiniteness. No trace
normalization, positive-event-probability, disjointness, commutativity,
invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeWeight_seven_stage_finite_event_nonneg_arbitrary_posSemidef
    {ι κ lam mu nu xi om pi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om) (Y : Finset pi)
    (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    0 ≤ ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
      ∑ o in W, ∑ p in X, ∑ q in Y,
        (Matrix.trace
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) * A *
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q)ᴴ))).re := by
  classical
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro l hl
  apply Finset.sum_nonneg
  intro m hm
  apply Finset.sum_nonneg
  intro n hn
  apply Finset.sum_nonneg
  intro o ho
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  let B :=
    ((((((finiteGeneralPOVMKraus M k * finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus P m) * finiteGeneralPOVMKraus Q n) *
          finiteGeneralPOVMKraus R o) * finiteGeneralPOVMKraus L p) *
            finiteGeneralPOVMKraus O q)
  have hB : Matrix.PosSemidef (B * A * Bᴴ) :=
    hA.mul_mul_conjTranspose_same B
  simpa [B, Matrix.mul_assoc] using
    finiteGeneralTrace_re_nonneg (B * A * Bᴴ) hB

/-- Enlarging only the final event in a seven-stage finite general-POVM
experiment cannot decrease the joint Born weight. The statement is
valid on the entire positive-semidefinite cone, not only for normalized
density states. The proof applies the preceding seven-stage
nonnegativity theorem to each fixed final outcome and then uses
monotonicity of finite sums over nested event sets.

**Assumptions:** finite coordinate type and seven finite outcome types;
seven normalized finite general POVMs with positive effects; arbitrary
finite events at the first six stages; two finite final events with
inclusion; and an arbitrary positive-semidefinite complex input matrix.
No trace-one normalization, positive-event-probability, commutativity,
invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeWeight_seven_stage_last_event_mono_arbitrary_posSemidef
    {ι κ lam mu nu xi om pi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (Y Z : Finset pi) (hYZ : Y ⊆ Z)
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A) :
    (∑ q in Y, ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
      ∑ o in W, ∑ p in X,
        (Matrix.trace
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) * A *
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q)ᴴ))).re) ≤
    ∑ q in Z, ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
      ∑ o in W, ∑ p in X,
        (Matrix.trace
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) * A *
          (((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q)ᴴ))).re := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg hYZ
  intro q hqY hqZ
  have hq :=
    finiteGeneralMixedOutcomeWeight_seven_stage_finite_event_nonneg_arbitrary_posSemidef
      M N P Q R L O S T U V W X {q} A hA
  simpa using hq



/-- The seven-stage joint selective Born weight splits exactly into
the contribution of a contained final event and the contribution of
the newly added final outcomes. This is an exact finite-event
increment law for a sequential instrument, stronger than monotonicity.

**Assumptions:** finite coordinate type and seven finite outcome types;
seven normalized finite general POVMs with positive effects; arbitrary
finite events at the first six stages; nested final events
`Y ⊆ Z`; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace-one normalization, positive-event-probability,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralMixedOutcomeWeight_seven_stage_sdiff_additivity_arbitrary_matrix
    {ι κ lam mu nu xi om pi : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (Y Z : Finset pi) (hYZ : Y ⊆ Z)
    (A : Matrix ι ι ℂ) :
    let branchWeight : pi → ℝ := fun q =>
      ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
        ∑ o in W, ∑ p in X,
          (Matrix.trace
            (((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q) * A *
            (((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q)ᴴ))).re
    (∑ q in Z, branchWeight q) =
      (∑ q in Y, branchWeight q) +
        (∑ q in Z \ Y, branchWeight q) := by
  intro branchWeight
  classical
  have hdisj : Disjoint Y (Z \ Y) := by
    apply Finset.disjoint_left.mpr
    intro q hqY hqDiff
    exact (Finset.mem_sdiff.mp hqDiff).2 hqY
  have hunion : Y ∪ (Z \ Y) = Z :=
    Finset.union_sdiff_of_subset hYZ
  have hsum := Finset.sum_union (f := branchWeight) hdisj
  rw [hunion] at hsum
  exact hsum


/-- The eight-stage joint selective Born weight is nonnegative for
arbitrary finite event subsets whenever the input matrix is positive
semidefinite. Each ordered eight-Kraus branch is a congruence of the
input matrix, so its trace is nonnegative; iterated finite sums preserve
the bound.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite general POVMs with positive effects; arbitrary
finite event subsets at all eight stages; and an arbitrary complex
input matrix `A` satisfying `Matrix.PosSemidef A`. No trace-one
normalization, positive-event-probability, disjointness, commutativity,
invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeWeight_eight_stage_finite_event_nonneg_arbitrary_posSemidef
    {ι κ lam mu nu xi om pi rho : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (Y : Finset pi) (Z : Finset rho)
    (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    0 ≤ ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
      ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z,
        (Matrix.trace
          ((((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) *
                        finiteGeneralPOVMKraus B r) * A *
          ((((((((finiteGeneralPOVMKraus M k *
            finiteGeneralPOVMKraus N l) *
              finiteGeneralPOVMKraus P m) *
                finiteGeneralPOVMKraus Q n) *
                  finiteGeneralPOVMKraus R o) *
                    finiteGeneralPOVMKraus L p) *
                      finiteGeneralPOVMKraus O q) *
                        finiteGeneralPOVMKraus B r)ᴴ))).re := by
  classical
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro l hl
  apply Finset.sum_nonneg
  intro m hm
  apply Finset.sum_nonneg
  intro n hn
  apply Finset.sum_nonneg
  intro o ho
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  apply Finset.sum_nonneg
  intro r hr
  let C :=
    (((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
              finiteGeneralPOVMKraus L p) *
                finiteGeneralPOVMKraus O q) *
                  finiteGeneralPOVMKraus B r)
  have hC : Matrix.PosSemidef (C * A * Cᴴ) :=
    hA.mul_mul_conjTranspose_same C
  simpa [C, Matrix.mul_assoc] using
    finiteGeneralTrace_re_nonneg (C * A * Cᴴ) hC


/-- For eight sequential finite general-POVM measurements, enlarging the
eighth-stage event from `Z` to `H` cannot decrease the joint Born
weight. The result holds for every positive-semidefinite input matrix,
including unnormalized inputs, and follows by summing the nonnegative
contributions of the newly included outcomes.

**Assumptions:** finite coordinate type and eight finite outcome types;
eight normalized finite general POVMs with positive effects; arbitrary
finite events at the first seven stages; nested final events
`Z ⊆ H`; and an arbitrary complex input matrix satisfying
`Matrix.PosSemidef A`. No trace-one normalization, positive-event-
probability, commutativity, invertibility, or full-rank assumption is
required. -/
theorem finiteGeneralMixedOutcomeWeight_eight_stage_last_event_mono_arbitrary_posSemidef
    {ι κ lam mu nu xi om pi rho : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (S : Finset κ) (T : Finset lam)
    (U : Finset mu) (V : Finset nu)
    (W : Finset xi) (X : Finset om)
    (Y : Finset pi) (Z H : Finset rho) (hZH : Z ⊆ H)
    (A : Matrix ι ι ℂ)
    (hA : Matrix.PosSemidef A) :
    let branchWeight : rho → ℝ := fun r =>
      ∑ k in S, ∑ l in T, ∑ m in U, ∑ n in V,
        ∑ o in W, ∑ p in X, ∑ q in Y,
          (Matrix.trace
            ((((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q) *
                          finiteGeneralPOVMKraus B r) * A *
            ((((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q) *
                          finiteGeneralPOVMKraus B r)ᴴ))).re
    (∑ r in Z, branchWeight r) ≤
      ∑ r in H, branchWeight r := by
  intro branchWeight
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg hZH
  intro r hrZ hrH
  have hr :=
    finiteGeneralMixedOutcomeWeight_eight_stage_finite_event_nonneg_arbitrary_posSemidef
      M N P Q R L O B S T U V W X Y {r} A hA
  simpa [branchWeight] using hr


/-- For nine sequential finite general-POVM measurements, enlarging
the ninth-stage event from `U` to `V` decomposes the joint Born
weight exactly into the contribution from `U` and that from
`V \ U`. The identity holds for arbitrary complex input matrices,
without positivity or normalization assumptions.

**Assumptions:** finite coordinate type and nine finite outcome types;
nine normalized finite general POVMs with positive effects; arbitrary
finite events at the first eight stages; nested final events
`U ⊆ V`; and an arbitrary complex input matrix. No positivity,
Hermiticity, trace-one normalization, positive-event-probability,
commutativity, invertibility, or full-rank assumption is imposed. -/
theorem finiteGeneralMixedOutcomeWeight_nine_stage_sdiff_additivity_arbitrary_matrix
    {ι κ lam mu nu xi om pi rho sigma : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (S : Finset κ) (T : Finset lam)
    (U₁ : Finset mu) (V₁ : Finset nu)
    (W : Finset xi) (X : Finset om)
    (Y : Finset pi) (Z : Finset rho)
    (U V : Finset sigma) (hUV : U ⊆ V)
    (A : Matrix ι ι ℂ) :
    let branchWeight : sigma → ℝ := fun t =>
      ∑ k in S, ∑ l in T, ∑ m in U₁, ∑ n in V₁,
        ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z,
          (Matrix.trace
            (((((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q) *
                          finiteGeneralPOVMKraus B r) *
                            finiteGeneralPOVMKraus C t) * A *
            (((((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q) *
                          finiteGeneralPOVMKraus B r) *
                            finiteGeneralPOVMKraus C t)ᴴ))).re
    (∑ t in V, branchWeight t) =
      (∑ t in U, branchWeight t) +
        (∑ t in V \ U, branchWeight t) := by
  intro branchWeight
  classical
  have hdisj : Disjoint U (V \ U) := by
    apply Finset.disjoint_left.mpr
    intro t htU htDiff
    exact (Finset.mem_sdiff.mp htDiff).2 htU
  have hunion : U ∪ (V \ U) = V :=
    Finset.union_sdiff_of_subset hUV
  have hsum := Finset.sum_union (f := branchWeight) hdisj
  rw [hunion] at hsum
  exact hsum


/-- Enlarging the ninth-stage event in a nine-stage finite general-POVM
experiment cannot decrease its joint Born weight on the positive
semidefinite cone. Each fixed nine-outcome branch is a congruence of
the input matrix; summing these nonnegative branch weights proves
monotonicity for arbitrary nested final events.

**Assumptions:** finite coordinate and nine finite outcome types;
nine normalized finite general POVMs with positive effects; arbitrary
finite events at the first eight stages; nested ninth-stage events
U ⊆ V; and an arbitrary positive-semidefinite complex input matrix.
No trace-one normalization, positive-event-probability, commutativity,
invertibility, or full-rank assumption is required. -/
theorem finiteGeneralMixedOutcomeWeight_nine_stage_last_event_mono_arbitrary_posSemidef
    {ι κ lam mu nu xi om pi rho sigma : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam]
    [Fintype mu] [DecidableEq mu]
    [Fintype nu] [DecidableEq nu]
    [Fintype xi] [DecidableEq xi]
    [Fintype om] [DecidableEq om]
    [Fintype pi] [DecidableEq pi]
    [Fintype rho] [DecidableEq rho]
    [Fintype sigma] [DecidableEq sigma]
    (M : FiniteGeneralPOVM ι κ)
    (N : FiniteGeneralPOVM ι lam)
    (P : FiniteGeneralPOVM ι mu)
    (Q : FiniteGeneralPOVM ι nu)
    (R : FiniteGeneralPOVM ι xi)
    (L : FiniteGeneralPOVM ι om)
    (O : FiniteGeneralPOVM ι pi)
    (B : FiniteGeneralPOVM ι rho)
    (C : FiniteGeneralPOVM ι sigma)
    (S : Finset κ) (T : Finset lam)
    (U₁ : Finset mu) (V₁ : Finset nu)
    (W : Finset xi) (X : Finset om)
    (Y : Finset pi) (Z : Finset rho)
    (U V : Finset sigma) (hUV : U ⊆ V)
    (A : Matrix ι ι ℂ) (hA : Matrix.PosSemidef A) :
    let branchWeight : sigma → ℝ := fun t =>
      ∑ k in S, ∑ l in T, ∑ m in U₁, ∑ n in V₁,
        ∑ o in W, ∑ p in X, ∑ q in Y, ∑ r in Z,
          (Matrix.trace
            (((((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q) *
                          finiteGeneralPOVMKraus B r) *
                            finiteGeneralPOVMKraus C t) * A *
            (((((((((finiteGeneralPOVMKraus M k *
              finiteGeneralPOVMKraus N l) *
                finiteGeneralPOVMKraus P m) *
                  finiteGeneralPOVMKraus Q n) *
                    finiteGeneralPOVMKraus R o) *
                      finiteGeneralPOVMKraus L p) *
                        finiteGeneralPOVMKraus O q) *
                          finiteGeneralPOVMKraus B r) *
                            finiteGeneralPOVMKraus C t)ᴴ))).re
    (∑ t in U, branchWeight t) ≤
      ∑ t in V, branchWeight t := by
  intro branchWeight
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg hUV
  intro t htU htV
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro l hl
  apply Finset.sum_nonneg
  intro m hm
  apply Finset.sum_nonneg
  intro n hn
  apply Finset.sum_nonneg
  intro o ho
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  apply Finset.sum_nonneg
  intro r hr
  let D :=
    ((((((((finiteGeneralPOVMKraus M k *
      finiteGeneralPOVMKraus N l) *
        finiteGeneralPOVMKraus P m) *
          finiteGeneralPOVMKraus Q n) *
            finiteGeneralPOVMKraus R o) *
              finiteGeneralPOVMKraus L p) *
                finiteGeneralPOVMKraus O q) *
                  finiteGeneralPOVMKraus B r) *
                    finiteGeneralPOVMKraus C t)
  have hD : Matrix.PosSemidef (D * A * Dᴴ) :=
    hA.mul_mul_conjTranspose_same D
  simpa [D, Matrix.mul_assoc, branchWeight] using
    finiteGeneralTrace_re_nonneg (D * A * Dᴴ) hD

end CRPCRD
