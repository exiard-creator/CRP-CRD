import Mathlib
import CRPCRD.FiniteDiagonalPOVM
import CRPCRD.FiniteDimensionalIsometryExtension

/-!
# General finite-dimensional quantum effects, POVMs, and instruments

Source correspondence: Section 8.4, Theorem 8.17, Corollary 8.18,
Theorem 8.19, and Proposition 8.20 of "Complementary Relational
Dynamics and Three-Dimensional Closure".

This module starts from explicitly supplied finite-dimensional
Hermitian effects and normalized positive effect families. It proves
their pure-vector quadratic readout bounds and finite outcome
normalization, constructs the square-root Kraus amplitudes, and proves
the total direct-sum norm identity and pointer-sector probability
identity. It also defines the normalized selective update for the
single-Kraus square-root (Lüders) choice when the outcome probability
is positive.

Important source boundary:
- This module itself takes Hermitian effects as input; its effect
  matrix is not reconstructed here. The finite-dimensional derivation
  from an affine density-domain readout is provided separately in
  FiniteDensityAffineReadoutEffect.lean. Its input structure consists
  of the binary affine law (53) on finite density-state mixtures and
  the probability bounds [0, 1]; the complex-linear extension and
  star-compatible readout are constructed, not assumed. This is a
  finite-dimensional result only, with no continuity or
  infinite-dimensional claim.
- Corollary 8.18 is treated here for a finite normalized matrix POVM
  and pure-vector readouts; this module does not derive the POVM
  representation from a family of affine density-domain readouts.
- Theorem 8.19 is represented by a function-valued direct-sum
  amplitude map, its total norm preservation, and the pointer-sector
  quadratic identity. A bundled Hilbert-space isometry and the full
  operator compression identity V†ΠₖV = Eₖ are not proved in this
  module.
- Proposition 8.20 allows an arbitrary finite family Mₖα and mixed
  density operators. This module treats only the one-square-root-
  Kraus-per-outcome pure-vector update. It does not establish the
  general mixed-state instrument theorem or its unitary extension.

The scalar readout is not interpreted as a complete measurement of
the state or its coherences. The diagonal two-level model is embedded
as a special case, with basis-state readouts checked explicitly.
All spaces and outcome sets are finite-dimensional. No
infinite-dimensional, trace-class, or measure-theoretic extension is
claimed. The code has not been verified by a Lean build.
-/ 

namespace CRPCRD

open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A general finite-dimensional Hermitian effect: both E and I-E
are positive semidefinite. -/
structure FiniteHermitianEffect (ι : Type*) [Fintype ι] [DecidableEq ι] where
  toMatrix : Matrix ι ι ℂ
  positive : Matrix.PosSemidef toMatrix
  complement_positive : Matrix.PosSemidef (1 - toMatrix)

/-- The pure-vector quadratic readout of a finite Hermitian effect. -/
def finiteHermitianEffectReadout
    (E : FiniteHermitianEffect ι) (ψ : ι → ℂ) : ℝ :=
  Complex.re (dotProduct (star ψ) (E.toMatrix *ᵥ ψ))

/-- The effect readout is nonnegative. -/
theorem finiteHermitianEffectReadout_nonneg
    (E : FiniteHermitianEffect ι) (ψ : ι → ℂ) :
    0 ≤ finiteHermitianEffectReadout E ψ :=
  E.positive.re_dotProduct_nonneg ψ


/-- An effect readout is bounded above by the input squared norm.
Together with nonnegativity, this gives the finite pure-state
probability interval for normalized input vectors. -/
theorem finiteHermitianEffectReadout_le_normSq
    (E : FiniteHermitianEffect ι) (ψ : ι → ℂ) :
    finiteHermitianEffectReadout E ψ ≤
      Complex.re (dotProduct (star ψ) ψ) := by
  have hcomp := E.complement_positive.re_dotProduct_nonneg ψ
  have hsplit :
      dotProduct (star ψ) ((1 - E.toMatrix) *ᵥ ψ) =
        dotProduct (star ψ) ψ -
          dotProduct (star ψ) (E.toMatrix *ᵥ ψ) := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  rw [hsplit] at hcomp
  unfold finiteHermitianEffectReadout
  exact sub_nonneg.mp (by simpa using hcomp)

/-- A finite POVM is a finite family of positive effects summing to I.
The upper-bound property of each effect is inherited from positivity
of the other outcomes. -/
structure FiniteGeneralPOVM (ι : Type*) [Fintype ι] [DecidableEq ι]
    (κ : Type*) [Fintype κ] [DecidableEq κ] where
  effects : κ → Matrix ι ι ℂ
  effects_positive : ∀ k, Matrix.PosSemidef (effects k)
  normalized : ∑ k, effects k = 1


/-- Every outcome effect in a finite normalized positive family is
a contraction: its complement is the sum of the other positive
outcomes. -/
theorem finiteGeneralPOVM_effect_complement_positive
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (k : κ) :
    Matrix.PosSemidef (1 - M.effects k) := by
  have hsumPos : ∀ s : Finset κ,
      Matrix.PosSemidef (∑ j in s, M.effects j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
        exact Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (M.effects_positive a).add ih
  have hsum :
      (∑ j in (Finset.univ.erase k), M.effects j) +
        M.effects k = 1 := by
    calc
      (∑ j in (Finset.univ.erase k), M.effects j) + M.effects k =
          ∑ j in (Finset.univ : Finset κ), M.effects j :=
        Finset.sum_erase_add _ _ (Finset.mem_univ k)
      _ = 1 := M.normalized
  have hEq :
      (∑ j in (Finset.univ.erase k), M.effects j) =
        1 - M.effects k :=
    (eq_sub_iff_add_eq).2 (by simpa [add_comm] using hsum)
  rw [← hEq]
  exact hsumPos (Finset.univ.erase k)

/-- Package one normalized POVM outcome as a Hermitian effect with
positive complement. -/
def finiteGeneralPOVM_effect
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (k : κ) :
    FiniteHermitianEffect ι where
  toMatrix := M.effects k
  positive := M.effects_positive k
  complement_positive := finiteGeneralPOVM_effect_complement_positive M k

/-- A POVM outcome probability for a finite pure input vector. -/
def finiteGeneralPOVMReadout
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (k : κ) (ψ : ι → ℂ) : ℝ :=
  Complex.re (dotProduct (star ψ) (M.effects k *ᵥ ψ))

/-- Every finite POVM outcome has a nonnegative pure-vector readout. -/
theorem finiteGeneralPOVMReadout_nonneg
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (k : κ) (ψ : ι → ℂ) :
    0 ≤ finiteGeneralPOVMReadout M k ψ :=
  (finiteGeneralPOVM_effect M k).positive.re_dotProduct_nonneg ψ

/-- Every finite POVM outcome readout is bounded by the input
squared norm. -/
theorem finiteGeneralPOVMReadout_le_normSq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (k : κ) (ψ : ι → ℂ) :
    finiteGeneralPOVMReadout M k ψ ≤
      Complex.re (dotProduct (star ψ) ψ) :=
  finiteHermitianEffectReadout_le_normSq
    (finiteGeneralPOVM_effect M k) ψ

/-- The finite POVM readouts sum to the squared norm of the input.
For a normalized pure state this is probability normalization. -/
theorem finiteGeneralPOVMReadout_sum
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (ψ : ι → ℂ) :
    ∑ k, finiteGeneralPOVMReadout M k ψ =
      Complex.re (dotProduct (star ψ) ψ) := by
  unfold finiteGeneralPOVMReadout
  rw [← Complex.re_sum]
  have hdot (u : ι → ℂ) (v : κ → (ι → ℂ)) :
      dotProduct u (∑ k, v k) = ∑ k, dotProduct u (v k) := by
    classical
    simp only [dotProduct, Finset.sum_apply]
    calc
      (∑ i : ι, u i * (∑ k : κ, v k i)) =
          ∑ i : ι, ∑ k : κ, u i * v k i := by
            apply Fintype.sum_congr
            intro i
            rw [Finset.mul_sum]
      _ = ∑ k : κ, ∑ i : ι, u i * v k i := by
            rw [Finset.sum_comm]
  have hsum :
      (∑ k, M.effects k) *ᵥ ψ = ∑ k, M.effects k *ᵥ ψ := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply]
    change
      (∑ x : ι, (∑ k : κ, M.effects k i x) * ψ x) =
        ∑ k : κ, ∑ x : ι, M.effects k i x * ψ x
    calc
      (∑ x : ι, (∑ k : κ, M.effects k i x) * ψ x) =
          ∑ x : ι, ∑ k : κ, M.effects k i x * ψ x := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.sum_mul]
      _ = ∑ k : κ, ∑ x : ι, M.effects k i x * ψ x := by
            rw [Finset.sum_comm]
  rw [← hdot (star ψ) (fun k => M.effects k *ᵥ ψ)]
  rw [← hsum]
  rw [M.normalized]
  simp [dotProduct]

/-- The square-root Kraus operator associated with an effect. -/
def finiteGeneralKraus
    (E : FiniteHermitianEffect ι) : Matrix ι ι ℂ :=
  E.positive.sqrt

/-- The square-root Kraus operator is self-adjoint. -/
theorem finiteGeneralKraus_hermitian
    (E : FiniteHermitianEffect ι) :
    (finiteGeneralKraus E).IsHermitian :=
  E.positive.posSemidef_sqrt.isHermitian

/-- The Kraus square is the original effect. -/
theorem finiteGeneralKraus_square
    (E : FiniteHermitianEffect ι) :
    finiteGeneralKraus E * finiteGeneralKraus E = E.toMatrix :=
  E.positive.sqrt_mul_self

/-- The square-root Kraus family of a finite POVM. -/
def finiteGeneralPOVMKraus
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (k : κ) :
    Matrix ι ι ℂ :=
  (M.effects_positive k).sqrt



/-- Completeness relation for the square-root Kraus operators:
the sum of K_k† K_k is the identity. -/
theorem finiteGeneralPOVMKraus_completeness
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) :
    ∑ k, (finiteGeneralPOVMKraus M k)ᴴ *
      finiteGeneralPOVMKraus M k = 1 := by
  calc
    (∑ k, (finiteGeneralPOVMKraus M k)ᴴ *
        finiteGeneralPOVMKraus M k) =
      ∑ k, M.effects k := by
        apply Finset.sum_congr rfl
        intro k hk
        change (M.effects_positive k).sqrtᴴ *
          (M.effects_positive k).sqrt = M.effects k
        rw [(M.effects_positive k).posSemidef_sqrt.isHermitian.eq,
          (M.effects_positive k).sqrt_mul_self]
    _ = 1 := M.normalized

/-- The pointer projection onto outcome sector k in the
outcome-labelled finite direct sum. -/
def finiteGeneralPointerProjection
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) (Φ : κ → (ι → ℂ)) : κ → (ι → ℂ) :=
  fun j => if j = k then Φ j else 0

/-- Each outcome pointer projection is idempotent. -/
theorem finiteGeneralPointerProjection_idempotent
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) (Φ : κ → (ι → ℂ)) :
    finiteGeneralPointerProjection k
      (finiteGeneralPointerProjection k Φ) =
        finiteGeneralPointerProjection k Φ := by
  funext j
  by_cases h : j = k <;> simp [finiteGeneralPointerProjection, h]


/-- Distinct outcome pointer sectors are orthogonal: selecting l
and then k gives zero whenever k ≠ l. -/
theorem finiteGeneralPointerProjection_orthogonal
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k l : κ) (hkl : k ≠ l) (Φ : κ → (ι → ℂ)) :
    finiteGeneralPointerProjection k
      (finiteGeneralPointerProjection l Φ) = 0 := by
  funext j
  by_cases hjl : j = l
  · subst j
    simp [finiteGeneralPointerProjection, hkl.symm]
  · simp [finiteGeneralPointerProjection, hjl]

/-- The finite Naimark lift into the outcome-labelled direct sum.
The components are the Kraus amplitudes K_k ψ. -/
def finiteGeneralNaimarkLift
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (ψ : ι → ℂ) :
    κ → (ι → ℂ) :=
  fun k => finiteGeneralPOVMKraus M k *ᵥ ψ

/-- The norm-square in one pointer sector is its POVM probability. -/
theorem finiteGeneralNaimark_sector_normSq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (ψ : ι → ℂ) (k : κ) :
    Complex.re (dotProduct
      (star (finiteGeneralNaimarkLift M ψ k))
      (finiteGeneralNaimarkLift M ψ k)) =
      finiteGeneralPOVMReadout M k ψ := by
  unfold finiteGeneralNaimarkLift finiteGeneralPOVMKraus
    finiteGeneralPOVMReadout
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  rw [(M.effects_positive k).posSemidef_sqrt.isHermitian.eq,
    (M.effects_positive k).sqrt_mul_self]

/-- The Naimark lift preserves total squared norm, and hence is an
isometry on the finite direct sum of outcome sectors. -/
theorem finiteGeneralNaimarkLift_normSq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (ψ : ι → ℂ) :
    ∑ k, Complex.re (dotProduct
      (star (finiteGeneralNaimarkLift M ψ k))
      (finiteGeneralNaimarkLift M ψ k)) =
      Complex.re (dotProduct (star ψ) ψ) := by
  calc
    (∑ k, Complex.re (dotProduct
        (star (finiteGeneralNaimarkLift M ψ k))
        (finiteGeneralNaimarkLift M ψ k))) =
      ∑ k, finiteGeneralPOVMReadout M k ψ := by
        apply Finset.sum_congr rfl
        intro k hk
        exact finiteGeneralNaimark_sector_normSq M ψ k
    _ = Complex.re (dotProduct (star ψ) ψ) :=
      finiteGeneralPOVMReadout_sum M ψ

/-- The normalized selective pure-state update, defined only for a
strictly positive outcome probability. The probability remains a
separate scalar readout; the state update is the normalized Kraus
amplitude. -/
def finiteGeneralConditionalState
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (k : κ) (ψ : ι → ℂ)
    (hp : 0 < finiteGeneralPOVMReadout M k ψ) : ι → ℂ :=
  (1 / Real.sqrt (finiteGeneralPOVMReadout M k ψ) : ℂ) •
    finiteGeneralNaimarkLift M ψ k

/-- The conditional state has unit squared norm whenever its outcome
probability is positive. -/
theorem finiteGeneralConditionalState_normSq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (k : κ) (ψ : ι → ℂ)
    (hp : 0 < finiteGeneralPOVMReadout M k ψ) :
    Complex.re (dotProduct
      (star (finiteGeneralConditionalState M k ψ hp))
      (finiteGeneralConditionalState M k ψ hp)) = 1 := by
  let p := finiteGeneralPOVMReadout M k ψ
  let c : ℂ := (1 / Real.sqrt p : ℂ)
  have hsqrt : Real.sqrt p ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hp)
  have hc : star c * c = (((Real.sqrt p)⁻¹ ^ 2 : ℝ) : ℂ) := by
    simp [c, Complex.star_def, div_eq_mul_inv]
    ring
  have hsector := finiteGeneralNaimark_sector_normSq M ψ k
  unfold finiteGeneralConditionalState
  rw [star_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul, mul_assoc]
  rw [← mul_assoc, mul_comm c (star c), hc,
    Complex.re_ofReal_mul, hsector]
  have hsquare : Real.sqrt p ^ 2 = p :=
    Real.sq_sqrt (le_of_lt hp)
  field_simp [hsqrt]
  nlinarith [hsquare]



/-! ## Compatibility with the existing two-level diagonal effect -/

/-- The existing two-level diagonal effect embedded as a diagonal
matrix effect on ℂ². This is a specialization, not a modification of
the original FiniteDiagonalEffect2 API. -/
def finiteDiagonalEffect2_asGeneral
    (E : FiniteDiagonalEffect2) :
    FiniteHermitianEffect (Fin 2) where
  toMatrix := Matrix.diagonal (fun i =>
    (if i = 0 then E.e0 else E.e1 : ℝ) )
  positive := by
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : i = 0
    · simpa [hi] using (show (0 : ℂ) ≤ (E.e0 : ℂ) by exact_mod_cast E.e0_nonneg)
    · simpa [hi] using (show (0 : ℂ) ≤ (E.e1 : ℂ) by exact_mod_cast E.e1_nonneg)
  complement_positive := by
    have hdiag :
        1 - Matrix.diagonal (fun i : Fin 2 =>
          ((if i = 0 then E.e0 else E.e1 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin 2 =>
          ((if i = 0 then 1 - E.e0 else 1 - E.e1 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        fin_cases i <;> simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    rw [hdiag]
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · change (0 : ℂ) ≤ ((1 - E.e0 : ℝ) : ℂ)
      exact_mod_cast (sub_nonneg.mpr E.e0_le_one)
    · change (0 : ℂ) ≤ ((1 - E.e1 : ℝ) : ℂ)
      exact_mod_cast (sub_nonneg.mpr E.e1_le_one)

/-- The general matrix effect reproduces the first diagonal-effect
eigenvalue on the first computational basis vector. -/
theorem finiteDiagonalEffect2_asGeneral_basis0
    (E : FiniteDiagonalEffect2) :
    finiteHermitianEffectReadout (finiteDiagonalEffect2_asGeneral E)
      (Pi.single 0 1) = E.e0 := by
  simp [finiteHermitianEffectReadout, finiteDiagonalEffect2_asGeneral,
    Matrix.mulVec_diagonal, Matrix.dotProduct]

/-- The general matrix effect reproduces the second diagonal-effect
eigenvalue on the second computational basis vector. -/
theorem finiteDiagonalEffect2_asGeneral_basis1
    (E : FiniteDiagonalEffect2) :
    finiteHermitianEffectReadout (finiteDiagonalEffect2_asGeneral E)
      (Pi.single 1 1) = E.e1 := by
  simp [finiteHermitianEffectReadout, finiteDiagonalEffect2_asGeneral,
    Matrix.mulVec_diagonal, Matrix.dotProduct]


/-- The effect associated with an arbitrary event (a subset of
outcomes) is the sum of the effects in that event. -/
def finiteGeneralPOVMEventEffect
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) :
    Matrix ι ι ℂ :=
  ∑ k ∈ S, M.effects k

/-- Coarse-graining any finite event preserves positivity of its
effect. No commutativity or rank assumption on the individual effects
is required. -/
theorem finiteGeneralPOVM_eventEffect_positive
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) :
    Matrix.PosSemidef (finiteGeneralPOVMEventEffect M S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [finiteGeneralPOVMEventEffect]
      exact Matrix.PosSemidef.zero
  | @insert a S ha ih =>
      simpa [finiteGeneralPOVMEventEffect, Finset.sum_insert, ha] using
        (M.effects_positive a).add ih

/-- The probability assigned to a coarse-grained event is the sum
of its outcome probabilities. -/
def finiteGeneralPOVMEventReadout
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) (ψ : ι → ℂ) : ℝ :=
  ∑ k ∈ S, finiteGeneralPOVMReadout M k ψ

/-- Every coarse-grained event has nonnegative probability. -/
theorem finiteGeneralPOVM_eventReadout_nonneg
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) (ψ : ι → ℂ) :
    0 ≤ finiteGeneralPOVMEventReadout M S ψ := by
  classical
  unfold finiteGeneralPOVMEventReadout
  apply Finset.sum_nonneg
  intro k hk
  exact finiteGeneralPOVMReadout_nonneg M k ψ


/-- A coarse-grained event probability is bounded by the total
input squared norm. In particular, normalized pure inputs assign
probability at most one to every event, not only to individual
outcomes. -/
theorem finiteGeneralPOVM_eventReadout_le_normSq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) (ψ : ι → ℂ) :
    finiteGeneralPOVMEventReadout M S ψ ≤
      Complex.re (dotProduct (star ψ) ψ) := by
  classical
  unfold finiteGeneralPOVMEventReadout
  calc
    (∑ k ∈ S, finiteGeneralPOVMReadout M k ψ) ≤
        ∑ k ∈ (Finset.univ : Finset κ),
          finiteGeneralPOVMReadout M k ψ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ S
      · intro k hk hnot
        exact finiteGeneralPOVMReadout_nonneg M k ψ
    _ = Complex.re (dotProduct (star ψ) ψ) :=
      finiteGeneralPOVMReadout_sum M ψ


/-- The probabilities of a finite event and its complement sum to
the squared norm of the input. For normalized pure inputs this is
exactly one. This holds for arbitrary, possibly noncommuting POVM
effects and arbitrary finite outcome events. -/
theorem finiteGeneralPOVM_eventReadout_compl
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) (ψ : ι → ℂ) :
    finiteGeneralPOVMEventReadout M S ψ +
      finiteGeneralPOVMEventReadout M Sᶜ ψ =
        Complex.re (dotProduct (star ψ) ψ) := by
  classical
  have hdisj : Disjoint S Sᶜ := by
    simp [Finset.disjoint_left]
  have hunion : S ∪ Sᶜ = (Finset.univ : Finset κ) := by
    ext k
    simp
  have htotal :
      finiteGeneralPOVMEventReadout M S ψ +
        finiteGeneralPOVMEventReadout M Sᶜ ψ =
          finiteGeneralPOVMEventReadout M (S ∪ Sᶜ) ψ := by
    unfold finiteGeneralPOVMEventReadout
    exact (Finset.sum_union hdisj).symm
  calc
    finiteGeneralPOVMEventReadout M S ψ +
        finiteGeneralPOVMEventReadout M Sᶜ ψ =
          finiteGeneralPOVMEventReadout M (S ∪ Sᶜ) ψ := htotal
    _ = finiteGeneralPOVMEventReadout M Finset.univ ψ := by
      rw [hunion]
    _ = Complex.re (dotProduct (star ψ) ψ) := by
      unfold finiteGeneralPOVMEventReadout
      exact finiteGeneralPOVMReadout_sum M ψ


/-- The complement of a coarse-grained event effect is positive
semidefinite. Thus every finite event defines a genuine effect
operator between zero and the identity, even for noncommuting POVMs. -/
theorem finiteGeneralPOVM_eventEffect_complement_positive
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) :
    Matrix.PosSemidef (1 - finiteGeneralPOVMEventEffect M S) := by
  classical
  have hdisj : Disjoint S Sᶜ := by
    simp [Finset.disjoint_left]
  have hunion : S ∪ Sᶜ = (Finset.univ : Finset κ) := by
    ext k
    simp
  have hsum :
      finiteGeneralPOVMEventEffect M S +
        finiteGeneralPOVMEventEffect M Sᶜ = 1 := by
    calc
      finiteGeneralPOVMEventEffect M S +
          finiteGeneralPOVMEventEffect M Sᶜ =
          finiteGeneralPOVMEventEffect M (S ∪ Sᶜ) := by
            unfold finiteGeneralPOVMEventEffect
            exact (Finset.sum_union hdisj).symm
      _ = finiteGeneralPOVMEventEffect M Finset.univ := by
        rw [hunion]
      _ = 1 := by
        unfold finiteGeneralPOVMEventEffect
        simpa using M.normalized
  have hEq :
      finiteGeneralPOVMEventEffect M Sᶜ =
        1 - finiteGeneralPOVMEventEffect M S :=
    (eq_sub_iff_add_eq).2 (by simpa [add_comm] using hsum)
  rw [← hEq]
  exact finiteGeneralPOVM_eventEffect_positive M Sᶜ


/-- Package an arbitrary coarse-grained POVM event as a single
finite Hermitian effect. Both positivity and positivity of the
complement are inherited from the event and its complementary event. -/
def finiteGeneralPOVMEventEffectAsEffect
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) :
    FiniteHermitianEffect ι where
  toMatrix := finiteGeneralPOVMEventEffect M S
  positive := finiteGeneralPOVM_eventEffect_positive M S
  complement_positive :=
    finiteGeneralPOVM_eventEffect_complement_positive M S

/-- The quadratic readout of the event effect is exactly the sum
of the original POVM outcome probabilities in that event. -/
theorem finiteGeneralPOVMEventReadout_eq_effectReadout
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) (ψ : ι → ℂ) :
    finiteHermitianEffectReadout
        (finiteGeneralPOVMEventEffectAsEffect M S) ψ =
      finiteGeneralPOVMEventReadout M S ψ := by
  classical
  have hvec :
      finiteGeneralPOVMEventEffect M S *ᵥ ψ =
        ∑ k ∈ S, M.effects k *ᵥ ψ := by
    ext i
    simp only [finiteGeneralPOVMEventEffect, Matrix.mulVec, dotProduct,
      Matrix.sum_apply, Finset.sum_apply]
    change
      (∑ x : ι, (∑ k ∈ S, M.effects k i x) * ψ x) =
        ∑ k ∈ S, ∑ x : ι, M.effects k i x * ψ x
    calc
      (∑ x : ι, (∑ k ∈ S, M.effects k i x) * ψ x) =
          ∑ x : ι, ∑ k ∈ S, M.effects k i x * ψ x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_mul]
      _ = ∑ k ∈ S, ∑ x : ι, M.effects k i x * ψ x := by
        rw [Finset.sum_comm]
  have hdot :
      dotProduct (star ψ) (∑ k ∈ S, M.effects k *ᵥ ψ) =
        ∑ k ∈ S, dotProduct (star ψ) (M.effects k *ᵥ ψ) := by
    simp only [dotProduct, Finset.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
  change
    Complex.re (dotProduct (star ψ)
      (finiteGeneralPOVMEventEffect M S *ᵥ ψ)) =
      ∑ k ∈ S, Complex.re
        (dotProduct (star ψ) (M.effects k *ᵥ ψ))
  rw [hvec, hdot, Complex.re_sum]

/-- The square-root Kraus operator for a coarse-grained event. -/
def finiteGeneralPOVMEventKraus
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) :
    Matrix ι ι ℂ :=
  (finiteGeneralPOVMEventEffectAsEffect M S).positive.sqrt

/-- The norm-square of the event Kraus amplitude equals the total
probability of the original outcomes in the event. Thus coarse
graining outcomes before taking the square root preserves the
event's probability as a single effective branch. -/
theorem finiteGeneralPOVMEventKraus_readout
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) (ψ : ι → ℂ) :
    Complex.re (dotProduct
      (star (finiteGeneralPOVMEventKraus M S *ᵥ ψ))
      (finiteGeneralPOVMEventKraus M S *ᵥ ψ)) =
      finiteGeneralPOVMEventReadout M S ψ := by
  let E := finiteGeneralPOVMEventEffectAsEffect M S
  have hread := finiteGeneralPOVMEventReadout_eq_effectReadout M S ψ
  change Complex.re (dotProduct (star (E.positive.sqrt *ᵥ ψ))
    (E.positive.sqrt *ᵥ ψ)) = finiteGeneralPOVMEventReadout M S ψ
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  rw [E.positive.posSemidef_sqrt.isHermitian.eq,
    E.positive.sqrt_mul_self]
  change finiteHermitianEffectReadout E ψ = _
  exact hread


/-- The square-root Kraus operator of a coarse-grained event
reproduces that event's effect through K†K. -/
theorem finiteGeneralPOVMEventKraus_effect
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) :
    (finiteGeneralPOVMEventKraus M S)ᴴ *
      finiteGeneralPOVMEventKraus M S =
        finiteGeneralPOVMEventEffect M S := by
  let E := finiteGeneralPOVMEventEffectAsEffect M S
  change E.positive.sqrtᴴ * E.positive.sqrt = E.toMatrix
  rw [E.positive.posSemidef_sqrt.isHermitian.eq,
    E.positive.sqrt_mul_self]

/-- The two square-root Kraus branches associated with an arbitrary
event and its complement satisfy the operator-level completeness
identity. This is stronger than equality of their readout
probabilities: their effects sum to the identity on the full space. -/
theorem finiteGeneralPOVMEventKraus_compl_completeness
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : FiniteGeneralPOVM ι κ) (S : Finset κ) :
    (finiteGeneralPOVMEventKraus M S)ᴴ *
        finiteGeneralPOVMEventKraus M S +
      (finiteGeneralPOVMEventKraus M Sᶜ)ᴴ *
        finiteGeneralPOVMEventKraus M Sᶜ = 1 := by
  classical
  rw [finiteGeneralPOVMEventKraus_effect,
    finiteGeneralPOVMEventKraus_effect]
  have hdisj : Disjoint S Sᶜ := by
    simp [Finset.disjoint_left]
  have hunion : S ∪ Sᶜ = (Finset.univ : Finset κ) := by
    ext k
    simp
  calc
    finiteGeneralPOVMEventEffect M S +
        finiteGeneralPOVMEventEffect M Sᶜ =
      finiteGeneralPOVMEventEffect M (S ∪ Sᶜ) := by
        unfold finiteGeneralPOVMEventEffect
        exact (Finset.sum_union hdisj).symm
    _ = finiteGeneralPOVMEventEffect M Finset.univ := by
      rw [hunion]
    _ = 1 := by
      unfold finiteGeneralPOVMEventEffect
      simpa using M.normalized

end

end CRPCRD
