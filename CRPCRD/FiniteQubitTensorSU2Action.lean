import CRPCRD.FiniteQubitSU2Action

/-!
# Componentwise diagonal SU(2) matrices on finite bit strings

This module is a finite-qubit extension of the two-qubit SU(2)
calculation in Proposition 16.5 of Section 16 of
*Complementary Relational Dynamics and Three-Dimensional Closure*.
For n qubits it defines the matrix A(U) by
  A(U) x y = ∏ i, U (x i) (y i),
and proves the identity and composition laws. For 2k qubits it defines
the unnormalized product of singlets on the fixed adjacent pairing
(0,1),(2,3),... and proves that this particular vector is invariant
under the componentwise action.

The arbitrary-k tensor action and adjacent-pair product-singlet
invariance are finite-dimensional consequences/extensions of the
two-qubit statement; they are not separately stated as Proposition
16.5 in the paper. This theorem does not classify all invariant
vectors for 2k qubits, prove that the pairing singlets span the full
invariant subspace, or establish a general singlet multiplicity
formula. The unnormalized convention differs from the paper's
normalized two-qubit vector only by a nonzero scalar for each pair.

UNVERIFIED: this addition has not yet been checked by the project's
Lean 4.19.0 / Mathlib 4.19.0 build.
-/

namespace CRPCRD

open scoped Matrix

/-- Computational basis labels for n qubits, represented as bit-strings. -/
abbrev FiniteQubitBitString (n : Nat) := Fin n → Fin 2

/-- The componentwise diagonal action matrix on n-qubit bit-strings.
Its (x,y) entry is the product of the one-qubit matrix entries
U (x i) (y i) over all sites i. -/
def finiteQubitDiagonalSU2Matrix (n : Nat) (U : FiniteQubitSU2) :
    Matrix (FiniteQubitBitString n) (FiniteQubitBitString n) ℂ :=
  fun x y => ∏ i, (U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)

/-- The componentwise matrix associated with the identity SU(2)
element is the identity matrix on the full bit-string space. -/
theorem finiteQubitDiagonalSU2Matrix_one (n : Nat) :
    finiteQubitDiagonalSU2Matrix n (1 : FiniteQubitSU2) = 1 := by
  classical
  ext x y
  simp only [finiteQubitDiagonalSU2Matrix, Matrix.one_apply]
  change (∏ i : Fin n, if x i = y i then (1 : ℂ) else 0) =
    if x = y then 1 else 0
  by_cases hxy : x = y
  · subst y
    simp
  · have hcoord : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push_neg at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hcoord
    have hzero : (if x i = y i then (1 : ℂ) else 0) = 0 := by
      simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp [hxy]

/-- The componentwise diagonal action respects multiplication in SU(2):
the matrix associated with U * V is the product of the matrices
associated with U and V. -/
theorem finiteQubitDiagonalSU2Matrix_mul (n : Nat)
    (U V : FiniteQubitSU2) :
    finiteQubitDiagonalSU2Matrix n (U * V) =
      finiteQubitDiagonalSU2Matrix n U *
        finiteQubitDiagonalSU2Matrix n V := by
  classical
  ext x z
  simp only [finiteQubitDiagonalSU2Matrix, Matrix.mul_apply]
  calc
    (∏ i : Fin n, ∑ b : Fin 2,
        ((U : Matrix (Fin 2) (Fin 2) ℂ) (x i) b *
          (V : Matrix (Fin 2) (Fin 2) ℂ) b (z i))) =
      ∑ y : FiniteQubitBitString n,
        ∏ i, ((U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i) *
          (V : Matrix (Fin 2) (Fin 2) ℂ) (y i) (z i)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ y : FiniteQubitBitString n,
        (∏ i, (U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) *
          (∏ i, (V : Matrix (Fin 2) (Fin 2) ℂ) (y i) (z i)) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [← Finset.prod_mul_distrib]

/-- The character (matrix trace) of the componentwise diagonal
SU(2) action on n qubits is the n-th power of the one-qubit
character. This is the exact finite tensor-power character formula.

**Assumptions:** an arbitrary natural number of qubits and an
arbitrary element of the finite matrix group SU(2). -/
theorem finiteQubitDiagonalSU2Matrix_trace_eq_pow (n : Nat)
    (U : FiniteQubitSU2) :
    Matrix.trace (finiteQubitDiagonalSU2Matrix n U) =
      (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)) ^ n := by
  classical
  simp only [Matrix.trace, Matrix.diag, finiteQubitDiagonalSU2Matrix]
  rw [show
      (∑ b : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℂ) b b) ^ n =
        ∏ i : Fin n,
          ∑ b : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℂ) b b by simp]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The componentwise diagonal SU(2) action on any finite
number of qubits has an explicit two-sided inverse: the action matrix
of the group inverse. Thus the tensor-power representation is
invertible at every finite register size.

**Assumptions:** an arbitrary natural number of qubits and an arbitrary
element of the finite matrix group SU(2); no state or normalization
condition is imposed. -/
theorem finiteQubitDiagonalSU2Matrix_inverse (n : Nat)
    (U : FiniteQubitSU2) :
    ∃ V : FiniteQubitSU2,
      finiteQubitDiagonalSU2Matrix n U *
          finiteQubitDiagonalSU2Matrix n V = 1 ∧
        finiteQubitDiagonalSU2Matrix n V *
          finiteQubitDiagonalSU2Matrix n U = 1 := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  have hmul : (U : Matrix (Fin 2) (Fin 2) ℂ) *
      star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hU
  have hmul' : star (U : Matrix (Fin 2) (Fin 2) ℂ) *
      (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU
  let V : FiniteQubitSU2 :=
    ⟨star (U : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.mem_specialUnitaryGroup_iff.mpr
        ⟨Matrix.mem_unitaryGroup_iff.mpr (by simpa using hmul'),
          by show ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).det = 1; rw [Matrix.det_conjTranspose, hdet]; simp⟩⟩
  have hUV : U * V = 1 := by
    apply Subtype.ext
    simpa [V] using hmul
  have hVU : V * U = 1 := by
    apply Subtype.ext
    simpa [V] using hmul'
  refine ⟨V, ?_, ?_⟩
  · rw [← finiteQubitDiagonalSU2Matrix_mul n U V, hUV]
    exact finiteQubitDiagonalSU2Matrix_one n
  · rw [← finiteQubitDiagonalSU2Matrix_mul n V U, hVU]
    exact finiteQubitDiagonalSU2Matrix_one n
/-- The unnormalized standard adjacent-pairing singlet on 2*k qubits.
For each pair (2*j, 2*j+1), the component vanishes unless the two
bits differ; the pair contributes +1 on |01⟩ and -1 on |10⟩.
The component is the product of these pair contributions. -/
def finiteQubitStandardPairingSinglet (k : Nat) :
    FiniteQubitBitString (2 * k) → ℂ :=
  fun x => ∏ j : Fin k,
    if x ⟨2 * j.val, by omega⟩ = x ⟨2 * j.val + 1, by omega⟩ then 0
    else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1

/-- For one pair, the standard-pairing component is exactly the
computational two-qubit singlet component of the corresponding bits. -/
theorem finiteQubitStandardPairingSinglet_one_apply
    (x : FiniteQubitBitString 2) :
    finiteQubitStandardPairingSinglet 1 x =
      finiteTwoQubitSU2Singlet (x 0, x 1) := by
  generalize hx0 : x 0 = a
  generalize hx1 : x 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [finiteQubitStandardPairingSinglet,
      finiteTwoQubitSU2Singlet, Prod.ext_iff, Fin.ext_iff, hx0, hx1]


/-- The local two-qubit contraction appearing in a standard-pairing
factorization. Its value is the original singlet component; this is
exactly the already established two-qubit SU(2) invariance. -/
theorem finiteQubitPairSinglet_contraction
    (U : FiniteQubitSU2) (i j : Fin 2) :
    (∑ a : Fin 2, ∑ b : Fin 2,
      (U : Matrix (Fin 2) (Fin 2) ℂ) i a *
        (U : Matrix (Fin 2) (Fin 2) ℂ) j b *
          finiteTwoQubitSU2Singlet (a, b)) =
      finiteTwoQubitSU2Singlet (i, j) := by
  have h := congrFun (finiteTwoQubitDiagonalSU2Action_singlet U) (i, j)
  simpa [finiteTwoQubitDiagonalSU2Action, Matrix.mulVec,
    dotProduct, Matrix.kronecker, Fintype.sum_prod_type] using h



/-- Reindex the two coordinates of an adjacent pair by
Fin k × Fin 2 ≃ Fin (2*k). The underlying arithmetic is
b + 2*j, so the two values b=0 and b=1 are exactly
the standard-pairing coordinates 2*j and 2*j+1. -/
def finiteQubitPairingIndexEquiv (k : Nat) :
    Fin k × Fin 2 ≃ Fin (2 * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

@[simp]
theorem finiteQubitPairingIndexEquiv_apply (k : Nat)
    (j : Fin k) (b : Fin 2) :
    finiteQubitPairingIndexEquiv k (j, b) =
      ⟨b.val + 2 * j.val, by omega⟩ := by
  simp [finiteQubitPairingIndexEquiv, finProdFinEquiv]

/-- The corresponding equivalence with the dependent-sum index
used by Equiv.piCurry. -/
def finiteQubitPairingSigmaIndexEquiv (k : Nat) :
    (Σ j : Fin k, Fin 2) ≃ Fin (2 * k) :=
  (Equiv.sigmaEquivProd (Fin k) (Fin 2)).trans
    (finiteQubitPairingIndexEquiv k)

/-- Reindex bit-strings as a family of two-bit functions, one for
each adjacent pair. This is built using piCongrLeft and piCurry. -/
def finiteQubitPairingBitStringEquiv (k : Nat) :
    FiniteQubitBitString (2 * k) ≃ (Fin k → Fin 2 → Fin 2) :=
  ((Equiv.piCongrLeft (fun _ : Fin (2 * k) => Fin 2)
      (finiteQubitPairingSigmaIndexEquiv k)).symm).trans
    (Equiv.piCurry (fun _ _ => Fin 2))

@[simp]
theorem finiteQubitPairingBitStringEquiv_apply (k : Nat)
    (y : FiniteQubitBitString (2 * k)) (j : Fin k) (b : Fin 2) :
    finiteQubitPairingBitStringEquiv k y j b =
      y ⟨2 * j.val + b.val, by omega⟩ := by
  change y (finiteQubitPairingSigmaIndexEquiv k ⟨j, b⟩) =
    y ⟨2 * j.val + b.val, by omega⟩
  apply congrArg y
  apply Fin.ext
  simp [finiteQubitPairingSigmaIndexEquiv,
    finiteQubitPairingIndexEquiv_apply]
  exact Nat.add_comm _ _

/-- A two-bit function is equivalently its ordered pair of values. -/
def finiteQubitPairBitsEquiv : (Fin 2 → Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun f := (f 0, f 1)
  invFun p b := if b = 0 then p.1 else p.2
  left_inv f := by
    funext b
    fin_cases b <;> simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

/-- Reindexing the full bit-string sum by adjacent pairs separates
a product of pair-local factors into the product of pair-local sums. -/
theorem finiteQubitPairing_sum_prod (k : Nat)
    (f : Fin k → Fin 2 → Fin 2 → ℂ) :
    (∑ y : FiniteQubitBitString (2 * k),
      ∏ j : Fin k,
        f j (y ⟨2 * j.val, by omega⟩)
          (y ⟨2 * j.val + 1, by omega⟩)) =
      ∏ j : Fin k, ∑ a : Fin 2, ∑ b : Fin 2, f j a b := by
  classical
  calc
    (∑ y : FiniteQubitBitString (2 * k),
        ∏ j : Fin k,
          f j (y ⟨2 * j.val, by omega⟩)
            (y ⟨2 * j.val + 1, by omega⟩)) =
      ∑ g : Fin k → Fin 2 → Fin 2,
        ∏ j : Fin k, f j (g j 0) (g j 1) := by
          refine Fintype.sum_equiv (finiteQubitPairingBitStringEquiv k) _ _ ?_
          intro y
          simp only [finiteQubitPairingBitStringEquiv_apply,
            Fin.val_zero, Fin.val_one, Nat.add_zero]
    _ = ∏ j : Fin k, ∑ h : Fin 2 → Fin 2, f j (h 0) (h 1) := by
          exact (Fintype.prod_sum
            (fun j : Fin k => fun h : Fin 2 → Fin 2 =>
              f j (h 0) (h 1))).symm
    _ = ∏ j : Fin k, ∑ a : Fin 2, ∑ b : Fin 2, f j a b := by
          apply Finset.prod_congr rfl
          intro j hj
          calc
            (∑ h : Fin 2 → Fin 2, f j (h 0) (h 1)) =
                ∑ p : Fin 2 × Fin 2, f j p.1 p.2 := by
              exact Fintype.sum_equiv finiteQubitPairBitsEquiv
                (fun h : Fin 2 → Fin 2 => f j (h 0) (h 1))
                (fun p : Fin 2 × Fin 2 => f j p.1 p.2)
                (by intro h; rfl)
            _ = ∑ a : Fin 2, ∑ b : Fin 2, f j a b := by
              rw [Fintype.sum_prod_type]


/-- Rewrite the componentwise matrix coefficient multiplied by the
standard-pairing singlet component as a product of pair-local terms.
This is the factorization needed before applying the sum decomposition. -/
theorem finiteQubitPairing_actionTerm_factorization
    (k : Nat) (U : FiniteQubitSU2)
    (x y : FiniteQubitBitString (2 * k)) :
    (∏ i : Fin (2 * k),
        (U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) *
        finiteQubitStandardPairingSinglet k y =
      ∏ j : Fin k,
        ((U : Matrix (Fin 2) (Fin 2) ℂ)
            (x ⟨2 * j.val, by omega⟩)
            (y ⟨2 * j.val, by omega⟩) *
          (U : Matrix (Fin 2) (Fin 2) ℂ)
            (x ⟨2 * j.val + 1, by omega⟩)
            (y ⟨2 * j.val + 1, by omega⟩) *
          finiteTwoQubitSU2Singlet
            (y ⟨2 * j.val, by omega⟩,
             y ⟨2 * j.val + 1, by omega⟩)) := by
  classical
  simp only [finiteQubitStandardPairingSinglet]
  calc
    (∏ i : Fin (2 * k),
        (U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) *
        ∏ j : Fin k,
          (if y ⟨2 * j.val, by omega⟩ =
              y ⟨2 * j.val + 1, by omega⟩ then 0
           else if y ⟨2 * j.val, by omega⟩ = 0 then 1 else -1) =
      (∏ j : Fin k,
        ∏ b : Fin 2,
          (U : Matrix (Fin 2) (Fin 2) ℂ)
            (x (finiteQubitPairingIndexEquiv k (j, b)))
            (y (finiteQubitPairingIndexEquiv k (j, b)))) *
        ∏ j : Fin k,
          (if y ⟨2 * j.val, by omega⟩ =
              y ⟨2 * j.val + 1, by omega⟩ then 0
           else if y ⟨2 * j.val, by omega⟩ = 0 then 1 else -1) := by
            congr 1
            rw [Fintype.prod_equiv
              (finiteQubitPairingIndexEquiv k).symm
              (fun i : Fin (2 * k) =>
                (U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i))
              (fun p : Fin k × Fin 2 =>
                (U : Matrix (Fin 2) (Fin 2) ℂ)
                  (x (finiteQubitPairingIndexEquiv k p))
                  (y (finiteQubitPairingIndexEquiv k p)))
              (by intro i; simp)]
            simp only [Fintype.prod_prod_type]
    _ = ∏ j : Fin k,
        ((U : Matrix (Fin 2) (Fin 2) ℂ)
            (x ⟨2 * j.val, by omega⟩)
            (y ⟨2 * j.val, by omega⟩) *
          (U : Matrix (Fin 2) (Fin 2) ℂ)
            (x ⟨2 * j.val + 1, by omega⟩)
            (y ⟨2 * j.val + 1, by omega⟩) *
          finiteTwoQubitSU2Singlet
            (y ⟨2 * j.val, by omega⟩,
             y ⟨2 * j.val + 1, by omega⟩)) := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro j hj
          simp only [finiteQubitPairingIndexEquiv_apply]
          rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
          rw [Finset.prod_insert
            (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]
          rw [Finset.prod_singleton]
          simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
          have hidx :
              (⟨1 + 2 * j.val, by omega⟩ : Fin (2 * k)) =
                ⟨2 * j.val + 1, by omega⟩ := by
            apply Fin.ext
            exact Nat.add_comm 1 (2 * j.val)
          rw [hidx]
          generalize ha : y ⟨2 * j.val, by omega⟩ = a
          generalize hb : y ⟨2 * j.val + 1, by omega⟩ = b
          fin_cases a <;> fin_cases b <;>
            simp [finiteTwoQubitSU2Singlet, Prod.ext_iff,
              Fin.ext_iff, ha, hb]



/-- The standard adjacent-pairing singlet on any finite even number
of qubits is invariant under the componentwise diagonal SU(2) action.
The proof expands the matrix-vector product, factors each summand
pairwise, separates the finite sum by adjacent pairs, and applies the
two-qubit singlet contraction independently at every pair. -/
theorem finiteQubitStandardPairingSinglet_invariant
    (k : Nat) (U : FiniteQubitSU2) :
    finiteQubitDiagonalSU2Matrix (2 * k) U *ᵥ
        finiteQubitStandardPairingSinglet k =
      finiteQubitStandardPairingSinglet k := by
  classical
  ext x
  simp only [Matrix.mulVec, finiteQubitDiagonalSU2Matrix]
  calc
    (∑ y : FiniteQubitBitString (2 * k),
        (∏ i : Fin (2 * k),
          (U : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) *
          finiteQubitStandardPairingSinglet k y) =
      ∑ y : FiniteQubitBitString (2 * k),
        ∏ j : Fin k,
          ((U : Matrix (Fin 2) (Fin 2) ℂ)
              (x ⟨2 * j.val, by omega⟩)
              (y ⟨2 * j.val, by omega⟩) *
            (U : Matrix (Fin 2) (Fin 2) ℂ)
              (x ⟨2 * j.val + 1, by omega⟩)
              (y ⟨2 * j.val + 1, by omega⟩) *
            finiteTwoQubitSU2Singlet
              (y ⟨2 * j.val, by omega⟩,
               y ⟨2 * j.val + 1, by omega⟩)) := by
        apply Finset.sum_congr rfl
        intro y hy
        exact finiteQubitPairing_actionTerm_factorization k U x y
    _ = ∏ j : Fin k,
          ∑ a : Fin 2, ∑ b : Fin 2,
            ((U : Matrix (Fin 2) (Fin 2) ℂ)
                (x ⟨2 * j.val, by omega⟩) a *
              (U : Matrix (Fin 2) (Fin 2) ℂ)
                (x ⟨2 * j.val + 1, by omega⟩) b *
              finiteTwoQubitSU2Singlet (a, b)) := by
        exact finiteQubitPairing_sum_prod k (fun j a b =>
          (U : Matrix (Fin 2) (Fin 2) ℂ)
              (x ⟨2 * j.val, by omega⟩) a *
            (U : Matrix (Fin 2) (Fin 2) ℂ)
              (x ⟨2 * j.val + 1, by omega⟩) b *
            finiteTwoQubitSU2Singlet (a, b))
    _ = ∏ j : Fin k,
          finiteTwoQubitSU2Singlet
            (x ⟨2 * j.val, by omega⟩,
             x ⟨2 * j.val + 1, by omega⟩) := by
        apply Finset.prod_congr rfl
        intro j hj
        exact finiteQubitPairSinglet_contraction U
          (x ⟨2 * j.val, by omega⟩)
          (x ⟨2 * j.val + 1, by omega⟩)
    _ = finiteQubitStandardPairingSinglet k x := by
        unfold finiteQubitStandardPairingSinglet
        have hpair (a b : Fin 2) :
            finiteTwoQubitSU2Singlet (a, b) =
              (if a = b then 0 else if a = 0 then 1 else -1) := by
          fin_cases a <;> fin_cases b <;>
            simp [finiteTwoQubitSU2Singlet, Prod.ext_iff, Fin.ext_iff]
        apply Finset.prod_congr rfl
        intro j hj
        exact hpair _ _



/-- Every computational-basis component of the unnormalized
standard adjacent-pairing singlet has squared magnitude either zero
or one. Thus every nonzero component has unit magnitude. This is a
finite-coordinate statement, not an infinite tensor-product claim. -/
theorem finiteQubitStandardPairingSinglet_component_normSq_zero_or_one
    (k : Nat) (x : FiniteQubitBitString (2 * k)) :
    Complex.normSq (finiteQubitStandardPairingSinglet k x) = 0 ∨
      Complex.normSq (finiteQubitStandardPairingSinglet k x) = 1 := by
  classical
  have hprod (g : Fin k → ℂ) (s : Finset (Fin k))
      (hg : ∀ j, Complex.normSq (g j) = 0 ∨
        Complex.normSq (g j) = 1) :
      Complex.normSq (∏ j ∈ s, g j) = 0 ∨
        Complex.normSq (∏ j ∈ s, g j) = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        have h := hg j
        have hs := ih
        simp only [Finset.prod_insert hj, Complex.normSq_mul]
        rcases h with h | h <;> rcases hs with hs | hs <;>
          simp [h, hs]
  have hlocal (j : Fin k) :
      Complex.normSq
        (if x ⟨2 * j.val, by omega⟩ =
            x ⟨2 * j.val + 1, by omega⟩ then (0 : ℂ)
         else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1) = 0 ∨
      Complex.normSq
        (if x ⟨2 * j.val, by omega⟩ =
            x ⟨2 * j.val + 1, by omega⟩ then (0 : ℂ)
         else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1) = 1 := by
    generalize ha : x ⟨2 * j.val, by omega⟩ = a
    generalize hb : x ⟨2 * j.val + 1, by omega⟩ = b
    fin_cases a <;> fin_cases b <;>
      simp [ha, hb, Complex.normSq_ofReal]
  rw [finiteQubitStandardPairingSinglet]
  exact hprod
    (fun j =>
      if x ⟨2 * j.val, by omega⟩ =
          x ⟨2 * j.val + 1, by omega⟩ then 0
      else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1)
    Finset.univ hlocal



/-- Exact support criterion for the standard adjacent-pairing singlet:
a computational-basis coefficient is nonzero precisely when every
adjacent pair contains opposite bits. Thus the support is described
without reference to coefficient magnitudes or phase conventions. -/
theorem finiteQubitStandardPairingSinglet_ne_zero_iff
    (k : Nat) (x : FiniteQubitBitString (2 * k)) :
    finiteQubitStandardPairingSinglet k x ≠ 0 ↔
      ∀ j : Fin k,
        x ⟨2 * j.val, by omega⟩ ≠
          x ⟨2 * j.val + 1, by omega⟩ := by
  classical
  simp [finiteQubitStandardPairingSinglet, Finset.prod_ne_zero_iff]
  constructor
  · intro h j
    exact (h j).1
  · intro h j
    refine ⟨h j, ?_⟩
    split <;> norm_num


/-- The squared coefficient norm of the unnormalized standard
adjacent-pairing singlet, summed over the computational basis, is
exactly 2^k. Each adjacent pair contributes two basis states of
squared magnitude one. This gives the exact finite normalization
constant without assuming a normalized state. -/
theorem finiteQubitStandardPairingSinglet_sum_normSq
    (k : Nat) :
    (∑ x : FiniteQubitBitString (2 * k),
      Complex.normSq (finiteQubitStandardPairingSinglet k x)) =
      (2 : ℝ) ^ k := by
  classical
  have hprod (g : Fin k → ℂ) (s : Finset (Fin k)) :
      Complex.normSq (∏ j ∈ s, g j) =
        ∏ j ∈ s, Complex.normSq (g j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        simp only [Finset.prod_insert hj, Complex.normSq_mul, ih]
  show (∑ x : FiniteQubitBitString (2 * k),
      Complex.normSq
        (∏ j : Fin k,
          (if x ⟨2 * j.val, by omega⟩ =
              x ⟨2 * j.val + 1, by omega⟩ then (0 : ℂ)
           else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1))) =
    (2 : ℝ) ^ k
  calc
    (∑ x : FiniteQubitBitString (2 * k),
        Complex.normSq
          (∏ j : Fin k,
            (if x ⟨2 * j.val, by omega⟩ =
                x ⟨2 * j.val + 1, by omega⟩ then (0 : ℂ)
             else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1))) =
      ∑ x : FiniteQubitBitString (2 * k),
        ∏ j : Fin k,
          Complex.normSq
            (if x ⟨2 * j.val, by omega⟩ =
                x ⟨2 * j.val + 1, by omega⟩ then (0 : ℂ)
             else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hprod
            (fun j =>
              if x ⟨2 * j.val, by omega⟩ =
                  x ⟨2 * j.val + 1, by omega⟩ then 0
              else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1)
            Finset.univ
    _ = ∏ j : Fin k,
          ∑ a : Fin 2, ∑ b : Fin 2,
            Complex.normSq
              (if a = b then (0 : ℂ) else if a = 0 then 1 else -1) := by
          exact_mod_cast finiteQubitPairing_sum_prod k (fun _ a b =>
            Complex.normSq
              (if a = b then (0 : ℂ) else if a = 0 then 1 else -1))
    _ = ∏ j : Fin k, (2 : ℝ) := by
          apply Finset.prod_congr rfl
          intro j hj
          norm_num [Complex.normSq_ofReal]
    _ = (2 : ℝ) ^ k := by
          simp


/-- The computational support of the standard adjacent-pairing
singlet has exactly 2^k basis strings. The proof combines the exact
coefficient support criterion with the zero-or-one coefficient norm:
the total squared norm is therefore precisely the number of supported
basis strings. -/
theorem finiteQubitStandardPairingSinglet_support_card
    (k : Nat) :
    (Finset.univ.filter
      (fun x : FiniteQubitBitString (2 * k) =>
        finiteQubitStandardPairingSinglet k x ≠ 0)).card = 2 ^ k := by
  classical
  have hsum :
      (∑ x : FiniteQubitBitString (2 * k),
        Complex.normSq (finiteQubitStandardPairingSinglet k x)) =
      ∑ x ∈ Finset.univ.filter
        (fun x : FiniteQubitBitString (2 * k) =>
          finiteQubitStandardPairingSinglet k x ≠ 0), (1 : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    rcases finiteQubitStandardPairingSinglet_component_normSq_zero_or_one
        k x with hzero | hone
    · have hxzero :
          finiteQubitStandardPairingSinglet k x = 0 :=
        Complex.normSq_eq_zero.mp hzero
      simp [hxzero]
    · have hxne : finiteQubitStandardPairingSinglet k x ≠ 0 := by
        intro h
        simp [h] at hone
      simp [hxne, hone]
  rw [finiteQubitStandardPairingSinglet_sum_normSq] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact_mod_cast hsum.symm


end CRPCRD
