import Mathlib

/-!
# Finite spin-half singlet multiplicity from SU(2) weight data

For an even number 2k of spin-half factors, assume the standard
finite-dimensional SU(2) decomposition into integer-spin irreducibles.
Each spin-j irreducible with j >= 1 contributes one vector to weight
0 and one to weight 1, while the trivial (spin-0) representation
contributes only to weight 0. The weight-space dimensions of the
tensor product are binomial coefficients. Their difference therefore
counts the singlet multiplicity.

This file formalizes that finite character-counting consequence.
It does not construct the Clebsch-Gordan decomposition or prove that
the concrete bit-string action has the assumed decomposition. The
paper's Proposition 16.5 itself concerns exactly two qubits; the
arbitrary-even-qubit statement is a clearly identified finite
representation-theoretic extension. Odd tensor powers have no
singlet because the central element -I acts as -1.
-/

namespace CRPCRD

/-- Finite weight data for the standard integer-spin decomposition
of an even tensor power of spin-half representations.

The higher-spin multiplicity is the sum of multiplicities of all
nontrivial integer-spin irreducibles. -/
structure FiniteEvenQubitSU2WeightData (k : ℕ) where
  singletMultiplicity : ℕ
  higherSpinMultiplicity : ℕ
  weightZeroDimension : ℕ
  weightOneDimension : ℕ
  weightZero_decomposition :
    weightZeroDimension =
      singletMultiplicity + higherSpinMultiplicity
  weightOne_decomposition :
    weightOneDimension = higherSpinMultiplicity
  weightZero_tensor :
    weightZeroDimension = Nat.choose (2 * k) k
  weightOne_tensor :
    weightOneDimension = Nat.choose (2 * k) (k + 1)

/-- Under the standard complete-reducibility and weight-multiplicity
hypotheses encoded by FiniteEvenQubitSU2WeightData, the number of
simultaneously SU(2)-invariant vectors in 2k qubits is the binomial
difference C(2k,k)-C(2k,k+1). -/
theorem finiteEvenQubit_singlet_multiplicity
    (k : ℕ) (D : FiniteEvenQubitSU2WeightData k) :
    D.singletMultiplicity =
      Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1) := by
  have hsum :
      D.singletMultiplicity + Nat.choose (2 * k) (k + 1) =
        Nat.choose (2 * k) k := by
    calc
      D.singletMultiplicity + Nat.choose (2 * k) (k + 1) =
          D.singletMultiplicity + D.weightOneDimension := by
            rw [← D.weightOne_tensor]
      _ = D.singletMultiplicity + D.higherSpinMultiplicity := by
            rw [D.weightOne_decomposition]
      _ = D.weightZeroDimension := by
            rw [D.weightZero_decomposition]
      _ = Nat.choose (2 * k) k := D.weightZero_tensor
  omega

/-- The two-qubit case has exactly one singlet copy. -/
theorem finiteTwoQubit_singlet_multiplicity
    (D : FiniteEvenQubitSU2WeightData 1) :
    D.singletMultiplicity = 1 := by
  have h := finiteEvenQubit_singlet_multiplicity 1 D
  norm_num at h ⊢
  exact h

/-- For an odd tensor power, the central SU(2) element -I acts by
(-1)^n on the tensor product and by +1 on an invariant vector;
therefore an invariant vector must be zero. -/
theorem finiteOddQubit_singlet_obstruction
    (n m : ℕ) (hn : Odd n) (v : Fin m → ℂ)
    (hcentral : (fun i => (-1 : ℂ) ^ n * v i) = v) :
    v = 0 := by
  have hpow : (-1 : ℂ) ^ n = -1 := by
    obtain ⟨k, rfl⟩ := hn
    rw [pow_add]
    simp [← pow_mul]
  funext i
  have hi := congrFun hcentral i
  rw [hpow] at hi
  have hzero : (2 : ℂ) * v i = 0 := by linear_combination -hi
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)


/-- Four qubits have two singlet copies under the stated weight
decomposition hypotheses. -/
theorem finiteFourQubit_singlet_multiplicity
    (D : FiniteEvenQubitSU2WeightData 2) :
    D.singletMultiplicity = 2 := by
  have h := finiteEvenQubit_singlet_multiplicity 2 D
  norm_num at h ⊢
  exact h

/-- Six qubits have five singlet copies under the stated weight
 decomposition hypotheses. -/
theorem finiteSixQubit_singlet_multiplicity
    (D : FiniteEvenQubitSU2WeightData 3) :
    D.singletMultiplicity = 5 := by
  have h := finiteEvenQubit_singlet_multiplicity 3 D
  norm_num at h ⊢
  exact h

end CRPCRD
