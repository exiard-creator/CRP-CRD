import Mathlib
import CRPCRD.FiniteQubitTensorSU2Action

/-!
# Infinitesimal SU(2) operators on finite qubit bit-strings

This module starts the concrete weight-space construction for the
finite (2k)-qubit representation. Vectors are functions from bit-strings
to complex amplitudes.

The operators E and F are the sums of the one-site transitions
1 → 0 and 0 → 1, respectively. H is diagonal, with eigenvalue
(number of zero bits) − (number of one bits).

The weight index is the subtype of bit-strings with a prescribed
number of one bits. Its coordinate delta vectors are defined explicitly.

UNVERIFIED: this addition has not been checked by the project's Lean
4.19.0 / Mathlib 4.19.0 build. The commutator identities, annihilation
of the standard pairing singlet, and binomial dimension theorem are
subsequent obligations. No existing declarations are changed.
-/

namespace CRPCRD

/-- Number of zero bits in a finite qubit bit-string. -/
def finiteQubitZeroCount (n : Nat) (x : FiniteQubitBitString n) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = 0)).card

/-- Number of one bits in a finite qubit bit-string. -/
def finiteQubitOneCount (n : Nat) (x : FiniteQubitBitString n) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = 1)).card

/-- The raising operator E: at output string x, sum the amplitudes
of strings obtained by changing one zero of x into a one.
Equivalently, E changes one input 1 into output 0. -/
def finiteQubitLadderE (n : Nat)
    (v : FiniteQubitBitString n → ℂ) :
    FiniteQubitBitString n → ℂ :=
  fun x => ∑ i : Fin n,
    if x i = 0 then v (Function.update x i 1) else 0

/-- The lowering operator F: at output string x, sum the amplitudes
of strings obtained by changing one one of x into a zero.
Equivalently, F changes one input 0 into output 1. -/
def finiteQubitLadderF (n : Nat)
    (v : FiniteQubitBitString n → ℂ) :
    FiniteQubitBitString n → ℂ :=
  fun x => ∑ i : Fin n,
    if x i = 1 then v (Function.update x i 0) else 0

/-- The diagonal Cartan operator H, with weight
(number of zero bits) − (number of one bits). -/
def finiteQubitLadderH (n : Nat)
    (v : FiniteQubitBitString n → ℂ) :
    FiniteQubitBitString n → ℂ :=
  fun x =>
    ((finiteQubitZeroCount n x : ℂ) -
      (finiteQubitOneCount n x : ℂ)) * v x

/-- Bit-strings with exactly m one-bits: the computational labels
of the m-th weight layer. -/
def finiteQubitWeightIndex (n m : Nat) :=
  {x : FiniteQubitBitString n // finiteQubitOneCount n x = m}

/-- The coordinate delta vector at a weight-layer label. -/
def finiteQubitWeightBasisVector {n m : Nat}
    (x : finiteQubitWeightIndex n m) :
    FiniteQubitBitString n → ℂ :=
  fun y => if y = x.1 then 1 else 0

/-- Every coordinate delta vector indexed by the m-th weight layer
is supported in that weight layer. -/
theorem finiteQubitWeightBasisVector_mem
    {n m : Nat} (x : finiteQubitWeightIndex n m) :
    ∀ y : FiniteQubitBitString n,
      finiteQubitOneCount n y ≠ m →
        finiteQubitWeightBasisVector x y = 0 := by
  intro y hy
  by_cases h : y = x.1
  · subst y
    exact (hy x.2).elim
  · simp [finiteQubitWeightBasisVector, h]

@[simp]
theorem finiteQubitWeightBasisVector_at
    {n m : Nat} (x : finiteQubitWeightIndex n m) :
    finiteQubitWeightBasisVector x x.1 = 1 := by
  simp [finiteQubitWeightBasisVector]

@[simp]
theorem finiteQubitWeightBasisVector_ne
    {n m : Nat} (x : finiteQubitWeightIndex n m)
    (y : FiniteQubitBitString n) (h : y ≠ x.1) :
    finiteQubitWeightBasisVector x y = 0 := by
  simp [finiteQubitWeightBasisVector, h]

end CRPCRD
