import Mathlib
import CRPCRD.FiniteQubitPauliTensor

/-!
# Commutation of local Pauli operators on distinct qubit sites

The finite bit-string tensor model from FiniteQubitPauliTensor is
used without changing its existing operators. Every Pauli axis acting
on one site commutes with every Pauli axis acting on a distinct site.
-/

namespace CRPCRD

/-- Select one of the three local Pauli operators. -/
def finiteQubitPauliAxis {n : ℕ} (axis : Fin 3) (site : Fin n)
    (ψ : FiniteQubitTensorState n) : FiniteQubitTensorState n :=
  if axis = 0 then finiteQubitPauliX site ψ
  else if axis = 1 then finiteQubitPauliY site ψ
  else finiteQubitPauliZ site ψ

/-- Local Pauli operators at distinct sites commute, for all nine
choices of Pauli axes. -/
theorem finiteQubitPauliAxis_commute_of_ne
    {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (a b : Fin 3) (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliAxis a i (finiteQubitPauliAxis b j ψ) =
      finiteQubitPauliAxis b j (finiteQubitPauliAxis a i ψ) := by
  funext x
  have hupdate (u v : Bool) :
      Function.update (Function.update x i u) j v =
        Function.update (Function.update x j v) i u :=
    Function.update_comm hij u v x
  fin_cases a <;> fin_cases b <;>
    by_cases hi : x i <;> by_cases hj : x j <;>
    simp [finiteQubitPauliAxis, finiteQubitPauliX,
      finiteQubitPauliY, finiteQubitPauliZ, hi, hj, hupdate,
      Function.update_of_ne hij,
      Function.update_of_ne (Ne.symm hij)] <;> ring_nf

/-- The X operators at distinct sites commute. -/
theorem finiteQubitPauliX_commute_of_ne
    {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliX i (finiteQubitPauliX j ψ) =
      finiteQubitPauliX j (finiteQubitPauliX i ψ) :=
  finiteQubitPauliAxis_commute_of_ne i j hij 0 0 ψ

/-- The Y operators at distinct sites commute. -/
theorem finiteQubitPauliY_commute_of_ne
    {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliY i (finiteQubitPauliY j ψ) =
      finiteQubitPauliY j (finiteQubitPauliY i ψ) :=
  finiteQubitPauliAxis_commute_of_ne i j hij 1 1 ψ

/-- The Z operators at distinct sites commute. -/
theorem finiteQubitPauliZ_commute_of_ne
    {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliZ i (finiteQubitPauliZ j ψ) =
      finiteQubitPauliZ j (finiteQubitPauliZ i ψ) :=
  finiteQubitPauliAxis_commute_of_ne i j hij 2 2 ψ

end CRPCRD
