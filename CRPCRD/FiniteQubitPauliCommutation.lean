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


/-! ### Same-site Pauli anticommutation

The distinct-site commutation laws above express tensor independence.
At one site, distinct Pauli axes instead anticommute. These identities
are the finite-coordinate algebra behind the Pauli product identity
used in Proposition 16.4; they are stated for arbitrary spectator
qubits and do not assume a state or a particular tensor size.
-/

/-- At one site, X and Y anticommute. -/
theorem finiteQubitPauliX_anticommute_Y
    {n : ℕ} (site : Fin n) (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliX site (finiteQubitPauliY site ψ) =
      -finiteQubitPauliY site (finiteQubitPauliX site ψ) := by
  funext x
  by_cases h : x site
  · have hback :
        Function.update (Function.update x site false) site true = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [h]
      · simp [Function.update_of_ne hj]
    simp [finiteQubitPauliX, finiteQubitPauliY, h, hback,
      Function.update_self]
  · have hback :
        Function.update (Function.update x site true) site false = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [h]
      · simp [Function.update_of_ne hj]
    simp [finiteQubitPauliX, finiteQubitPauliY, h, hback,
      Function.update_self]

/-- At one site, X and Z anticommute. -/
theorem finiteQubitPauliX_anticommute_Z
    {n : ℕ} (site : Fin n) (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliX site (finiteQubitPauliZ site ψ) =
      -finiteQubitPauliZ site (finiteQubitPauliX site ψ) := by
  funext x
  by_cases h : x site <;>
    simp [finiteQubitPauliX, finiteQubitPauliZ, h,
      Function.update_self]

/-- At one site, Y and Z anticommute. -/
theorem finiteQubitPauliY_anticommute_Z
    {n : ℕ} (site : Fin n) (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliY site (finiteQubitPauliZ site ψ) =
      -finiteQubitPauliZ site (finiteQubitPauliY site ψ) := by
  funext x
  by_cases h : x site
  · simp [finiteQubitPauliY, finiteQubitPauliZ, h,
      Function.update_self]
  · simp [finiteQubitPauliY, finiteQubitPauliZ, h,
      Function.update_self]



/-! ### Same-site Pauli multiplication table

The anticommutation laws and involution identities determine the
same-site Pauli products. The following three cyclic identities give
the orientation/sign convention explicitly in the finite bit-string
representation. They are finite coordinate identities, not a claim
about an infinite tensor product.
-/

/-- The ordered product X Y at one site is i Z. -/
theorem finiteQubitPauliX_mul_Y
    {n : ℕ} (site : Fin n) (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliX site (finiteQubitPauliY site ψ) =
      fun x => Complex.I * finiteQubitPauliZ site ψ x := by
  funext x
  by_cases h : x site
  · have hupdate : Function.update x site true = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [Function.update_apply, h]
      · simp [Function.update_apply, hj, Ne.symm hj]
    simp [finiteQubitPauliX, finiteQubitPauliY,
      finiteQubitPauliZ, h, hupdate, Function.update_self,
      Complex.I_mul_I] <;> ring
  · have hupdate : Function.update x site false = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [Function.update_apply, h]
      · simp [Function.update_apply, hj, Ne.symm hj]
    simp [finiteQubitPauliX, finiteQubitPauliY,
      finiteQubitPauliZ, h, hupdate, Function.update_self,
      Complex.I_mul_I] <;> ring

/-- The ordered product Y Z at one site is i X. -/
theorem finiteQubitPauliY_mul_Z
    {n : ℕ} (site : Fin n) (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliY site (finiteQubitPauliZ site ψ) =
      fun x => Complex.I * finiteQubitPauliX site ψ x := by
  funext x
  by_cases h : x site
  · have hupdate : Function.update x site true = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [Function.update_apply, h]
      · simp [Function.update_apply, hj, Ne.symm hj]
    simp [finiteQubitPauliX, finiteQubitPauliY,
      finiteQubitPauliZ, h, hupdate, Function.update_self,
      Complex.I_mul_I] <;> ring
  · have hupdate : Function.update x site false = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [Function.update_apply, h]
      · simp [Function.update_apply, hj, Ne.symm hj]
    simp [finiteQubitPauliX, finiteQubitPauliY,
      finiteQubitPauliZ, h, hupdate, Function.update_self,
      Complex.I_mul_I] <;> ring

/-- The ordered product Z X at one site is i Y. -/
theorem finiteQubitPauliZ_mul_X
    {n : ℕ} (site : Fin n) (ψ : FiniteQubitTensorState n) :
    finiteQubitPauliZ site (finiteQubitPauliX site ψ) =
      fun x => Complex.I * finiteQubitPauliY site ψ x := by
  funext x
  by_cases h : x site
  · have hupdate : Function.update x site true = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [Function.update_apply, h]
      · simp [Function.update_apply, hj, Ne.symm hj]
    simp [finiteQubitPauliX, finiteQubitPauliY,
      finiteQubitPauliZ, h, hupdate, Function.update_self,
      Function.update_self]
    rw [Complex.I_sq]
    ring
  · have hupdate : Function.update x site false = x := by
      funext j
      by_cases hj : j = site
      · subst j
        simp [Function.update_apply, h]
      · simp [Function.update_apply, hj, Ne.symm hj]
    simp [finiteQubitPauliX, finiteQubitPauliY,
      finiteQubitPauliZ, h, hupdate, Function.update_self,
      Function.update_self]
    rw [Complex.I_sq]
    ring

end CRPCRD
