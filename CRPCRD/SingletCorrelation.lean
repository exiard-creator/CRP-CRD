import Mathlib
import CRPCRD.CrossProduct
import CRPCRD.SingletUniqueness

/-!
# Singlet Pauli correlation in a finite two-qubit model

This module connects the computational-basis singlet vector to the
correlation formula used in BellCHSH. It defines the Pauli observable
for an arbitrary real three-vector on each tensor factor and proves
that the normalized singlet expectation is minus the Euclidean dot
product. This is a finite explicit matrix-action model; the general
CHSH operator inequality remains separate.
-/

namespace CRPCRD

noncomputable section

open SpatialClosure

/-- A one-qubit spinor in the computational basis. -/
abbrev OneQubitState := ℂ × ℂ

/-- Pauli observable in direction a acting on a single qubit. -/
def pauliDirectionAction (a : Vec3) (ψ : OneQubitState) :
    OneQubitState :=
  ((a 2 : ℂ) * ψ.1 +
      ((a 0 : ℂ) - Complex.I * (a 1 : ℂ)) * ψ.2,
    ((a 0 : ℂ) + Complex.I * (a 1 : ℂ)) * ψ.1 -
      (a 2 : ℂ) * ψ.2)

/--
The square of a Pauli observable in direction a is |a|² times the
identity on a one-qubit spinor.
-/
theorem pauliDirectionAction_square (a : Vec3) (ψ : OneQubitState) :
    pauliDirectionAction a (pauliDirectionAction a ψ) =
      (((normSq3 a : ℝ) : ℂ) * ψ.1,
       ((normSq3 a : ℝ) : ℂ) * ψ.2) := by
  rcases ψ with ⟨u, v⟩
  ext <;> simp [pauliDirectionAction, normSq3, dot3]
  all_goals
    norm_num
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- A unit direction gives an involutive Pauli observable. -/
theorem pauliDirectionAction_involutive_of_unit
    (a : Vec3) (ψ : OneQubitState) (ha : normSq3 a = 1) :
    pauliDirectionAction a (pauliDirectionAction a ψ) = ψ := by
  rw [pauliDirectionAction_square, ha]
  simp

/-- Pauli observable in the direction a acting on the first qubit. -/
def pauliDirectionFirst (a : Vec3) (ψ : TwoQubitState) :
    TwoQubitState :=
  fun i =>
    if i = 0 then
      (a 2 : ℂ) * ψ 0 +
        ((a 0 : ℂ) - Complex.I * (a 1 : ℂ)) * ψ 2
    else if i = 1 then
      (a 2 : ℂ) * ψ 1 +
        ((a 0 : ℂ) - Complex.I * (a 1 : ℂ)) * ψ 3
    else if i = 2 then
      ((a 0 : ℂ) + Complex.I * (a 1 : ℂ)) * ψ 0 -
        (a 2 : ℂ) * ψ 2
    else
      ((a 0 : ℂ) + Complex.I * (a 1 : ℂ)) * ψ 1 -
        (a 2 : ℂ) * ψ 3

/-- Pauli observable in the direction b acting on the second qubit. -/
def pauliDirectionSecond (b : Vec3) (ψ : TwoQubitState) :
    TwoQubitState :=
  fun i =>
    if i = 0 then
      (b 2 : ℂ) * ψ 0 +
        ((b 0 : ℂ) - Complex.I * (b 1 : ℂ)) * ψ 1
    else if i = 1 then
      ((b 0 : ℂ) + Complex.I * (b 1 : ℂ)) * ψ 0 -
        (b 2 : ℂ) * ψ 1
    else if i = 2 then
      (b 2 : ℂ) * ψ 2 +
        ((b 0 : ℂ) - Complex.I * (b 1 : ℂ)) * ψ 3
    else
      ((b 0 : ℂ) + Complex.I * (b 1 : ℂ)) * ψ 2 -
        (b 2 : ℂ) * ψ 3

/-- The standard complex inner product in the computational basis. -/
def twoQubitInner (ψ φ : TwoQubitState) : ℂ :=
  star (ψ 0) * φ 0 +
    star (ψ 1) * φ 1 +
    star (ψ 2) * φ 2 +
    star (ψ 3) * φ 3

/-- The unnormalized computational singlet has squared norm 2. -/
theorem computationalSinglet_inner_self :
    twoQubitInner computationalSinglet computationalSinglet = 2 := by
  simp [twoQubitInner, computationalSinglet, Complex.star_def]
  norm_num

/-- Normalized expectation of a Pauli observable on the first qubit. -/
def singletFirstPauliExpectation (a : Vec3) : ℝ :=
  (twoQubitInner computationalSinglet
    (pauliDirectionFirst a computationalSinglet)).re / 2

/-- Normalized expectation of a Pauli observable on the second qubit. -/
def singletSecondPauliExpectation (b : Vec3) : ℝ :=
  (twoQubitInner computationalSinglet
    (pauliDirectionSecond b computationalSinglet)).re / 2

/-- Each one-qubit Pauli marginal of the singlet is zero. -/
theorem singletFirstPauliExpectation_eq_zero (a : Vec3) :
    singletFirstPauliExpectation a = 0 := by
  simp [singletFirstPauliExpectation, twoQubitInner,
    pauliDirectionFirst, computationalSinglet,
    Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.sub_re, Complex.I_re, Complex.I_im]

/-- The second one-qubit Pauli marginal of the singlet is zero. -/
theorem singletSecondPauliExpectation_eq_zero (b : Vec3) :
    singletSecondPauliExpectation b = 0 := by
  simp [singletSecondPauliExpectation, twoQubitInner,
    pauliDirectionSecond, computationalSinglet,
    Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.sub_re, Complex.I_re, Complex.I_im]

/-- Unnormalized complex singlet amplitude for the Pauli product. -/
def singletPauliAmplitude (a b : Vec3) : ℂ :=
  twoQubitInner computationalSinglet
    (pauliDirectionFirst a
      (pauliDirectionSecond b computationalSinglet))

/-- Normalized singlet expectation of the tensor-product Pauli observables. -/
def singletPauliExpectation (a b : Vec3) : ℝ :=
  (singletPauliAmplitude a b).re / 2

/-- Hermiticity of the Pauli product makes the singlet amplitude real. -/
theorem singletPauliAmplitude_im_eq_zero (a b : Vec3) :
    (singletPauliAmplitude a b).im = 0 := by
  simp [singletPauliAmplitude, twoQubitInner,
    pauliDirectionFirst, pauliDirectionSecond,
    computationalSinglet,
    Complex.mul_im, Complex.add_im, Complex.sub_im,
    Complex.I_re, Complex.I_im]
  ring

/--
The two-qubit singlet expectation is exactly −a·b for arbitrary
real measurement directions a and b.
-/
theorem singletPauliExpectation_eq_neg_dot3
    (a b : Vec3) :
    singletPauliExpectation a b = -dot3 a b := by
  simp [singletPauliExpectation, singletPauliAmplitude, twoQubitInner,
    pauliDirectionFirst, pauliDirectionSecond,
    computationalSinglet, dot3,
    Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.sub_re,
    Complex.I_re, Complex.I_im, Complex.I_sq]
  norm_num <;> ring


/-- The full Pauli product identity in the concrete one-qubit spinor
model: σ(a)σ(b) = (a · b) I + i σ(a × b). -/
theorem pauliDirectionAction_product_formula
    (a b : Vec3) (ψ : OneQubitState) :
    pauliDirectionAction a (pauliDirectionAction b ψ) =
      (((dot3 a b : ℝ) : ℂ) * ψ.1 +
          Complex.I * (pauliDirectionAction (cross3 a b) ψ).1,
       ((dot3 a b : ℝ) : ℂ) * ψ.2 +
          Complex.I * (pauliDirectionAction (cross3 a b) ψ).2) := by
  rcases ψ with ⟨u, v⟩
  apply Prod.ext
  · simp [pauliDirectionAction, dot3, cross3]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp [pauliDirectionAction, dot3, cross3]
    ring_nf
    simp only [Complex.I_sq]
    ring


/-- The 2×2 matrix of the Pauli observable in a real direction.
Its diagonal entries are opposite and its off-diagonal entries are
complex conjugates. -/
def pauliDirectionMatrix (a : Vec3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = 0 then
      if j = 0 then (a 2 : ℂ)
      else (a 0 : ℂ) - Complex.I * (a 1 : ℂ)
    else if j = 0 then
      (a 0 : ℂ) + Complex.I * (a 1 : ℂ)
    else -(a 2 : ℂ)

/-- Every traceless Hermitian 2×2 complex matrix has a unique real
Pauli-direction representation. The hypotheses spell out Hermiticity
on the diagonal and off-diagonal entries, together with trace zero.
No involution or unit-length assumption is included: those are
additional conditions on the represented matrix. -/
theorem tracelessHermitian_twoByTwo_eq_unique_pauliDirection
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h00 : (M 0 0).im = 0)
    (h10 : M 1 0 = star (M 0 1))
    (htrace : M 0 0 + M 1 1 = 0) :
    ∃! a : Vec3, M = pauliDirectionMatrix a := by
  have h00real : M 0 0 = ((M 0 0).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [h00]
  have h11eq : M 1 1 = -M 0 0 := by
    linear_combination htrace
  have h01decomp :
      M 0 1 = ((M 0 1).re : ℂ) +
        Complex.I * ((M 0 1).im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have h01star :
      star (M 0 1) = ((M 0 1).re : ℂ) -
        Complex.I * ((M 0 1).im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  let a : Vec3 := fun r =>
    if r = 0 then (M 0 1).re
    else if r = 1 then -(M 0 1).im
    else (M 0 0).re
  have ha0 : a 0 = (M 0 1).re := by simp [a]
  have ha1 : a 1 = -(M 0 1).im := by simp [a]
  have ha2 : a 2 = (M 0 0).re := by simp [a]
  have hrepr : M = pauliDirectionMatrix a := by
    ext i j
    fin_cases i <;> fin_cases j
    · show M 0 0 = (a 2 : ℂ)
      rw [ha2, h00real]
      simp
    · show M 0 1 = (a 0 : ℂ) - Complex.I * (a 1 : ℂ)
      rw [h01decomp, ha0, ha1]
      push_cast
      ring
    · show M 1 0 = (a 0 : ℂ) + Complex.I * (a 1 : ℂ)
      rw [h10, h01star, ha0, ha1]
      push_cast
      ring
    · show M 1 1 = -(a 2 : ℂ)
      rw [h11eq, h00real, ha2]
  refine ⟨a, hrepr, ?_⟩
  intro b hb
  have hab : pauliDirectionMatrix a = pauliDirectionMatrix b :=
    hrepr.symm.trans hb
  have h00b := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hab
  have h01b := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hab
  have ha2b : a 2 = b 2 := by
    have h : (a 2 : ℂ) = (b 2 : ℂ) := by
      simpa [pauliDirectionMatrix] using h00b
    exact_mod_cast h
  have ha0b : a 0 = b 0 := by
    have h : (a 0 : ℂ) - Complex.I * (a 1 : ℂ) =
        (b 0 : ℂ) - Complex.I * (b 1 : ℂ) := by
      simpa [pauliDirectionMatrix] using h01b
    have hre := congrArg Complex.re h
    simpa [Complex.mul_re, Complex.I_re, Complex.I_im] using hre
  have ha1b : a 1 = b 1 := by
    have h : (a 0 : ℂ) - Complex.I * (a 1 : ℂ) =
        (b 0 : ℂ) - Complex.I * (b 1 : ℂ) := by
      simpa [pauliDirectionMatrix] using h01b
    have him := congrArg Complex.im h
    have him' : -(a 1) = -(b 1) := by
      simpa [Complex.mul_im, Complex.I_re, Complex.I_im] using him
    linarith
  funext r
  fin_cases r
  · show b 0 = a 0
    exact ha0b.symm
  · show b 1 = a 1
    exact ha1b.symm
  · show b 2 = a 2
    exact ha2b.symm

end

end CRPCRD
