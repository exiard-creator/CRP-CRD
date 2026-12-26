import Mathlib
import CRPCRD.CrossProduct

/-!
# Finite classification of unbiased binary qubit observables

Finite-coordinate formalization of Proposition 16.4, equation (170), in
Section 16 of the CRP/CRD paper.

The hypotheses (Hermiticity, zero trace, and involutivity) remain explicit
on the theorem. The proof extracts the three real coordinates from the
matrix entries and proves uniqueness by comparing entries.

UNVERIFIED: this file has not yet been checked by the project's
Lean 4.19.0 / Mathlib 4.19.0 build.
-/

namespace CRPCRD

open SpatialClosure

/-- The matrix of the Pauli observable in the real direction a,
using the convention σ(a) = a₀σₓ + a₁σᵧ + a₂σ_z. -/
def finitePauliDirectionMatrix (a : Vec3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = 0 then
      if j = 0 then (a 2 : ℂ)
      else (a 0 : ℂ) - Complex.I * (a 1 : ℂ)
    else
      if j = 0 then (a 0 : ℂ) + Complex.I * (a 1 : ℂ)
      else -(a 2 : ℂ)

/-- Every Hermitian, traceless, involutive 2×2 complex matrix is
represented by a unique unit vector in ℝ³.

This is the finite matrix statement of Proposition 16.4 (equation (170)).
-/
theorem finiteQubitPauliDirection_existsUnique
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : A.IsHermitian)
    (hTrace : Matrix.trace A = 0)
    (hInvol : A * A = 1) :
    ∃! a : Vec3,
      normSq3 a = 1 ∧ A = finitePauliDirectionMatrix a := by
  classical
  let p : ℝ := (A 0 0).re
  let z : ℂ := A 0 1
  let a : Vec3 := ![z.re, -z.im, p]

  have h00 : star (A 0 0) = A 0 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hHerm
    simpa using h
  have h10 : star (A 0 1) = A 1 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hHerm
    simpa using h
  have hpIm : (A 0 0).im = 0 := by
    have h := congrArg Complex.im h00
    simp at h
    linarith
  have h00_eq : A 0 0 = (p : ℂ) := by
    apply Complex.ext
    · simp [p]
    · simp [hpIm]
  have hTrace' : A 0 0 + A 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_succ] using hTrace
  have h11_eq : A 1 1 = -(p : ℂ) := by
    rw [h00_eq] at hTrace'
    linear_combination hTrace'
  have h10_eq : A 1 0 = star z := by
    simpa [z] using h10.symm

  have hInvol00 : (A * A) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hInvol
  have hSquare : (p : ℂ) * (p : ℂ) + z * star z = 1 := by
    have h := hInvol00
    simp [Matrix.mul_apply, Fin.sum_univ_succ, h00_eq, h10_eq,
      Matrix.one_apply] at h
    simpa [z] using h
  have hReal : p * p + z.re * z.re + z.im * z.im = 1 := by
    have hr := congrArg Complex.re hSquare
    simp [Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] at hr
    linarith [hr]
  have hUnit : normSq3 a = 1 := by
    simp [normSq3, dot3, a]
    nlinarith [hReal]

  have hMatrix : A = finitePauliDirectionMatrix a := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [finitePauliDirectionMatrix, a, h00_eq]
    · apply Complex.ext <;>
        simp [finitePauliDirectionMatrix, a, z, Complex.mul_re, Complex.mul_im]
    · apply Complex.ext <;>
        simp [finitePauliDirectionMatrix, a, z, h10_eq,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    · simp [finitePauliDirectionMatrix, a, h11_eq]

  refine ⟨a, ⟨hUnit, hMatrix⟩, ?_⟩
  intro b hb
  have hEq : finitePauliDirectionMatrix a =
      finitePauliDirectionMatrix b := hMatrix.symm.trans hb.2
  have h22 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hEq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) hEq
  have h01im := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) hEq
  have h2 : a 2 = b 2 := by
    simpa [finitePauliDirectionMatrix] using h22
  have h0 : a 0 = b 0 := by
    simpa [finitePauliDirectionMatrix] using h01
  have h1 : a 1 = b 1 := by
    simpa [finitePauliDirectionMatrix] using h01im
  ext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

end CRPCRD
