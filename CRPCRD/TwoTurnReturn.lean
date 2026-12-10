import Mathlib

/-!
# Finite spinor two-turn return and relational readout

This module formalizes the finite-dimensional algebraic core of
Sections 3.1–3.4 of "Omnidirectional Complementary Relational
Dynamics".

A real-linear complex structure on a two-component complex spinor
space is supplied explicitly. The half-angle action is then defined
by the declared physical-angle-to-internal-angle rule. Its values at
zero, one full frame turn, and two full frame turns are proved.

The interferometric readout retains a coherent reference. Its
one-turn and two-turn values differ exactly by the sign of the real
cross term. This is a finite algebraic model: it does not construct
the topological double cover SU(2) → SO(3), a spin structure, or a
principal/associated bundle.
-/

namespace CRPCRD.Omnidirectional

/-- A two-component complex spinor, represented by its components. -/
abbrev Spinor2 := ℂ × ℂ

/-- A real-linear complex structure on the finite spinor space. -/
structure SpinorComplexStructure where
  exchange : Spinor2 →ₗ[ℝ] Spinor2
  square_neg : ∀ ψ, exchange (exchange ψ) = -ψ

/--
The half-angle action associated with a declared complex structure.
The parameter θ is the physical frame angle; the internal angle is θ/2.
-/
def halfAngleLift (J : SpinorComplexStructure) (θ : ℝ)
    (ψ : Spinor2) : Spinor2 :=
  (Real.cos (θ / 2)) • ψ +
    (Real.sin (θ / 2)) • J.exchange ψ

/-- At zero physical angle, the half-angle action is the identity. -/
theorem halfAngleLift_zero (J : SpinorComplexStructure)
    (ψ : Spinor2) :
    halfAngleLift J 0 ψ = ψ := by
  simp [halfAngleLift]

/-- A 2π physical frame turn changes the lifted spinor's sign. -/
theorem halfAngleLift_two_pi (J : SpinorComplexStructure)
    (ψ : Spinor2) :
    halfAngleLift J (2 * Real.pi) ψ = -ψ := by
  have harg : (2 * Real.pi) / 2 = Real.pi := by ring
  simp [halfAngleLift, harg]

/-- A 4π physical frame turn returns the lifted spinor. -/
theorem halfAngleLift_four_pi (J : SpinorComplexStructure)
    (ψ : Spinor2) :
    halfAngleLift J (4 * Real.pi) ψ = ψ := by
  have harg : (4 * Real.pi) / 2 = 2 * Real.pi := by ring
  simp [halfAngleLift, harg]

/-- The finite spinor norm squared. -/
def spinorNormSq (ψ : Spinor2) : ℝ :=
  ψ.1.re ^ 2 + ψ.1.im ^ 2 +
    ψ.2.re ^ 2 + ψ.2.im ^ 2

/-- The real part of the standard complex inner product. -/
def spinorRealPairing (r ψ : Spinor2) : ℝ :=
  r.1.re * ψ.1.re + r.1.im * ψ.1.im +
    r.2.re * ψ.2.re + r.2.im * ψ.2.im

/-- The interference intensity of a reference spinor and a state spinor. -/
def spinorReferenceIntensity (r ψ : Spinor2) : ℝ :=
  spinorNormSq (r.1 + ψ.1, r.2 + ψ.2)

/-- The reference intensity after the one-turn sign change. -/
def spinorReferenceIntensityOneTurn (r ψ : Spinor2) : ℝ :=
  spinorNormSq (r.1 - ψ.1, r.2 - ψ.2)

/--
Expansion of the coherent-reference intensity before a frame turn.
The cross term is twice the real part of the reference-state pairing.
-/
theorem spinorReferenceIntensity_eq
    (r ψ : Spinor2) :
    spinorReferenceIntensity r ψ =
      spinorNormSq r + spinorNormSq ψ +
        2 * spinorRealPairing r ψ := by
  simp [spinorReferenceIntensity, spinorNormSq,
    spinorRealPairing, Complex.add_re, Complex.add_im] <;> ring

/--
After one full frame turn, the lifted spinor changes sign and the
interference cross term reverses.
-/
theorem spinorReferenceIntensityOneTurn_eq
    (r ψ : Spinor2) :
    spinorReferenceIntensityOneTurn r ψ =
      spinorNormSq r + spinorNormSq ψ -
        2 * spinorRealPairing r ψ := by
  simp [spinorReferenceIntensityOneTurn, spinorNormSq,
    spinorRealPairing, Complex.sub_re, Complex.sub_im] <;> ring

/-- The spinor norm is unchanged by the one-turn sign change. -/
theorem spinorNormSq_neg (ψ : Spinor2) :
    spinorNormSq (-ψ) = spinorNormSq ψ := by
  simp [spinorNormSq, Complex.neg_re, Complex.neg_im]

/--
The one-turn and zero-turn reference intensities differ whenever
the retained reference cross term is nonzero.
-/
theorem spinorReferenceIntensityOneTurn_ne_of_pairing_ne_zero
    (r ψ : Spinor2)
    (hpair : spinorRealPairing r ψ ≠ 0) :
    spinorReferenceIntensityOneTurn r ψ ≠
      spinorReferenceIntensity r ψ := by
  rw [spinorReferenceIntensityOneTurn_eq,
    spinorReferenceIntensity_eq]
  intro h
  have hzero : 4 * spinorRealPairing r ψ = 0 := by linarith
  exact hpair (mul_eq_zero.mp hzero |>.resolve_left (by norm_num))

end CRPCRD.Omnidirectional
