import Mathlib
import CRPCRD.SingletCorrelation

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

noncomputable section

/-- A two-component complex spinor, represented by its components. -/
abbrev Spinor2 := ℂ × ℂ

/-- A Pauli-axis generator Jₙ = −i σ(n) acting on a one-qubit spinor. -/
def pauliAxisExchange (n : SpatialClosure.Vec3) (ψ : Spinor2) : Spinor2 :=
  (-Complex.I) • pauliDirectionAction n ψ

/-- The Pauli action is complex-linear in the spinor argument. -/
theorem pauliDirectionAction_complex_smul
    (n : SpatialClosure.Vec3) (z : ℂ) (ψ : Spinor2) :
    pauliDirectionAction n (z • ψ) =
      z • pauliDirectionAction n ψ := by
  ext <;>
    simp [pauliDirectionAction, mul_add, mul_assoc,
      mul_comm, mul_left_comm] <;> ring

/-- A real-linear complex structure on the finite spinor space. -/
structure SpinorComplexStructure where
  exchange : Spinor2 →ₗ[ℝ] Spinor2
  square_neg : ∀ ψ, exchange (exchange ψ) = -ψ

/-- A unit Pauli direction defines a real-linear complex structure
Jₙ = −iσ(n), whose square is −I. -/
def pauliAxisComplexStructure
    (n : SpatialClosure.Vec3) (hn : SpatialClosure.normSq3 n = 1) :
    SpinorComplexStructure where
  exchange := {
    toFun := pauliAxisExchange n
    map_add' := by
      intro ψ φ
      ext <;>
        simp [pauliAxisExchange, pauliDirectionAction, smul_add] <;> ring
    map_smul' := by
      intro r ψ
      ext <;>
        simp [pauliAxisExchange, pauliDirectionAction,
          Complex.ofReal_mul, mul_assoc, mul_comm, mul_left_comm] <;> ring
  }
  square_neg := by
    intro ψ
    change (-Complex.I) •
      pauliDirectionAction n ((-Complex.I) • pauliDirectionAction n ψ) = -ψ
    rw [pauliDirectionAction_complex_smul, pauliDirectionAction_square, hn]
    ext <;> simp [smul_smul, Complex.I_sq] <;> ring

/--
The half-angle action associated with a declared complex structure.
The parameter θ is the physical frame angle; the internal angle is θ/2.
-/
def halfAngleLift (J : SpinorComplexStructure) (θ : ℝ)
    (ψ : Spinor2) : Spinor2 :=
  (Real.cos (θ / 2)) • ψ +
    (Real.sin (θ / 2)) • J.exchange ψ

/--
The half-angle actions compose according to addition of physical
frame angles. The complex-structure identity J² = -I is essential
for this one-parameter action law.
-/
theorem halfAngleLift_add (J : SpinorComplexStructure)
    (θ φ : ℝ) (ψ : Spinor2) :
    halfAngleLift J θ (halfAngleLift J φ ψ) =
      halfAngleLift J (θ + φ) ψ := by
  have hangle : (θ + φ) / 2 = θ / 2 + φ / 2 := by ring
  unfold halfAngleLift
  rw [hangle, Real.cos_add, Real.sin_add]
  simp only [map_add, map_smul, smul_add,
    add_smul, smul_smul, J.square_neg]
  module

/-- At zero physical angle, the half-angle action is the identity. -/
theorem halfAngleLift_zero (J : SpinorComplexStructure)
    (ψ : Spinor2) :
    halfAngleLift J 0 ψ = ψ := by
  simp [halfAngleLift]

/-- Every half-angle spinor action is invertible, with the action at
negative physical angle giving both a left and a right inverse.
The only structural assumption is the declared real-linear complex
structure whose square is minus the identity. -/
theorem halfAngleLift_inverse (J : SpinorComplexStructure)
    (θ : ℝ) (ψ : Spinor2) :
    halfAngleLift J (-θ) (halfAngleLift J θ ψ) = ψ ∧
      halfAngleLift J θ (halfAngleLift J (-θ) ψ) = ψ := by
  constructor
  · have h := halfAngleLift_add J (-θ) θ ψ
    rw [show -θ + θ = 0 by ring, halfAngleLift_zero] at h
    exact h
  · have h := halfAngleLift_add J θ (-θ) ψ
    rw [show θ + -θ = 0 by ring, halfAngleLift_zero] at h
    exact h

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

/-- The half-angle spinor action is globally anti-periodic under
a physical 2π shift and periodic under a physical 4π shift, at every
starting angle. Thus the sign change is not restricted to the
zero-angle initial condition.

**Assumptions:** a real-linear complex structure on the finite
two-component spinor space, with square equal to minus the identity,
and arbitrary real angle and spinor. -/
theorem halfAngleLift_shift_periodicity
    (J : SpinorComplexStructure) (θ : ℝ) (ψ : Spinor2) :
    halfAngleLift J (θ + 2 * Real.pi) ψ =
        -halfAngleLift J θ ψ ∧
      halfAngleLift J (θ + 4 * Real.pi) ψ =
        halfAngleLift J θ ψ := by
  constructor
  · calc
      halfAngleLift J (θ + 2 * Real.pi) ψ =
          halfAngleLift J θ
            (halfAngleLift J (2 * Real.pi) ψ) := by
              rw [halfAngleLift_add]
      _ = halfAngleLift J θ (-ψ) := by
            rw [halfAngleLift_two_pi]
      _ = -halfAngleLift J θ ψ := by
            simp [halfAngleLift]
            abel
  · calc
      halfAngleLift J (θ + 4 * Real.pi) ψ =
          halfAngleLift J θ
            (halfAngleLift J (4 * Real.pi) ψ) := by
              rw [halfAngleLift_add]
      _ = halfAngleLift J θ ψ := by
            rw [halfAngleLift_four_pi]

/-- Repeated physical frame turns obey an exact integer-parity law.
An arbitrary natural number of full 2π turns multiplies the lifted
spinor by the scalar (-1)^n, uniformly for every starting angle.
This strengthens the one-turn sign flip and two-turn return
statements by determining the result for every finite number of turns.

**Assumptions:** a real-linear complex structure on the finite
two-component spinor space with square equal to minus the identity,
a natural number of full turns, an arbitrary real starting angle,
and an arbitrary spinor. -/
theorem halfAngleLift_integer_turn_parity
    (J : SpinorComplexStructure) (n : ℕ) (θ : ℝ) (ψ : Spinor2) :
    halfAngleLift J (θ + (n : ℝ) * (2 * Real.pi)) ψ =
      ((-1 : ℝ) ^ n) • halfAngleLift J θ ψ := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hangle :
          θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [hangle, ← halfAngleLift_add]
      rw [halfAngleLift_two_pi]
      have hneg (φ : ℝ) (χ : Spinor2) :
          halfAngleLift J φ (-χ) = -halfAngleLift J φ χ := by
        simp [halfAngleLift]
        abel
      rw [hneg, ih, pow_succ]
      simp [smul_smul]

/--
The ordinary complex-exchange action uses the parameter itself,
rather than the physical-frame half-angle.
-/
def ordinaryAngleAction (J : SpinorComplexStructure) (φ : ℝ)
    (ψ : Spinor2) : Spinor2 :=
  (Real.cos φ) • ψ + (Real.sin φ) • J.exchange ψ

/-- The ordinary angle action is the half-angle action with the
physical angle set to twice the phase parameter. -/
theorem ordinaryAngleAction_eq_halfAngleLift
    (J : SpinorComplexStructure) (φ : ℝ) (ψ : Spinor2) :
    ordinaryAngleAction J φ ψ = halfAngleLift J (2 * φ) ψ := by
  have hangle : (2 * φ) / 2 = φ := by ring
  simp [ordinaryAngleAction, halfAngleLift, hangle]

/-- The ordinary complex-exchange action obeys the additive
one-parameter composition law. -/
theorem ordinaryAngleAction_add
    (J : SpinorComplexStructure) (φ ψ : ℝ) (χ : Spinor2) :
    ordinaryAngleAction J φ (ordinaryAngleAction J ψ χ) =
      ordinaryAngleAction J (φ + ψ) χ := by
  rw [ordinaryAngleAction_eq_halfAngleLift,
    ordinaryAngleAction_eq_halfAngleLift,
    ordinaryAngleAction_eq_halfAngleLift]
  rw [halfAngleLift_add]
  congr 1
  ring

/-- Ordinary complex exchange changes sign at a phase angle π. -/
theorem ordinaryAngleAction_pi
    (J : SpinorComplexStructure) (ψ : Spinor2) :
    ordinaryAngleAction J Real.pi ψ = -ψ := by
  simp [ordinaryAngleAction]

/-- Ordinary complex exchange returns after a 2π phase cycle. -/
theorem ordinaryAngleAction_two_pi
    (J : SpinorComplexStructure) (ψ : Spinor2) :
    ordinaryAngleAction J (2 * Real.pi) ψ = ψ := by
  simp [ordinaryAngleAction]

/-- Ordinary complex exchange changes sign at π, whereas the
half-angle frame action changes sign at a physical 2π turn. -/
theorem ordinaryAngleAction_pi_eq_halfAngleLift_two_pi
    (J : SpinorComplexStructure) (ψ : Spinor2) :
    ordinaryAngleAction J Real.pi ψ =
      halfAngleLift J (2 * Real.pi) ψ := by
  rw [ordinaryAngleAction_eq_halfAngleLift]

/-- The same complex structure therefore has distinct return
parameters depending on whether its argument is a phase angle or
half of a physical frame angle. -/
theorem ordinary_and_frame_two_turn_distinction
    (J : SpinorComplexStructure) (ψ : Spinor2) :
    ordinaryAngleAction J (2 * Real.pi) ψ = ψ ∧
    halfAngleLift J (2 * Real.pi) ψ = -ψ ∧
    halfAngleLift J (4 * Real.pi) ψ = ψ := by
  exact ⟨ordinaryAngleAction_two_pi J ψ,
    halfAngleLift_two_pi J ψ, halfAngleLift_four_pi J ψ⟩

/-- The Pauli-axis half-angle lift changes sign after one 2π frame turn. -/
theorem pauliAxisHalfAngle_two_pi
    (n : SpatialClosure.Vec3) (hn : SpatialClosure.normSq3 n = 1)
    (ψ : Spinor2) :
    halfAngleLift (pauliAxisComplexStructure n hn)
      (2 * Real.pi) ψ = -ψ :=
  halfAngleLift_two_pi (pauliAxisComplexStructure n hn) ψ

/-- The Pauli-axis half-angle lift returns after a 4π frame turn. -/
theorem pauliAxisHalfAngle_four_pi
    (n : SpatialClosure.Vec3) (hn : SpatialClosure.normSq3 n = 1)
    (ψ : Spinor2) :
    halfAngleLift (pauliAxisComplexStructure n hn)
      (4 * Real.pi) ψ = ψ :=
  halfAngleLift_four_pi (pauliAxisComplexStructure n hn) ψ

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
Interferometric intensity after applying the half-angle action to
the signal branch while retaining a fixed reference branch.
-/
def spinorReferenceIntensityAt
    (J : SpinorComplexStructure) (θ : ℝ)
    (r ψ : Spinor2) : ℝ :=
  spinorNormSq
    (r.1 + (halfAngleLift J θ ψ).1,
     r.2 + (halfAngleLift J θ ψ).2)

/-- At 2π, the reference readout is the one-turn sign-reversed value. -/
theorem spinorReferenceIntensityAt_two_pi
    (J : SpinorComplexStructure) (r ψ : Spinor2) :
    spinorReferenceIntensityAt J (2 * Real.pi) r ψ =
      spinorReferenceIntensityOneTurn r ψ := by
  simp [spinorReferenceIntensityAt, spinorReferenceIntensityOneTurn,
    halfAngleLift_two_pi, sub_eq_add_neg]

/-- At 4π, the reference readout returns to its initial value. -/
theorem spinorReferenceIntensityAt_four_pi
    (J : SpinorComplexStructure) (r ψ : Spinor2) :
    spinorReferenceIntensityAt J (4 * Real.pi) r ψ =
      spinorReferenceIntensity r ψ := by
  simp [spinorReferenceIntensityAt, spinorReferenceIntensity,
    halfAngleLift_four_pi]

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
The one-turn and zero-turn reference intensities agree exactly when
the real reference cross term vanishes.
-/
theorem spinorReferenceIntensityOneTurn_eq_iff_pairing_eq_zero
    (r ψ : Spinor2) :
    spinorReferenceIntensityOneTurn r ψ =
      spinorReferenceIntensity r ψ ↔
      spinorRealPairing r ψ = 0 := by
  rw [spinorReferenceIntensityOneTurn_eq, spinorReferenceIntensity_eq]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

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

/-- The coherent reference intensity at one turn differs from that at
two turns exactly when the retained real cross term is nonzero. -/
theorem spinorReferenceIntensityAt_two_pi_ne_four_pi_iff_pairing_ne_zero
    (J : SpinorComplexStructure) (r ψ : Spinor2) :
    spinorReferenceIntensityAt J (2 * Real.pi) r ψ ≠
      spinorReferenceIntensityAt J (4 * Real.pi) r ψ ↔
      spinorRealPairing r ψ ≠ 0 := by
  rw [spinorReferenceIntensityAt_two_pi,
    spinorReferenceIntensityAt_four_pi]
  constructor
  · intro h hzero
    apply h
    rw [spinorReferenceIntensityOneTurn_eq,
      spinorReferenceIntensity_eq, hzero]
    ring
  · exact spinorReferenceIntensityOneTurn_ne_of_pairing_ne_zero r ψ

/-- A quadratic norm readout cannot distinguish the one-turn sign
change from the original spinor. -/
theorem spinorNormSq_one_turn_eq (ψ : Spinor2) :
    spinorNormSq (-ψ) = spinorNormSq ψ :=
  spinorNormSq_neg ψ

/-- The two-turn reference intensity is exactly the initial intensity. -/
theorem spinorReferenceIntensityAt_two_turn_return
    (J : SpinorComplexStructure) (r ψ : Spinor2) :
    spinorReferenceIntensityAt J (4 * Real.pi) r ψ =
      spinorReferenceIntensity r ψ :=
  spinorReferenceIntensityAt_four_pi J r ψ


/-- The coherent reference intensity after any finite number of
physical 2π frame turns has an exact parity-weighted interference
formula. The reference and signal populations remain unchanged;
only the real cross term is multiplied by the spinor's integer-turn
parity.

**Assumptions:** a real-linear complex structure on the finite
two-component spinor space with square equal to minus the identity,
a natural number of physical frame turns, and arbitrary reference
and signal spinors. No normalization or nonzero-pairing condition
is imposed. -/
theorem spinorReferenceIntensityAt_integer_turn_parity_formula
    (J : SpinorComplexStructure) (n : ℕ) (r ψ : Spinor2) :
    spinorReferenceIntensityAt J ((n : ℝ) * (2 * Real.pi)) r ψ =
      spinorNormSq r + spinorNormSq ψ +
        2 * ((-1 : ℝ) ^ n) * spinorRealPairing r ψ := by
  rw [spinorReferenceIntensityAt]
  rw [show (n : ℝ) * (2 * Real.pi) =
      0 + (n : ℝ) * (2 * Real.pi) by ring]
  rw [halfAngleLift_integer_turn_parity]
  simp only [halfAngleLift_zero, one_smul]
  have hs : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [spinorNormSq, spinorRealPairing, Prod.smul_fst,
    Prod.smul_snd, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [hs]



/-- Two finite physical-turn readouts agree exactly when the two
turn counts have the same parity or the retained reference-signal
real pairing vanishes. Thus any distinction between two turn counts
is entirely an interference effect, and occurs precisely when their
parities differ and the reference pairing is nonzero.

**Assumptions:** a real-linear complex structure on the finite
two-component spinor space whose square is minus the identity,
arbitrary natural turn counts, and arbitrary reference and signal
spinors. No normalization or nonzero-pairing assumption is imposed. -/
theorem spinorReferenceIntensityAt_turn_pair_eq_iff_same_parity_or_zero_pairing
    (J : SpinorComplexStructure) (n m : ℕ) (r ψ : Spinor2) :
    spinorReferenceIntensityAt J ((n : ℝ) * (2 * Real.pi)) r ψ =
        spinorReferenceIntensityAt J ((m : ℝ) * (2 * Real.pi)) r ψ ↔
      ((-1 : ℝ) ^ n = (-1 : ℝ) ^ m ∨
        spinorRealPairing r ψ = 0) := by
  rw [spinorReferenceIntensityAt_integer_turn_parity_formula,
    spinorReferenceIntensityAt_integer_turn_parity_formula]
  constructor
  · intro h
    have hprod :
        (((-1 : ℝ) ^ n) - ((-1 : ℝ) ^ m)) *
          spinorRealPairing r ψ = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with hparity | hpair
    · exact Or.inl (sub_eq_zero.mp hparity)
    · exact Or.inr hpair
  · rintro (hparity | hpair)
    · rw [hparity]
    · rw [hpair]
      ring


end

end CRPCRD.Omnidirectional
