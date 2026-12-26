import Mathlib

namespace CRPCRD

/-- Finite-coordinate form of the compatible field-generator identity.
If the pair rotation J squares to -1 and commutes with the real spatial
frequency operator Ω, then the composed first-order generator JΩ squares
to -Ω². This is the algebraic second-order identity underlying the wave
equation; no continuum Laplacian or dispersion law is inferred. -/
theorem finiteCompatibleFieldGenerator_second_order_identity
    {n : ℕ}
    (J Ω : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hJ : ∀ x, J (J x) = -x)
    (hcomm : ∀ x, J (Ω x) = Ω (J x))
    (x : Fin n → ℝ) :
    J (Ω (J (Ω x))) = -Ω (Ω x) := by
  calc
    J (Ω (J (Ω x))) = J (J (Ω (Ω x))) := by
      rw [← hcomm (Ω x)]
    _ = -Ω (Ω x) := hJ (Ω (Ω x))

end CRPCRD
