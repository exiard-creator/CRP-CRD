import Mathlib

/-!
# Observation kernels and future readouts

Abstract linear-map formalizations of Theorem 6.2 and Proposition 6.3
in Section 6, "Observation Fibers and Zero-State Replacement", of
"Complementary Relational Dynamics and Three-Dimensional Closure".

The results distinguish an initially invisible state that later becomes
visible from a state whose observation-kernel membership is preserved
by every allowed evolution.

No ordering or positivity structure on the time index, topology,
continuity, semigroup law, differential equation, or physical
realization of the evolution family is assumed here.
-/

namespace CRPCRD

variable {R V W T : Type*}
variable [Semiring R]
variable [AddCommMonoid V] [Module R V]
variable [AddCommMonoid W] [Module R W]

/--
Future-readout test (Theorem 6.2).

If a state is initially in the kernel of a linear observation, but one
allowed linear evolution makes its readout nonzero, then replacing the
state by zero changes the later readout in that same observation channel.
-/
theorem futureReadout_test
    (U : T → V →ₗ[R] V)
    (B : V →ₗ[R] W)
    (σ : V) (tstar : T)
    (hσ : σ ∈ LinearMap.ker B)
    (hfuture : B (U tstar σ) ≠ 0) :
    B σ = 0 ∧ B (U tstar σ) ≠ B (U tstar 0) := by
  constructor
  · exact LinearMap.mem_ker.mp hσ
  · simpa using hfuture

/--
Invariant-kernel boundary (Proposition 6.3).

If every allowed evolution maps the observation kernel into itself,
then no state initially in that kernel can become visible through
the same observation channel.
-/
theorem invariantKernel_hides_future_readout
    (U : T → V →ₗ[R] V)
    (B : V →ₗ[R] W)
    (hInv : ∀ t σ, σ ∈ LinearMap.ker B →
      U t σ ∈ LinearMap.ker B) :
    ∀ t σ, σ ∈ LinearMap.ker B → B (U t σ) = 0 := by
  intro t σ hσ
  exact LinearMap.mem_ker.mp (hInv t σ hσ)

/--
Exact characterization of kernel invariance.

Preservation of the observation kernel by every allowed evolution is
equivalent to vanishing of every later readout for every initially
kernel-valued state. This is the converse as well as the forward
implication recorded above.
-/
theorem invariantKernel_iff_futureReadouts_zero
    (U : T → V →ₗ[R] V)
    (B : V →ₗ[R] W) :
    (∀ t σ, σ ∈ LinearMap.ker B →
      U t σ ∈ LinearMap.ker B) ↔
    (∀ t σ, σ ∈ LinearMap.ker B → B (U t σ) = 0) := by
  constructor
  · exact invariantKernel_hides_future_readout U B
  · intro h t σ hσ
    exact LinearMap.mem_ker.mpr (h t σ hσ)

/--
A single nonzero future readout from an initially invisible state
certifies failure of kernel invariance.
-/
theorem nonzero_futureReadout_breaks_invariance
    (U : T → V →ₗ[R] V)
    (B : V →ₗ[R] W)
    (σ : V) (tstar : T)
    (hσ : σ ∈ LinearMap.ker B)
    (hfuture : B (U tstar σ) ≠ 0) :
    ¬ (∀ t σ, σ ∈ LinearMap.ker B →
      U t σ ∈ LinearMap.ker B) := by
  intro hInv
  have hzero : B (U tstar σ) = 0 :=
    LinearMap.mem_ker.mp (hInv tstar σ hσ)
  exact hfuture hzero

/--
Separation of two states in the same initial observation fiber.

If two states have equal initial readout but different readouts after
one allowed evolution, their difference is initially invisible and
becomes visible under that evolution.
-/
theorem sameFiber_future_separation
    [Ring R] [AddCommGroup V] [AddCommGroup W]
    (U : T → V →ₗ[R] V)
    (B : V →ₗ[R] W)
    (σ₁ σ₂ : V) (tstar : T)
    (hinitial : B σ₁ = B σ₂)
    (hfuture : B (U tstar σ₁) ≠ B (U tstar σ₂)) :
    B (σ₁ - σ₂) = 0 ∧
      B (U tstar (σ₁ - σ₂)) ≠ 0 := by
  constructor
  · rw [map_sub, hinitial, sub_self]
  · have hdiff : B (U tstar σ₁ - U tstar σ₂) ≠ 0 :=
      sub_ne_zero.mpr hfuture
    simpa only [map_sub] using hdiff

/--
A linear evolution that separates one observation fiber cannot
preserve the observation kernel.
-/
theorem sameFiber_separation_breaks_invariance
    [Ring R] [AddCommGroup V] [AddCommGroup W]
    (U : T → V →ₗ[R] V)
    (B : V →ₗ[R] W)
    (σ₁ σ₂ : V) (tstar : T)
    (hinitial : B σ₁ = B σ₂)
    (hfuture : B (U tstar σ₁) ≠ B (U tstar σ₂)) :
    ¬ (∀ t σ, σ ∈ LinearMap.ker B →
      U t σ ∈ LinearMap.ker B) := by
  obtain ⟨hzero, hvisible⟩ :=
    sameFiber_future_separation U B σ₁ σ₂ tstar hinitial hfuture
  intro hInv
  have hhidden :
      B (U tstar (σ₁ - σ₂)) = 0 :=
    LinearMap.mem_ker.mp
      (hInv tstar (σ₁ - σ₂) (LinearMap.mem_ker.mpr hzero))
  exact hvisible hhidden

/--
Two states have the same observation exactly when their difference
belongs to the kernel of the observation map. Thus every nonempty
observation fiber is a translate of the kernel.
-/
theorem sameObservation_iff_difference_mem_kernel
    [Ring R] [AddCommGroup V] [AddCommGroup W]
    (B : V →ₗ[R] W) (σ₁ σ₂ : V) :
    B σ₁ = B σ₂ ↔ σ₁ - σ₂ ∈ LinearMap.ker B := by
  constructor
  · intro h
    apply LinearMap.mem_ker.mpr
    rw [map_sub, h, sub_self]
  · intro h
    have hzero : B (σ₁ - σ₂) = 0 :=
      LinearMap.mem_ker.mp h
    have hsub : B σ₁ - B σ₂ = 0 := by
      simpa only [map_sub] using hzero
    exact sub_eq_zero.mp hsub

/--
A state lies in the observation fiber of σ₀ exactly when its
difference from σ₀ lies in the observation kernel.
-/
theorem observationFiber_eq_translate_kernel
    [Ring R] [AddCommGroup V] [AddCommGroup W]
    (B : V →ₗ[R] W) (σ σ₀ : V) :
    B σ = B σ₀ ↔ σ - σ₀ ∈ LinearMap.ker B :=
  sameObservation_iff_difference_mem_kernel B σ σ₀

end CRPCRD
