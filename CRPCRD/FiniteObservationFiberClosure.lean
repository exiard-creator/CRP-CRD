import Mathlib

/-!
# Exact predictive closure of a reduced readout

Finite-set-free formulation of Theorem 9.1 in
"Omnidirectional Complementary Relational Dynamics".

A readout admits a deterministic reduced evolution precisely when
its fibers are invariant under the admitted state evolution, as seen
through the readout. The theorem is purely set-theoretic and does
not assume continuity, linearity, or finite-dimensionality.
-/

namespace CRPCRD.Omnidirectional

/-- A state evolution is exactly closed under a readout if there is
a deterministic update on the image of the readout reproducing the
readout of every evolved state. -/
def HasExactReducedEvolution
    {S Y : Type*} (B : S → Y) (U : S → S) : Prop :=
  ∃ R : Set.range B → Set.range B,
    ∀ s : S, (R ⟨B s, ⟨s, rfl⟩⟩).val = B (U s)

/-- The observation-fiber criterion is necessary and sufficient
for an exact deterministic reduced evolution. -/
theorem observationFiber_iff_exactReducedEvolution
    {S Y : Type*} (B : S → Y) (U : S → S) :
    (∀ s₁ s₂ : S, B s₁ = B s₂ →
      B (U s₁) = B (U s₂)) ↔
    HasExactReducedEvolution B U := by
  constructor
  · intro hfiber
    classical
    let R : Set.range B → Set.range B := fun y =>
      ⟨B (U (Classical.choose y.property)),
        ⟨U (Classical.choose y.property), rfl⟩⟩
    refine ⟨R, ?_⟩
    intro s
    have hrepr : B (Classical.choose
        (show ∃ x : S, B x = B s from ⟨s, rfl⟩)) = B s :=
      Classical.choose_spec
        (show ∃ x : S, B x = B s from ⟨s, rfl⟩)
    exact hfiber _ _ hrepr
  · rintro ⟨R, hR⟩ s₁ s₂ hobs
    calc
      B (U s₁) = (R ⟨B s₁, ⟨s₁, rfl⟩⟩).val := (hR s₁).symm
      _ = (R ⟨B s₂, ⟨s₂, hobs.symm⟩⟩).val := by
        simp [hobs]
      _ = B (U s₂) := hR s₂

/-- A readout that identifies two states with different evolved
readouts cannot have an exact deterministic reduced evolution. -/
theorem no_exactReducedEvolution_of_fiber_collision
    {S Y : Type*} (B : S → Y) (U : S → S)
    (s₁ s₂ : S) (hobs : B s₁ = B s₂)
    (hfuture : B (U s₁) ≠ B (U s₂)) :
    ¬ HasExactReducedEvolution B U := by
  intro h
  have hfiber := (observationFiber_iff_exactReducedEvolution B U).mpr h
  exact hfuture (hfiber s₁ s₂ hobs)

/-- If the observation map is injective, every state evolution
induces an exact deterministic evolution on the readout image. -/
theorem exactReducedEvolution_of_injective
    {S Y : Type*} (B : S → Y) (U : S → S)
    (hinj : Function.Injective B) :
    HasExactReducedEvolution B U := by
  apply (observationFiber_iff_exactReducedEvolution B U).mp
  intro s₁ s₂ h
  exact congrArg B (congrArg U (hinj h))

/-- Identity evolution always descends to the readout image,
regardless of whether the readout is injective. -/
theorem identityEvolution_hasExactReducedEvolution
    {S Y : Type*} (B : S → Y) :
    HasExactReducedEvolution B id := by
  apply (observationFiber_iff_exactReducedEvolution B id).mp
  intro s₁ s₂ h
  exact h

end CRPCRD.Omnidirectional
