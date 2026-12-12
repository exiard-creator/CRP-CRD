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
        have hsub :
            (⟨B s₁, ⟨s₁, rfl⟩⟩ : Set.range B) =
              ⟨B s₂, ⟨s₂, hobs.symm⟩⟩ := by
          apply Subtype.ext
          exact hobs
        rw [hsub]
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


/-- Any single estimate z for two targets x and y has worst-case
error at least half their mutual distance. -/
theorem twoTarget_worstError_lower_bound
    {E : Type*} [NormedAddCommGroup E]
    (x y z : E) :
    ‖x - y‖ / 2 ≤ max ‖x - z‖ ‖y - z‖ := by
  have htriangle : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
    calc
      ‖x - y‖ = ‖(x - z) + (z - y)‖ := by congr 1 <;> abel
      _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
      _ = ‖x - z‖ + ‖y - z‖ := by
        congr 1
        rw [show z - y = -(y - z) by abel, norm_neg]
  have hx : ‖x - z‖ ≤ max ‖x - z‖ ‖y - z‖ := le_max_left _ _
  have hy : ‖y - z‖ ≤ max ‖x - z‖ ‖y - z‖ := le_max_right _ _
  linarith

/-- Proposition 9.2: if two states have the same readout, every
deterministic predictor based only on that readout incurs worst-case
error at least half the distance between their target values. -/
theorem twoState_prediction_error_lower_bound
    {S Y E : Type*} [NormedAddCommGroup E]
    (B : S → Y) (target : S → E)
    (predictor : Y → E) (s₁ s₂ : S)
    (hobs : B s₁ = B s₂) :
    ‖target s₁ - target s₂‖ / 2 ≤
      max ‖target s₁ - predictor (B s₁)‖
          ‖target s₂ - predictor (B s₂)‖ := by
  rw [hobs]
  exact twoTarget_worstError_lower_bound
    (target s₁) (target s₂) (predictor (B s₂))


/-- A family of admitted evolutions has exact reduced dynamics when
each time-indexed evolution descends to the readout image. -/
def HasExactReducedEvolutionFamily
    {S Y T : Type*} (B : S → Y) (U : T → S → S) : Prop :=
  ∀ t : T, HasExactReducedEvolution B (U t)

/-- Time-uniform observation-fiber criterion: a deterministic
reduced evolution exists at every admitted time exactly when every
observation fiber is preserved by every evolved readout. -/
theorem observationFiber_iff_exactReducedEvolutionFamily
    {S Y T : Type*} (B : S → Y) (U : T → S → S) :
    (∀ t : T, ∀ s₁ s₂ : S, B s₁ = B s₂ →
      B (U t s₁) = B (U t s₂)) ↔
    HasExactReducedEvolutionFamily B U := by
  constructor
  · intro hfiber t
    exact (observationFiber_iff_exactReducedEvolution B (U t)).mp
      (hfiber t)
  · intro h t
    exact (observationFiber_iff_exactReducedEvolution B (U t)).mpr
      (h t)

end CRPCRD.Omnidirectional
