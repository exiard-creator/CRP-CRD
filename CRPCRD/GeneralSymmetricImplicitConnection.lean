import Mathlib

/-!
# General symmetric implicit connection damping

This file isolates a finite-step consequence of the positive-definite
connection matrix in Theorem 11.1 of
"Omnidirectional Complementary Relational Dynamics".

The result is stated on a real inner-product space and does not assume
that the self-adjoint positive operator is diagonal or that its matrix
has a small absolute row sum. It proves an energy identity for one
implicit-Euler resolvent step. It does not construct the resolvent,
prove the continuous trace-class ODE, or establish the full coupled
kernel–connection well-posedness theorem.
-/

namespace CRPCRD.Omnidirectional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact energy identity for one implicit-Euler step
x = y + τ K y, where K is self-adjoint. -/
theorem symmetricImplicitConnection_energy_identity
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (τ : ℝ) (y : E) :
    @inner ℝ E _ (K (y + τ • K y)) (y + τ • K y) =
      @inner ℝ E _ (K y) y
        + (2 * τ) * @inner ℝ E _ (K y) (K y)
        + τ ^ 2 * @inner ℝ E _ (K (K y)) (K y) := by
  have hmap : K (y + τ • K y) = K y + τ • K (K y) := by
    simp
  rw [hmap]
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have hcross : @inner ℝ E _ (K (K y)) y =
      @inner ℝ E _ (K y) (K y) := by
    rw [hK (K y) y]
  rw [hcross]
  ring

/-- For a positive-semidefinite self-adjoint connection operator,
the implicit-Euler resolvent step cannot decrease its K-energy. -/
theorem symmetricImplicitConnection_energy_le
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) (y : E) :
    @inner ℝ E _ (K y) y ≤
      @inner ℝ E _ (K (y + τ • K y)) (y + τ • K y) := by
  rw [symmetricImplicitConnection_energy_identity K hK τ y]
  have hnorm : 0 ≤ @inner ℝ E _ (K y) (K y) := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hlast : 0 ≤ @inner ℝ E _ (K (K y)) (K y) :=
    hpos (K y)
  have hmiddle : 0 ≤ (2 * τ) * @inner ℝ E _ (K y) (K y) :=
    mul_nonneg (mul_nonneg (by norm_num) hτ) hnorm
  have htail : 0 ≤ τ ^ 2 * @inner ℝ E _ (K (K y)) (K y) :=
    mul_nonneg (sq_nonneg τ) hlast
  linarith


/-- The same implicit-Euler step is contractive in the ambient
Hilbert norm: the squared norm of the old state is the squared norm
of the new state plus nonnegative damping terms. -/
theorem symmetricImplicitConnection_inner_norm_identity
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (τ : ℝ) (y : E) :
    @inner ℝ E _ (y + τ • K y) (y + τ • K y) =
      @inner ℝ E _ y y
        + (2 * τ) * @inner ℝ E _ (K y) y
        + τ ^ 2 * @inner ℝ E _ (K y) (K y) := by
  simp [inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  rw [hK y y]
  ring

/-- A positive-semidefinite self-adjoint operator makes its
implicit-Euler resolvent step nonexpansive in the Hilbert norm. -/
theorem symmetricImplicitConnection_inner_norm_le
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) (y : E) :
    @inner ℝ E _ y y ≤
      @inner ℝ E _ (y + τ • K y) (y + τ • K y) := by
  rw [symmetricImplicitConnection_inner_norm_identity K hK τ y]
  have hmiddle : 0 ≤ (2 * τ) * @inner ℝ E _ (K y) y :=
    mul_nonneg (mul_nonneg (by norm_num) hτ) (hpos y)
  have htail : 0 ≤ τ ^ 2 * @inner ℝ E _ (K y) (K y) :=
    mul_nonneg (sq_nonneg τ) (by
      rw [real_inner_self_eq_norm_sq]
      positivity)
  linarith


/-- Monotonicity of the implicit resolvent relation. If
x₁ - x₂ = (y₁ - y₂) + τ K (y₁ - y₂), then
⟪x₁ - x₂, y₁ - y₂⟫ ≥ ‖y₁ - y₂‖².
This is the key estimate behind uniqueness and nonexpansiveness. -/
theorem symmetricImplicitConnection_resolvent_monotone
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (dx dy : E)
    (hrel : dx = dy + τ • K dy) :
    @inner ℝ E _ dy dy ≤ @inner ℝ E _ dx dy := by
  rw [hrel, inner_add_left, inner_smul_left]
  have hterm : 0 ≤ τ * @inner ℝ E _ (K dy) dy :=
    mul_nonneg hτ (hpos dy)
  exact le_add_of_nonneg_right hterm

/-- The positive-semidefinite implicit resolvent relation has at
most one solution for each right-hand side. This is an injectivity
statement; existence of a solution is not assumed or proved here. -/
theorem symmetricImplicitConnection_resolvent_unique
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (x y₁ y₂ : E)
    (h₁ : x = y₁ + τ • K y₁)
    (h₂ : x = y₂ + τ • K y₂) :
    y₁ = y₂ := by
  have hx : y₁ + τ • K y₁ = y₂ + τ • K y₂ :=
    h₁.symm.trans h₂
  have hrel : (0 : E) = (y₁ - y₂) + τ • K (y₁ - y₂) := by
    calc
      0 = (y₁ + τ • K y₁) - (y₂ + τ • K y₂) := by rw [hx]; simp
      _ = (y₁ - y₂) + τ • K (y₁ - y₂) := by
        rw [map_sub, smul_sub]
        abel
  have hmono :=
    symmetricImplicitConnection_resolvent_monotone
      K hpos τ hτ (0 : E) (y₁ - y₂) hrel
  have hzero : @inner ℝ E _ (y₁ - y₂) (y₁ - y₂) = 0 := by
    have hnonneg : 0 ≤ @inner ℝ E _ (y₁ - y₂) (y₁ - y₂) :=
      by
        rw [real_inner_self_eq_norm_sq]
        positivity
    have hupper : @inner ℝ E _ (y₁ - y₂) (y₁ - y₂) ≤ 0 := by
      simpa using hmono
    linarith
  have hnorm : ‖y₁ - y₂‖ = 0 := by
    have hsq : ‖y₁ - y₂‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using hzero
    nlinarith [sq_nonneg ‖y₁ - y₂‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)


/-- The implicit resolvent relation is nonexpansive: if
dx = dy + τ K dy and K is positive semidefinite, then
‖dy‖ ≤ ‖dx‖. This is the norm estimate for differences of two
resolvent solutions, and hence gives Lipschitz constant one with
respect to the right-hand side whenever solutions exist. -/
theorem symmetricImplicitConnection_resolvent_nonexpansive
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (dx dy : E)
    (hrel : dx = dy + τ • K dy) :
    ‖dy‖ ≤ ‖dx‖ := by
  have hmono :=
    symmetricImplicitConnection_resolvent_monotone
      K hpos τ hτ dx dy hrel
  have hprod : ‖dy‖ * ‖dy‖ ≤ ‖dx‖ * ‖dy‖ := by
    calc
      ‖dy‖ * ‖dy‖ = @inner ℝ E _ dy dy := by
        rw [real_inner_self_eq_norm_sq]
        ring
      _ ≤ @inner ℝ E _ dx dy := hmono
      _ ≤ ‖dx‖ * ‖dy‖ := real_inner_le_norm dx dy
  by_cases hdy : dy = 0
  · simp [hdy]
  · have hdypos : 0 < ‖dy‖ := norm_pos_iff.mpr hdy
    exact le_of_mul_le_mul_right hprod hdypos



/-- Two existing solutions of the same positive-semidefinite
implicit resolvent equation satisfy a Lipschitz-one estimate in
their right-hand sides. No existence assumption beyond the displayed
candidate equations is needed. -/
theorem symmetricImplicitConnection_resolvent_solutions_lipschitz
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (x₁ x₂ y₁ y₂ : E)
    (h₁ : x₁ = y₁ + τ • K y₁)
    (h₂ : x₂ = y₂ + τ • K y₂) :
    ‖y₁ - y₂‖ ≤ ‖x₁ - x₂‖ := by
  apply symmetricImplicitConnection_resolvent_nonexpansive
    K hpos τ hτ (x₁ - x₂) (y₁ - y₂)
  calc
    x₁ - x₂ = (y₁ + τ • K y₁) - (y₂ + τ • K y₂) := by
      rw [h₁, h₂]
    _ = (y₁ - y₂) + τ • K (y₁ - y₂) := by
      rw [map_sub, smul_sub]
      abel


/-- Coercivity of the stiffness operator yields the resolvent decay
factor associated with a lower spectral bound. The coercivity premise
is ⟪K z,z⟫ ≥ κ₀ ‖z‖²; for κ₀ > 0 and τ ≥ 0, every solution of
dx = dy + τ K dy satisfies
(1 + τ κ₀) ‖dy‖ ≤ ‖dx‖.
This is the abstract Hilbert-space counterpart of the smallest-
eigenvalue estimate for a positive-definite stiffness matrix. -/
theorem symmetricImplicitConnection_resolvent_coercive_bound
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (dx dy : E)
    (hrel : dx = dy + τ • K dy) :
    (1 + τ * κ₀) * ‖dy‖ ≤ ‖dx‖ := by
  have hlower :
      (1 + τ * κ₀) * ‖dy‖ ^ 2 ≤ @inner ℝ E _ dx dy := by
    rw [hrel, inner_add_left, inner_smul_left]
    have hself : @inner ℝ E _ dy dy = ‖dy‖ ^ 2 :=
      real_inner_self_eq_norm_sq dy
    have hk := hcoercive dy
    have hτk : 0 ≤ τ * κ₀ := mul_nonneg hτ hκ.le
    have hscaled := mul_le_mul_of_nonneg_left hk hτ
    rw [hself]
    have hstar : starRingEnd ℝ τ = τ := by simp
    rw [hstar]
    nlinarith [hτk, hscaled]
  have hprod :
      ((1 + τ * κ₀) * ‖dy‖) * ‖dy‖ ≤ ‖dx‖ * ‖dy‖ := by
    calc
      ((1 + τ * κ₀) * ‖dy‖) * ‖dy‖ =
          (1 + τ * κ₀) * ‖dy‖ ^ 2 := by ring
      _ ≤ @inner ℝ E _ dx dy := hlower
      _ ≤ ‖dx‖ * ‖dy‖ := real_inner_le_norm dx dy
  by_cases hdy : dy = 0
  · simp [hdy]
  · have hdypos : 0 < ‖dy‖ := norm_pos_iff.mpr hdy
    exact le_of_mul_le_mul_right hprod hdypos


/-- Iterating the coercive implicit step gives a geometric decay
estimate at every discrete time. If each consecutive pair satisfies
u n = u (n+1) + τ K (u (n+1)), then
(1 + τ κ₀)^n ‖u n‖ ≤ ‖u 0‖.
-/
theorem symmetricImplicitConnection_resolvent_iterated_bound
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (u : ℕ → E)
    (hstep : ∀ n, u n = u (n + 1) + τ • K (u (n + 1))) :
    ∀ n, (1 + τ * κ₀) ^ n * ‖u n‖ ≤ ‖u 0‖ := by
  have hfactor : 0 ≤ 1 + τ * κ₀ := by positivity
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hlocal :=
        symmetricImplicitConnection_resolvent_coercive_bound
          K κ₀ τ hκ hτ hcoercive (u n) (u (n + 1)) (hstep n)
      calc
        (1 + τ * κ₀) ^ (n + 1) * ‖u (n + 1)‖ =
            (1 + τ * κ₀) ^ n *
              ((1 + τ * κ₀) * ‖u (n + 1)‖) := by
                rw [pow_succ]
                ring
        _ ≤ (1 + τ * κ₀) ^ n * ‖u n‖ :=
          mul_le_mul_of_nonneg_left hlocal (pow_nonneg hfactor n)
        _ ≤ ‖u 0‖ := ih


/-- Linear operator defining the implicit resolvent equation
x = y + τ K y. -/
def symmetricImplicitConnectionResolventMap
    (K : E →ₗ[ℝ] E) (τ : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id + τ • K

@[simp]
theorem symmetricImplicitConnectionResolventMap_apply
    (K : E →ₗ[ℝ] E) (τ : ℝ) (y : E) :
    symmetricImplicitConnectionResolventMap K τ y =
      y + τ • K y := by
  simp [symmetricImplicitConnectionResolventMap]

/-- In finite dimension, positive semidefiniteness makes the implicit
resolvent operator injective, and finite-dimensional linear algebra
then makes it surjective. Thus every right-hand side has a solution.
Combined with the uniqueness theorem, this gives existence and
uniqueness for every x. -/
theorem symmetricImplicitConnection_resolvent_exists
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) (x : E) :
    ∃ y : E, x = y + τ • K y := by
  have hinj : Function.Injective
      (symmetricImplicitConnectionResolventMap K τ) := by
    intro y₁ y₂ h
    have h₁ :
        symmetricImplicitConnectionResolventMap K τ y₁ =
          y₁ + τ • K y₁ := by simp
    have h₂ :
        symmetricImplicitConnectionResolventMap K τ y₁ =
          y₂ + τ • K y₂ := by
      calc
        symmetricImplicitConnectionResolventMap K τ y₁ =
            symmetricImplicitConnectionResolventMap K τ y₂ := h
        _ = y₂ + τ • K y₂ := by simp
    exact symmetricImplicitConnection_resolvent_unique
      K hpos τ hτ
      (symmetricImplicitConnectionResolventMap K τ y₁)
      y₁ y₂ h₁ h₂
  have hsurj : Function.Surjective
      (symmetricImplicitConnectionResolventMap K τ) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj x
  refine ⟨y, ?_⟩
  simpa using hy.symm

/-- The finite-dimensional positive-semidefinite implicit resolvent
has exactly one solution for every right-hand side. -/
theorem symmetricImplicitConnection_resolvent_existsUnique
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) (x : E) :
    ∃! y : E, x = y + τ • K y := by
  obtain ⟨y, hy⟩ :=
    symmetricImplicitConnection_resolvent_exists K hpos τ hτ x
  refine ⟨y, hy, ?_⟩
  intro z hz
  exact (symmetricImplicitConnection_resolvent_unique
    K hpos τ hτ x y z hy hz).symm


/-- The finite-dimensional implicit resolvent map is injective. -/
theorem symmetricImplicitConnectionResolventMap_injective
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    Function.Injective (symmetricImplicitConnectionResolventMap K τ) := by
  intro y₁ y₂ h
  have h₁ :
      symmetricImplicitConnectionResolventMap K τ y₁ =
        y₁ + τ • K y₁ := by simp
  have h₂ :
      symmetricImplicitConnectionResolventMap K τ y₁ =
        y₂ + τ • K y₂ := by
    calc
      symmetricImplicitConnectionResolventMap K τ y₁ =
          symmetricImplicitConnectionResolventMap K τ y₂ := h
      _ = y₂ + τ • K y₂ := by simp
  exact symmetricImplicitConnection_resolvent_unique
    K hpos τ hτ
    (symmetricImplicitConnectionResolventMap K τ y₁)
    y₁ y₂ h₁ h₂

/-- In finite dimension, the implicit resolvent operator is a linear
equivalence. Its inverse maps each right-hand side to its unique
implicit-step solution. -/
noncomputable def symmetricImplicitConnectionResolventEquiv
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofInjectiveEndo
    (symmetricImplicitConnectionResolventMap K τ)
    (symmetricImplicitConnectionResolventMap_injective K hpos τ hτ)

/-- Applying the inverse resolvent equivalence produces the unique
solution of the implicit equation. -/
theorem symmetricImplicitConnectionResolventEquiv_apply
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) (x : E) :
    x =
      (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x
        + τ • K ((symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x) := by
  have h :=
    (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).apply_symm_apply x
  change x =
    (symmetricImplicitConnectionResolventEquiv K hpos τ hτ)
      ((symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x)
  exact h.symm


/-- The inverse finite-dimensional resolvent is nonexpansive. Thus
the unique solution depends Lipschitz-continuously, with constant one,
on the right-hand side in the ambient Hilbert norm. -/
theorem symmetricImplicitConnectionResolventEquiv_inverse_nonexpansive
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ) (x₁ x₂ : E) :
    ‖(symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x₁ -
      (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x₂‖
        ≤ ‖x₁ - x₂‖ := by
  have h₁ :=
    symmetricImplicitConnectionResolventEquiv_apply K hpos τ hτ x₁
  have h₂ :=
    symmetricImplicitConnectionResolventEquiv_apply K hpos τ hτ x₂
  exact symmetricImplicitConnection_resolvent_solutions_lipschitz
    K hpos τ hτ x₁ x₂
    ((symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x₁)
    ((symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x₂)
    h₁ h₂


/-- A strict coercivity lower bound sharpens inverse-resolvent
stability to Lipschitz constant 1 / (1 + τ κ₀). -/
theorem symmetricImplicitConnectionResolventEquiv_inverse_coercive_lipschitz
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (x₁ x₂ : E) :
    ‖(symmetricImplicitConnectionResolventEquiv K
        (fun z => by
          have h := hcoercive z
          have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
          nlinarith) τ hτ).symm x₁ -
      (symmetricImplicitConnectionResolventEquiv K
        (fun z => by
          have h := hcoercive z
          have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
          nlinarith) τ hτ).symm x₂‖
      ≤ ‖x₁ - x₂‖ / (1 + τ * κ₀) := by
  let hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z := by
    intro z
    have h := hcoercive z
    have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    nlinarith
  let y₁ := (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x₁
  let y₂ := (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x₂
  have h₁ : x₁ = y₁ + τ • K y₁ := by
    simpa [y₁] using
      symmetricImplicitConnectionResolventEquiv_apply K hpos τ hτ x₁
  have h₂ : x₂ = y₂ + τ • K y₂ := by
    simpa [y₂] using
      symmetricImplicitConnectionResolventEquiv_apply K hpos τ hτ x₂
  have hrel : x₁ - x₂ = (y₁ - y₂) + τ • K (y₁ - y₂) := by
    calc
      x₁ - x₂ = (y₁ + τ • K y₁) - (y₂ + τ • K y₂) := by
        rw [h₁, h₂]
      _ = (y₁ - y₂) + τ • K (y₁ - y₂) := by
        rw [map_sub, smul_sub]
        abel
  have hbound :=
    symmetricImplicitConnection_resolvent_coercive_bound
      K κ₀ τ hκ hτ hcoercive (x₁ - x₂) (y₁ - y₂) hrel
  have hfactor : 0 < 1 + τ * κ₀ := by positivity
  have hdiv : ‖y₁ - y₂‖ ≤ ‖x₁ - x₂‖ / (1 + τ * κ₀) := by
    rw [le_div_iff₀ hfactor]
    nlinarith
  simpa [y₁, y₂, hpos] using hdiv


/-- Constant forcing with an equilibrium is reduced to the homogeneous
implicit step by subtracting the equilibrium. If
uₙ = uNext + τ K (uNext - q), then the distance to q decays
geometrically under a coercivity lower bound. This is the constant-
readout forced implicit-Euler case. -/
theorem symmetricImplicitConnection_forced_iterated_bound
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (u : ℕ → E) (q : E)
    (hstep : ∀ n, u n = u (n + 1) + τ • K (u (n + 1) - q)) :
    ∀ n, (1 + τ * κ₀) ^ n * ‖u n - q‖ ≤ ‖u 0 - q‖ := by
  apply symmetricImplicitConnection_resolvent_iterated_bound
    K κ₀ τ hκ hτ hcoercive (fun n => u n - q)
  intro n
  calc
    u n - q =
        (u (n + 1) + τ • K (u (n + 1) - q)) - q := by
          rw [hstep n]
    _ = (u (n + 1) - q) + τ • K (u (n + 1) - q) := by
          abel


/-- Finite-horizon variation-of-constants bound for time-dependent
forcing in the finite-dimensional implicit scheme. The forcing need
not be constant: the solution norm is bounded by its initial norm
plus the accumulated norms of the forcing increments. -/
theorem symmetricImplicitConnection_forced_finite_horizon_bound
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (f : ℕ → E) (u : ℕ → E)
    (hstep : ∀ n,
      u (n + 1) =
        (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
          (u n + τ • f (n + 1))) :
    ∀ n, ‖u n‖ ≤ ‖u 0‖ +
      ∑ k ∈ Finset.range n, τ * ‖f (k + 1)‖ := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hnonexp :=
        symmetricImplicitConnectionResolventEquiv_inverse_nonexpansive
          K hpos τ hτ (u n + τ • f (n + 1)) 0
      have hzero :
          (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm 0 = 0 :=
        map_zero _
      have hlocal :
          ‖u (n + 1)‖ ≤ ‖u n + τ • f (n + 1)‖ := by
        rw [hstep n]
        simpa [hzero] using hnonexp
      have htriangle :
          ‖u n + τ • f (n + 1)‖ ≤
            ‖u n‖ + τ * ‖f (n + 1)‖ := by
        calc
          ‖u n + τ • f (n + 1)‖ ≤
              ‖u n‖ + ‖τ • f (n + 1)‖ := norm_add_le _ _
          _ = ‖u n‖ + τ * ‖f (n + 1)‖ := by
              simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      calc
        ‖u (n + 1)‖ ≤ ‖u n‖ + τ * ‖f (n + 1)‖ :=
          le_trans hlocal htriangle
        _ ≤ (‖u 0‖ +
              ∑ k ∈ Finset.range n, τ * ‖f (k + 1)‖) +
              τ * ‖f (n + 1)‖ := add_le_add_right ih _
        _ = ‖u 0‖ +
              ∑ k ∈ Finset.range (n + 1), τ * ‖f (k + 1)‖ := by
                rw [Finset.sum_range_succ]
                ring



/-- A coercive resolvent step with time-dependent forcing has a
strict one-step contraction estimate. For
uNext = Rτ⁻¹(uₙ + τ fNext), the inverse resolvent contributes the
factor 1/(1+τκ₀), while the forcing enters additively. -/
theorem symmetricImplicitConnection_forced_coercive_one_step
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (uₙ fNext uNext : E)
    (hstep :
      uNext =
        (symmetricImplicitConnectionResolventEquiv K
          (fun z => by
            have h := hcoercive z
            have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
            nlinarith) τ hτ).symm (uₙ + τ • fNext)) :
    ‖uNext‖ ≤
      (‖uₙ‖ + τ * ‖fNext‖) / (1 + τ * κ₀) := by
  let hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z := by
    intro z
    have h := hcoercive z
    have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    nlinarith
  have hzero :
      (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm 0 = 0 :=
    map_zero _
  have hcontract :=
    symmetricImplicitConnectionResolventEquiv_inverse_coercive_lipschitz
      K κ₀ τ hκ hτ hcoercive (uₙ + τ • fNext) 0
  have hnorm :
      ‖uNext‖ ≤
        ‖uₙ + τ • fNext‖ / (1 + τ * κ₀) := by
    rw [hstep]
    simpa [hpos, hzero] using hcontract
  have htriangle :
      ‖uₙ + τ • fNext‖ ≤ ‖uₙ‖ + τ * ‖fNext‖ := by
    calc
      ‖uₙ + τ • fNext‖ ≤ ‖uₙ‖ + ‖τ • fNext‖ :=
        norm_add_le _ _
      _ = ‖uₙ‖ + τ * ‖fNext‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
  have hden : 0 < 1 + τ * κ₀ := by positivity
  exact le_trans hnorm (div_le_div_of_nonneg_right htriangle (le_of_lt hden))


/-- Iterated coercive variation-of-constants estimate. With
ρ = 1/(1+τκ₀), every time-dependent forcing sequence satisfies
‖uₙ‖ ≤ ρⁿ‖u₀‖ + τ Σₖ₌₀ⁿ⁻¹ ρ^(n-1-k) ‖fₖ₊₁‖
for the implicit recurrence uNext = Rτ⁻¹(uₙ + τfNext).
The forcing history is weighted by the remaining number of resolvent
steps, giving the discrete convolution analogue of variation of
constants. -/
theorem symmetricImplicitConnection_forced_coercive_convolution_bound
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (f : ℕ → E) (u : ℕ → E)
    (hstep : ∀ n,
      u (n + 1) =
        (symmetricImplicitConnectionResolventEquiv K
          (fun z => by
            have h := hcoercive z
            have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
            nlinarith) τ hτ).symm (u n + τ • f (n + 1))) :
    ∀ n,
      ‖u n‖ ≤
        (1 / (1 + τ * κ₀)) ^ n * ‖u 0‖ +
          τ * ∑ k ∈ Finset.range n,
            (1 / (1 + τ * κ₀)) ^ (n - 1 - k) * ‖f (k + 1)‖ := by
  let ρ : ℝ := 1 / (1 + τ * κ₀)
  have hden : 0 < 1 + τ * κ₀ := by positivity
  have hρnonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hρle : ρ ≤ 1 := by
    dsimp [ρ]
    rw [div_le_one hden]
    nlinarith [mul_nonneg hτ hκ.le]
  have hone :
      ∀ n, ‖u (n + 1)‖ ≤ ρ * ‖u n‖ + ρ * τ * ‖f (n + 1)‖ := by
    intro n
    have h := symmetricImplicitConnection_forced_coercive_one_step
      K κ₀ τ hκ hτ hcoercive (u n) (f (n + 1)) (u (n + 1)) (hstep n)
    have hscaled :
        ‖u (n + 1)‖ * (1 + τ * κ₀) ≤
          ‖u n‖ + τ * ‖f (n + 1)‖ := by
      rw [le_div_iff₀ hden] at h
      exact h
    calc
      ‖u (n + 1)‖ ≤
          (‖u n‖ + τ * ‖f (n + 1)‖) / (1 + τ * κ₀) :=
        (le_div_iff₀ hden).2 hscaled
      _ = ρ * ‖u n‖ + ρ * τ * ‖f (n + 1)‖ := by
        dsimp [ρ]
        ring
  intro n
  induction n with
  | zero =>
      simp [ρ]
  | succ n ih =>
      have hlocal := hone n
      have hsum :
          ∑ k ∈ Finset.range (n + 1),
              ρ ^ (n - k) * ‖f (k + 1)‖ =
            ρ * (∑ k ∈ Finset.range n,
                ρ ^ (n - 1 - k) * ‖f (k + 1)‖) +
              ‖f (n + 1)‖ := by
        rw [Finset.sum_range_succ]
        have hshift :
            ∑ k ∈ Finset.range n,
                ρ ^ (n - k) * ‖f (k + 1)‖ =
              ρ * (∑ k ∈ Finset.range n,
                  ρ ^ (n - 1 - k) * ‖f (k + 1)‖) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          have hexp : n - k = (n - 1 - k) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hshift]
        simp
      calc
        ‖u (n + 1)‖ ≤ ρ * ‖u n‖ + ρ * τ * ‖f (n + 1)‖ := hlocal
        _ ≤ ρ * (ρ ^ n * ‖u 0‖ +
              τ * ∑ k ∈ Finset.range n,
                ρ ^ (n - 1 - k) * ‖f (k + 1)‖) +
              ρ * τ * ‖f (n + 1)‖ := by
                exact add_le_add_right
                  (mul_le_mul_of_nonneg_left ih hρnonneg) _
        _ = ρ ^ (n + 1) * ‖u 0‖ +
              τ * (ρ *
                (∑ k ∈ Finset.range n,
                  ρ ^ (n - 1 - k) * ‖f (k + 1)‖) +
                ρ * ‖f (n + 1)‖) := by
                rw [pow_succ]
                ring
        _ ≤ ρ ^ (n + 1) * ‖u 0‖ +
              τ * (ρ *
                (∑ k ∈ Finset.range n,
                  ρ ^ (n - 1 - k) * ‖f (k + 1)‖) +
                ‖f (n + 1)‖) := by
                apply add_le_add_left
                apply mul_le_mul_of_nonneg_left _ hτ
                apply add_le_add_left
                calc
                  ρ * ‖f (n + 1)‖ ≤ 1 * ‖f (n + 1)‖ :=
                    mul_le_mul_of_nonneg_right hρle (norm_nonneg _)
                  _ = ‖f (n + 1)‖ := by ring
        _ = ρ ^ (n + 1) * ‖u 0‖ +
              τ * (∑ k ∈ Finset.range (n + 1),
                ρ ^ (n - k) * ‖f (k + 1)‖) := by
                rw [hsum]


/-- Sharp coercive discrete variation-of-constants estimate.
For ρ = 1/(1+τκ₀), the forcing increment introduced at step k+1
is attenuated by every resolvent step, including the step at which it
enters. Thus the exact discrete convolution is
‖uₙ‖ ≤ ρⁿ‖u₀‖ + τ Σₖ₌₀ⁿ⁻¹ ρ^(n-k) ‖fₖ₊₁‖.
-/
theorem symmetricImplicitConnection_forced_coercive_sharp_convolution_bound
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (f : ℕ → E) (u : ℕ → E)
    (hstep : ∀ n,
      u (n + 1) =
        (symmetricImplicitConnectionResolventEquiv K
          (fun z => by
            have h := hcoercive z
            have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
            nlinarith) τ hτ).symm (u n + τ • f (n + 1))) :
    ∀ n,
      ‖u n‖ ≤
        (1 / (1 + τ * κ₀)) ^ n * ‖u 0‖ +
          τ * ∑ k ∈ Finset.range n,
            (1 / (1 + τ * κ₀)) ^ (n - k) * ‖f (k + 1)‖ := by
  let ρ : ℝ := 1 / (1 + τ * κ₀)
  have hden : 0 < 1 + τ * κ₀ := by positivity
  have hρnonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hone :
      ∀ n, ‖u (n + 1)‖ ≤ ρ * ‖u n‖ + ρ * τ * ‖f (n + 1)‖ := by
    intro n
    have h := symmetricImplicitConnection_forced_coercive_one_step
      K κ₀ τ hκ hτ hcoercive (u n) (f (n + 1)) (u (n + 1)) (hstep n)
    have hscaled :
        ‖u (n + 1)‖ * (1 + τ * κ₀) ≤
          ‖u n‖ + τ * ‖f (n + 1)‖ := by
      rw [le_div_iff₀ hden] at h
      exact h
    calc
      ‖u (n + 1)‖ ≤
          (‖u n‖ + τ * ‖f (n + 1)‖) / (1 + τ * κ₀) :=
        (le_div_iff₀ hden).2 hscaled
      _ = ρ * ‖u n‖ + ρ * τ * ‖f (n + 1)‖ := by
        dsimp [ρ]
        ring
  intro n
  induction n with
  | zero =>
      simp [ρ]
  | succ n ih =>
      have hlocal := hone n
      have hsum :
          ∑ k ∈ Finset.range (n + 1),
              ρ ^ (n + 1 - k) * ‖f (k + 1)‖ =
            ρ * (∑ k ∈ Finset.range n,
                ρ ^ (n - k) * ‖f (k + 1)‖) +
              ρ * ‖f (n + 1)‖ := by
        rw [Finset.sum_range_succ]
        have hshift :
            ∑ k ∈ Finset.range n,
                ρ ^ (n + 1 - k) * ‖f (k + 1)‖ =
              ρ * (∑ k ∈ Finset.range n,
                  ρ ^ (n - k) * ‖f (k + 1)‖) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          have hexp : n + 1 - k = (n - k) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hshift]
        simp
      calc
        ‖u (n + 1)‖ ≤ ρ * ‖u n‖ + ρ * τ * ‖f (n + 1)‖ := hlocal
        _ ≤ ρ * (ρ ^ n * ‖u 0‖ +
              τ * ∑ k ∈ Finset.range n,
                ρ ^ (n - k) * ‖f (k + 1)‖) +
              ρ * τ * ‖f (n + 1)‖ := by
                exact add_le_add_right
                  (mul_le_mul_of_nonneg_left ih hρnonneg) _
        _ = ρ ^ (n + 1) * ‖u 0‖ +
              τ * (ρ *
                (∑ k ∈ Finset.range n,
                  ρ ^ (n - k) * ‖f (k + 1)‖) +
                ρ * ‖f (n + 1)‖) := by
                rw [pow_succ]
                ring
        _ = ρ ^ (n + 1) * ‖u 0‖ +
              τ * (∑ k ∈ Finset.range (n + 1),
                ρ ^ (n + 1 - k) * ‖f (k + 1)‖) := by
                rw [hsum]

/-- Uniform boundedness under uniformly bounded forcing.
If every forcing value has norm at most C, then the coercive
implicit recurrence remains in the ball of radius ‖u₀‖ + C/κ₀.
The estimate is uniform in the time index and does not require a
summability assumption on the forcing sequence. -/
theorem symmetricImplicitConnection_forced_coercive_uniform_bound
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (κ₀ τ C : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (f : ℕ → E) (u : ℕ → E)
    (hforce : ∀ n, ‖f n‖ ≤ C)
    (hstep : ∀ n,
      u (n + 1) =
        (symmetricImplicitConnectionResolventEquiv K
          (fun z => by
            have h := hcoercive z
            have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
            nlinarith) τ hτ).symm (u n + τ • f (n + 1))) :
    ∀ n, ‖u n‖ ≤ ‖u 0‖ + C / κ₀ := by
  let ρ : ℝ := 1 / (1 + τ * κ₀)
  have hden : 0 < 1 + τ * κ₀ := by positivity
  have hρnonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hρle : ρ ≤ 1 := by
    dsimp [ρ]
    rw [div_le_one hden]
    nlinarith [mul_nonneg hτ hκ.le]
  have hbalance : ρ * (C / κ₀ + τ * C) = C / κ₀ := by
    dsimp [ρ]
    field_simp
    ring
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hforce 0)
  intro n
  induction n with
  | zero =>
      exact le_add_of_nonneg_right (div_nonneg hC hκ.le)
  | succ n ih =>
      have hone :=
        symmetricImplicitConnection_forced_coercive_one_step
          K κ₀ τ hκ hτ hcoercive
          (u n) (f (n + 1)) (u (n + 1)) (hstep n)
      have hforce_n := hforce (n + 1)
      calc
        ‖u (n + 1)‖ ≤
            (‖u n‖ + τ * ‖f (n + 1)‖) / (1 + τ * κ₀) := hone
        _ = ρ * ‖u n‖ + ρ * τ * ‖f (n + 1)‖ := by
          dsimp [ρ]
          ring
        _ ≤ ρ * (‖u n‖ + τ * C) := by
          have hτf : τ * ‖f (n + 1)‖ ≤ τ * C :=
            mul_le_mul_of_nonneg_left hforce_n hτ
          have hscaledForce :=
            mul_le_mul_of_nonneg_left hτf hρnonneg
          nlinarith
        _ ≤ ρ * (‖u 0‖ + C / κ₀ + τ * C) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right ih (τ * C)) hρnonneg
        _ = ρ * ‖u 0‖ + C / κ₀ := by
          calc
            ρ * (‖u 0‖ + C / κ₀ + τ * C) =
                ρ * ‖u 0‖ + ρ * (C / κ₀ + τ * C) := by ring
            _ = ρ * ‖u 0‖ + C / κ₀ := by rw [hbalance]
        _ ≤ ‖u 0‖ + C / κ₀ := by
          calc
            ρ * ‖u 0‖ + C / κ₀ ≤ 1 * ‖u 0‖ + C / κ₀ :=
              add_le_add_right
                (mul_le_mul_of_nonneg_right hρle (norm_nonneg (u 0))) _
            _ = ‖u 0‖ + C / κ₀ := by ring


/-- Two forced trajectories driven by the same input sequence
contract toward one another at the coercive resolvent rate.
If both use the same K, τ, and forcing f, then their difference
satisfies ‖uₙ-vₙ‖ ≤ ρⁿ‖u₀-v₀‖ with ρ = 1/(1+τκ₀).
This is a discrete initial-data stability theorem. -/
theorem symmetricImplicitConnection_forced_same_input_stability
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (f : ℕ → E) (u v : ℕ → E)
    (hstepU : ∀ n,
      u (n + 1) =
        (symmetricImplicitConnectionResolventEquiv K
          (fun z => by
            have h := hcoercive z
            have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
            nlinarith) τ hτ).symm (u n + τ • f (n + 1)))
    (hstepV : ∀ n,
      v (n + 1) =
        (symmetricImplicitConnectionResolventEquiv K
          (fun z => by
            have h := hcoercive z
            have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
            nlinarith) τ hτ).symm (v n + τ • f (n + 1))) :
    ∀ n,
      ‖u n - v n‖ ≤
        (1 / (1 + τ * κ₀)) ^ n * ‖u 0 - v 0‖ := by
  let hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z := by
    intro z
    have h := hcoercive z
    have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    nlinarith
  let ρ : ℝ := 1 / (1 + τ * κ₀)
  have hden : 0 < 1 + τ * κ₀ := by positivity
  have hρnonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hone : ∀ n, ‖u (n + 1) - v (n + 1)‖ ≤
      ρ * ‖u n - v n‖ := by
    intro n
    have hcontract :=
      symmetricImplicitConnectionResolventEquiv_inverse_coercive_lipschitz
        K κ₀ τ hκ hτ hcoercive
        (u n + τ • f (n + 1)) (v n + τ • f (n + 1))
    have hinput :
        ‖(u n + τ • f (n + 1)) -
          (v n + τ • f (n + 1))‖ = ‖u n - v n‖ := by
      congr 1
      abel
    have hcontract' :
        ‖(symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
            (u n + τ • f (n + 1)) -
          (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
            (v n + τ • f (n + 1))‖ ≤
          ‖(u n + τ • f (n + 1)) -
            (v n + τ • f (n + 1))‖ / (1 + τ * κ₀) := by
      simpa [hpos] using hcontract
    rw [hstepU n, hstepV n]
    rw [hinput] at hcontract'
    calc
      ‖(symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
          (u n + τ • f (n + 1)) -
        (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
          (v n + τ • f (n + 1))‖ ≤
          ‖u n - v n‖ / (1 + τ * κ₀) := hcontract'
      _ = ρ * ‖u n - v n‖ := by
        dsimp [ρ]
        ring
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        ‖u (n + 1) - v (n + 1)‖ ≤
            ρ * ‖u n - v n‖ := hone n
        _ ≤ ρ * (ρ ^ n * ‖u 0 - v 0‖) :=
          mul_le_mul_of_nonneg_left ih hρnonneg
        _ = ρ ^ (n + 1) * ‖u 0 - v 0‖ := by
          rw [pow_succ]
          ring


/-- Stability under perturbations of both initial data and forcing.
For two coercive implicit trajectories with forcing sequences f and g,
the difference is bounded by the initial discrepancy plus the
resolvent-weighted history of forcing discrepancies:
‖uₙ-vₙ‖ ≤ ρⁿ‖u₀-v₀‖ +
  τ Σₖ₌₀ⁿ⁻¹ ρ^(n-k) ‖fₖ₊₁-gₖ₊₁‖.
This is the discrete input-to-state stability estimate. -/
theorem symmetricImplicitConnection_forced_perturbation_stability
    [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E)
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (f g : ℕ → E) (u v : ℕ → E)
    (hstepU : ∀ n,
      u (n + 1) =
        (symmetricImplicitConnectionResolventEquiv K
          (fun z => by
            have h := hcoercive z
            have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
            nlinarith) τ hτ).symm (u n + τ • f (n + 1)))
    (hstepV : ∀ n,
      v (n + 1) =
        (symmetricImplicitConnectionResolventEquiv K
          (fun z => by
            have h := hcoercive z
            have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
            nlinarith) τ hτ).symm (v n + τ • g (n + 1))) :
    ∀ n,
      ‖u n - v n‖ ≤
        (1 / (1 + τ * κ₀)) ^ n * ‖u 0 - v 0‖ +
          τ * ∑ k ∈ Finset.range n,
            (1 / (1 + τ * κ₀)) ^ (n - k) *
              ‖f (k + 1) - g (k + 1)‖ := by
  let hpos : ∀ z, 0 ≤ @inner ℝ E _ (K z) z := by
    intro z
    have h := hcoercive z
    have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    nlinarith
  let ρ : ℝ := 1 / (1 + τ * κ₀)
  have hden : 0 < 1 + τ * κ₀ := by positivity
  have hρnonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hone :
      ∀ n, ‖u (n + 1) - v (n + 1)‖ ≤
        ρ * ‖u n - v n‖ +
          ρ * τ * ‖f (n + 1) - g (n + 1)‖ := by
    intro n
    have hcontract :=
      symmetricImplicitConnectionResolventEquiv_inverse_coercive_lipschitz
        K κ₀ τ hκ hτ hcoercive
        (u n + τ • f (n + 1)) (v n + τ • g (n + 1))
    have hcontract' :
        ‖(symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
            (u n + τ • f (n + 1)) -
          (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
            (v n + τ • g (n + 1))‖ ≤
          ‖(u n + τ • f (n + 1)) -
            (v n + τ • g (n + 1))‖ / (1 + τ * κ₀) := by
      simpa [hpos] using hcontract
    have hinput :
        (u n + τ • f (n + 1)) -
          (v n + τ • g (n + 1)) =
        (u n - v n) + τ • (f (n + 1) - g (n + 1)) := by
      rw [smul_sub]
      abel
    have htriangle :
        ‖(u n + τ • f (n + 1)) -
            (v n + τ • g (n + 1))‖ ≤
          ‖u n - v n‖ + τ * ‖f (n + 1) - g (n + 1)‖ := by
      rw [hinput]
      calc
        ‖(u n - v n) + τ • (f (n + 1) - g (n + 1))‖ ≤
            ‖u n - v n‖ + ‖τ • (f (n + 1) - g (n + 1))‖ :=
          norm_add_le _ _
        _ = ‖u n - v n‖ +
            τ * ‖f (n + 1) - g (n + 1)‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
    rw [hstepU n, hstepV n]
    have hscaled :=
      div_le_div_of_nonneg_right htriangle (le_of_lt hden)
    calc
      ‖(symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
          (u n + τ • f (n + 1)) -
        (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm
          (v n + τ • g (n + 1))‖ ≤
          ‖(u n + τ • f (n + 1)) -
            (v n + τ • g (n + 1))‖ / (1 + τ * κ₀) := hcontract'
      _ ≤
          (‖u n - v n‖ +
            τ * ‖f (n + 1) - g (n + 1)‖) /
              (1 + τ * κ₀) := hscaled
      _ = ρ * ‖u n - v n‖ +
          ρ * τ * ‖f (n + 1) - g (n + 1)‖ := by
        dsimp [ρ]
        ring
  intro n
  induction n with
  | zero =>
      simp [ρ]
  | succ n ih =>
      have hlocal := hone n
      have hsum :
          ∑ k ∈ Finset.range (n + 1),
              ρ ^ (n + 1 - k) * ‖f (k + 1) - g (k + 1)‖ =
            ρ * (∑ k ∈ Finset.range n,
                ρ ^ (n - k) * ‖f (k + 1) - g (k + 1)‖) +
              ρ * ‖f (n + 1) - g (n + 1)‖ := by
        rw [Finset.sum_range_succ]
        have hshift :
            ∑ k ∈ Finset.range n,
                ρ ^ (n + 1 - k) * ‖f (k + 1) - g (k + 1)‖ =
              ρ * (∑ k ∈ Finset.range n,
                  ρ ^ (n - k) * ‖f (k + 1) - g (k + 1)‖) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          have hexp : n + 1 - k = (n - k) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hshift]
        simp
      calc
        ‖u (n + 1) - v (n + 1)‖ ≤
            ρ * ‖u n - v n‖ +
              ρ * τ * ‖f (n + 1) - g (n + 1)‖ := hlocal
        _ ≤ ρ * (ρ ^ n * ‖u 0 - v 0‖ +
              τ * ∑ k ∈ Finset.range n,
                ρ ^ (n - k) * ‖f (k + 1) - g (k + 1)‖) +
              ρ * τ * ‖f (n + 1) - g (n + 1)‖ := by
                exact add_le_add_right
                  (mul_le_mul_of_nonneg_left ih hρnonneg) _
        _ = ρ ^ (n + 1) * ‖u 0 - v 0‖ +
              τ * (ρ *
                (∑ k ∈ Finset.range n,
                  ρ ^ (n - k) * ‖f (k + 1) - g (k + 1)‖) +
                ρ * ‖f (n + 1) - g (n + 1)‖) := by
                rw [pow_succ]
                ring
        _ = ρ ^ (n + 1) * ‖u 0 - v 0‖ +
              τ * (∑ k ∈ Finset.range (n + 1),
                ρ ^ (n + 1 - k) *
                  ‖f (k + 1) - g (k + 1)‖) := by
                rw [hsum]


/-- Coercivity gives a one-step squared-norm dissipation inequality.
For x = y + τ K y, the loss in squared norm controls
2 τ κ₀ ‖y‖². The additional τ²‖Ky‖² term is retained in the
underlying exact identity but is not needed for this estimate. -/
theorem symmetricImplicitConnection_coercive_step_dissipation
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (x y : E) (hrel : x = y + τ • K y) :
    2 * τ * κ₀ * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  have hidentity :=
    symmetricImplicitConnection_inner_norm_identity K hK τ y
  have hself : @inner ℝ E _ y y = ‖y‖ ^ 2 :=
    real_inner_self_eq_norm_sq y
  have hKy : @inner ℝ E _ (K y) (K y) = ‖K y‖ ^ 2 :=
    real_inner_self_eq_norm_sq (K y)
  have hco := hcoercive y
  have htail : 0 ≤ τ ^ 2 * ‖K y‖ ^ 2 :=
    mul_nonneg (sq_nonneg τ) (sq_nonneg ‖K y‖)
  have hscaled :
      0 ≤ (2 * τ) *
        (@inner ℝ E _ (K y) y - κ₀ * ‖y‖ ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hco)
  rw [hrel]
  rw [← real_inner_self_eq_norm_sq (y + τ • K y)]
  rw [hidentity, hself, hKy]
  nlinarith

/-- Summed Lyapunov dissipation along an arbitrary implicit trajectory.
The total squared norm dissipated by the coercive term over the first
n steps is bounded by the initial squared norm minus the final one. -/
theorem symmetricImplicitConnection_coercive_trajectory_dissipation
    (K : E →ₗ[ℝ] E)
    (hK : ∀ u v, @inner ℝ E _ (K u) v = @inner ℝ E _ u (K v))
    (κ₀ τ : ℝ) (hκ : 0 < κ₀) (hτ : 0 ≤ τ)
    (hcoercive : ∀ z, κ₀ * ‖z‖ ^ 2 ≤ @inner ℝ E _ (K z) z)
    (u : ℕ → E)
    (hstep : ∀ n, u n = u (n + 1) + τ • K (u (n + 1))) :
    ∀ n,
      2 * τ * κ₀ *
        (∑ k ∈ Finset.range n, ‖u (k + 1)‖ ^ 2) ≤
          ‖u 0‖ ^ 2 - ‖u n‖ ^ 2 := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hlocal :=
        symmetricImplicitConnection_coercive_step_dissipation
          K hK κ₀ τ hκ hτ hcoercive (u n) (u (n + 1)) (hstep n)
      have hcoef : 0 ≤ 2 * τ * κ₀ :=
        mul_nonneg (mul_nonneg (by norm_num) hτ) hκ.le
      rw [Finset.sum_range_succ]
      have hsum := add_le_add ih hlocal
      nlinarith


end CRPCRD.Omnidirectional
