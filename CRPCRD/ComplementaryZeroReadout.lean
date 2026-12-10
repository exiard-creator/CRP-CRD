import Mathlib

/-!
# Complementary pair and zero readout

Finite scalar model of Proposition 4.8 and Corollary 4.9 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The observation adds the two components of a real pair. Every
nonzero complementary pair (a,-a) is therefore mapped to zero.
This explicitly witnesses non-injectivity of the observation.
-/

namespace CRPCRD

/-- The scalar readout that adds the two components of a pair. -/
def complementaryPairReadout (x : Fin 2 → ℝ) : ℝ :=
  x 0 + x 1

/-- The complementary pair (a,-a). -/
def complementaryPair (a : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then a else -a

/-- A complementary pair has zero scalar readout. -/
theorem complementaryPair_readout_zero (a : ℝ) :
    complementaryPairReadout (complementaryPair a) = 0 := by
  simp [complementaryPairReadout, complementaryPair]

/-- A complementary pair is nonzero whenever its component is nonzero. -/
theorem complementaryPair_ne_zero {a : ℝ} (ha : a ≠ 0) :
    complementaryPair a ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [complementaryPair] at h0
  exact ha h0

/-- Every nonzero complementary pair is a nonzero state with zero readout. -/
theorem nonzero_complementary_pair_zero_readout {a : ℝ}
    (ha : a ≠ 0) :
    complementaryPair a ≠ 0 ∧
      complementaryPairReadout (complementaryPair a) = 0 :=
  ⟨complementaryPair_ne_zero ha, complementaryPair_readout_zero a⟩

/-- The pair-sum observation is not injective. -/
theorem complementaryPairReadout_not_injective :
    ¬ Function.Injective complementaryPairReadout := by
  intro hinj
  have hzero :
      complementaryPairReadout (complementaryPair 1) =
        complementaryPairReadout (0 : Fin 2 → ℝ) := by
    rw [complementaryPair_readout_zero]
    simp [complementaryPairReadout]
  have hpair : complementaryPair 1 = (0 : Fin 2 → ℝ) :=
    hinj hzero
  exact complementaryPair_ne_zero (by norm_num : (1 : ℝ) ≠ 0) hpair

/--
Exact kernel characterization for the pair-sum readout: a pair is
invisible precisely when its second component is the negative of
its first component.
-/
theorem complementaryPairReadout_eq_zero_iff
    (x : Fin 2 → ℝ) :
    complementaryPairReadout x = 0 ↔ x 1 = -x 0 := by
  unfold complementaryPairReadout
  constructor <;> intro h <;> linarith

/--
Two pairs have the same readout exactly when their difference is a
complementary pair. Thus the fibers of the pair-sum observation are
precisely translates of its complementary kernel.
-/
theorem complementaryPairReadout_eq_iff_difference_complementary
    (x y : Fin 2 → ℝ) :
    complementaryPairReadout x = complementaryPairReadout y ↔
      (x 1 - y 1) = -(x 0 - y 0) := by
  unfold complementaryPairReadout
  constructor <;> intro h <;> linarith

end CRPCRD
