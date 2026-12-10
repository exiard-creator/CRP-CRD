import Mathlib

/-!
# Finite overlap cocycle identity

A pointwise scalar consequence related to Proposition 4.4 in
"Omnidirectional Relational Dynamics".

The proposition states a cocycle condition for transition functions
of a line bundle. This file proves only that, if a local scalar value
is nonzero and three local representative equations hold at that
value, then the product of the three transition scalars is one.
It does not formalize the bundle transition-function axioms, an open
cover, or continuous transition functions.
-/

namespace CRPCRD.Omnidirectional

/--
If three nonzero-compatible local representatives are related around
a triple overlap, the transition factors satisfy the cocycle identity.
-/
theorem triple_overlap_cocycle_from_nonzero_local_value
    (za zb zc gab gbc gca : ℂ)
    (hab : za = gab * zb)
    (hbc : zb = gbc * zc)
    (hca : zc = gca * za)
    (hza : za ≠ 0) :
    gab * gbc * gca = 1 := by
  have hreturn : (gab * gbc * gca) * za = za := by
    calc
      (gab * gbc * gca) * za = gab * gbc * (gca * za) := by ring
      _ = gab * gbc * zc := by rw [hca]
      _ = gab * (gbc * zc) := by ring
      _ = gab * zb := by rw [hbc]
      _ = za := hab.symm
  have hzero : ((gab * gbc * gca) - 1) * za = 0 := by
    calc
      ((gab * gbc * gca) - 1) * za =
          (gab * gbc * gca) * za - 1 * za := by ring
      _ = za - za := by rw [hreturn]; ring
      _ = 0 := by ring
  rcases mul_eq_zero.mp hzero with hfactor | hstate
  · exact sub_eq_zero.mp hfactor
  · exact False.elim (hza hstate)


/--
Nonvanishing propagates around a triple overlap: if one local
representative is nonzero and the three transition equations hold,
then the other two representatives and all three transition factors
are nonzero as well.
-/
theorem triple_overlap_nonzero_propagation
    (za zb zc gab gbc gca : ℂ)
    (hab : za = gab * zb)
    (hbc : zb = gbc * zc)
    (hca : zc = gca * za)
    (hza : za ≠ 0) :
    zb ≠ 0 ∧ zc ≠ 0 ∧ gab ≠ 0 ∧ gbc ≠ 0 ∧ gca ≠ 0 := by
  have hzb : zb ≠ 0 := by
    intro hz
    apply hza
    calc
      za = gab * zb := hab
      _ = 0 := by simp [hz]
  have hgab : gab ≠ 0 := by
    intro hg
    apply hza
    calc
      za = gab * zb := hab
      _ = 0 := by simp [hg]
  have hzc : zc ≠ 0 := by
    intro hz
    apply hzb
    calc
      zb = gbc * zc := hbc
      _ = 0 := by simp [hz]
  have hgbc : gbc ≠ 0 := by
    intro hg
    apply hzb
    calc
      zb = gbc * zc := hbc
      _ = 0 := by simp [hg]
  have hgca : gca ≠ 0 := by
    intro hg
    apply hzc
    calc
      zc = gca * za := hca
      _ = 0 := by simp [hg]
  exact ⟨hzb, hzc, hgab, hgbc, hgca⟩

/--
The triple-overlap cocycle identity and nonvanishing propagation
hold together under the same local representative hypotheses.
-/
theorem triple_overlap_cocycle_and_nonzero
    (za zb zc gab gbc gca : ℂ)
    (hab : za = gab * zb)
    (hbc : zb = gbc * zc)
    (hca : zc = gca * za)
    (hza : za ≠ 0) :
    gab * gbc * gca = 1 ∧
      zb ≠ 0 ∧ zc ≠ 0 ∧ gab ≠ 0 ∧ gbc ≠ 0 ∧ gca ≠ 0 := by
  exact ⟨triple_overlap_cocycle_from_nonzero_local_value
      za zb zc gab gbc gca hab hbc hca hza,
    triple_overlap_nonzero_propagation
      za zb zc gab gbc gca hab hbc hca hza⟩

/--
The nonzero-local-value hypothesis is essential: when all local
representatives vanish, the three transition equations alone do not
force the cocycle product to be one.
-/
theorem zero_local_values_do_not_force_cocycle :
    ∃ (za zb zc gab gbc gca : ℂ),
      za = gab * zb ∧ zb = gbc * zc ∧ zc = gca * za ∧
        gab * gbc * gca ≠ 1 := by
  refine ⟨0, 0, 0, 1, 1, 2, ?_, ?_, ?_, ?_⟩ <;> norm_num

end CRPCRD.Omnidirectional
