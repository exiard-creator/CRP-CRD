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

end CRPCRD.Omnidirectional
