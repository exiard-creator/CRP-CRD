import Mathlib

/-!
# Existence of an orthogonal unit direction

In a finite-dimensional complex inner-product space of dimension at
least two, every unit vector has a unit vector orthogonal to it. The
proof computes the dimension of the orthogonal complement of the
one-dimensional span and normalizes a nonzero element of that
complement.
-/

namespace CRPCRD

theorem exists_unit_orthogonal_vector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (e : E) (he : ‖e‖ = 1)
    (hdim : 2 ≤ Module.finrank ℂ E) :
    ∃ f : E, ‖f‖ = 1 ∧ inner e f = 0 := by
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at he
  let n : ℕ := Module.finrank ℂ E - 1
  have hdim' : Module.finrank ℂ E = n + 1 := by
    dsimp [n]
    omega
  have hn : 0 < n := by
    dsimp [n]
    omega
  letI : Fact (Module.finrank ℂ E = n + 1) := ⟨hdim'⟩
  have horthDim :
      Module.finrank ℂ (ℂ ∙ e)ᗮ = n :=
    Submodule.finrank_orthogonal_span_singleton (n := n) he0
  letI : Nontrivial ((ℂ ∙ e)ᗮ) :=
    Module.nontrivial_of_finrank_pos (by
      rw [horthDim]
      exact hn)
  obtain ⟨g, hg⟩ := exists_ne (0 : (ℂ ∙ e)ᗮ)
  have hg0 : (g : E) ≠ 0 := by
    intro h
    apply hg
    exact Subtype.ext h
  have hgf : ⟪e, (g : E)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp g.property
  have hgnorm : 0 < ‖(g : E)‖ := norm_pos_iff.mpr hg0
  let f : E := (‖(g : E)‖⁻¹ : ℝ) • (g : E)
  have hfnorm : ‖f‖ = 1 := by
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hgnorm)]
    exact inv_mul_cancel₀ (ne_of_gt hgnorm)
  have hfortho : ⟪e, f⟫_ℂ = 0 := by
    dsimp [f]
    rw [inner_smul_right_eq_smul]
    simp [hgf]
  exact ⟨f, hfnorm, hfortho⟩

end CRPCRD
