
**Assumptions:** finite discarded coordinate type and finite Kraus
index types E, F, G, H, I, J; arbitrary complex Kraus matrices
V, W, U, X, Y, Z; and an arbitrary complex observable T. No
Kraus-completeness, positivity, Hermiticity, invertibility, or
normalization assumption is imposed. -/
theorem finiteGeneralPartialTraceRight_discardedKraus_six_stage_weighted_compose
    {E F G H I J : Type*}
    [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (V : E → Matrix D D ℂ)
    (W : F → Matrix D D ℂ)
    (U : G → Matrix D D ℂ)
    (X : H → Matrix D D ℂ)
    (Y : I → Matrix D D ℂ)
    (Z : J → Matrix D D ℂ)
    (T : Matrix D D ℂ) :
    (∑ p : (J × (I × H)) × (G × (F × E)),
      ((Z p.1.1 * (Y p.1.2.1 * X p.1.2.2)) *
        (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ *
      T *
      ((Z p.1.1 * (Y p.1.2.1 * X p.1.2.2)) *
        (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))) =
    ∑ e, ((V e)ᴴ *
      (∑ f, ((W f)ᴴ *
        (∑ g, ((U g)ᴴ *
          (∑ h, ((X h)ᴴ *
            (∑ i, ((Y i)ᴴ * (∑ j, (Z j)ᴴ * T * Z j)) * Y i)) * X h)) *
          U g)) * W f)) * V e := by
  calc
    (∑ p : (J × (I × H)) × (G × (F × E)),
        ((Z p.1.1 * (Y p.1.2.1 * X p.1.2.2)) *
          (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))ᴴ *
          T *
        ((Z p.1.1 * (Y p.1.2.1 * X p.1.2.2)) *
          (U p.2.1 * (W p.2.2.1 * V p.2.2.2)))) =
      ∑ e, ((V e)ᴴ *
        (∑ f, ((W f)ᴴ *
          (∑ g, ((U g)ᴴ *
            (∑ q : J × (I × H),
              (Z q.1 * (Y q.2.1 * X q.2.2))ᴴ *
                T * (Z q.1 * (Y q.2.1 * X q.2.2)))) *
            U g)) * W f)) * V e := by
              exact finiteGeneralPartialTraceRight_discardedKraus_four_stage_weighted_compose
                (D := D) (V := V) (W := W) (U := U)
                (X := fun q : J × (I × H) =>
                  Z q.1 * (Y q.2.1 * X q.2.2)) T
    _ = ∑ e, ((V e)ᴴ *
        (∑ f, ((W f)ᴴ *
          (∑ g, ((U g)ᴴ *
            (∑ h, ((X h)ᴴ *
              (∑ i, ((Y i)ᴴ * (∑ j, (Z j)ᴴ * T * Z j)) * Y i)) * X h)) *
            U g)) * W f)) * V e := by
              rw [finiteGeneralPartialTraceRight_discardedKraus_three_stage_weighted_compose
                (D := D) (V := X) (W := Y) (U := Z) T]

end

end CRPCRD