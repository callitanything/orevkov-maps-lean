module

public import PlaneJacobian.Orevkov.Examples

/-!
# Proof of the statement of `Challenge.lean`

The structure `PlaneJacobian.Orevkov.BoundaryData` is the one of
`PlaneJacobian/Orevkov/LinePosition.lean`, which `Challenge.lean` repeats with the same
definition. The theorem is `PlaneJacobian.Orevkov.BoundaryData.eq_seriesIII_one` of
`PlaneJacobian/Orevkov/Examples.lean`, under the name that `Challenge.lean` gives it, with the value
of `d₂'` that relation (9) then gives.
-/

public section

namespace PlaneJacobian.Orevkov

theorem BoundaryData.eq_S1_of_degree_le_nine (d : BoundaryData)
    (h9 : d.d₂' = d.dR * d.dD * d.d₂ - d.dQ) (hN : d.n₁ * d.m₁ ≤ 9) :
    d.m₁ = 9 ∧ d.n₁ = 1 ∧ d.n = 2 ∧ d.m = 1 ∧ d.dH = 1 ∧ d.n₂ = 1 ∧ d.m₂ = 5 ∧ d.ιQ = 5 ∧
      d.ιΛ = 2 ∧ d.ιD = 1 ∧ d.ι₂ = 1 ∧ d.kR = 3 ∧ d.kD = 2 ∧ d.kQ = 4 ∧ d.k₂ = 1 ∧
      d.dR = 3 ∧ d.d₂' = 23 ∧ d.dD = 4 ∧ d.d₂ = 4 ∧ d.dQ = 25 ∧ d.tdD = 4 ∧ d.td₂ = 4 ∧
      d.tdQ = 5 ∧ d.td₁' = 1 ∧ d.dΛ = 1 ∧ d.x = 3 ∧ d.dT = 1 ∧ d.dA = -1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9', h10, h11, h12, h13, h14, h15, hR, hD, h₂, hQ,
    h16, h17, h18, h19, h20, h21, h22, h23⟩ := d.eq_seriesIII_one hN
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9', h10, h11, h12, h13, h14, h15, hR, ?_, hD, h₂, hQ,
    h16, h17, h18, h19, h20, h21, h22, h23⟩
  rw [h9, hR, hD, h₂, hQ]
  norm_num

end PlaneJacobian.Orevkov
