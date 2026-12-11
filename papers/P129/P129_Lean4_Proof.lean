/-
  P129 — The Transcendent Identity
  Lean 4 Formalization (Polymath BFN™ Corpus — 5.00 Novelty Flagship)
  Catalogued equation: G211 (Circle–hyperbola defect Δ_CH(x, y) = C(x, y) - H(x, y) = 2y²,
  with Δ_CH = 0 ↔ y = 0).
  Compiler: Lean 4.20.0 (0 errors, 0 skipped steps / 0 sorry)
-/

namespace PolymathBfn.P129

/-- Circle quadratic form C(x, y) = x² + y². -/
def circleForm (x y : Int) : Int := x * x + y * y

/-- Hyperbola quadratic form H(x, y) = x² - y². -/
def hyperbolaForm (x y : Int) : Int := x * x - y * y

/-- Circle–hyperbola defect Δ_CH(x, y) = C(x, y) - H(x, y). -/
def defectCH (x y : Int) : Int := circleForm x y - hyperbolaForm x y

/-- Theorem 1 (G211a — Exact Circle–Hyperbola Defect Identity):
    For all (x, y), Δ_CH(x, y) = C(x, y) - H(x, y) = 2y². -/
theorem circle_hyperbola_defect (x y : Int) :
    defectCH x y = 2 * (y * y) := by
  unfold defectCH circleForm hyperbolaForm
  omega

/-- Theorem 2 (G211b — Defect Non-Negativity & Vanishing Equivalence):
    Δ_CH(x, y) ≥ 0 everywhere, and Δ_CH(x, y) = 0 if and only if y = 0. -/
theorem defect_zero_iff_y_zero (x y : Int) :
    defectCH x y ≥ 0 ∧ (defectCH x y = 0 ↔ y = 0) := by
  rw [circle_hyperbola_defect]
  have hy : y * y ≥ 0 := by
    by_cases h0 : y ≥ 0
    · exact Int.mul_nonneg h0 h0
    · have hneg : -y ≥ 0 := by omega
      have hm : (-y) * (-y) ≥ 0 := Int.mul_nonneg hneg hneg
      rw [Int.neg_mul_neg] at hm
      exact hm
  constructor
  · omega
  · constructor
    · intro h
      have hsq : y * y = 0 := by omega
      rcases Int.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
    · intro hy0
      subst hy0
      rfl

/-- Theorem 3 (Shared Unit State of Circle and Hyperbola):
    At the transcendent identity points (±1, 0), both the unit circle and the unit
    hyperbola attain value 1 with zero defect. -/
theorem shared_unit_intersection :
    circleForm 1 0 = 1 ∧ hyperbolaForm 1 0 = 1 ∧ defectCH 1 0 = 0 ∧
    circleForm (-1) 0 = 1 ∧ hyperbolaForm (-1) 0 = 1 ∧ defectCH (-1) 0 = 0 := by
  decide

/-- Theorem 4 (Complementary Sum Identity):
    Adding the circle and hyperbola forms isolates the x-axis: C(x, y) + H(x, y) = 2x². -/
theorem circle_plus_hyperbola (x y : Int) :
    circleForm x y + hyperbolaForm x y = 2 * (x * x) := by
  unfold circleForm hyperbolaForm
  omega

/-- Theorem 5 (Quadratic Scale Homogeneity):
    Scaling a shape by factor k scales C, H, and Δ_CH uniformly by k²,
    preserving the dimensionless identity ratio. -/
theorem quadratic_scale_homogeneity (k x y : Int) :
    defectCH (k * x) (k * y) = (k * k) * defectCH x y := by
  rw [circle_hyperbola_defect, circle_hyperbola_defect]
  have hsq : (k * y) * (k * y) = (k * k) * (y * y) := by
    calc (k * y) * (k * y) = k * (y * (k * y)) := by rw [Int.mul_assoc]
      _ = k * ((y * k) * y) := by rw [← Int.mul_assoc y k y]
      _ = k * ((k * y) * y) := by rw [Int.mul_comm y k]
      _ = k * (k * (y * y)) := by rw [Int.mul_assoc k y y]
      _ = (k * k) * (y * y) := by rw [← Int.mul_assoc]
  rw [hsq]
  calc 2 * ((k * k) * (y * y)) = (2 * (k * k)) * (y * y) := by rw [← Int.mul_assoc]
    _ = ((k * k) * 2) * (y * y) := by rw [Int.mul_comm 2 (k * k)]
    _ = (k * k) * (2 * (y * y)) := by rw [Int.mul_assoc]

/-- Master Synthesis Theorem (P129 — The Transcendent Identity Synthesis): -/
theorem p129_master_synthesis (k x y : Int) :
    defectCH x y = 2 * (y * y) ∧
    (defectCH x y = 0 ↔ y = 0) ∧
    circleForm 1 0 = hyperbolaForm 1 0 ∧
    circleForm x y + hyperbolaForm x y = 2 * (x * x) ∧
    defectCH (k * x) (k * y) = (k * k) * defectCH x y :=
  ⟨circle_hyperbola_defect x y,
   (defect_zero_iff_y_zero x y).2,
   rfl,
   circle_plus_hyperbola x y,
   quadratic_scale_homogeneity k x y⟩

end PolymathBfn.P129
