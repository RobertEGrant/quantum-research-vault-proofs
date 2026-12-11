/-
  P004 — Decadic Factorization via the Logarithmic–Geometric Split
         (The Exact Integer Correction to the Mantissa Bridge)
  Lean 4 Formalization (Polymath BFN™ Corpus)
  Author: Robert Edward Grant (December 4, 2026)
  Compiler: Lean 4.20.0 (0 errors, 0 skipped steps / 0 sorry)
-/

namespace PolymathBfn.P004

/-- Theorem 1 (Right-Triangle Factor Identity A² = G² + D²):
    For any factor pair (p, q) with cleared midpoint 2A = p + q,
    product G² = p·q, and cleared half-gap 2D = q - p:
    (p + q)² = 4·p·q + (q - p)². -/
theorem factor_right_triangle_identity (p q : Int) :
    (p + q) * (p + q) = 4 * (p * q) + (q - p) * (q - p) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (q - p) * (q - p) = q * q - q * p - p * q + p * p := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h3 : p * q = q * p := Int.mul_comm p q
  omega

/-- Theorem 2 (Exact Integer Correction to Floor Square Root):
    Writing N = m² + r with m = ⌊√N⌋ and 0 ≤ r ≤ 2m, and exact midpoint
    A = m + c (integer correction c ≥ 0), the half-gap square is exactly
    D² = A² - N = c² + 2·m·c - r. -/
theorem exact_integer_mantissa_correction (m r c : Int) :
    (m + c) * (m + c) - (m * m + r) = c * c + 2 * (m * c) - r := by
  have h1 : (m + c) * (m + c) = m * m + m * c + c * m + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : m * c = c * m := Int.mul_comm m c
  omega

/-- Theorem 3 (Zero-Correction Special Case c = 0):
    When c = 0, A = m = √N requires r = 0 and D = 0 (perfect square N = m²). -/
theorem zero_correction_perfect_square (m r D : Int) (hr : 0 ≤ r)
    (h : (m + 0) * (m + 0) - (m * m + r) = D * D) :
    r = 0 ∧ D * D = 0 := by
  have hsq : 0 ≤ D * D := by
    by_cases hp : 0 ≤ D
    · exact Int.mul_nonneg hp hp
    · have hn : 0 ≤ -D := by omega
      have hm := Int.mul_nonneg hn hn
      rw [Int.neg_mul_neg] at hm
      exact hm
  simp only [Int.add_zero] at h
  omega

/-- Theorem 4 (Exact Factor Reconstruction from Integer Correction c):
    If c² + 2·m·c - r = D², then (m + c - D)(m + c + D) = m² + r = N. -/
theorem factor_reconstruction_from_correction (m r c D : Int)
    (h : c * c + 2 * (m * c) - r = D * D) :
    (m + c - D) * (m + c + D) = m * m + r := by
  have h1 := exact_integer_mantissa_correction m r c
  have h2 : (m + c - D) * (m + c + D) = (m + c) * (m + c) - D * D := by
    rw [Int.sub_mul, Int.mul_add (m + c), Int.mul_add D]
    have hc : (m + c) * D = D * (m + c) := Int.mul_comm (m + c) D
    omega
  omega

/-- Theorem 5 (Unified Capstone — P004 Master Synthesis):
    Combines the factor right-triangle identity, exact integer mantissa correction,
    and exact factor reconstruction. -/
theorem p004_master_synthesis (p q m r c D : Int)
    (h : c * c + 2 * (m * c) - r = D * D) :
    (p + q) * (p + q) = 4 * (p * q) + (q - p) * (q - p) ∧
    (m + c) * (m + c) - (m * m + r) = c * c + 2 * (m * c) - r ∧
    (m + c - D) * (m + c + D) = m * m + r := by
  exact ⟨factor_right_triangle_identity p q, exact_integer_mantissa_correction m r c,
    factor_reconstruction_from_correction m r c D h⟩

end PolymathBfn.P004
