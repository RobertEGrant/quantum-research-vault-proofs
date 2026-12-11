/-
  P113 — The Physics of Self-Recursion: Force as Closure-Seeking Recursion,
         the Force-Triangle Cascade, and Annihilation as the Non-Recursive Principle
  Lean 4 Formalization (Polymath BFN™ Corpus — 5.00 Novelty Flagship)
  Catalogued equations: G182 (Closure residue c - b), G183 (Momentum as differential
  geometric mean c² = m² + p²), G184 (Alternating ladder branch invariants c - b ∈ {1, 2}).
  Compiler: Lean 4.20.0 (0 errors, 0 skipped steps / 0 sorry)
-/

namespace PolymathBfn.P113

/-- Odd-branch Pythagorean force triangle: a = 2k + 1, b = 2k² + 2k, c = 2k² + 2k + 1. -/
def oddLegA (k : Int) : Int := 2 * k + 1
def oddLegB (k : Int) : Int := 2 * k * k + 2 * k
def oddHypC (k : Int) : Int := 2 * k * k + 2 * k + 1

/-- Even-branch Pythagorean force triangle: a = 2k, b = k² - 1, c = k² + 1. -/
def evenLegA (k : Int) : Int := 2 * k
def evenLegB (k : Int) : Int := k * k - 1
def evenHypC (k : Int) : Int := k * k + 1

/-- Theorem 1 (G184a — Odd-Branch Force-Triangle Cascade & Closure Residue = 1):
    Every odd-branch force triangle satisfies a² + b² = c² with exact closure residue c - b = 1. -/
theorem odd_branch_force_triangle (k : Int) :
    oddLegA k * oddLegA k + oddLegB k * oddLegB k = oddHypC k * oddHypC k ∧
    oddHypC k - oddLegB k = 1 := by
  unfold oddLegA oddLegB oddHypC
  constructor
  · have hdiff : (2 * k * k + 2 * k + 1) * (2 * k * k + 2 * k + 1) -
        (2 * k * k + 2 * k) * (2 * k * k + 2 * k) =
        2 * (2 * k * k + 2 * k) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have ha : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have h4 : (2 * k) * (2 * k) = 4 * (k * k) := by
        calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := by rw [Int.mul_assoc]
          _ = 2 * ((k * 2) * k) := by rw [Int.mul_assoc]
          _ = 2 * ((2 * k) * k) := by rw [Int.mul_comm k 2]
          _ = 2 * (2 * (k * k)) := by rw [Int.mul_assoc]
          _ = 4 * (k * k) := by rw [← Int.mul_assoc]; rfl
      omega
    have hb2 : 2 * (2 * k * k + 2 * k) + 1 = 4 * (k * k) + 4 * k + 1 := by
      rw [Int.mul_assoc 2 k k]
      omega
    omega
  · omega

/-- Theorem 2 (G184b — Even-Branch Force-Triangle Cascade & Closure Residue = 2):
    Every even-branch force triangle satisfies a² + b² = c² with exact closure residue c - b = 2. -/
theorem even_branch_force_triangle (k : Int) :
    evenLegA k * evenLegA k + evenLegB k * evenLegB k = evenHypC k * evenHypC k ∧
    evenHypC k - evenLegB k = 2 := by
  unfold evenLegA evenLegB evenHypC
  constructor
  · have hb : (k * k - 1) * (k * k - 1) = (k * k) * (k * k) - 2 * (k * k) + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    have hc : (k * k + 1) * (k * k + 1) = (k * k) * (k * k) + 2 * (k * k) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have ha : (2 * k) * (2 * k) = 4 * (k * k) := by
      calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := by rw [Int.mul_assoc]
        _ = 2 * ((k * 2) * k) := by rw [Int.mul_assoc]
        _ = 2 * ((2 * k) * k) := by rw [Int.mul_comm k 2]
        _ = 2 * (2 * (k * k)) := by rw [Int.mul_assoc]
        _ = 4 * (k * k) := by rw [← Int.mul_assoc]; rfl
    omega
  · omega

/-- Theorem 3 (G182 — General Closure Residue Factorization):
    For any Pythagorean triple a² + b² = c², the closure residue r = c - b
    factors the short leg squared: a² = (c - b)(c + b). -/
theorem closure_residue_factorization (a b c : Int) (h : a * a + b * b = c * c) :
    (c - b) * (c + b) = a * a := by
  have hdiff : (c - b) * (c + b) = c * c - b * b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b c]
    omega
  omega

/-- Theorem 4 (G183 — Relativistic Momentum-Mass-Energy Closure):
    If p² = (c - m)(c + m) (momentum as differential geometric mean),
    then c² = m² + p² identically. -/
theorem momentum_differential_geometric_mean (c m p : Int)
    (hp : p * p = (c - m) * (c + m)) :
    c * c = m * m + p * p := by
  have hdiff : (c - m) * (c + m) = c * c - m * m := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm m c]
    omega
  omega

/-- Theorem 5 (Annihilation as the Non-Recursive Principle):
    When the recursive displacement vanishes (a = 0) with b ≥ 0, c ≥ 0,
    closure residue collapses to c - b = 0 (c = b), terminating recursion. -/
theorem annihilation_non_recursive_limit (b c : Int) (hb : b ≥ 0) (hc : c ≥ 0)
    (h : 0 * 0 + b * b = c * c) :
    c = b := by
  have hdiff : (c - b) * (c + b) = 0 := by
    have hd : (c - b) * (c + b) = c * c - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b c]
      omega
    omega
  rcases Int.mul_eq_zero.mp hdiff with h1 | h2
  · omega
  · omega

/-- Master Synthesis Theorem (P113 — Physics of Self-Recursion Synthesis): -/
theorem p113_master_synthesis (k a b c m p : Int)
    (htrip : a * a + b * b = c * c)
    (hp : p * p = (c - m) * (c + m)) :
    oddHypC k - oddLegB k = 1 ∧
    evenHypC k - evenLegB k = 2 ∧
    (c - b) * (c + b) = a * a ∧
    c * c = m * m + p * p :=
  ⟨(odd_branch_force_triangle k).2,
   (even_branch_force_triangle k).2,
   closure_residue_factorization a b c htrip,
   momentum_differential_geometric_mean c m p hp⟩

end PolymathBfn.P113
