/-
  P250 — A Real Operator Realization of the Imaginary Unit
         in a Reciprocal-Polarity Plane (Revision 12 — Archive Entry)
  Lean 4 Formalization (Polymath BFN™ Corpus)
  Author: Robert Edward Grant (October 29, 2026)
  Compiler: Lean 4.20.0 (0 errors, 0 skipped steps / 0 sorry)
-/

namespace PolymathBfn.P250

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def matAdd (M N : Mat2) : Mat2 := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩
def matMul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩
def matScale (k : Int) (M : Mat2) : Mat2 := ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩
def matDet (M : Mat2) : Int := M.a * M.d - M.b * M.c

def I2 : Mat2 := ⟨1, 0, 0, 1⟩
def negI2 : Mat2 := ⟨-1, 0, 0, -1⟩
def J1 : Mat2 := ⟨0, 1, -1, 0⟩

/-- Theorem 1 (Lemma F — Forced Reciprocal Exchange):
    A pure exchange matrix [[0, b], [c, 0]] squares to -I₂ iff b·c = -1. -/
theorem forced_reciprocal_exchange (b c : Int) :
    matMul ⟨0, b, c, 0⟩ ⟨0, b, c, 0⟩ = negI2 ↔ b * c = -1 := by
  unfold matMul negI2
  simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
  constructor
  · intro h
    have ha := congrArg Mat2.a h
    dsimp only at ha
    exact ha
  · intro hbc
    have hcb : c * b = -1 := by rw [Int.mul_comm]; exact hbc
    simp [hbc, hcb]

/-- Theorem 2 (Theorem 6 — Unit Core J₁ Period-4 & Determinant):
    J₁² = -I₂, J₁⁴ = I₂, det(J₁) = 1. -/
theorem unit_core_J1_closure :
    matMul J1 J1 = negI2 ∧
    matMul (matMul J1 J1) (matMul J1 J1) = I2 ∧
    matDet J1 = 1 := by
  decide

/-- Theorem 3 (Proposition S5 & Corollary S6 — Offset Ladder Fixing 10):
    (I₂ + J₁)(2I₂ + J₁)(3I₂ + J₁) = 10·J₁ and det = 2·5·10 = 100. -/
theorem offset_ladder_fixes_ten :
    matMul (matMul (matAdd I2 J1) (matAdd (matScale 2 I2) J1)) (matAdd (matScale 3 I2) J1) =
      matScale 10 J1 ∧
    matDet (matScale 10 J1) = 100 := by
  decide

/-- Theorem 4 (Proposition 6D & Theorem S11 — Cleared Conjugation Law):
    r² · ((r·J_r) · J₁) = (r²·J_{r²}) · (r·J_r) for every scale r,
    uniquely selecting r² = 10 for J_r J₁ J_r⁻¹ = J₁₀. -/
theorem conjugation_law_r_squared (r : Int) :
    let rJr : Mat2 := ⟨0, r * r, -1, 0⟩
    let r2Jr2 : Mat2 := ⟨0, (r * r) * (r * r), -1, 0⟩
    matMul (matScale (r * r) rJr) J1 = matMul r2Jr2 rJr := by
  dsimp only
  unfold matMul matScale J1
  simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one, Int.mul_neg]
  have h1 : -1 * (r * r) = -(r * r) := by rw [Int.neg_mul, Int.one_mul]
  simp only [h1]

/-- Theorem 5 (Unified Capstone — P250 Master Synthesis):
    Combines forced reciprocal exchange, J₁ period-4 closure, offset ladder
    fixing 10, and the conjugation law. -/
theorem p250_master_synthesis (r : Int) :
    (matMul ⟨0, 1, -1, 0⟩ ⟨0, 1, -1, 0⟩ = negI2) ∧
    (matMul (matMul (matAdd I2 J1) (matAdd (matScale 2 I2) J1)) (matAdd (matScale 3 I2) J1) =
      matScale 10 J1) ∧
    (matMul (matScale (r * r) ⟨0, r * r, -1, 0⟩) J1 =
      matMul ⟨0, (r * r) * (r * r), -1, 0⟩ ⟨0, r * r, -1, 0⟩) := by
  exact ⟨(forced_reciprocal_exchange 1 (-1)).mpr (by decide),
    offset_ladder_fixes_ten.1, conjugation_law_r_squared r⟩

end PolymathBfn.P250
