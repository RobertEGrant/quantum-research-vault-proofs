/-
  Paper ID: P274
  Title: The Phenomenology of Time Revised
         (The Phenomenology of Time — The Hurwitz Resonance and Antiresonance)
  Author: Robert Edward Grant (The Institute of Unified Mathematics)
  Formalization: Standalone Lean 4.20.0 (zero external imports, core prelude only)
-/

namespace PolymathBfn.P274

/-! ### Section 1: Magnitude, Polarity, and Reciprocal Geometry (Section 2) -/

inductive Polarity where
  | pos : Polarity
  | neg : Polarity
  deriving DecidableEq, Repr

def Polarity.mul : Polarity → Polarity → Polarity
  | .pos, .pos => .pos
  | .pos, .neg => .neg
  | .neg, .pos => .neg
  | .neg, .neg => .pos

def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

def Polarity.toInt : Polarity → Int
  | .pos => 1
  | .neg => -1

structure PolarState where
  mag : Int
  pol : Polarity
  deriving DecidableEq, Repr

def PolarState.mul (A B : PolarState) : PolarState :=
  ⟨A.mag * B.mag, A.pol.mul B.pol⟩

def PolarState.I : PolarState := ⟨1, .pos⟩
def PolarState.J : PolarState := ⟨1, .neg⟩

def PolarState.scalar (A : PolarState) : Int :=
  A.pol.toInt * A.mag

/-- Eq. (1): Multiplication by `J = (1, -1)` reverses polarity while preserving magnitude. -/
theorem polar_J_mul (A : PolarState) :
    PolarState.J.mul A = ⟨A.mag, A.pol.flip⟩ := by
  cases A with
  | mk a s =>
    cases s <;> simp [PolarState.mul, PolarState.J, Polarity.mul, Polarity.flip]

/-- Eq. (1): `J^2 = I`. -/
theorem polar_J_sq :
    PolarState.J.mul PolarState.J = PolarState.I := by
  rfl

/-- Associativity of the polarity-magnitude product `⊙`. -/
theorem polar_mul_assoc (A B C : PolarState) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  cases A with
  | mk a sa =>
    cases B with
    | mk b sb =>
      cases C with
      | mk c sc =>
        cases sa <;> cases sb <;> cases sc <;>
          simp [PolarState.mul, Polarity.mul, Int.mul_assoc]

/-- Section 2.2: The scalar representation `(a, s) ↦ s * a` preserves multiplication. -/
theorem polar_scalar_hom (A B : PolarState) :
    (A.mul B).scalar = A.scalar * B.scalar := by
  cases A with
  | mk a sa =>
    cases B with
    | mk b sb =>
      cases sa <;> cases sb <;>
        simp [PolarState.mul, PolarState.scalar, Polarity.mul, Polarity.toInt,
              Int.mul_neg, Int.neg_mul, Int.neg_neg]

/-- Rational-magnitude polarity state `(num / den, pol)` for exact reciprocal inversion. -/
structure RecipState where
  num : Int
  den : Int
  pol : Polarity
  deriving DecidableEq, Repr

def RecipState.mul (A B : RecipState) : RecipState :=
  ⟨A.num * B.num, A.den * B.den, A.pol.mul B.pol⟩

/-- Eq. (2): Polarity-reversing reciprocal partner `C(a, s) = (a⁻¹, -s)`. -/
def RecipState.C (A : RecipState) : RecipState :=
  ⟨A.den, A.num, A.pol.flip⟩

/-- Eq. (2): `C` is involutive, `C(C(A)) = A`. -/
theorem recip_C_involutive (A : RecipState) :
    A.C.C = A := by
  cases A with
  | mk n d s =>
    cases s <;> rfl

/-- Eq. (2): `A ⊙ C(A)` has unit magnitude (`num = den`) and negative polarity (`J`). -/
theorem recip_mul_C_eq_J (A : RecipState) :
    (A.mul A.C).num = (A.mul A.C).den ∧ (A.mul A.C).pol = .neg := by
  cases A with
  | mk n d s =>
    cases s <;> simp [RecipState.mul, RecipState.C, Polarity.mul, Polarity.flip, Int.mul_comm]

/-! ### Section 2: Fixed-Product Hyperbola and the 31 × 61 Benchmark (Section 2.1 & Intro) -/

/-- Eq. (5): With `X = (p + q)/2` and `Y = (q - p)/2`, `X² - Y² = pq` (cleared of denominators). -/
theorem fixed_product_hyperbola (p q : Int) :
    (p + q) * (p + q) - (q - p) * (q - p) = 4 * (p * q) := by
  have h1 : (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
    calc (p + q) * (p + q)
        = p * (p + q) + q * (p + q) := Int.add_mul p q (p + q)
      _ = (p * p + p * q) + (q * p + q * q) := by rw [Int.mul_add, Int.mul_add]
      _ = (p * p + p * q) + (p * q + q * q) := by rw [Int.mul_comm q p]
      _ = p * p + 2 * (p * q) + q * q := by omega
  have h2 : (q - p) * (q - p) = q * q - 2 * (p * q) + p * p := by
    calc (q - p) * (q - p)
        = q * (q - p) - p * (q - p) := Int.sub_mul q p (q - p)
      _ = (q * q - q * p) - (p * q - p * p) := by rw [Int.mul_sub, Int.mul_sub]
      _ = (q * q - p * q) - (p * q - p * p) := by rw [Int.mul_comm q p]
      _ = q * q - 2 * (p * q) + p * p := by omega
  omega

/-- Introduction: Exact arithmetic invariants of the `(31, 61)` benchmark pair. -/
theorem benchmark_31_61 :
    31 * 61 = 1891 ∧
    (31 + 61) / 2 = 46 ∧
    (61 - 31) / 2 = 15 ∧
    46 * 46 - 15 * 15 = 1891 ∧
    43 * 43 < 1891 ∧
    1891 < 44 * 44 := by
  decide

/-! ### Section 3: Midpoint Transfer and Contrast Squaring `h ↦ h²` (Abstract) -/

/-- Abstract: Replacing `(p, q)` by `(G²/A, A) = (2pq/(p+q), (p+q)/2)` preserves the product `pq`. -/
theorem midpoint_product_preservation (p q : Int) :
    (2 * (p * q)) * (p + q) = (p * q) * ((p + q) * 2) := by
  calc (2 * (p * q)) * (p + q)
      = (p * q) * 2 * (p + q) := by rw [Int.mul_comm 2 (p * q)]
    _ = (p * q) * (2 * (p + q)) := Int.mul_assoc (p * q) 2 (p + q)
    _ = (p * q) * ((p + q) * 2) := by rw [Int.mul_comm 2 (p + q)]

/-- Abstract: Algebraic core of the contrast-coordinate squaring law `h ↦ h²`.
    For `p = u²`, `q = v²`, `h = (v - u)/(v + u)`, the updated numerator and denominator
    factors `(u² + v²) ∓ 2uv` equal `(v ∓ u)²`. -/
theorem contrast_squaring_identities (u v : Int) :
    (u * u + v * v) - 2 * (u * v) = (v - u) * (v - u) ∧
    (u * u + v * v) + 2 * (u * v) = (v + u) * (v + u) := by
  constructor
  · symm
    calc (v - u) * (v - u)
        = v * (v - u) - u * (v - u) := Int.sub_mul v u (v - u)
      _ = (v * v - v * u) - (u * v - u * u) := by rw [Int.mul_sub, Int.mul_sub]
      _ = (v * v - u * v) - (u * v - u * u) := by rw [Int.mul_comm v u]
      _ = (u * u + v * v) - 2 * (u * v) := by omega
  · symm
    calc (v + u) * (v + u)
        = v * (v + u) + u * (v + u) := Int.add_mul v u (v + u)
      _ = (v * v + v * u) + (u * v + u * u) := by rw [Int.mul_add, Int.mul_add]
      _ = (v * v + u * v) + (u * v + u * u) := by rw [Int.mul_comm v u]
      _ = (u * u + v * v) + 2 * (u * v) := by omega

/-! ### Section 4: Metallic Means and the `√10` Radical Progression (Section 3) -/

/-- Even-indexed metallic-mean radicand `k² + 1` in `δ_{2k} = k + √(k² + 1)`. -/
def evenRadicand (k : Int) : Int := k * k + 1

/-- Multiplication in the quadratic ring `ℤ[√d]`, represented as pairs `(a, b)` for `a + b√d`. -/
def quadMul (d : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + d * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

/-- Eqs. (7)–(9): The even-indexed radicands `2, 5, 10` satisfy `2 * 5 = 10` (`√2 * √5 = √10`). -/
theorem metallic_radical_progression :
    evenRadicand 1 = 2 ∧
    evenRadicand 2 = 5 ∧
    evenRadicand 3 = 10 ∧
    evenRadicand 1 * evenRadicand 2 = evenRadicand 3 := by
  decide

/-- Eq. (6)–(7): Every even-indexed metallic mean `δ_{2k} = k + √(k² + 1)` satisfies
    `δ_{2k}² = 2k · δ_{2k} + 1` in `ℤ[√(k² + 1)]`. -/
theorem even_metallic_quadratic (k : Int) :
    quadMul (evenRadicand k) (k, 1) (k, 1) = (2 * (k * k) + 1, 2 * k) := by
  simp only [quadMul, evenRadicand, Int.mul_one, Int.one_mul]
  apply Prod.ext <;> omega

/-- Section 3 Table: The golden-ratio cubic `ϕ³ = ((1 + √5)/2)³ = 2 + √5 = δ₄`,
    verified in `ℤ[√5]` as `(1 + √5)³ = 8(2 + √5) = 16 + 8√5`. -/
theorem golden_ratio_cubic_eq_delta4 :
    quadMul 5 (quadMul 5 (1, 1) (1, 1)) (1, 1) = (16, 8) := by
  rfl

/-! ### Section 5: Decimal Reciprocal Equivalence and Uniqueness of `√10` (Sections 4–5) -/

/-- Theorem 1 & Eq. (14)–(16): For any positive starting value `a` and base `B`,
    the parallel-multiplication condition `a * r = B * (a / r)` (cleared: `a * r² = B * a`)
    uniquely selects `r² = B`. -/
theorem decimal_reciprocal_uniqueness (a r B : Int) (ha : a > 0) :
    a * (r * r) = B * a ↔ r * r = B := by
  constructor
  · intro h
    rw [Int.mul_comm B a] at h
    exact Int.eq_of_mul_eq_mul_left (by omega) h
  · intro h
    rw [h, Int.mul_comm]

/-- Section 4.1: `√10` is not an integer (`3² = 9 < 10 < 16 = 4²`). -/
theorem sqrt10_non_integer (r : Int) : r * r ≠ 10 := by
  by_cases hhi : 4 ≤ r
  · have hnonneg : 0 ≤ r - 4 := by omega
    have hsq : 0 ≤ (r - 4) * (r - 4) := Int.mul_nonneg hnonneg hnonneg
    have hexp : (r - 4) * (r - 4) = r * r - 8 * r + 16 := by
      calc (r - 4) * (r - 4)
          = r * (r - 4) - 4 * (r - 4) := Int.sub_mul r 4 (r - 4)
        _ = (r * r - r * 4) - (4 * r - 4 * 4) := by rw [Int.mul_sub, Int.mul_sub]
        _ = r * r - 8 * r + 16 := by omega
    omega
  · by_cases hlo : r ≤ -4
    · have hnonneg : 0 ≤ -4 - r := by omega
      have hsq : 0 ≤ (-4 - r) * (-4 - r) := Int.mul_nonneg hnonneg hnonneg
      have hexp : (-4 - r) * (-4 - r) = r * r + 8 * r + 16 := by
        calc (-4 - r) * (-4 - r)
            = (-4) * (-4 - r) - r * (-4 - r) := Int.sub_mul (-4) r (-4 - r)
          _ = ((-4) * (-4) - (-4) * r) - (r * (-4) - r * r) := by rw [Int.mul_sub, Int.mul_sub]
          _ = r * r + 8 * r + 16 := by omega
      omega
    · have hrange : r = -3 ∨ r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Section 6: Scale-Invariant Opposite-Polarity Pairing (Section 6, Theorem 2) -/

/-- Theorem 2: If `u = -10v` and `uv = -A`, then `u² = 10A` and `10v² = A`. -/
theorem opposite_polarity_pairing (u v A : Int) (hratio : u = -10 * v) (hprod : u * v = -A) :
    u * u = 10 * A ∧ 10 * (v * v) = A := by
  have hv : 10 * (v * v) = A := by
    rw [hratio] at hprod
    have h1 : (-10 * v) * v = -(10 * (v * v)) := by
      calc (-10 * v) * v
          = (-10) * (v * v) := Int.mul_assoc (-10) v v
        _ = -(10 * (v * v)) := Int.neg_mul 10 (v * v)
    omega
  constructor
  · rw [hratio]
    have h2 : (-10 * v) * (-10 * v) = 10 * (10 * (v * v)) := by
      calc (-10 * v) * (-10 * v)
          = (-10) * (v * (-10 * v)) := Int.mul_assoc (-10) v (-10 * v)
        _ = (-10) * ((-10 * v) * v) := by rw [Int.mul_comm v (-10 * v)]
        _ = (-10) * ((-10) * (v * v)) := by rw [Int.mul_assoc (-10) v v]
        _ = ((-10) * (-10)) * (v * v) := (Int.mul_assoc (-10) (-10) (v * v)).symm
        _ = 100 * (v * v) := by rfl
        _ = 10 * (10 * (v * v)) := by omega
    rw [h2, hv]
  · exact hv

/-- Theorem 2 (Scale Covariance): Uniform scaling by `c` preserves the tenfold ratio
    and scales the paired product by `c²`. -/
theorem opposite_polarity_scale_covariance (u v A c : Int)
    (hratio : u = -10 * v) (hprod : u * v = -A) :
    c * u = -10 * (c * v) ∧ (c * u) * (c * v) = -(c * c * A) := by
  constructor
  · rw [hratio]
    calc c * (-10 * v)
        = (c * (-10)) * v := (Int.mul_assoc c (-10) v).symm
      _ = ((-10) * c) * v := by rw [Int.mul_comm c (-10)]
      _ = -10 * (c * v) := Int.mul_assoc (-10) c v
  · calc (c * u) * (c * v)
        = c * (u * (c * v)) := Int.mul_assoc c u (c * v)
      _ = c * ((c * v) * u) := by rw [Int.mul_comm u (c * v)]
      _ = c * (c * (v * u)) := by rw [Int.mul_assoc c v u]
      _ = (c * c) * (v * u) := (Int.mul_assoc c c (v * u)).symm
      _ = (c * c) * (u * v) := by rw [Int.mul_comm v u]
      _ = (c * c) * (-A) := by rw [hprod]
      _ = -(c * c * A) := Int.mul_neg (c * c) A

/-! ### Section 7: Master Synthesis Theorem -/

/-- Capstone synthesis combining the core algebraic, geometric, and number-theoretic
    invariants of P274 (The Phenomenology of Time Revised). -/
theorem p274_master_synthesis :
    (PolarState.J.mul PolarState.J = PolarState.I) ∧
    (31 * 61 = 1891 ∧ 46 * 46 - 15 * 15 = 1891) ∧
    (evenRadicand 1 * evenRadicand 2 = evenRadicand 3) ∧
    (quadMul 5 (quadMul 5 (1, 1) (1, 1)) (1, 1) = (16, 8)) ∧
    (∀ p q : Int, (p + q) * (p + q) - (q - p) * (q - p) = 4 * (p * q)) ∧
    (∀ r : Int, r * r ≠ 10) := by
  refine ⟨polar_J_sq, ?_, ?_, golden_ratio_cubic_eq_delta4, fixed_product_hyperbola, sqrt10_non_integer⟩
  · exact ⟨by decide, by decide⟩
  · exact (metallic_radical_progression).2.2.2

end PolymathBfn.P274
