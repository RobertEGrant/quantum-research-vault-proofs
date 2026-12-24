/-
  Paper ID: P272
  Title: Reciprocal Coordinate Plane Academic
  Author: Robert Edward Grant (The Institute of Unified Mathematics)
  Formalization: Standalone Lean 4.20.0 (core prelude only, zero external imports)

  This file formalizes the core algebraic, geometric, and symmetry results of
  "The Reciprocal Coordinate Plane: An Integrated Atlas for Arithmetic,
  Logarithmic Symmetry, Real Complex Structures, and Analytic Continuation":
    - Complete reciprocal cell encoding and decoding (Theorem 1)
    - Transported cell arithmetic, neutral unity center, and cross-center examples (Theorem 2, §2.2–2.3)
    - Euclidean metric on planar cell states (Theorem 2)
    - Real complex structure operator J with J² = -I, J⁴ = I, norm preservation, and mirror reversal (§12.4)
    - Diagonal geometry, Lorentzian sign flip, and Euclidean/Lorentzian non-equivalence (§12.4)
    - AM–GM right-triangle quadratic identity (§2.5, §12.4)
    - Spherical octant sign-reflection isometry and six axis intersections (Theorem 5)
-/

namespace PolymathBfn.P272

/-! ### 1. Directed Cell Encoding and Transported Arithmetic (Section 2.1–2.3) -/

/-- Reciprocal cell state: neutral `N` (displayed 1/1), direct `R m` (→ m/1),
    or reciprocal `L m` (← 1/m). -/
inductive CellState where
  | N : CellState
  | R : Nat → CellState
  | L : Nat → CellState
  deriving DecidableEq, Repr

/-- Validity predicate: positive displayed magnitudes for `R` and `L`. -/
def isValid : CellState → Prop
  | CellState.N => True
  | CellState.R m => m > 0
  | CellState.L m => m > 0

/-- Encoding `E : Int → CellState` (Theorem 1, integer cell lattice). -/
def encode (c : Int) : CellState :=
  if c > 0 then CellState.R c.toNat
  else if c < 0 then CellState.L (-c).toNat
  else CellState.N

/-- Decoding `D : CellState → Int` (Theorem 1). -/
def decode : CellState → Int
  | CellState.N => 0
  | CellState.R m => Int.ofNat m
  | CellState.L m => -Int.ofNat m

/-- Transported cell operations (Section 2.2). -/
def cellAdd (x y : CellState) : CellState := encode (decode x + decode y)
def cellSub (x y : CellState) : CellState := encode (decode x - decode y)
def cellMul (x y : CellState) : CellState := encode (decode x * decode y)
def cellReflect (x : CellState) : CellState := encode (-decode x)

/-- Theorem 1 (first direction): `D(E(c)) = c` for every integer cell position `c`. -/
theorem decode_encode (c : Int) : decode (encode c) = c := by
  unfold encode
  split
  · simp [decode]
    omega
  · split
    · simp [decode]
      omega
    · simp [decode]
      omega

/-- Theorem 1 (second direction): `E(D(X)) = X` for every valid cell state `X`. -/
theorem encode_decode (x : CellState) (h : isValid x) : encode (decode x) = x := by
  cases x with
  | N => rfl
  | R m =>
    simp [isValid] at h
    dsimp [decode, encode]
    split
    · congr 1
    · omega
  | L m =>
    simp [isValid] at h
    dsimp [decode, encode]
    split
    · omega
    · split
      · congr 1
        omega
      · omega

/-- Theorem 2 (additive structure): transported addition is commutative and `N`
    is the additive identity on valid states. -/
theorem cell_add_comm_and_id (x y : CellState) (hx : isValid x) :
    cellAdd x y = cellAdd y x ∧ cellAdd x CellState.N = x := by
  constructor
  · unfold cellAdd
    rw [Int.add_comm]
  · unfold cellAdd
    simp [decode]
    exact encode_decode x hx

/-- Theorem 2 & Section 2.2: `R 1` is the multiplicative identity on valid states,
    and `(→ n) ⊙ (← 1/n)` decodes to `-(n²)` (distinct from magnitude product `n · (1/n) = 1`). -/
theorem cell_mul_id_and_opposite_product (x : CellState) (hx : isValid x) (n : Int) :
    cellMul x (CellState.R 1) = x ∧
    decode (cellMul (encode n) (encode (-n))) = -(n * n) := by
  constructor
  · unfold cellMul
    simp [decode]
    exact encode_decode x hx
  · unfold cellMul
    rw [decode_encode, decode_encode, decode_encode, Int.mul_neg]

/-- Section 2.2 & 2.3 worked cross-center examples:
    `(→ 3) ⊖ (→ 5) = ← 1/2`, `(← 1/2) ⊕ (→ 5) = → 3`, `(← 1/2) ⊕ (→ 3) = → 1`. -/
theorem cross_center_examples :
    cellSub (CellState.R 3) (CellState.R 5) = CellState.L 2 ∧
    cellAdd (CellState.L 2) (CellState.R 5) = CellState.R 3 ∧
    cellAdd (CellState.L 2) (CellState.R 3) = CellState.R 1 := by
  decide

/-- Section 2.2: cell reflection `E(c) ↦ E(-c)` is an involution on valid states,
    swapping direct and reciprocal orientations while fixing neutral `N`. -/
theorem cell_reflect_involution (x : CellState) (hx : isValid x) :
    cellReflect (cellReflect x) = x ∧
    cellReflect CellState.N = CellState.N := by
  constructor
  · unfold cellReflect
    rw [decode_encode, Int.neg_neg]
    exact encode_decode x hx
  · rfl

/-! ### 2. Planar Euclidean Metric (Theorem 2) -/

/-- Squared Euclidean distance on planar reciprocal cell states `U, V ∈ C²`. -/
def planeDistSq (u v : CellState × CellState) : Int :=
  (decode u.1 - decode v.1) * (decode u.1 - decode v.1) +
  (decode u.2 - decode v.2) * (decode u.2 - decode v.2)

/-- Helper: every integer square is non-negative. -/
private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have hsq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

/-- Theorem 2: squared Euclidean distance on `C²` is symmetric and non-negative. -/
theorem plane_distance_symm_and_nonneg (u v : CellState × CellState) :
    planeDistSq u v = planeDistSq v u ∧ 0 ≤ planeDistSq u v := by
  constructor
  · unfold planeDistSq
    have h1 : (decode u.1 - decode v.1) * (decode u.1 - decode v.1) =
              (decode v.1 - decode u.1) * (decode v.1 - decode u.1) := by
      have hneg : decode u.1 - decode v.1 = -(decode v.1 - decode u.1) := by omega
      rw [hneg, Int.neg_mul_neg]
    have h2 : (decode u.2 - decode v.2) * (decode u.2 - decode v.2) =
              (decode v.2 - decode u.2) * (decode v.2 - decode u.2) := by
      have hneg : decode u.2 - decode v.2 = -(decode v.2 - decode u.2) := by omega
      rw [hneg, Int.neg_mul_neg]
    rw [h1, h2]
  · unfold planeDistSq
    exact Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)

/-! ### 3. Real Complex Structure `J`, Fourfold Symmetry, and Diagonal Geometry (§12.4) -/

/-- Real complex structure operator `J(x, y) = (-y, x)` on the logarithmic plane. -/
def realJ (p : Int × Int) : Int × Int := (-p.2, p.1)

/-- Diagonal mirror reflection `M(x, y) = (y, x)`. -/
def mirror (p : Int × Int) : Int × Int := (p.2, p.1)

/-- Componentwise negation `-I(x, y) = (-x, -y)` (reciprocal inversion in log space). -/
def negVec (p : Int × Int) : Int × Int := (-p.1, -p.2)

/-- Euclidean squared norm `Q_E(x, y) = x² + y²`. -/
def euclidNormSq (p : Int × Int) : Int := p.1 * p.1 + p.2 * p.2

/-- Lorentzian quadratic form `Q_L(x, y) = x² - y²`. -/
def lorentzForm (p : Int × Int) : Int := p.1 * p.1 - p.2 * p.2

/-- Abstract & Section 12.4: `J² = -I` (half-turn is componentwise reciprocal inversion)
    and `J⁴ = I` (fourfold symmetry). -/
theorem realJ_fourfold_symmetry (p : Int × Int) :
    realJ (realJ p) = negVec p ∧
    realJ (realJ (realJ (realJ p))) = p := by
  cases p with
  | mk x y =>
    simp [realJ, negVec]

/-- Section 12.4: `J` preserves the Euclidean squared norm, and the diagonal mirror
    reverses `J` (`M(J(p)) = -J(M(p))`). -/
theorem realJ_norm_and_mirror_reverses (p : Int × Int) :
    euclidNormSq (realJ p) = euclidNormSq p ∧
    mirror (realJ p) = negVec (realJ (mirror p)) := by
  cases p with
  | mk x y =>
    constructor
    · simp [euclidNormSq, realJ, Int.neg_mul_neg, Int.add_comm]
    · simp [mirror, realJ, negVec]

/-- Section 12.4: diagonal fixed-point characterization `M(x, y) = (x, y) ↔ x = y`,
    and Lorentzian sign flip `Q_L(M(p)) = -Q_L(p)` with vanishing on the diagonal. -/
theorem diagonal_fixed_and_lorentz_flip (x y : Int) :
    (mirror (x, y) = (x, y) ↔ x = y) ∧
    lorentzForm (mirror (x, y)) = -lorentzForm (x, y) ∧
    lorentzForm (x, x) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      simp [mirror] at h
      exact h.2
    · intro h
      subst h
      rfl
  · simp [lorentzForm, mirror]
    have hflip : ∀ a b : Int, b - a = -(a - b) := by intro a b; omega
    exact hflip (x * x) (y * y)
  · simp [lorentzForm]

/-- Section 12.4: Euclidean and Lorentzian quadratic forms are not identical. -/
theorem no_euclidean_lorentz_identification :
    ∃ p : Int × Int, euclidNormSq p ≠ lorentzForm p := by
  refine ⟨(0, 1), ?_⟩
  decide

/-! ### 4. AM–GM Right-Triangle Identity (§2.5, §12.4) -/

/-- Exact algebraic core of the AM–GM right-triangle / hyperbola-semicircle identity:
    `(a + b)² - (a - b)² = 4ab`. -/
theorem am_gm_triangle_identity (a b : Int) :
    (a + b) * (a + b) - (a - b) * (a - b) = 4 * (a * b) := by
  have h1 : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h3 : b * a = a * b := Int.mul_comm b a
  rw [h1, h2, h3]
  omega

/-! ### 5. Spherical Octant Reflections and Six Axis Intersections (Theorem 5) -/

/-- Squared Euclidean norm on `ℤ³`. -/
def normSq3 (x y z : Int) : Int := x * x + y * y + z * z

/-- Sign-reflection action of `Bool × Bool × Bool` (the 8 octant symmetries). -/
def octantReflect (sx sy sz : Bool) (x y z : Int) : Int × Int × Int :=
  (if sx then -x else x, if sy then -y else y, if sz then -z else z)

/-- Theorem 5: independent sign reflections in `X, Y, Z` preserve the spherical norm
    (making the 8 octants isometric), and all 6 axis intersections `±e₁, ±e₂, ±e₃`
    lie on the unit sphere `X² + Y² + Z² = 1`. -/
theorem spherical_octant_reflection_isometry (sx sy sz : Bool) (x y z : Int) :
    (let p := octantReflect sx sy sz x y z
     normSq3 p.1 p.2.1 p.2.2 = normSq3 x y z) ∧
    normSq3 1 0 0 = 1 ∧ normSq3 (-1) 0 0 = 1 ∧
    normSq3 0 1 0 = 1 ∧ normSq3 0 (-1) 0 = 1 ∧
    normSq3 0 0 1 = 1 ∧ normSq3 0 0 (-1) = 1 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  cases sx <;> cases sy <;> cases sz <;>
    simp [octantReflect, normSq3, Int.neg_mul_neg]

/-! ### 6. Master Synthesis Capstone Theorem -/

/-- Capstone synthesis combining the core verified invariants of Paper P272
    (The Reciprocal Coordinate Plane). -/
theorem p272_master_synthesis (c a b : Int) (p : Int × Int) :
    decode (encode c) = c ∧
    cellSub (CellState.R 3) (CellState.R 5) = CellState.L 2 ∧
    realJ (realJ p) = negVec p ∧
    realJ (realJ (realJ (realJ p))) = p ∧
    euclidNormSq (realJ p) = euclidNormSq p ∧
    lorentzForm (mirror p) = -lorentzForm p ∧
    (a + b) * (a + b) - (a - b) * (a - b) = 4 * (a * b) := by
  refine ⟨decode_encode c,
          cross_center_examples.1,
          (realJ_fourfold_symmetry p).1,
          (realJ_fourfold_symmetry p).2,
          (realJ_norm_and_mirror_reverses p).1,
          ?_,
          am_gm_triangle_identity a b⟩
  cases p with
  | mk x y => exact (diagonal_fixed_and_lorentz_flip x y).2.1

end PolymathBfn.P272
