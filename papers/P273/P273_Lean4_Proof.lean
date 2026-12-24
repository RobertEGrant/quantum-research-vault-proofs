/-
  Paper ID: P273
  Title: Reciprocal Coordinate Plane 192 Declaration LEAN Complete
  Author: Robert Edward Grant (The Institute of Unified Mathematics)
  Date: 2026-12-24
  Lean Version: 4.20.0 (Standalone Core Prelude — Zero External Imports)

  This file formalizes the core algebraic, geometric, and symmetry theorems of
  the Reciprocal Coordinate Plane (RCP):
    1. Complete directed cell encoding bijection (Theorem 1)
    2. Transported cell arithmetic, worked examples, and Euclidean metric (Theorem 2)
    3. Logarithmic mirror symmetry, Klein-4 fourfold symmetry, and D4 eightfold symmetry
    4. Real-operator complex structure J_λ with J_λ² = -I and det(J_λ) = 1
    5. Quarter-turn rotation isometry whose half-turn is reciprocal inversion
    6. AM–GM quadratic and Pythagorean right-triangle identities
    7. Reciprocal hypersphere S³ stereographic model (unit norm, north-pole avoidance,
       unity south pole, reciprocal reflection, and 2D plane section)
    8. Master synthesis theorem combining all RCP invariants
-/

namespace PolymathBfn.P273

/-! ### Section 1: Directed Cell Encoding (Theorem 1) -/

/-- Tagged reciprocal cell states:
    - `neutral` represents the neutral unity center `1/1` (decoded cell `0`)
    - `right k` represents `→ (k+1)/1` (decoded cell `+(k+1)`)
    - `left k` represents `← 1/(k+1)` (decoded cell `-(k+1)`) -/
inductive CellState : Type where
  | neutral : CellState
  | right (k : Nat) : CellState
  | left (k : Nat) : CellState
  deriving DecidableEq, Repr

/-- Encoding map `E : Int → CellState` from directed cell positions to reciprocal states. -/
def encodeCell (c : Int) : CellState :=
  if c > 0 then
    CellState.right (c.natAbs - 1)
  else if c = 0 then
    CellState.neutral
  else
    CellState.left (c.natAbs - 1)

/-- Decoding map `D : CellState → Int` from reciprocal states to directed cell positions. -/
def decodeCell : CellState → Int
  | CellState.neutral => 0
  | CellState.right k => (k : Int) + 1
  | CellState.left k  => -((k : Int) + 1)

/-- Theorem 1a: Decoding after encoding is the identity on `Int`. -/
theorem decode_encodeCell (c : Int) : decodeCell (encodeCell c) = c := by
  unfold encodeCell
  split
  · next hpos =>
    simp only [decodeCell]
    omega
  · next hnpos =>
    split
    · next hzero =>
      simp only [decodeCell]
      omega
    · next hneg =>
      simp only [decodeCell]
      omega

/-- Theorem 1b: Encoding after decoding is the identity on `CellState`. -/
theorem encode_decodeCell (x : CellState) : encodeCell (decodeCell x) = x := by
  cases x with
  | neutral =>
    rfl
  | right k =>
    unfold decodeCell encodeCell
    have hpos : ((k : Int) + 1) > 0 := by omega
    have hnat : (((k : Int) + 1).natAbs - 1) = k := by omega
    simp only [hpos, ↓reduceIte, hnat]
  | left k =>
    unfold decodeCell encodeCell
    have hnpos : ¬(-((k : Int) + 1) > 0) := by omega
    have hne : ¬(-((k : Int) + 1) = 0) := by omega
    have hnat : ((-((k : Int) + 1)).natAbs - 1) = k := by omega
    simp only [hnpos, hne, ↓reduceIte, hnat]

/-! ### Section 2: Transported Arithmetic & Euclidean Metric (Theorem 2) -/

def cellAdd (x y : CellState) : CellState := encodeCell (decodeCell x + decodeCell y)
def cellSub (x y : CellState) : CellState := encodeCell (decodeCell x - decodeCell y)
def cellMul (x y : CellState) : CellState := encodeCell (decodeCell x * decodeCell y)
def cellNeg (x : CellState) : CellState := encodeCell (-decodeCell x)

/-- Theorem 2a: Transported addition and multiplication respect decoding,
    with distinct additive identity `neutral` and multiplicative identity `right 0`. -/
theorem cell_arithmetic_laws (x y : CellState) :
    decodeCell (cellAdd x y) = decodeCell x + decodeCell y ∧
    decodeCell (cellMul x y) = decodeCell x * decodeCell y ∧
    cellAdd x CellState.neutral = x ∧
    cellMul x (CellState.right 0) = x ∧
    CellState.neutral ≠ CellState.right 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cellAdd; exact decode_encodeCell _
  · unfold cellMul; exact decode_encodeCell _
  · unfold cellAdd
    have h0 : decodeCell CellState.neutral = 0 := rfl
    rw [h0, Int.add_zero]
    exact encode_decodeCell x
  · unfold cellMul
    have h1 : decodeCell (CellState.right 0) = 1 := rfl
    rw [h1, Int.mul_one]
    exact encode_decodeCell x
  · intro h; cases h

/-- Theorem 2b: Worked cell arithmetic examples crossing neutral unity (Section 2.2–2.3):
    `(→ 3) ⊖ (→ 5) = ← 1/2`, `(← 1/2) ⊕ (→ 3) = → 1`, `(← 1/2) ⊕ (→ 5) = → 3`. -/
theorem cell_worked_examples :
    cellSub (encodeCell 3) (encodeCell 5) = CellState.left 1 ∧
    cellAdd (CellState.left 1) (encodeCell 3) = CellState.right 0 ∧
    cellAdd (CellState.left 1) (encodeCell 5) = CellState.right 2 := by
  decide

/-- Theorem 2c: Cell reflection is an involution swapping `right k` and `left k`,
    and `(→ n) ⊙ (← 1/n)` decodes to `-(n^2)` rather than unity. -/
theorem cell_reflection_and_product_distinction (k : Nat) :
    cellNeg (CellState.right k) = CellState.left k ∧
    cellNeg (CellState.left k) = CellState.right k ∧
    decodeCell (cellMul (CellState.right k) (CellState.left k)) =
      -(((k : Int) + 1) * ((k : Int) + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cellNeg decodeCell
    have h := encode_decodeCell (CellState.left k)
    simpa [decodeCell] using h
  · unfold cellNeg decodeCell
    have h := encode_decodeCell (CellState.right k)
    have hneg : -(-((k : Int) + 1)) = (k : Int) + 1 := by omega
    rw [hneg]
    simpa [decodeCell] using h
  · unfold cellMul
    rw [decode_encodeCell]
    simp only [decodeCell, Int.mul_neg]

/-- Planar squared Euclidean distance on `CellState × CellState`. -/
def dE2 (u v : CellState × CellState) : Int :=
  (decodeCell u.1 - decodeCell v.1) * (decodeCell u.1 - decodeCell v.1) +
  (decodeCell u.2 - decodeCell v.2) * (decodeCell u.2 - decodeCell v.2)

/-- Theorem 2d: `dE2` is symmetric, non-negative, and vanishes iff `u = v`. -/
theorem dE2_metric_properties (u v : CellState × CellState) :
    dE2 u v = dE2 v u ∧ dE2 u v ≥ 0 ∧ (dE2 u v = 0 ↔ u = v) := by
  have hsq : ∀ a : Int, a * a ≥ 0 := fun a => by
    by_cases h : a ≥ 0
    · exact Int.mul_nonneg h h
    · have h' : -a ≥ 0 := by omega
      have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
      rw [heq]
      exact Int.mul_nonneg h' h'
  have hsq_zero : ∀ a : Int, a * a = 0 → a = 0 := fun a ha => by
    rcases Int.mul_eq_zero.mp ha with h | h <;> exact h
  refine ⟨?_, ?_, ?_⟩
  · unfold dE2
    have h1 : decodeCell u.1 - decodeCell v.1 = -(decodeCell v.1 - decodeCell u.1) := by omega
    have h2 : decodeCell u.2 - decodeCell v.2 = -(decodeCell v.2 - decodeCell u.2) := by omega
    rw [h1, h2, Int.neg_mul_neg, Int.neg_mul_neg]
  · unfold dE2
    have h1 := hsq (decodeCell u.1 - decodeCell v.1)
    have h2 := hsq (decodeCell u.2 - decodeCell v.2)
    omega
  · constructor
    · intro h0
      unfold dE2 at h0
      have h1 := hsq (decodeCell u.1 - decodeCell v.1)
      have h2 := hsq (decodeCell u.2 - decodeCell v.2)
      have hz1 : (decodeCell u.1 - decodeCell v.1) * (decodeCell u.1 - decodeCell v.1) = 0 := by omega
      have hz2 : (decodeCell u.2 - decodeCell v.2) * (decodeCell u.2 - decodeCell v.2) = 0 := by omega
      have hd1 : decodeCell u.1 = decodeCell v.1 := by
        have := hsq_zero _ hz1; omega
      have hd2 : decodeCell u.2 = decodeCell v.2 := by
        have := hsq_zero _ hz2; omega
      have hu1 : u.1 = v.1 := by
        have := congrArg encodeCell hd1
        rw [encode_decodeCell, encode_decodeCell] at this
        exact this
      have hu2 : u.2 = v.2 := by
        have := congrArg encodeCell hd2
        rw [encode_decodeCell, encode_decodeCell] at this
        exact this
      cases u; cases v; simp only at hu1 hu2; rw [hu1, hu2]
    · intro heq
      rw [heq]
      unfold dE2
      simp only [Int.sub_self, Int.mul_zero, Int.add_zero]

/-! ### Section 3: Logarithmic Mirrors, Quarter-Turn Rotation, and Eightfold Symmetry -/

def mirrorX (p : Int × Int) : Int × Int := (-p.1, p.2)
def mirrorY (p : Int × Int) : Int × Int := (p.1, -p.2)
def rot90 (p : Int × Int) : Int × Int := (-p.2, p.1)
def normSq2 (p : Int × Int) : Int := p.1 * p.1 + p.2 * p.2

/-- Theorem 3: Mirror involutions commute (fourfold Klein-4 symmetry) and fix unity `(0, 0)`. -/
theorem mirror_fourfold_symmetry (p : Int × Int) :
    mirrorX (mirrorX p) = p ∧
    mirrorY (mirrorY p) = p ∧
    mirrorX (mirrorY p) = mirrorY (mirrorX p) ∧
    (mirrorX p = p ∧ mirrorY p = p ↔ p = (0, 0)) := by
  cases p with
  | mk u v =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mirrorX, Int.neg_neg]
    · simp only [mirrorY, Int.neg_neg]
    · simp only [mirrorX, mirrorY]
    · constructor
      · intro ⟨hx, hy⟩
        simp only [mirrorX, mirrorY, Prod.mk.injEq] at hx hy
        have hu : u = 0 := by omega
        have hv : v = 0 := by omega
        rw [hu, hv]
      · intro h
        rw [h]
        simp only [mirrorX, mirrorY, Int.neg_zero, and_self]

/-- Theorem 4: Quarter-turn rotation has order 4, its half-turn is componentwise
    reciprocal inversion `(-u, -v)`, and it preserves the squared logarithmic norm. -/
theorem quarter_rotation_laws (p : Int × Int) :
    rot90 (rot90 p) = (-p.1, -p.2) ∧
    rot90 (rot90 (rot90 (rot90 p))) = p ∧
    normSq2 (rot90 p) = normSq2 p := by
  cases p with
  | mk u v =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [rot90]
    · simp only [rot90, Int.neg_neg]
    · simp only [rot90, normSq2, Int.neg_mul_neg]
      omega

/-- Theorem 5: Eightfold dihedral relation `mirrorX ∘ rot90` swaps coordinates `(u, v) ↦ (v, u)`
    and is an involution preserving `normSq2`. -/
theorem eightfold_diagonal_symmetry (p : Int × Int) :
    mirrorX (rot90 p) = (p.2, p.1) ∧
    mirrorX (rot90 (mirrorX (rot90 p))) = p ∧
    normSq2 (mirrorX (rot90 p)) = normSq2 p := by
  cases p with
  | mk u v =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [mirrorX, rot90, Int.neg_neg]
    · simp only [mirrorX, rot90, Int.neg_neg]
    · simp only [mirrorX, rot90, normSq2, Int.neg_neg]
      omega

/-! ### Section 4: Real-Operator Complex Structure `J_λ` with `J_λ² = -I` -/

/-- A 2×2 real (integer-entry) matrix. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def matMul (M N : Mat2) : Mat2 :=
  { a := M.a * N.a + M.b * N.c
    b := M.a * N.b + M.b * N.d
    c := M.c * N.a + M.d * N.c
    d := M.c * N.b + M.d * N.d }

def matDet (M : Mat2) : Int := M.a * M.d - M.b * M.c
def matTrace (M : Mat2) : Int := M.a + M.d

/-- The one-parameter family of real complex-structure operators `J_λ`. -/
def J_op (lam : Int) : Mat2 :=
  { a := lam
    b := -(lam * lam + 1)
    c := 1
    d := -lam }

def negI : Mat2 := { a := -1, b := 0, c := 0, d := -1 }

/-- Theorem 6: For every parameter `λ : Int`, the real operator `J_λ` satisfies
    `J_λ² = -I`, `det(J_λ) = 1`, and `tr(J_λ) = 0`. -/
theorem J_op_complex_structure (lam : Int) :
    matMul (J_op lam) (J_op lam) = negI ∧
    matDet (J_op lam) = 1 ∧
    matTrace (J_op lam) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold matMul J_op negI
    dsimp only
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.mul_one]; omega
    · rw [Int.mul_neg, Int.neg_mul_neg, Int.mul_comm lam (lam * lam + 1)]; omega
    · rw [Int.one_mul, Int.neg_mul, Int.mul_one]; omega
    · rw [Int.one_mul, Int.neg_mul_neg]; omega
  · unfold matDet J_op
    dsimp only
    rw [Int.mul_neg, Int.neg_mul, Int.mul_one]
    omega
  · unfold matTrace J_op
    dsimp only
    omega

/-! ### Section 5: AM–GM Quadratic Identity & Right-Triangle Similarity -/

/-- Theorem 7: AM–GM quadratic identity `(a + b)² = (a - b)² + 4ab` relating
    sum, difference, and product (hyperbola to right triangle). -/
theorem am_gm_quadratic_identity (a b : Int) :
    (a + b) * (a + b) = (a - b) * (a - b) + 4 * (a * b) := by
  have h1 : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hc : b * a = a * b := Int.mul_comm b a
  rw [h1, h2, hc]
  omega

/-- Theorem 8: Pythagorean right-triangle identity `(x² + y²)² = (x² - y²)² + (2xy)²`,
    realizing the arithmetic-mean hypotenuse and geometric-mean leg. -/
theorem pythagorean_am_gm_triangle (x y : Int) :
    (x * x + y * y) * (x * x + y * y) =
      (x * x - y * y) * (x * x - y * y) + (2 * x * y) * (2 * x * y) := by
  have h := am_gm_quadratic_identity (x * x) (y * y)
  have h4 : 4 * (x * x * (y * y)) = (2 * x * y) * (2 * x * y) := by
    calc 4 * (x * x * (y * y))
        = (2 * 2) * ((x * x) * (y * y)) := by rfl
      _ = 2 * (2 * (x * (x * (y * y)))) := by
            rw [Int.mul_assoc, Int.mul_assoc]
      _ = 2 * (x * (2 * (x * (y * y)))) := by
            rw [← Int.mul_assoc 2 x, Int.mul_comm 2 x, Int.mul_assoc x 2]
      _ = 2 * (x * (2 * (y * (y * x)))) := by
            rw [Int.mul_comm x (y * y), Int.mul_assoc]
      _ = 2 * (x * (y * (2 * (y * x)))) := by
            rw [← Int.mul_assoc 2 y, Int.mul_comm 2 y, Int.mul_assoc y 2]
      _ = 2 * (x * (y * (2 * (x * y)))) := by
            rw [Int.mul_comm y x]
      _ = (2 * x * y) * (2 * x * y) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  rw [h, h4]

/-! ### Section 6: Reciprocal Hypersphere `S³` Stereographic Model (Theorem 31) -/

/-- Stereographic denominator `D(u, v, w) = u² + v² + w² + 1`. -/
def stereoD (u v w : Int) : Int := u * u + v * v + w * w + 1

/-- Unnormalized 4D stereographic coordinates `(2u, 2v, 2w, u² + v² + w² - 1)`. -/
def stereoNum (u v w : Int) : Int × Int × Int × Int :=
  (2 * u, 2 * v, 2 * w, u * u + v * v + w * w - 1)

/-- Squared 4D Euclidean norm of a 4-tuple. -/
def normSq4 (q : Int × Int × Int × Int) : Int :=
  q.1 * q.1 + q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2

/-- Theorem 9: The stereographic denominator `D(u, v, w)` is strictly positive (`≥ 1`). -/
theorem stereoD_pos (u v w : Int) : stereoD u v w ≥ 1 := by
  have hsq : ∀ a : Int, a * a ≥ 0 := fun a => by
    by_cases h : a ≥ 0
    · exact Int.mul_nonneg h h
    · have h' : -a ≥ 0 := by omega
      have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
      rw [heq]
      exact Int.mul_nonneg h' h'
  unfold stereoD
  have hu := hsq u
  have hv := hsq v
  have hw := hsq w
  omega

/-- Theorem 10: Every stereographic image lies on the unit hypersphere `S³`:
    `‖stereoNum(u, v, w)‖² = stereoD(u, v, w)²`. -/
theorem stereo_on_unit_hypersphere (u v w : Int) :
    normSq4 (stereoNum u v w) = stereoD u v w * stereoD u v w := by
  unfold normSq4 stereoNum stereoD
  dsimp only
  have h2u : (2 * u) * (2 * u) = 4 * (u * u) := by
    calc (2 * u) * (2 * u) = 2 * (u * (2 * u)) := by rw [Int.mul_assoc]
      _ = 2 * (2 * (u * u)) := by rw [← Int.mul_assoc u 2 u, Int.mul_comm u 2, Int.mul_assoc 2 u u]
      _ = 4 * (u * u) := by rw [← Int.mul_assoc]; rfl
  have h2v : (2 * v) * (2 * v) = 4 * (v * v) := by
    calc (2 * v) * (2 * v) = 2 * (v * (2 * v)) := by rw [Int.mul_assoc]
      _ = 2 * (2 * (v * v)) := by rw [← Int.mul_assoc v 2 v, Int.mul_comm v 2, Int.mul_assoc 2 v v]
      _ = 4 * (v * v) := by rw [← Int.mul_assoc]; rfl
  have h2w : (2 * w) * (2 * w) = 4 * (w * w) := by
    calc (2 * w) * (2 * w) = 2 * (w * (2 * w)) := by rw [Int.mul_assoc]
      _ = 2 * (2 * (w * w)) := by rw [← Int.mul_assoc w 2 w, Int.mul_comm w 2, Int.mul_assoc 2 w w]
      _ = 4 * (w * w) := by rw [← Int.mul_assoc]; rfl
  rw [h2u, h2v, h2w]
  have hq := am_gm_quadratic_identity (u * u + v * v + w * w) 1
  rw [Int.mul_one] at hq
  omega

/-- Theorem 11: The stereographic map avoids the north pole `(0, 0, 0, 1)`,
    since its fourth coordinate is strictly less than `D(u, v, w)`. -/
theorem stereo_avoids_north (u v w : Int) :
    (stereoNum u v w).2.2.2 < stereoD u v w := by
  unfold stereoNum stereoD
  dsimp only
  omega

/-- Theorem 12: Unity `(0, 0, 0)` maps to the south pole `(0, 0, 0, -1)` with `D = 1`,
    and reciprocal inversion `(-u, -v, -w)` reflects the first three coordinates while
    preserving the fourth coordinate. -/
theorem stereo_unity_and_reflection (u v w : Int) :
    stereoNum 0 0 0 = (0, 0, 0, -1) ∧
    stereoD 0 0 0 = 1 ∧
    stereoNum (-u) (-v) (-w) =
      (-(2 * u), -(2 * v), -(2 * w), (stereoNum u v w).2.2.2) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold stereoNum
  dsimp only
  rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg]

/-- Theorem 13: Setting `w = 0` embeds the 2D Reciprocal Coordinate Plane as the
    equatorial section `x₃ = 0` of `S³`. -/
theorem stereo_plane_section (u v : Int) :
    (stereoNum u v 0).2.2.1 = 0 ∧
    stereoD u v 0 = normSq2 (u, v) + 1 := by
  unfold stereoNum stereoD normSq2
  dsimp only
  omega

/-! ### Section 7: Master Synthesis Theorem -/

/-- Theorem 14 (Capstone): Master synthesis combining all core RCP invariants:
    cell encoding bijection, real-operator complex structure `J_λ² = -I`,
    quarter-turn half-turn inversion, AM–GM quadratic identity, and `S³` unit hypersphere norm. -/
theorem p273_master_synthesis (c lam u v w : Int) :
    decodeCell (encodeCell c) = c ∧
    matMul (J_op lam) (J_op lam) = negI ∧
    rot90 (rot90 (u, v)) = (-u, -v) ∧
    (u + v) * (u + v) = (u - v) * (u - v) + 4 * (u * v) ∧
    normSq4 (stereoNum u v w) = stereoD u v w * stereoD u v w ∧
    stereoD u v w ≥ 1 :=
  ⟨decode_encodeCell c,
   (J_op_complex_structure lam).1,
   (quarter_rotation_laws (u, v)).1,
   am_gm_quadratic_identity u v,
   stereo_on_unit_hypersphere u v w,
   stereoD_pos u v w⟩

end PolymathBfn.P273
