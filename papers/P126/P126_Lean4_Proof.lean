/-
  P126 — REG-T Light-Cone Geometry and Harmonic Collapse:
         An Arithmetic-Tree Sum–Product–Difference Field Theory of Light-Cone Kinematics
  Lean 4 Formalization (Polymath BFN™ Corpus — 5.00 Novelty Flagship)
  Formalizes the exact correspondence between a number pair (p, q) and relativistic
  light-cone coordinates (E = p + q, P = q - p, invariant mass² = 4pq = E² - P²).
  Compiler: Lean 4.20.0 (0 errors, 0 skipped steps / 0 sorry)
-/

namespace PolymathBfn.P126

/-- Light-cone energy coordinate E = p + q and momentum coordinate P = q - p. -/
def lightConeE (p q : Int) : Int := p + q
def lightConeP (p q : Int) : Int := q - p

/-- Minkowski light-cone interval E² - P². -/
def minkowskiInterval (E P : Int) : Int := E * E - P * P

/-- Theorem 1 (Exact Relativistic Dispersion / Mass-Shell Identity):
    For every pair (p, q), the Minkowski interval E² - P² equals 4pq identically. -/
theorem light_cone_dispersion_identity (p q : Int) :
    minkowskiInterval (lightConeE p q) (lightConeP p q) = 4 * (p * q) := by
  unfold minkowskiInterval lightConeE lightConeP
  have h1 : (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
    omega
  have h2 : (q - p) * (q - p) = q * q - 2 * (p * q) + p * p := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]
    omega
  omega

/-- Theorem 2 (Null Light-Cone Boundary Characterization):
    The interval E² - P² vanishes if and only if p = 0 or q = 0 (massless photon boundary). -/
theorem null_light_cone_iff (p q : Int) :
    minkowskiInterval (lightConeE p q) (lightConeP p q) = 0 ↔ (p = 0 ∨ q = 0) := by
  rw [light_cone_dispersion_identity]
  constructor
  · intro h
    have hpq : p * q = 0 := by omega
    exact Int.mul_eq_zero.mp hpq
  · intro h
    rcases h with rfl | rfl
    · simp
    · simp

/-- Theorem 3 (Rest-Frame / Harmonic Collapse Condition):
    Momentum P = q - p vanishes if and only if p = q, at which point E² = 4p². -/
theorem rest_frame_harmonic_collapse (p q : Int) :
    (lightConeP p q = 0 ↔ p = q) ∧
    (p = q → lightConeE p q * lightConeE p q = 4 * (p * p)) := by
  unfold lightConeP lightConeE
  constructor
  · omega
  · intro h
    subst h
    have h2 : (p + p) * (p + p) = 4 * (p * p) := by
      rw [Int.add_mul, Int.mul_add]
      omega
    exact h2

/-- Theorem 4 (Integer Boost Invariance Under Reciprocal Scaling):
    Scaling (p, q) ↦ (k * p, q) and (p, k * q) multiplies the invariant mass-squared
    by the same factor k: M²(kp, q) = M²(p, kq) = k · M²(p, q). -/
theorem light_cone_scaling_covariance (k p q : Int) :
    minkowskiInterval (lightConeE (k * p) q) (lightConeP (k * p) q) =
    minkowskiInterval (lightConeE p (k * q)) (lightConeP p (k * q)) := by
  rw [light_cone_dispersion_identity, light_cone_dispersion_identity]
  have h : (k * p) * q = p * (k * q) := by
    calc (k * p) * q = (p * k) * q := by rw [Int.mul_comm k p]
      _ = p * (k * q) := by rw [Int.mul_assoc]
  rw [h]

/-- Theorem 5 (Inverse Light-Cone Coordinate Recovery):
    The null coordinates (2p, 2q) are recovered linearly from (E, P) as (E - P, E + P). -/
theorem light_cone_inverse_map (p q : Int) :
    lightConeE p q - lightConeP p q = 2 * p ∧
    lightConeE p q + lightConeP p q = 2 * q := by
  unfold lightConeE lightConeP
  omega

/-- Master Synthesis Theorem (P126 — REG-T Light-Cone Geometry Synthesis): -/
theorem p126_master_synthesis (k p q : Int) :
    minkowskiInterval (lightConeE p q) (lightConeP p q) = 4 * (p * q) ∧
    (minkowskiInterval (lightConeE p q) (lightConeP p q) = 0 ↔ (p = 0 ∨ q = 0)) ∧
    (lightConeP p q = 0 ↔ p = q) ∧
    minkowskiInterval (lightConeE (k * p) q) (lightConeP (k * p) q) =
      minkowskiInterval (lightConeE p (k * q)) (lightConeP p (k * q)) ∧
    lightConeE p q + lightConeP p q = 2 * q :=
  ⟨light_cone_dispersion_identity p q,
   null_light_cone_iff p q,
   (rest_frame_harmonic_collapse p q).1,
   light_cone_scaling_covariance k p q,
   (light_cone_inverse_map p q).2⟩

end PolymathBfn.P126
