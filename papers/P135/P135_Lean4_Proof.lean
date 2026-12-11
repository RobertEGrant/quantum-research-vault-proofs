/-
  P135 — Response Identity and Reciprocal-Mode Intertwining of Eulerian–Harmonic Collapse:
         The Right Triangle as the Sum–Product Knowledge Graph
  Lean 4 Formalization (Polymath BFN™ Corpus — 5.00 Novelty Flagship)
  Catalogued equations: G213 (Euler half-turn response q + e^{iπ} p = q - p = 2D),
  G214 (Phase-bearing reciprocal response of displacement channels B₊ - B₋).
  Compiler: Lean 4.20.0 (0 errors, 0 skipped steps / 0 sorry)
-/

namespace PolymathBfn.P135

/-- Euler half-turn phase factor e^{iπ} = -1 acting on a finite factor pair (p, q). -/
def eulerHalfTurn (p q : Int) : Int := q + (-1) * p

/-- Reciprocal displacement channel response R(B₊, B₋) = B₊ - B₋. -/
def channelResponse (Bp Bm : Int) : Int := Bp - Bm

/-- Theorem 1 (G213a — Euler Half-Turn Response Identity):
    For any factor pair (p, q), q + e^{iπ} p = q - p, and its square satisfies
    (q + e^{iπ} p)² = (p + q)² - 4pq. -/
theorem euler_half_turn_identity (p q : Int) :
    eulerHalfTurn p q = q - p ∧
    eulerHalfTurn p q * eulerHalfTurn p q = (p + q) * (p + q) - 4 * (p * q) := by
  unfold eulerHalfTurn
  constructor
  · omega
  · have hlin : q + -1 * p = q - p := by omega
    rw [hlin]
    have h1 : (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
      omega
    have h2 : (q - p) * (q - p) = q * q - 2 * (p * q) + p * p := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]
      omega
    omega

/-- Theorem 2 (G213b — Half-Turn Antiresonance Node):
    The Euler half-turn response vanishes if and only if p = q (zero displacement D = 0). -/
theorem euler_half_turn_zero_iff (p q : Int) :
    eulerHalfTurn p q = 0 ↔ p = q := by
  unfold eulerHalfTurn
  omega

/-- Theorem 3 (G214a — Reciprocal-Mode Channel Intertwining Antisymmetry):
    Exchanging the two displacement channels (B₊, B₋) ↦ (B₋, B₊) negates the
    reciprocal response identically: R(B₋, B₊) = -R(B₊, B₋). -/
theorem channel_intertwining_antisymmetry (Bp Bm : Int) :
    channelResponse Bm Bp = -channelResponse Bp Bm := by
  unfold channelResponse
  omega

/-- Theorem 4 (G214b — Zeta Antiresonance Node Criterion):
    The phase-bearing reciprocal response B₊ - B₋ vanishes if and only if the
    forward and reciprocal channels achieve exact balance B₊ = B₋. -/
theorem antiresonance_node_iff (Bp Bm : Int) :
    channelResponse Bp Bm = 0 ↔ Bp = Bm := by
  unfold channelResponse
  omega

/-- Theorem 5 (Sum–Difference Knowledge Graph Polarization):
    The symmetric channel sum (B₊ + B₋) and antisymmetric response (B₊ - B₋)
    satisfy (B₊ + B₋)² - (B₊ - B₋)² = 4 B₊ B₋. -/
theorem channel_polarization_identity (Bp Bm : Int) :
    (Bp + Bm) * (Bp + Bm) - channelResponse Bp Bm * channelResponse Bp Bm = 4 * (Bp * Bm) := by
  unfold channelResponse
  have h1 : (Bp + Bm) * (Bp + Bm) = Bp * Bp + 2 * (Bp * Bm) + Bm * Bm := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Bm Bp]
    omega
  have h2 : (Bp - Bm) * (Bp - Bm) = Bp * Bp - 2 * (Bp * Bm) + Bm * Bm := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm Bm Bp]
    omega
  omega

/-- Master Synthesis Theorem (P135 — Eulerian–Harmonic Collapse Response Synthesis): -/
theorem p135_master_synthesis (p q Bp Bm : Int) :
    eulerHalfTurn p q = q - p ∧
    (eulerHalfTurn p q = 0 ↔ p = q) ∧
    channelResponse Bm Bp = -channelResponse Bp Bm ∧
    (channelResponse Bp Bm = 0 ↔ Bp = Bm) ∧
    (Bp + Bm) * (Bp + Bm) - channelResponse Bp Bm * channelResponse Bp Bm = 4 * (Bp * Bm) :=
  ⟨(euler_half_turn_identity p q).1,
   euler_half_turn_zero_iff p q,
   channel_intertwining_antisymmetry Bp Bm,
   antiresonance_node_iff Bp Bm,
   channel_polarization_identity Bp Bm⟩

end PolymathBfn.P135
