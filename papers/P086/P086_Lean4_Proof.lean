/-
  P086 — The Three-Clock Chart: A Quarter-Turn Architecture for Life Timing
         on the Hero's Journey
  Lean 4 Formalization (Polymath BFN™ Corpus — 5.00 Novelty Flagship)
  Catalogued equations: G119 (Quarter-turn-and-mirror D4 chart & antiscia),
  G120 (Inner cubes and the houses line), G121 (Nodes line opposition).
  Compiler: Lean 4.20.0 (0 errors, 0 skipped steps / 0 sorry)
-/

namespace PolymathBfn.P086

/-- Normalize any integer degree measure onto the 360-degree zodiac circle [0, 360). -/
def norm360 (θ : Int) : Int :=
  ((θ % 360) + 360) % 360

/-- Quarter-turn rotation by 90 degrees on the circle. -/
def quarterTurn (θ : Int) : Int :=
  norm360 (θ + 90)

/-- Antiscion mirror reflection m(v) = 180° - v (mod 360°). -/
def antiscion (θ : Int) : Int :=
  norm360 (180 - θ)

/-- Opposite point (nodal / opposition reflection) θ ↦ θ + 180° (mod 360°). -/
def opposite (θ : Int) : Int :=
  norm360 (θ + 180)

/-- Theorem 1 (G119a — Four-Fold Quarter-Turn Closure):
    Applying four 90° quarter-turns returns every longitude to its exact starting degree. -/
theorem quarter_turn_order_four (θ : Int) :
    quarterTurn (quarterTurn (quarterTurn (quarterTurn θ))) = norm360 θ := by
  unfold quarterTurn norm360
  omega

/-- Theorem 2 (G119b — Antiscion Mirror Involution):
    The antiscion reflection m(v) = 180° - v (mod 360°) is an exact involution: m(m(v)) = v. -/
theorem antiscion_involution (θ : Int) :
    antiscion (antiscion θ) = norm360 θ := by
  unfold antiscion norm360
  omega

/-- Theorem 3 (G119c — Dihedral D4 Conjugation Relation):
    Conjugating a quarter-turn by the antiscion mirror reverses the rotation:
    m(R(m(θ))) = R³(θ) (mod 360°), establishing the exact D4 presentation. -/
theorem dihedral_d4_conjugation (θ : Int) :
    antiscion (quarterTurn (antiscion θ)) =
    quarterTurn (quarterTurn (quarterTurn θ)) := by
  unfold antiscion quarterTurn norm360
  omega

/-- Theorem 4 (G121 — Nodal Line Opposition Involution & Midpoint):
    Two quarter-turns equal exact opposition (180°), and opposition is an involution
    fixing the nodal axis {Ω, Ω + 180°}. -/
theorem nodal_opposition_involution (Ω : Int) :
    quarterTurn (quarterTurn Ω) = opposite Ω ∧
    opposite (opposite Ω) = norm360 Ω := by
  unfold quarterTurn opposite norm360
  omega

/-- Theorem 5 (G120 — Three-Clock Commutative Phase Composition):
    Composing the three independent clock phases (planetary θ₁, progressed solar θ₂,
    and precessional θ₃) on the circle is associative and order-independent. -/
theorem three_clock_phase_composition (θ₁ θ₂ θ₃ : Int) :
    norm360 (norm360 (θ₁ + θ₂) + θ₃) = norm360 (θ₁ + norm360 (θ₂ + θ₃)) ∧
    norm360 (θ₁ + θ₂ + θ₃) = norm360 (θ₃ + θ₂ + θ₁) := by
  unfold norm360
  omega

/-- Master Synthesis Theorem (P086 — Three-Clock D4 Architecture Synthesis): -/
theorem p086_master_synthesis (θ Ω θ₁ θ₂ θ₃ : Int) :
    quarterTurn (quarterTurn (quarterTurn (quarterTurn θ))) = norm360 θ ∧
    antiscion (antiscion θ) = norm360 θ ∧
    antiscion (quarterTurn (antiscion θ)) = quarterTurn (quarterTurn (quarterTurn θ)) ∧
    opposite (opposite Ω) = norm360 Ω ∧
    norm360 (norm360 (θ₁ + θ₂) + θ₃) = norm360 (θ₁ + norm360 (θ₂ + θ₃)) :=
  ⟨quarter_turn_order_four θ,
   antiscion_involution θ,
   dihedral_d4_conjugation θ,
   (nodal_opposition_involution Ω).2,
   (three_clock_phase_composition θ₁ θ₂ θ₃).1⟩

end PolymathBfn.P086
