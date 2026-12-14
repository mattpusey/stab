import Stab.Weyl

/-!
# Value assignments to the Weyl operators

The algebraic core of Appendix C. The ontic state `(0, 0)` of a noncontextual model assigns to
each Weyl operator `W_{p,q}` an outcome `v_{p,q}`, i.e. an eigenvalue `f (p, q) = ω ^ v_{p,q}`.
The outcomes `v_{p,q}` only ever appear as exponents of `ω`, and in even dimension they need not
be integers, so we work multiplicatively with `f`. This file records the constraints on `f`
derived in Appendix C (Eqs. (C13), (C15), (C19)) and their consequences: in odd dimension the
unique solution is Gross's, in even dimension there is none.
-/

namespace Stab

variable {d : ℕ} [NeZero d]

/-- The constraints derived in Appendix C on the values `f (p, q) = ω ^ v_{p,q}` assigned to the
Weyl operators by the ontic state `(0, 0)`. -/
structure IsWeylValueAssignment (f : PhaseSpace d → ℂ) : Prop where
  /-- The values are eigenvalues of unitaries. -/
  norm : ∀ a, ‖f a‖ = 1
  /-- Hermiticity of `F_{0,0}`, Eq. (C13): `v_{p,q} = -v_{-p,-q} + p q`. -/
  hermitian : ∀ p q, f (p, q) = star (f (-p, -q)) * ω (p * q)
  /-- Invariance of `F_{0,0}` under the Hadamard gate, Eq. (C15): `v_{p,q} = v_{-q,p} + p q`. -/
  hadamard : ∀ p q, f (p, q) = f (-q, p) * ω (p * q)
  /-- Product rule for commuting Weyl operators, Eq. (C19): if `p q' - q p' = 0` then
  `v_{p+p',q+q'} = v_{p,q} + v_{p',q'} + p' q`. -/
  mul : ∀ p q p' q', p * q' - q * p' = 0 →
    f (p + p', q + q') = f (p, q) * f (p', q') * ω (p' * q)

namespace IsWeylValueAssignment

variable {f : PhaseSpace d → ℂ}

/-- Eq. (C16): `v_{p,q} = v_{-p,-q}`. -/
theorem neg (hf : IsWeylValueAssignment f) (p q : ZMod d) : f (p, q) = f (-p, -q) := by
  sorry

/-- Eq. (C17): `2 v_{p,q} = p q`. -/
theorem sq (hf : IsWeylValueAssignment f) (p q : ZMod d) : f (p, q) ^ 2 = ω (p * q) := by
  sorry

/-- Eq. (C21): `v_{2p,2q} = 2 p q`. -/
theorem two_mul (hf : IsWeylValueAssignment f) (p q : ZMod d) :
    f (2 * p, 2 * q) = ω (2 * p * q) := by
  sorry

/-- **Odd `d`**, Eq. (C22): the unique solution is `v_{p,q} = 2⁻¹ p q`, which is Gross's. -/
theorem eq_of_odd (hd : Odd d) (hf : IsWeylValueAssignment f) (hpow : ∀ a, f a ^ d = 1)
    (p q : ZMod d) : f (p, q) = ω (2⁻¹ * p * q) := by
  sorry

/-- **Even `d`**: the constraints have no solution. (For `d = 2h` with `h` odd this follows
from (C15) at `p = q = h`; for `d = 4r` from (C19) and (C21) with `(p, q) = (0, 2)` and
`(p', q') = (2r, 2(r - 1))`.) -/
theorem false_of_even (hd : Even d) (hf : IsWeylValueAssignment f) : False := by
  sorry

end IsWeylValueAssignment

end Stab
