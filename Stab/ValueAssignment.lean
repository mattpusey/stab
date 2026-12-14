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
  rw [hf.hadamard p q, hf.hadamard (-q) p, mul_assoc, ← AddChar.map_add_eq_mul]
  have : -q * p + p * q = 0 := by ring
  rw [this, AddChar.map_zero_eq_one, mul_one]

/-- Eq. (C17): `2 v_{p,q} = p q`. -/
theorem sq (hf : IsWeylValueAssignment f) (p q : ZMod d) : f (p, q) ^ 2 = ω (p * q) := by
  have h := hf.hermitian p q
  rw [← hf.neg p q] at h
  have hn : star (f (p, q)) * f (p, q) = 1 := by
    have := RCLike.conj_mul (f (p, q))
    rw [hf.norm] at this
    simpa using this
  calc f (p, q) ^ 2 = f (p, q) * f (p, q) := pow_two _
    _ = star (f (p, q)) * ω (p * q) * f (p, q) := by rw [← h]
    _ = (star (f (p, q)) * f (p, q)) * ω (p * q) := by ring
    _ = ω (p * q) := by rw [hn, one_mul]

/-- Eq. (C21): `v_{2p,2q} = 2 p q`. -/
theorem two_mul (hf : IsWeylValueAssignment f) (p q : ZMod d) :
    f (2 * p, 2 * q) = ω (2 * p * q) := by
  have h := hf.mul p q p q (by ring)
  have e1 : (2 : ZMod d) * p = p + p := by ring
  have e2 : (2 : ZMod d) * q = q + q := by ring
  have e3 : (2 : ZMod d) * p * q = p * q + p * q := by ring
  rw [show f (2 * p, 2 * q) = f (p + p, q + q) by rw [e1, e2], h, e3, AddChar.map_add_eq_mul,
    ← hf.sq, pow_two]

/-- **Odd `d`**, Eq. (C22): the unique solution is `v_{p,q} = 2⁻¹ p q`, which is Gross's. -/
theorem eq_of_odd (hd : Odd d) (hf : IsWeylValueAssignment f) (hpow : ∀ a, f a ^ d = 1)
    (p q : ZMod d) : f (p, q) = ω (2⁻¹ * p * q) := by
  obtain ⟨k, hk⟩ := hd
  have h2 : (2 : ZMod d) * ((k + 1 : ℕ) : ZMod d) = 1 := by
    have : ((2 * (k + 1) : ℕ) : ZMod d) = ((d : ℕ) : ZMod d) + 1 := by
      rw [hk]; push_cast; ring
    rw [ZMod.natCast_self, zero_add] at this
    exact_mod_cast this
  have hu : IsUnit (2 : ZMod d) := IsUnit.of_mul_eq_one _ h2
  have hinv : (2 : ZMod d)⁻¹ = ((k + 1 : ℕ) : ZMod d) := by
    calc (2 : ZMod d)⁻¹ = 2⁻¹ * (2 * ((k + 1 : ℕ) : ZMod d)) := by rw [h2, mul_one]
      _ = ((k + 1 : ℕ) : ZMod d) := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  calc f (p, q) = f (p, q) ^ d * f (p, q) := by rw [hpow, one_mul]
    _ = (f (p, q) ^ 2) ^ (k + 1) := by rw [← pow_succ, ← pow_mul]; congr 1; omega
    _ = ω ((k + 1) • (p * q)) := by rw [hf.sq, AddChar.map_nsmul_eq_pow]
    _ = ω (2⁻¹ * p * q) := by rw [hinv, nsmul_eq_mul, mul_assoc]

/-- **Even `d`**: the constraints have no solution. (For `d = 2h` with `h` odd this follows
from (C15) at `p = q = h`; for `d = 4r` from (C19) and (C21) with `(p, q) = (0, 2)` and
`(p', q') = (2r, 2(r - 1))`.) -/
theorem false_of_even (hd : Even d) (hf : IsWeylValueAssignment f) : False := by
  have hne : ∀ a, f a ≠ 0 := fun a h => by simpa [h] using hf.norm a
  have hd0 : d ≠ 0 := NeZero.ne d
  obtain ⟨h, hh⟩ := hd
  rcases Nat.even_or_odd h with ⟨r, rfl⟩ | ⟨m, hm⟩
  · -- d = 4 r
    have hr : 0 < r := by omega
    have h4 : (4 : ZMod d) * (r : ZMod d) = 0 := by
      have : ((4 * r : ℕ) : ZMod d) = 0 := by
        rw [show 4 * r = d by omega, ZMod.natCast_self]
      push_cast at this; exact this
    have hm := hf.mul 0 (2 * 1) (2 * (r : ZMod d)) (2 * ((r : ZMod d) - 1))
      (by linear_combination (-1 : ZMod d) * h4)
    rw [show ((0 : ZMod d) + 2 * (r : ZMod d), (2 : ZMod d) * 1 + 2 * ((r : ZMod d) - 1))
        = (2 * (r : ZMod d), 2 * (r : ZMod d)) by ext <;> simp; ring,
      show ((0 : ZMod d), (2 : ZMod d) * 1) = (2 * 0, 2 * 1) by simp,
      hf.two_mul, hf.two_mul, hf.two_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul] at hm
    have := ω_injective hm
    have h2 : ((2 * r : ℕ) : ZMod d) = 0 := by
      push_cast; linear_combination -this
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  · -- d = 2 h with h odd
    have hneg : -(h : ZMod d) = (h : ZMod d) := by
      have : ((h + h : ℕ) : ZMod d) = 0 := by rw [← hh, ZMod.natCast_self]
      push_cast at this
      linear_combination -this
    have hm' := hf.hadamard (h : ZMod d) (h : ZMod d)
    rw [hneg] at hm'
    have h1 : ω ((h : ZMod d) * (h : ZMod d)) = 1 := by
      have := hne ((h : ZMod d), (h : ZMod d))
      have e : f ((h : ZMod d), (h : ZMod d)) * (ω ((h : ZMod d) * (h : ZMod d)) - 1) = 0 := by
        linear_combination -hm'
      rcases mul_eq_zero.mp e with e | e
      · exact absurd e this
      · exact sub_eq_zero.mp e
    rw [ω_eq_one_iff] at h1
    have h2 : ((h * h : ℕ) : ZMod d) = 0 := by push_cast; exact h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have h3 : h * h = h + (h + h) * m := by rw [hm]; ring
    rw [h3, hh] at h2
    have h4 := (Nat.dvd_add_left (dvd_mul_right (h + h) m)).mp h2
    have := Nat.le_of_dvd (by omega) h4
    omega

end IsWeylValueAssignment

end Stab
