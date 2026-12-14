import Stab.FrameRep

/-!
# Gross's representation

This file defines the phase point operators `A_a` of Gross's discrete Wigner function for a
qudit of odd dimension `d` (the section "Gross's representation" of the paper, Eq. (7)) and
states their standard properties.

**A sign correction.** The main text of the paper relates Gross's Weyl operators to
`W_{p,q} = Z ^ p X ^ q` by `W^G_{p,q} := ω ^ (2⁻¹ p q) W_{p,q}`. With that sign the operators
of Eq. (7) are not Hermitian. The intended relation, used at the end of Appendix C (Eq. (C22)
and the sentence after it, `F_{0,0} = (1/d) ∑ (ω ^ (-2⁻¹ p q) W_{p,q})†`), is
`W^G_{p,q} = ω ^ (-2⁻¹ p q) W_{p,q}`, and that is what is formalised here. With this sign
`(W^G_a)† = W^G_{-a}`, and all the properties below have been checked numerically for
`d = 3, 5, 9`.
-/

open Matrix

namespace Stab

variable {d : ℕ} [NeZero d]

/-- The symplectic form on phase space, `[(p, q), (p', q')] = p q' - q p'`. Two Weyl operators
commute iff the symplectic form of their labels vanishes (`W_commute_iff`). -/
def symp (a b : PhaseSpace d) : ZMod d := a.1 * b.2 - a.2 * b.1

/-- Gross's Weyl operators, `W^G_{p,q} = ω ^ (-2⁻¹ p q) Z ^ p X ^ q`. Only meaningful for odd
`d`, where `2` is invertible in `ZMod d`. (See the module docstring for the sign.) -/
noncomputable def grossW (a : PhaseSpace d) : QuditOp d := ω (-(2⁻¹ * a.1 * a.2)) • W a

/-- The phase point operators of Gross's representation (Eq. (7)),
`A_a = (1/d) ∑ b, ω ^ (-[a, b]) (W^G_b)†`. -/
noncomputable def phasePoint (a : PhaseSpace d) : QuditOp d :=
  (d : ℂ)⁻¹ • ∑ b : PhaseSpace d, ω (-symp a b) • (grossW b)ᴴ

/-- `(W^G_a)† = W^G_{-a}`. -/
theorem grossW_conjTranspose (hd : Odd d) (a : PhaseSpace d) : (grossW a)ᴴ = grossW (-a) := by
  sorry

/-- The phase point operator at the origin, in terms of the Weyl operators `Z ^ p X ^ q`
(the sentence after Eq. (C22)). -/
theorem phasePoint_zero :
    phasePoint (0 : PhaseSpace d) =
      (d : ℂ)⁻¹ • ∑ b : PhaseSpace d, ω (2⁻¹ * b.1 * b.2) • (W b)ᴴ := by
  sorry

theorem phasePoint_isHermitian (hd : Odd d) (a : PhaseSpace d) : (phasePoint a).IsHermitian := by
  sorry

theorem trace_phasePoint (hd : Odd d) (a : PhaseSpace d) : (phasePoint a).trace = 1 := by
  sorry

/-- The phase point operators are orthogonal, `tr (A_a A_b) = d δ_{a,b}`. -/
theorem trace_phasePoint_mul_phasePoint (hd : Odd d) (a b : PhaseSpace d) :
    (phasePoint a * phasePoint b).trace = if a = b then (d : ℂ) else 0 := by
  sorry

/-- The characteristic function of a phase point operator,
`tr (A_a W_b) = ω ^ (-[a, b] + 2⁻¹ p q)` for `b = (p, q)`. In particular the measurement of
`W_{p,q}` on the ontic state `(0, 0)` has outcome `v_{p,q} = 2⁻¹ p q` (Eq. (C22)). -/
theorem trace_phasePoint_mul_W (hd : Odd d) (a b : PhaseSpace d) :
    (phasePoint a * W b).trace = ω (-symp a b + 2⁻¹ * b.1 * b.2) := by
  sorry

/-- **Translational covariance** of Gross's representation (Eq. (8)),
`W_b A_a W_b† = A_{a+b}`. -/
theorem W_conj_phasePoint (hd : Odd d) (a b : PhaseSpace d) :
    W b * phasePoint a * (W b)ᴴ = phasePoint (a + b) := by
  sorry

/-- Covariance of Gross's representation under the Hadamard gate, `H A_{p,q} H† = A_{q,-p}`. -/
theorem hadamard_conj_phasePoint (hd : Odd d) (p q : ZMod d) :
    hadamard d * phasePoint (p, q) * (hadamard d)ᴴ = phasePoint (q, -p) := by
  sorry

/-- The phase point operators span the Hermitian operators. -/
theorem mem_span_phasePoint (hd : Odd d) (M : QuditOp d) (hM : M.IsHermitian) :
    M ∈ Submodule.span ℝ (Set.range (phasePoint : PhaseSpace d → QuditOp d)) := by
  sorry

/-- **Gross's representation** is a minimal frame representation on the phase space
`ZMod d × ZMod d`: the phase point operators `A_a` form a unit-trace basis of the Hermitian
operators, and the basis is self-dual up to normalisation, `D_a = A_a / d`. -/
theorem exists_grossRep (hd : Odd d) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d),
      (∀ a, R.F a = phasePoint a) ∧ ∀ a, R.D a = (d : ℂ)⁻¹ • phasePoint a := by
  sorry

end Stab
