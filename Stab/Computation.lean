import Stab.MultiParticle

/-!
# Generalized contextuality as a resource for quantum computation

Theorem 2 of the paper:

> Consider any state `ρ` which promotes the stabilizer subtheory to universal quantum
> computation. There is no generalized noncontextual model for the stabilizer subtheory
> together with `ρ`.

The paper obtains this by combining Theorem 1(a) with an external result (Veitch, Ferrie,
Gross and Emerson, 2012): any state that promotes the stabilizer subtheory to universal quantum
computation has negativity in its Gross representation. "Promoting to universal quantum
computation" is not formalised here; what is stated is the part contributed by the paper,
namely that *negativity in Gross's representation implies generalized contextuality*: if `ρ` is
negative in Gross's representation, then there is no nonnegative and diagram-preserving
quasiprobability representation of the stabilizer subtheory together with `ρ`.

Theorem 3 of the paper (negativity in Gross's representation is necessary and sufficient for a
pure state or unitary to promote the stabilizer subtheory to universal quantum computation) is
entirely about computational universality and is not formalised.
-/

open Matrix

namespace Stab

variable {d : ℕ} [NeZero d]

/-- **Theorem 2** (formal core), single qudit. If a state `ρ` has negativity in Gross's
representation, then there is no nonnegative and diagram-preserving quasiprobability
representation (i.e. no generalized noncontextual model) of the stabilizer subtheory together
with `ρ`. -/
theorem not_isNonneg_adjoinState_of_gross_neg (hd : Odd d) {ρ : QuditOp d}
    (hρ : ∃ a : PhaseSpace d, (phasePoint a * ρ).trace.re < 0)
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (R : FrameRep (ZMod d) Λ) :
    ¬ R.IsNonneg ((quditStabilizer d).adjoinState ρ) := by
  sorry

/-- **Theorem 2** (formal core), `n` qudits. If an `n`-qudit state `ρ` has negativity in the
`n`-qudit Gross representation, then there is no nonnegative and diagram-preserving
quasiprobability representation of the `n`-qudit stabilizer subtheory together with `ρ`. -/
theorem multi_not_isNonneg_adjoinState_of_gross_neg (hd : Odd d) {n : ℕ}
    {ρ : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ}
    (hρ : ∃ a : Fin n → PhaseSpace d, (piTensor (fun i => phasePoint (a i)) * ρ).trace.re < 0)
    {Λ : Fin n → Type*} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)]
    (R : ∀ i, FrameRep (ZMod d) (Λ i)) :
    ¬ (Frame.pi fun i => (R i).toFrame).IsNonneg ((multiStabilizer d n).adjoinState ρ) := by
  sorry

end Stab
