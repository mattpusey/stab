import Stab.Gross
import Stab.QuasiModel

/-!
# The main theorem (single-particle case)

This file states Theorem 1 of the paper for the stabilizer subtheory of a single qudit of
dimension `d`, and the intermediate steps of its proof in Appendix C.

In terms of frame representations (the form in which Appendix C proves it):

* `Stab.gross_isNonneg` and `Stab.eq_gross_of_isNonneg`: Theorem 1(a). In odd dimension Gross's
  representation is a nonnegative frame representation of the stabilizer subtheory, and it is
  the only one, up to relabelling the sample space.
* `Stab.not_isNonneg_of_even`: Theorem 1(b). In even dimension there is none.

In terms of diagram-preserving quasiprobability representations (`Stab.QuasiModel`), obtained
from the above via the structure theorem `Stab.QuasiModel.existsUnique_frameRep`:

* `Stab.QuasiModel.exists_gross`, `Stab.QuasiModel.eq_gross_of_isNonneg`: Theorem 1(a).
* `Stab.QuasiModel.not_isNonneg_of_even`: Theorem 1(b).

The multi-particle case is in `Stab.MultiParticle`.
-/

open Matrix

namespace Stab

variable {d : ℕ} [NeZero d]

section FrameLevel

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-! ## The main theorem, for frame representations -/

/-- **Theorem 1(a), existence.** In odd dimension, Gross's representation is a nonnegative
quasiprobability representation of the stabilizer subtheory. (This direction is due to Gross;
the paper takes it as known.) -/
theorem gross_isNonneg (hd : Odd d) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d),
      (∀ a, R.F a = phasePoint a) ∧ R.IsNonneg (quditStabilizer d) := by
  sorry

/-- **Theorem 1(a), uniqueness.** In odd dimension, every nonnegative and diagram-preserving
quasiprobability representation of the stabilizer subtheory is Gross's representation: there is
a relabelling `e` of the sample space by phase space points under which the frame operators are
exactly Gross's phase point operators. (By `FrameRep.ext_F` the dual frame, and hence the whole
representation, is then determined.) -/
theorem eq_gross_of_isNonneg (hd : Odd d) (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) :
    ∃ e : Λ ≃ PhaseSpace d, ∀ l, R.F l = phasePoint (e l) := by
  sorry

/-- **Theorem 1(b).** In even dimension, there is no nonnegative and diagram-preserving
quasiprobability representation of the stabilizer subtheory; i.e. the stabilizer subtheory is
contextual. -/
theorem not_isNonneg_of_even (hd : Even d) (R : FrameRep (ZMod d) Λ) :
    ¬ R.IsNonneg (quditStabilizer d) := by
  sorry

/-! ## Steps of the proof (Appendix C)

Throughout, `R` is a nonnegative frame representation of the single-qudit stabilizer subtheory.
The outcomes `v_{p,q}` of the paper only ever appear as exponents `ω ^ v_{p,q}`, and in even
dimension they need not be integers. We therefore work multiplicatively, with the eigenvalue
`ω ^ v_{p,q}` itself. -/

/-- The value `tr (F_λ W_a)` that the ontic state `λ` assigns to the Weyl operator `W_a`. By
outcome determinism this is the eigenvalue `ω ^ v` that a measurement of `W_a` reveals when the
ontic state is `λ` (Eq. (C7) and the sentence after it). -/
noncomputable def FrameRep.weylValue (R : FrameRep (ZMod d) Λ) (a : PhaseSpace d) (l : Λ) : ℂ :=
  (R.F l * W a).trace

/-- Eq. (C7): `tr (F_λ W_a)` is the eigenvalue of `W_a` whose spectral projector has response
`1` on the ontic state `λ`. -/
theorem FrameRep.effectRep_eigenProj_weylValue (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) {P : QuditOp d}
    (hP : IsEigenProj (W a) (R.weylValue a l) P) : R.effectRep P l = 1 := by
  sorry

/-- The values are eigenvalues of unitaries, hence of unit modulus. -/
theorem FrameRep.norm_weylValue (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) :
    ‖R.weylValue a l‖ = 1 := by
  sorry

/-- In odd dimension the values are `d`-th roots of unity, i.e. `v_{p,q} ∈ ℤ_d`. -/
theorem FrameRep.weylValue_pow_of_odd (hd : Odd d) (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) :
    R.weylValue a l ^ d = 1 := by
  sorry

/-- `e` is a *phase space labelling* of the ontic states of `R`: the ontic state labelled
`(p, q)` assigns outcome `p` to the measurement of `X†` and outcome `q` to the measurement
of `Z`. -/
def FrameRep.IsLabelling (R : FrameRep (ZMod d) Λ) (e : Λ ≃ PhaseSpace d) : Prop :=
  ∀ l, (R.F l * (X d)ᴴ).trace = ω (e l).1 ∧ (R.F l * Z d).trace = ω (e l).2

/-- The ontic states are in bijection with phase space: the outcomes of `X†` and of `Z` label
the ontic states uniquely. -/
theorem FrameRep.exists_isLabelling (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) : ∃ e : Λ ≃ PhaseSpace d, R.IsLabelling e := by
  sorry

/-- **Translational covariance.** With respect to a phase space labelling, the Weyl
superoperator `𝒲_a` is represented by the translation `b ↦ b + a`. -/
theorem FrameRep.W_conj_F (R : FrameRep (ZMod d) Λ) (hR : R.IsNonneg (quditStabilizer d))
    {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e) (a b : PhaseSpace d) :
    W a * R.F (e.symm b) * (W a)ᴴ = R.F (e.symm (b + a)) := by
  sorry

/-- With respect to a phase space labelling, the Hadamard superoperator is represented by the
permutation `(p, q) ↦ (q, -p)`. In particular it fixes the ontic state `(0, 0)`. -/
theorem FrameRep.hadamard_conj_F (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e)
    (p q : ZMod d) :
    hadamard d * R.F (e.symm (p, q)) * (hadamard d)ᴴ = R.F (e.symm (q, -p)) := by
  sorry

omit [Fintype Λ] in
/-- Eq. (C9): `F_{0,0} = (1/d) ∑ ω ^ v_{p,q} W_{p,q}†`. (This is the expansion
`eq_sum_trace_mul_W` in the Weyl basis.) -/
theorem FrameRep.F_eq_sum_weylValue (R : FrameRep (ZMod d) Λ) (l : Λ) :
    R.F l = (d : ℂ)⁻¹ • ∑ a : PhaseSpace d, R.weylValue a l • (W a)ᴴ :=
  eq_sum_trace_mul_W (R.F l)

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

/-- The values assigned by the ontic state `(0, 0)` of a nonnegative representation satisfy
the constraints (C13), (C15) and (C19). -/
theorem FrameRep.isWeylValueAssignment (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e) :
    IsWeylValueAssignment fun a => R.weylValue a (e.symm 0) := by
  sorry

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

/-- Odd `d`: the frame operator of the ontic state `(0, 0)` is Gross's phase point operator
`A_{0,0}`. -/
theorem FrameRep.F_zero_eq_phasePoint (hd : Odd d) (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e) :
    R.F (e.symm 0) = phasePoint 0 := by
  sorry

/-- Odd `d`: with respect to a phase space labelling the frame operators are exactly Gross's
phase point operators, by translational covariance of both. -/
theorem FrameRep.F_eq_phasePoint (hd : Odd d) (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e)
    (l : Λ) : R.F l = phasePoint (e l) := by
  sorry

end FrameLevel

/-! ## The main theorem, for diagram-preserving quasiprobability representations

Combining the frame-level statements with the structure theorem gives Theorem 1 as stated in the
paper: about nonnegative, diagram-preserving quasiprobability representations of the stabilizer
subtheory, with no assumption on the sample space or on the form of the representation. -/

section Abstract

variable {Λ : Sys → Type*} [∀ s, Fintype (Λ s)] [∀ s, DecidableEq (Λ s)]

/-- **Theorem 1(a), existence.** In odd dimension, Gross's representation is a nonnegative and
diagram-preserving quasiprobability representation of the stabilizer subtheory, on the sample
space `ℤ_d × ℤ_d`. -/
theorem QuasiModel.exists_gross (hd : Odd d) :
    ∃ ξ : QuasiModel (quditStabilizerTheory d) (Sys.space (PhaseSpace d)), ξ.IsNonneg ∧
      ∃ R : ∀ s, FrameRep (Sys.space (ZMod d) s) (Sys.space (PhaseSpace d) s),
        ξ.IsFrameRep R ∧ ∀ a : PhaseSpace d, (R .S).F a = phasePoint a := by
  sorry

/-- **Theorem 1(a), uniqueness.** In odd dimension, every nonnegative and diagram-preserving
quasiprobability representation `ξ` of the stabilizer subtheory is Gross's representation: `ξ`
is a frame representation, and there is a relabelling `e` of its sample space by phase space
points under which its frame consists of Gross's phase point operators. -/
theorem QuasiModel.eq_gross_of_isNonneg (hd : Odd d)
    (ξ : QuasiModel (quditStabilizerTheory d) Λ) (hξ : ξ.IsNonneg) :
    ∃ R : ∀ s, FrameRep (Sys.space (ZMod d) s) (Λ s), ξ.IsFrameRep R ∧
      ∃ e : Λ .S ≃ PhaseSpace d, ∀ l, (R .S).F l = phasePoint (e l) := by
  obtain ⟨R, hR, -⟩ :=
    ξ.existsUnique_frameRep quditStabilizerTheory_isGPT quditStabilizerTheory_isFullDimensional
  exact ⟨R, hR, Stab.eq_gross_of_isNonneg hd (R .S) (hξ.frameRep quditStabilizerTheory_isGPT hR .S)⟩

/-- **Theorem 1(b).** In even dimension, there is no nonnegative and diagram-preserving
quasiprobability representation of the stabilizer subtheory: the stabilizer subtheory is
contextual. -/
theorem QuasiModel.not_isNonneg_of_even (hd : Even d)
    (ξ : QuasiModel (quditStabilizerTheory d) Λ) : ¬ ξ.IsNonneg := by
  intro hξ
  obtain ⟨R, hR, -⟩ :=
    ξ.existsUnique_frameRep quditStabilizerTheory_isGPT quditStabilizerTheory_isFullDimensional
  exact Stab.not_isNonneg_of_even hd (R .S) (hξ.frameRep quditStabilizerTheory_isGPT hR .S)

end Abstract

end Stab
