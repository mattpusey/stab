import Stab.FrameRep

/-!
# Outcome determinism (Lemma 3)

Lemma 3 of Appendix B of the paper (due to Spekkens, 2005): in a noncontextual ontological
model, i.e. in a nonnegative frame representation, projective measurements are represented
outcome-deterministically. Here it is stated for the measurements of the Weyl operators in the
stabilizer subtheory of a single qudit.
-/

open Matrix

namespace Stab

variable {Λ : Type*} [DecidableEq Λ]

/-! ### Lemma 3: outcome determinism for stabilizer measurements -/

section OutcomeDeterminism

variable {d : ℕ} [NeZero d] [Fintype Λ]

/-- **Lemma 3** (outcome determinism), first part. In a nonnegative representation of the
stabilizer subtheory (i.e. in a noncontextual ontological model), the projectors of a
projective stabilizer measurement are represented by `{0, 1}`-valued response functions. -/
theorem FrameRep.effectRep_eigenProj_eq_zero_or_one (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (l : Λ) : R.effectRep P l = 0 ∨ R.effectRep P l = 1 := by
  sorry

/-- **Lemma 3** (outcome determinism), second part. Every ontic state `λ` assigns exactly one
outcome to the measurement of each Weyl operator `W a`: there is a unique eigenvalue `c` whose
spectral projector has response `1` at `λ`. -/
theorem FrameRep.existsUnique_outcome (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) :
    ∃! c : ℂ, ∀ P : QuditOp d, IsEigenProj (W a) c P → R.effectRep P l = 1 := by
  sorry

/-- **Lemma 3** (outcome determinism), last sentence. For a nondegenerate stabilizer
measurement, an ontic state `λ` is in the support of the representation of an eigenstate `P`
exactly when it assigns the corresponding outcome; hence every ontic state is in the support of
one and only one of the eigenstates. -/
theorem FrameRep.stateRep_eigenProj_pos_iff (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (hrank : P.trace = 1) (l : Λ) :
    0 < R.stateRep P l ↔ R.effectRep P l = 1 := by
  sorry

end OutcomeDeterminism

end Stab
