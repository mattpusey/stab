import Stab.MultiParticle

/-!
# Gross's representation is nonnegative (Theorem 1(a), existence)

In odd dimension, Gross's representation is a nonnegative and diagram-preserving
quasiprobability representation of the stabilizer subtheory. This direction of Theorem 1(a) is
due to Gross (J. Math. Phys. 47, 122107 (2006)); the paper takes it as known. It is stated here
for frame representations and for quasiprobability representations, in the single- and
multi-particle cases.
-/

open Matrix

namespace Stab

variable {d : ℕ} [NeZero d]

/-- **Theorem 1(a), existence.** In odd dimension, Gross's representation is a nonnegative
quasiprobability representation of the stabilizer subtheory. (This direction is due to Gross;
the paper takes it as known.) -/
theorem gross_isNonneg (hd : Odd d) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d),
      (∀ a, R.F a = phasePoint a) ∧ R.IsNonneg (quditStabilizer d) := by
  sorry

/-- **Theorem 1(a), multi-particle, existence.** In odd dimension, the `n`-qudit Gross
representation (the product of single-qudit Gross representations) is a nonnegative
quasiprobability representation of the `n`-qudit stabilizer subtheory. -/
theorem multi_gross_isNonneg (hd : Odd d) (n : ℕ) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d), (∀ a, R.F a = phasePoint a) ∧
      (Frame.pi fun _ : Fin n => R.toFrame).IsNonneg (multiStabilizer d n) := by
  sorry

/-- **Theorem 1(a), existence.** In odd dimension, Gross's representation is a nonnegative and
diagram-preserving quasiprobability representation of the stabilizer subtheory, on the sample
space `ℤ_d × ℤ_d`. -/
theorem QuasiModel.exists_gross (hd : Odd d) :
    ∃ ξ : QuasiModel (quditStabilizerTheory d) (Sys.space (PhaseSpace d)), ξ.IsNonneg ∧
      ∃ R : ∀ s, FrameRep (Sys.space (ZMod d) s) (Sys.space (PhaseSpace d) s),
        ξ.IsFrameRep R ∧ ∀ a : PhaseSpace d, (R .S).F a = phasePoint a := by
  sorry

/-- **Theorem 1(a), multi-particle, existence.** In odd dimension, Gross's representation is a
nonnegative and diagram-preserving quasiprobability representation of the multi-qudit
stabilizer subtheory. -/
theorem RegisterModel.exists_gross (hd : Odd d) :
    ∃ ξ : RegisterModel (multiStabilizerTheory d) (PhaseSpace d), ξ.IsNonneg ∧
      ∃ R : FrameRep (ZMod d) (PhaseSpace d), ξ.IsFrameRep R ∧ ∀ a, R.F a = phasePoint a := by
  sorry

end Stab
