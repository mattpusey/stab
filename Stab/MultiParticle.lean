import Stab.MainTheorem

/-!
# The main theorem (multi-particle case)

The stabilizer subtheory of `n` qudits is defined by the same recipe as for one qudit
(`Stab.stabilizerSubtheory`), applied to the multi-qudit Weyl operators, which are the tensor
products of single-qudit Weyl operators.

Diagram preservation with respect to *parallel* composition says that the frame representation
of a composite system is the tensor product of the frame representations of its components
(Proposition VI.6 of arXiv:2005.07161). So a diagram-preserving quasiprobability representation
of the `n`-qudit stabilizer subtheory is given by a frame representation `R i` of each qudit,
with the composite system represented by the product frame `Stab.Frame.pi`. (We allow a
different `R i` for each qudit; this only makes the uniqueness and no-go statements stronger.)

As in the paper, the multi-particle theorem is reduced to the single-particle one
(`Stab.isNonneg_of_pi_isNonneg`).
-/

open Matrix

namespace Stab

section Tensor

variable {ι : Type*} [Fintype ι] {H Λ : ι → Type*}

/-- The tensor (Kronecker) product `⨂ i, M i` of a finite family of operators, acting on the
tensor product Hilbert space `ℂ ^ (∀ i, H i)`. -/
def piTensor (M : ∀ i, Matrix (H i) (H i) ℂ) : Matrix (∀ i, H i) (∀ i, H i) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

/-- The product frame on a composite system: `F_λ = ⨂ i, F_{λ i}` and `D_λ = ⨂ i, D_{λ i}`. -/
def Frame.pi (𝓕 : ∀ i, Frame (H i) (Λ i)) : Frame (∀ i, H i) (∀ i, Λ i) where
  F l := piTensor fun i => (𝓕 i).F (l i)
  D l := piTensor fun i => (𝓕 i).D (l i)

theorem piTensor_conjTranspose (M : ∀ i, Matrix (H i) (H i) ℂ) :
    (piTensor M)ᴴ = piTensor fun i => (M i)ᴴ := by
  sorry

variable [∀ i, Fintype (H i)]

theorem piTensor_mul [DecidableEq ι] (M N : ∀ i, Matrix (H i) (H i) ℂ) :
    piTensor M * piTensor N = piTensor fun i => M i * N i := by
  sorry

theorem trace_piTensor [DecidableEq ι] (M : ∀ i, Matrix (H i) (H i) ℂ) :
    (piTensor M).trace = ∏ i, (M i).trace := by
  sorry

theorem piTensor_one [DecidableEq ι] [∀ i, DecidableEq (H i)] :
    piTensor (fun i => (1 : Matrix (H i) (H i) ℂ)) = 1 := by
  sorry

/-- The product of frame representations is a frame representation of the composite system
(cf. Proposition VI.6 of arXiv:2005.07161). -/
theorem FrameRep.exists_pi [DecidableEq ι] [∀ i, DecidableEq (Λ i)]
    (R : ∀ i, FrameRep (H i) (Λ i)) :
    ∃ R' : FrameRep (∀ i, H i) (∀ i, Λ i), R'.toFrame = Frame.pi fun i => (R i).toFrame := by
  sorry

end Tensor

section MultiQudit

variable {d : ℕ} [NeZero d] {n : ℕ}

/-- The multi-qudit Weyl operators, `W_a = ⨂ i, W_{a i}`, labelled by points
`a : Fin n → ZMod d × ZMod d` of the `n`-qudit phase space. -/
noncomputable def multiW (a : Fin n → PhaseSpace d) :
    Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  piTensor fun i => W (a i)

variable (d n) in
/-- The stabilizer subtheory of `n` qudits of dimension `d`. -/
noncomputable abbrev multiStabilizer : Subtheory (Fin n → ZMod d) :=
  stabilizerSubtheory (multiW : (Fin n → PhaseSpace d) → _)

variable {Λ : Fin n → Type*} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)]

/-- The key step of the multi-particle argument: the single-qudit stabilizer subtheory embeds
into the `n`-qudit one (acting on qudit `i`, with stabilizer states, identity transformations
and unit effects on the other qudits), and the product frame restricts along this embedding to
`R i`. Hence if the product frame represents the `n`-qudit stabilizer subtheory nonnegatively,
then every `R i` represents the single-qudit stabilizer subtheory nonnegatively. -/
theorem isNonneg_of_pi_isNonneg (R : ∀ i, FrameRep (ZMod d) (Λ i))
    (hR : (Frame.pi fun i => (R i).toFrame).IsNonneg (multiStabilizer d n)) (i : Fin n) :
    (R i).IsNonneg (quditStabilizer d) := by
  sorry

/-- **Theorem 1(a), multi-particle, existence.** In odd dimension, the `n`-qudit Gross
representation (the product of single-qudit Gross representations) is a nonnegative
quasiprobability representation of the `n`-qudit stabilizer subtheory. -/
theorem multi_gross_isNonneg (hd : Odd d) (n : ℕ) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d), (∀ a, R.F a = phasePoint a) ∧
      (Frame.pi fun _ : Fin n => R.toFrame).IsNonneg (multiStabilizer d n) := by
  sorry

/-- **Theorem 1(a), multi-particle, uniqueness.** In odd dimension, any nonnegative and
diagram-preserving quasiprobability representation of the `n`-qudit stabilizer subtheory is
Gross's representation: the frame of every qudit consists of Gross's phase point operators. -/
theorem multi_eq_gross_of_isNonneg (hd : Odd d) (R : ∀ i, FrameRep (ZMod d) (Λ i))
    (hR : (Frame.pi fun i => (R i).toFrame).IsNonneg (multiStabilizer d n)) (i : Fin n) :
    ∃ e : Λ i ≃ PhaseSpace d, ∀ l, (R i).F l = phasePoint (e l) :=
  eq_gross_of_isNonneg hd (R i) (isNonneg_of_pi_isNonneg R hR i)

/-- **Theorem 1(b), multi-particle.** In even dimension, there is no nonnegative and
diagram-preserving quasiprobability representation of the `n`-qudit stabilizer subtheory, for
any `n ≥ 1`. -/
theorem multi_not_isNonneg_of_even (hd : Even d) (hn : 0 < n)
    (R : ∀ i, FrameRep (ZMod d) (Λ i)) :
    ¬ (Frame.pi fun i => (R i).toFrame).IsNonneg (multiStabilizer d n) :=
  fun hR => not_isNonneg_of_even hd (R ⟨0, hn⟩) (isNonneg_of_pi_isNonneg R hR ⟨0, hn⟩)

end MultiQudit

end Stab
