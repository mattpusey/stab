import Stab.Stabilizer

/-!
# Quasiprobability (frame) representations

This file formalises the section "Quasiprobability representations" of the paper together with
Appendix B ("Useful preliminaries").

## What is a "diagram-preserving quasiprobability representation" here?

The paper does not work with the abstract definition of a diagram-preserving quasiprobability
representation. Instead it imports the structure theorem of Schmid, Selby, Pusey and Spekkens
(arXiv:2005.07161, Corollary VI.2 and Proposition VI.6), by which every diagram-preserving
quasiprobability representation of a full-dimensional subtheory of quantum theory is a *minimal
frame representation*:

* each system carries a basis `F : Λ → Herm` of the real vector space of Hermitian operators
  with `tr (F λ) = 1` (Eq. (2)), together with its dual basis `D`, characterised by
  `tr (D λ' * F λ) = δ` (Eq. (3));
* a channel `ℰ` is represented by `ξ_ℰ(λ'|λ) = tr (D λ' * ℰ (F λ))` (Eq. (4)), a state by
  `ξ_ρ(λ) = tr (D λ * ρ)` and an effect by `ξ_E(λ) = tr (F λ * E)` (Eq. (5));
* a composite system carries the tensor product frame (see `Stab.MultiParticle`).

Like the proofs in the paper, this formalisation *starts* from that description:
`Stab.FrameRep` is a minimal frame representation, and "nonnegative and diagram-preserving
quasiprobability representation of a subtheory `T`" is rendered as a `FrameRep` `R` with
`R.IsNonneg T`. The structure theorem itself is not formalised.
-/

open Matrix

namespace Stab

variable {H Λ : Type*}

variable (H Λ) in
/-- A pair of families of operators, `F` (representing effects) and `D` (representing states),
indexed by a sample space `Λ`. No conditions are imposed; see `Stab.FrameRep`. -/
structure Frame where
  /-- The frame `F_λ`. -/
  F : Λ → Matrix H H ℂ
  /-- The dual frame `D_λ`. -/
  D : Λ → Matrix H H ℂ

namespace Frame

variable [Fintype H]

/-- The quasiprobability distribution `ξ_ρ(λ) = tr (D_λ ρ)` representing a state (Eq. (5)). -/
noncomputable def stateRep (𝓕 : Frame H Λ) (ρ : Matrix H H ℂ) (l : Λ) : ℝ :=
  (𝓕.D l * ρ).trace.re

/-- The response function `ξ_E(λ) = tr (F_λ E)` representing an effect (Eq. (5)). -/
noncomputable def effectRep (𝓕 : Frame H Λ) (E : Matrix H H ℂ) (l : Λ) : ℝ :=
  (𝓕.F l * E).trace.re

/-- The quasistochastic map `ξ_ℰ(λ'|λ) = tr (D_λ' ℰ(F_λ))` representing a transformation
(Eq. (4)). -/
noncomputable def transRep (𝓕 : Frame H Λ) (Φ : Matrix H H ℂ →ₗ[ℂ] Matrix H H ℂ) (l' l : Λ) :
    ℝ :=
  (𝓕.D l' * Φ (𝓕.F l)).trace.re

/-- The frame `𝓕` represents every process of the subtheory `T` nonnegatively.

(The paper asks for `0 ≤ ξ ≤ 1`. For a `FrameRep` of the stabilizer subtheory the upper bound
follows from the lower bound and normalisation, so only the lower bound is imposed.) -/
structure IsNonneg (𝓕 : Frame H Λ) (T : Subtheory H) : Prop where
  state : ∀ ρ ∈ T.states, ∀ l, 0 ≤ 𝓕.stateRep ρ l
  effect : ∀ E ∈ T.effects, ∀ l, 0 ≤ 𝓕.effectRep E l
  trans : ∀ Φ ∈ T.transformations, ∀ l' l, 0 ≤ 𝓕.transRep Φ l' l

end Frame

variable [Fintype H] [DecidableEq Λ]

variable (H Λ) in
/-- A *minimal frame representation* of a quantum system with Hilbert space `ℂ ^ H` on the
sample space `Λ`: a basis `F` of the real vector space of Hermitian operators, normalised to
unit trace (Eq. (2)), together with its dual basis `D` (Eq. (3)).

By the structure theorem of arXiv:2005.07161 these are exactly the diagram-preserving
quasiprobability representations (see the module docstring).

Linear independence of `F` is not a field because it follows from the existence of the dual
family (`FrameRep.linearIndependent_F`). The dual `D` is uniquely determined by `F`
(`FrameRep.ext_F`, Lemma 1 of the paper). -/
structure FrameRep extends Frame H Λ where
  F_isHermitian : ∀ l, (F l).IsHermitian
  D_isHermitian : ∀ l, (D l).IsHermitian
  /-- The `F_λ` span the real vector space of Hermitian operators. -/
  span_F : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range F)
  /-- Normalisation, `tr F_λ = 1` (Eq. (2)). -/
  trace_F : ∀ l, (F l).trace = 1
  /-- Duality, `tr (D_λ' F_λ) = δ_{λ,λ'}` (Eq. (3)). -/
  trace_D_mul_F : ∀ l l', (D l' * F l).trace = if l = l' then 1 else 0

namespace FrameRep

/-- A frame representation `R` is *nonnegative* on the subtheory `T`: every state, effect and
transformation of `T` is represented by nonnegative numbers. Together with the structure
theorem this is the paper's "nonnegative and diagram-preserving quasiprobability
representation" of `T`, equivalently a (generalised) noncontextual ontological model of `T`. -/
abbrev IsNonneg (R : FrameRep H Λ) (T : Subtheory H) : Prop := R.toFrame.IsNonneg T

/-! ### Basic structure of frame representations -/

theorem linearIndependent_F (R : FrameRep H Λ) : LinearIndependent ℝ R.F := by
  sorry

theorem linearIndependent_D (R : FrameRep H Λ) : LinearIndependent ℝ R.D := by
  sorry

/-- The `D_λ` also span the Hermitian operators (the last claim of Lemma 1). -/
theorem span_D (R : FrameRep H Λ) (M : Matrix H H ℂ) (hM : M.IsHermitian) :
    M ∈ Submodule.span ℝ (Set.range R.D) := by
  sorry

variable [Fintype Λ]

/-- Every operator is recovered from its quasiprobability representation,
`M = ∑ λ, tr (D_λ M) F_λ`. -/
theorem eq_sum_trace_D_mul_smul_F (R : FrameRep H Λ) (M : Matrix H H ℂ) :
    M = ∑ l, (R.D l * M).trace • R.F l := by
  sorry

/-- `∑ λ, D_λ = 1` (Eq. (3)). -/
theorem sum_D (R : FrameRep H Λ) [DecidableEq H] : ∑ l, R.D l = 1 := by
  sorry

/-- The sample space of a minimal frame representation of a `d`-dimensional system has exactly
`d ^ 2` elements (the "ontic states"; cf. Corollary VI.2 of arXiv:2005.07161). -/
theorem card_eq (R : FrameRep H Λ) : Fintype.card Λ = Fintype.card H ^ 2 := by
  sorry

/-- The quantum probabilities are recovered from the representation (Eq. (6)):
`tr (E ℰ(ρ)) = ∑ λ' λ, ξ_E(λ') ξ_ℰ(λ'|λ) ξ_ρ(λ)`. -/
theorem born_rule (R : FrameRep H Λ) {ρ E : Matrix H H ℂ}
    {Φ : Matrix H H ℂ →ₗ[ℂ] Matrix H H ℂ} (hρ : ρ.IsHermitian) (hE : E.IsHermitian)
    (hΦ : ∀ M : Matrix H H ℂ, M.IsHermitian → (Φ M).IsHermitian) :
    (E * Φ ρ).trace.re = ∑ l', ∑ l, R.effectRep E l' * R.transRep Φ l' l * R.stateRep ρ l := by
  sorry

/-- A state is represented by a normalised quasiprobability distribution. -/
theorem sum_stateRep (R : FrameRep H Λ) (ρ : Matrix H H ℂ) :
    ∑ l, R.stateRep ρ l = ρ.trace.re := by
  sorry

/-- A unitary superoperator is represented by a quasistochastic matrix whose columns sum to
one. -/
theorem sum_transRep_superop (R : FrameRep H Λ) [DecidableEq H] {U : Matrix H H ℂ}
    (hU : U ∈ unitaryGroup H ℂ) (l : Λ) : ∑ l', R.transRep (superop U) l' l = 1 := by
  sorry

/-! ### Lemma 1: uniqueness of the dual basis -/

omit [Fintype Λ] in
/-- **Lemma 1** (uniqueness). A frame representation is determined by its frame `F`: the dual
`D` satisfying Eq. (B1) is unique. -/
theorem ext_F {R R' : FrameRep H Λ} (h : R.F = R'.F) : R = R' := by
  sorry

/-- **Lemma 1** (existence). Every basis `F` of the Hermitian operators consisting of
unit-trace operators is the frame of a frame representation: there are Hermitian operators
`D_λ` with `tr (D_λ' F_λ) = δ_{λ,λ'}`, and these again form a basis of the Hermitian operators
(`FrameRep.linearIndependent_D`, `FrameRep.span_D`). -/
theorem exists_of_basis (F : Λ → Matrix H H ℂ) (hF : ∀ l, (F l).IsHermitian)
    (hli : LinearIndependent ℝ F)
    (hspan : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range F))
    (htr : ∀ l, (F l).trace = 1) : ∃ R : FrameRep H Λ, R.F = F := by
  sorry

/-- **Lemma 1** in the form stated in the paper: given a basis `F` of the real vector space of
Hermitian operators, there is a unique family `D` of Hermitian operators satisfying
`tr (D_λ' F_λ) = δ_{λ,λ'}` (Eq. (B1)). -/
theorem existsUnique_dual (F : Λ → Matrix H H ℂ) (hF : ∀ l, (F l).IsHermitian)
    (hli : LinearIndependent ℝ F)
    (hspan : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range F)) :
    ∃! D : Λ → Matrix H H ℂ, (∀ l, (D l).IsHermitian) ∧
      ∀ l l', (D l' * F l).trace = if l = l' then 1 else 0 := by
  sorry

/-! ### Lemma 2: unitaries are represented by permutations -/

/-- **Lemma 2.** A nonnegative and diagram-preserving quasiprobability representation of a
unitary superoperator `𝒰` is a permutation: if both `𝒰` and `𝒰†` are represented
nonnegatively, then `ξ_𝒰(λ'|λ) = δ_{σ(λ'),λ}` for a permutation `σ` of the sample space
(Eq. (B3)). -/
theorem transRep_superop_eq_perm (R : FrameRep H Λ) [DecidableEq H] {U : Matrix H H ℂ}
    (hU : U ∈ unitaryGroup H ℂ) (h : ∀ l' l, 0 ≤ R.transRep (superop U) l' l)
    (h' : ∀ l' l, 0 ≤ R.transRep (superop Uᴴ) l' l) :
    ∃ σ : Equiv.Perm Λ, ∀ l' l, R.transRep (superop U) l' l = if σ l' = l then 1 else 0 := by
  sorry

/-- **Lemma 2**, restated in terms of the frame: a unitary represented nonnegatively (together
with its inverse) permutes the frame operators. -/
theorem superop_F_eq_F_perm (R : FrameRep H Λ) [DecidableEq H] {U : Matrix H H ℂ}
    (hU : U ∈ unitaryGroup H ℂ) (h : ∀ l' l, 0 ≤ R.transRep (superop U) l' l)
    (h' : ∀ l' l, 0 ≤ R.transRep (superop Uᴴ) l' l) :
    ∃ σ : Equiv.Perm Λ, ∀ l, U * R.F l * Uᴴ = R.F (σ l) := by
  sorry

end FrameRep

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
