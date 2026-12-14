import Stab.Stabilizer

/-!
# Quasiprobability (frame) representations

This file formalises the section "Quasiprobability representations" of the paper together with
Appendix B ("Useful preliminaries").

## Frame representations and diagram-preserving quasiprobability representations

By the structure theorem of Schmid, Selby, Pusey and Spekkens (arXiv:2005.07161), every diagram-preserving quasiprobability representation
of a full-dimensional subtheory of quantum theory is a *minimal frame representation*:

* each system carries a basis `F : Λ → Herm` of the real vector space of Hermitian operators
  with `tr (F λ) = 1` (Eq. (2)), together with its dual basis `D`, characterised by
  `tr (D λ' * F λ) = δ` (Eq. (3));
* a channel `ℰ` is represented by `ξ_ℰ(λ'|λ) = tr (D λ' * ℰ (F λ))` (Eq. (4)), a state by
  `ξ_ρ(λ) = tr (D λ * ρ)` and an effect by `ξ_E(λ) = tr (F λ * E)` (Eq. (5));
* a composite system carries the tensor product frame (see `Stab.MultiParticle`).

This file defines minimal frame representations (`Stab.FrameRep`) and what it means for one to
be nonnegative on a subtheory (`Stab.FrameRep.IsNonneg`), with Lemmas 1 and 2 of Appendix B;
Lemma 3 is in `Stab.OutcomeDeterminism`. The abstract notion of a
diagram-preserving quasiprobability representation, and the structure theorem relating it to
frame representations, are in `Stab.QuasiModel`. As in the paper, the proof of the main theorem
(Appendix C, `Stab.MainTheorem`) works with frame representations.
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

By the structure theorem (`Stab.QuasiModel.existsUnique_frameRep`) these are exactly the
diagram-preserving quasiprobability representations.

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

/-! ### Linear-algebra helpers -/

section Helpers

omit [Fintype H] [DecidableEq Λ]

theorem ofReal_smul_matrix (r : ℝ) (M : Matrix H H ℂ) : ((r : ℂ) • M) = r • M := by
  ext i j; simp [Complex.real_smul]

omit [Fintype H] in
/-- Every complex matrix is `A + i B` with `A`, `B` Hermitian. -/
theorem exists_isHermitian_add_I_smul (M : Matrix H H ℂ) :
    ∃ A B : Matrix H H ℂ, A.IsHermitian ∧ B.IsHermitian ∧ M = A + Complex.I • B := by
  refine ⟨(1/2 : ℂ) • (M + Mᴴ), (-Complex.I / 2) • (M - Mᴴ), ?_, ?_, ?_⟩
  · simp [IsHermitian, conjTranspose_smul, add_comm]
  · simp only [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext i j; simp [Complex.ext_iff]; constructor <;> ring
  · ext i j; simp [Complex.ext_iff]; constructor <;> ring

variable [Fintype H]

/-- The trace pairing is nondegenerate. -/
theorem eq_zero_of_forall_trace_mul (N : Matrix H H ℂ) (h : ∀ X, (N * X).trace = 0) :
    N = 0 := by
  classical
  ext i j
  simpa [trace_mul_single] using h (Matrix.single j i 1)

/-- The trace of a product of Hermitian matrices is real. -/
theorem ofReal_re_trace_mul {A B : Matrix H H ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have := congrArg Complex.im h
    simp at this
    linarith

omit [Fintype H] in
/-- A real-linearly independent family of Hermitian matrices is complex-linearly independent. -/
theorem linearIndependent_complex_of_real {F : Λ → Matrix H H ℂ} (hF : ∀ l, (F l).IsHermitian)
    (hli : LinearIndependent ℝ F) : LinearIndependent ℂ F := by
  classical
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg i hi
  have hc : ∑ i ∈ s, star (g i) • F i = 0 := by
    have := congrArg conjTranspose hg
    simpa [conjTranspose_sum, conjTranspose_smul, (hF _).eq] using this
  have hre : ∑ i ∈ s, (g i).re • F i = 0 := by
    have e : ∀ i, (((g i).re : ℂ)) • F i
        = (1/2 : ℂ) • (g i • F i) + (1/2 : ℂ) • (star (g i) • F i) := by
      intro i
      rw [Complex.re_eq_add_conj, smul_smul, smul_smul, ← add_smul]
      congr 1
      simp only [Complex.star_def]
      ring
    simp_rw [← ofReal_smul_matrix, e, Finset.sum_add_distrib, ← Finset.smul_sum, hg, hc,
      smul_zero, add_zero]
  have him : ∑ i ∈ s, (g i).im • F i = 0 := by
    have e : ∀ i, (((g i).im : ℂ)) • F i
        = (1 / (2 * Complex.I)) • (g i • F i) - (1 / (2 * Complex.I)) • (star (g i) • F i) := by
      intro i
      rw [Complex.im_eq_sub_conj, smul_smul, smul_smul, ← sub_smul]
      congr 1
      simp only [Complex.star_def]
      ring
    simp_rw [← ofReal_smul_matrix, e, Finset.sum_sub_distrib, ← Finset.smul_sum, hg, hc,
      smul_zero, sub_zero]
  exact Complex.ext (by simpa using hli s _ hre i hi) (by simpa using hli s _ him i hi)

omit [Fintype H] in
/-- A family spanning the Hermitian matrices over `ℝ` spans all matrices over `ℂ`. -/
theorem top_le_span_complex_of_real {F : Λ → Matrix H H ℂ}
    (hspan : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range F)) :
    ⊤ ≤ Submodule.span ℂ (Set.range F) := by
  intro M _
  obtain ⟨A, B, hA, hB, rfl⟩ := exists_isHermitian_add_I_smul M
  have h1 : ∀ X : Matrix H H ℂ, X.IsHermitian → X ∈ Submodule.span ℂ (Set.range F) :=
    fun X hX => Submodule.span_le_restrictScalars ℝ ℂ _ (hspan X hX)
  exact add_mem (h1 A hA) (Submodule.smul_mem _ _ (h1 B hB))

omit [Fintype H] in
theorem exists_eq_sum_smul [Fintype Λ] {F : Λ → Matrix H H ℂ}
    (hspan : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range F))
    (X : Matrix H H ℂ) : ∃ c : Λ → ℂ, ∑ l, c l • F l = X :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (top_le_span_complex_of_real hspan (Submodule.mem_top (x := X)))

/-- Two matrices with the same trace pairing against a spanning family are equal. -/
theorem eq_of_trace_mul_eq [Fintype Λ] {F : Λ → Matrix H H ℂ}
    (hspan : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range F))
    {N N' : Matrix H H ℂ} (h : ∀ m, (N * F m).trace = (N' * F m).trace) : N = N' := by
  apply sub_eq_zero.1
  apply eq_zero_of_forall_trace_mul
  intro X
  obtain ⟨c, rfl⟩ := exists_eq_sum_smul hspan X
  simp [Matrix.mul_sum, trace_sum, Matrix.sub_mul, h]

end Helpers

/-- A frame representation `R` is *nonnegative* on the subtheory `T`: every state, effect and
transformation of `T` is represented by nonnegative numbers. Via the structure theorem
(`Stab.QuasiModel.IsNonneg.frameRep`) this is the paper's "nonnegative and diagram-preserving
quasiprobability representation" of `T`, equivalently a (generalised) noncontextual ontological
model of `T`. -/
abbrev IsNonneg (R : FrameRep H Λ) (T : Subtheory H) : Prop := R.toFrame.IsNonneg T

/-! ### Basic structure of frame representations -/

theorem linearIndependent_F (R : FrameRep H Λ) : LinearIndependent ℝ R.F := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrArg (fun M => (R.D i * M).trace) hg
  simpa [Matrix.mul_sum, trace_sum, R.trace_D_mul_F, hi] using this

theorem linearIndependent_D (R : FrameRep H Λ) : LinearIndependent ℝ R.D := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrArg (fun M => (M * R.F i).trace) hg
  simpa [Matrix.sum_mul, trace_sum, R.trace_D_mul_F, hi] using this

/-- The `D_λ` also span the Hermitian operators (the last claim of Lemma 1). -/
theorem span_D (R : FrameRep H Λ) (M : Matrix H H ℂ) (hM : M.IsHermitian) :
    M ∈ Submodule.span ℝ (Set.range R.D) := by
  have : Finite Λ := R.linearIndependent_F.finite_of_isNoetherian
  let _ : Fintype Λ := Fintype.ofFinite Λ
  have hM' : M = ∑ l, (R.F l * M).trace.re • R.D l := by
    simp_rw [← ofReal_smul_matrix, ofReal_re_trace_mul (R.F_isHermitian _) hM]
    apply eq_of_trace_mul_eq R.span_F
    intro m
    simp [Matrix.sum_mul, trace_sum, R.trace_D_mul_F, trace_mul_comm M]
  rw [hM']
  exact Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

variable [Fintype Λ]

/-- Every operator is recovered from its quasiprobability representation,
`M = ∑ λ, tr (D_λ M) F_λ`. -/
theorem eq_sum_trace_D_mul_smul_F (R : FrameRep H Λ) (M : Matrix H H ℂ) :
    M = ∑ l, (R.D l * M).trace • R.F l := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_smul R.span_F M
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp [Matrix.mul_sum, trace_sum, R.trace_D_mul_F]

/-- `∑ λ, D_λ = 1` (Eq. (3)). -/
theorem sum_D (R : FrameRep H Λ) [DecidableEq H] : ∑ l, R.D l = 1 := by
  apply eq_of_trace_mul_eq R.span_F
  intro m
  simp [Matrix.sum_mul, trace_sum, R.trace_D_mul_F, R.trace_F]

/-- The sample space of a minimal frame representation of a `d`-dimensional system has exactly
`d ^ 2` elements (the "ontic states"). -/
theorem card_eq (R : FrameRep H Λ) : Fintype.card Λ = Fintype.card H ^ 2 := by
  let b := Module.Basis.mk (linearIndependent_complex_of_real R.F_isHermitian
    R.linearIndependent_F) (top_le_span_complex_of_real R.span_F)
  have := Module.finrank_eq_card_basis b
  rw [Module.finrank_matrix, Module.finrank_self] at this
  rw [← this, sq, mul_one]

/-- The quantum probabilities are recovered from the representation (Eq. (6)):
`tr (E ℰ(ρ)) = ∑ λ' λ, ξ_E(λ') ξ_ℰ(λ'|λ) ξ_ρ(λ)`. -/
theorem born_rule (R : FrameRep H Λ) {ρ E : Matrix H H ℂ}
    {Φ : Matrix H H ℂ →ₗ[ℂ] Matrix H H ℂ} (hρ : ρ.IsHermitian) (hE : E.IsHermitian)
    (hΦ : ∀ M : Matrix H H ℂ, M.IsHermitian → (Φ M).IsHermitian) :
    (E * Φ ρ).trace.re = ∑ l', ∑ l, R.effectRep E l' * R.transRep Φ l' l * R.stateRep ρ l := by
  have hρ' := R.eq_sum_trace_D_mul_smul_F ρ
  have hΦ' : ∀ l, Φ (R.F l) = ∑ l', (R.D l' * Φ (R.F l)).trace • R.F l' :=
    fun l => R.eq_sum_trace_D_mul_smul_F _
  have key : (E * Φ ρ).trace = ((∑ l', ∑ l, R.effectRep E l' * R.transRep Φ l' l *
      R.stateRep ρ l : ℝ) : ℂ) := by
    unfold Frame.effectRep Frame.transRep Frame.stateRep
    push_cast
    simp_rw [ofReal_re_trace_mul (R.F_isHermitian _) hE,
      ofReal_re_trace_mul (R.D_isHermitian _) (hΦ _ (R.F_isHermitian _)),
      ofReal_re_trace_mul (R.D_isHermitian _) hρ]
    have h1 : Φ ρ = ∑ l, (R.D l * ρ).trace • ∑ l', (R.D l' * Φ (R.F l)).trace • R.F l' := by
      conv_lhs => rw [hρ', map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, ← hΦ' l]
    rw [h1]
    simp only [Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
    rw [trace_mul_comm E]
    ring
  rw [key, Complex.ofReal_re]

/-- A state is represented by a normalised quasiprobability distribution. -/
theorem sum_stateRep (R : FrameRep H Λ) (ρ : Matrix H H ℂ) :
    ∑ l, R.stateRep ρ l = ρ.trace.re := by
  classical
  unfold Frame.stateRep
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, R.sum_D, Matrix.one_mul]

/-- A unitary superoperator is represented by a quasistochastic matrix whose columns sum to
one. -/
theorem sum_transRep_superop (R : FrameRep H Λ) [DecidableEq H] {U : Matrix H H ℂ}
    (hU : U ∈ unitaryGroup H ℂ) (l : Λ) : ∑ l', R.transRep (superop U) l' l = 1 := by
  unfold Frame.transRep
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, R.sum_D, Matrix.one_mul, superop_apply,
    Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hU,
    Matrix.one_mul, R.trace_F, Complex.one_re]

/-! ### Lemma 1: uniqueness of the dual basis -/

omit [Fintype Λ] in
/-- **Lemma 1** (uniqueness). A frame representation is determined by its frame `F`: the dual
`D` satisfying Eq. (B1) is unique. -/
theorem ext_F {R R' : FrameRep H Λ} (h : R.F = R'.F) : R = R' := by
  obtain ⟨⟨F, D⟩, hF, hD, hs, ht, hd⟩ := R
  obtain ⟨⟨F', D'⟩, hF', hD', hs', ht', hd'⟩ := R'
  simp only at h
  subst h
  have : Finite Λ := (linearIndependent_F ⟨⟨F, D⟩, hF, hD, hs, ht, hd⟩).finite_of_isNoetherian
  let _ : Fintype Λ := Fintype.ofFinite Λ
  have : D = D' := funext fun l => eq_of_trace_mul_eq hs fun m => by
    simp only at hd hd'
    rw [hd, hd']
  subst this
  rfl

/-- **Lemma 1** in the form stated in the paper: given a basis `F` of the real vector space of
Hermitian operators, there is a unique family `D` of Hermitian operators satisfying
`tr (D_λ' F_λ) = δ_{λ,λ'}` (Eq. (B1)). -/
theorem existsUnique_dual (F : Λ → Matrix H H ℂ) (hF : ∀ l, (F l).IsHermitian)
    (hli : LinearIndependent ℝ F)
    (hspan : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range F)) :
    ∃! D : Λ → Matrix H H ℂ, (∀ l, (D l).IsHermitian) ∧
      ∀ l l', (D l' * F l).trace = if l = l' then 1 else 0 := by
  classical
  let b := Module.Basis.mk (linearIndependent_complex_of_real hF hli)
    (top_le_span_complex_of_real hspan)
  have hb : ∀ l, b l = F l := fun l => by simp [b]
  -- represent the coordinate functionals through the trace pairing
  let N : Λ → Matrix H H ℂ := fun l => Matrix.of fun i j => b.coord l (Matrix.single j i 1)
  have hN : ∀ l X, (N l * X).trace = b.coord l X := by
    intro l X
    have hlin : (N l * X).trace = (Matrix.traceLinearMap H ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (N l)) X :=
      rfl
    rw [hlin]
    congr 1
    refine Matrix.ext_linearMap (h := fun i j => LinearMap.ext_ring ?_)
    simp [trace_mul_single, N]
  have hNF : ∀ l l', (N l' * F l).trace = if l = l' then 1 else 0 := by
    intro l l'
    rw [hN, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hherm : ∀ l, (N l).IsHermitian := fun l => by
    apply eq_of_trace_mul_eq hspan
    intro m
    rw [show (N l)ᴴ * F m = (F m * N l)ᴴ by rw [conjTranspose_mul, (hF m).eq],
      trace_conjTranspose, trace_mul_comm, hNF]
    split_ifs <;> simp
  refine ⟨N, ⟨hherm, hNF⟩, ?_⟩
  rintro D ⟨_, hD⟩
  funext l
  exact eq_of_trace_mul_eq hspan fun m => by rw [hD, hNF]

/-- **Lemma 1** (existence). Every basis `F` of the Hermitian operators consisting of
unit-trace operators is the frame of a frame representation: there are Hermitian operators
`D_λ` with `tr (D_λ' F_λ) = δ_{λ,λ'}`, and these again form a basis of the Hermitian operators
(`FrameRep.linearIndependent_D`, `FrameRep.span_D`). -/
theorem exists_of_basis (F : Λ → Matrix H H ℂ) (hF : ∀ l, (F l).IsHermitian)
    (hli : LinearIndependent ℝ F)
    (hspan : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range F))
    (htr : ∀ l, (F l).trace = 1) : ∃ R : FrameRep H Λ, R.F = F := by
  obtain ⟨D, ⟨hD, hDF⟩, -⟩ := existsUnique_dual F hF hli hspan
  exact ⟨⟨⟨F, D⟩, hF, hD, hspan, htr, hDF⟩, rfl⟩

/-! ### Lemma 2: unitaries are represented by permutations -/

omit [Fintype H] in
/-- A nonnegative square matrix with a nonnegative two-sided inverse and unit column sums is a
permutation matrix. -/
theorem exists_perm_of_nonneg {A B : Λ → Λ → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j)
    (hBA : ∀ m l, ∑ k, B m k * A k l = if m = l then 1 else 0)
    (hAB : ∀ m l, ∑ k, A m k * B k l = if m = l then 1 else 0)
    (hcol : ∀ l, ∑ l', A l' l = 1) :
    ∃ σ : Equiv.Perm Λ, ∀ l' l, A l' l = if σ l' = l then 1 else 0 := by
  classical
  have hex : ∀ l', ∃ k, 0 < A l' k ∧ 0 < B k l' := by
    intro l'
    have h1 := hAB l' l'
    simp only [↓reduceIte] at h1
    obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun k => A l' k * B k l') (by simp [h1])
    refine ⟨k, lt_of_le_of_ne (hA _ _) ?_, lt_of_le_of_ne (hB _ _) ?_⟩
    · intro h; simp [← h] at hk
    · intro h; simp [← h] at hk
  choose σf hσA hσB using hex
  have hsupp : ∀ l' k, k ≠ σf l' → A l' k = 0 := by
    intro l' k hk
    have h1 := hBA (σf l') k
    simp only [Ne.symm hk, ↓reduceIte] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hB _ _) (hA _ _))).1 h1
      l' (Finset.mem_univ _)
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (hσB l').ne'
    · exact h
  have hinj : Function.Injective σf := by
    intro l1 l2 h
    by_contra hne
    have h1 := hAB l1 l2
    simp only [hne, ↓reduceIte] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hA _ _) (hB _ _))).1 h1
      (σf l1) (Finset.mem_univ _)
    rw [h] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [← h] at h3; exact (hσA l1).ne' h3
    · exact (hσB l2).ne' h3
  refine ⟨Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hinj), fun l' l => ?_⟩
  simp only [Equiv.ofBijective_apply]
  split_ifs with h
  · subst h
    have h1 := hcol (σf l')
    rwa [Finset.sum_eq_single l' (fun b _ hb => hsupp b _ fun h => hb (hinj h).symm)
      (fun h => absurd (Finset.mem_univ _) h)] at h1
  · exact hsupp l' l (Ne.symm h)

/-- The representation of a composite map is the matrix product of the representations, provided
the first map preserves Hermitian operators. -/
theorem transRep_comp (R : FrameRep H Λ) (Φ Ψ : Matrix H H ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hΨ : ∀ M : Matrix H H ℂ, M.IsHermitian → (Ψ M).IsHermitian) (m l : Λ) :
    R.transRep (Φ ∘ₗ Ψ) m l = ∑ k, R.transRep Φ m k * R.transRep Ψ k l := by
  unfold Frame.transRep
  rw [LinearMap.comp_apply]
  conv_lhs => rw [R.eq_sum_trace_D_mul_smul_F (Ψ (R.F l))]
  rw [map_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    ← ofReal_re_trace_mul (R.D_isHermitian k) (hΨ _ (R.F_isHermitian l)), Complex.re_ofReal_mul,
    mul_comm, Complex.ofReal_re]

omit [Fintype Λ] in
theorem transRep_id (R : FrameRep H Λ) (m l : Λ) :
    R.transRep LinearMap.id m l = if m = l then 1 else 0 := by
  unfold Frame.transRep
  rw [LinearMap.id_apply, R.trace_D_mul_F]
  split_ifs with h1 h2 h2 <;> simp_all

theorem superop_isHermitian (U M : Matrix H H ℂ) (hM : M.IsHermitian) :
    (superop U M).IsHermitian := isHermitian_mul_mul_conjTranspose U hM

theorem sum_transRep_superop_mul (R : FrameRep H Λ) [DecidableEq H] {U : Matrix H H ℂ}
    (hU : U ∈ unitaryGroup H ℂ) (m l : Λ) :
    ∑ k, R.transRep (superop Uᴴ) m k * R.transRep (superop U) k l = if m = l then 1 else 0 := by
  rw [← transRep_comp R _ _ (superop_isHermitian U), ← superop_mul,
    ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hU, superop_one,
    transRep_id]

/-- **Lemma 2.** A nonnegative and diagram-preserving quasiprobability representation of a
unitary superoperator `𝒰` is a permutation: if both `𝒰` and `𝒰†` are represented
nonnegatively, then `ξ_𝒰(λ'|λ) = δ_{σ(λ'),λ}` for a permutation `σ` of the sample space
(Eq. (B3)). -/
theorem transRep_superop_eq_perm (R : FrameRep H Λ) [DecidableEq H] {U : Matrix H H ℂ}
    (hU : U ∈ unitaryGroup H ℂ) (h : ∀ l' l, 0 ≤ R.transRep (superop U) l' l)
    (h' : ∀ l' l, 0 ≤ R.transRep (superop Uᴴ) l' l) :
    ∃ σ : Equiv.Perm Λ, ∀ l' l, R.transRep (superop U) l' l = if σ l' = l then 1 else 0 := by
  have hU' : Uᴴ ∈ unitaryGroup H ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hU
  refine exists_perm_of_nonneg h h' (R.sum_transRep_superop_mul hU) ?_
    (R.sum_transRep_superop hU)
  intro m l
  have := R.sum_transRep_superop_mul hU' m l
  rwa [conjTranspose_conjTranspose] at this

/-- **Lemma 2**, restated in terms of the frame: a unitary represented nonnegatively (together
with its inverse) permutes the frame operators. -/
theorem superop_F_eq_F_perm (R : FrameRep H Λ) [DecidableEq H] {U : Matrix H H ℂ}
    (hU : U ∈ unitaryGroup H ℂ) (h : ∀ l' l, 0 ≤ R.transRep (superop U) l' l)
    (h' : ∀ l' l, 0 ≤ R.transRep (superop Uᴴ) l' l) :
    ∃ σ : Equiv.Perm Λ, ∀ l, U * R.F l * Uᴴ = R.F (σ l) := by
  obtain ⟨σ, hσ⟩ := R.transRep_superop_eq_perm hU h h'
  refine ⟨σ.symm, fun l => ?_⟩
  have hM : (U * R.F l * Uᴴ).IsHermitian := superop_isHermitian U _ (R.F_isHermitian l)
  rw [R.eq_sum_trace_D_mul_smul_F (U * R.F l * Uᴴ)]
  have e : ∀ l', (R.D l' * (U * R.F l * Uᴴ)).trace = if l' = σ.symm l then 1 else 0 := by
    intro l'
    rw [← ofReal_re_trace_mul (R.D_isHermitian l') hM]
    have := hσ l' l
    unfold Frame.transRep at this
    rw [superop_apply] at this
    rw [this]
    by_cases hl : σ l' = l <;> simp [hl, Equiv.eq_symm_apply]
  simp_rw [e, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end FrameRep

end Stab
