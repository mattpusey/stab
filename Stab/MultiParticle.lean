import Stab.MainTheorem
import Stab.Tensor

/-!
# The main theorem (multi-particle case)

The stabilizer subtheory of `n` qudits is defined by the same recipe as for one qudit, applied
to the multi-qudit Weyl operators (the tensor products of single-qudit Weyl operators), and
closed under parallel as well as sequential composition. It is formalised as a process theory
`Stab.multiStabilizerTheory d` whose systems are the registers of `n` qudits, `n : ℕ`, with the
empty register as trivial system.

Diagram preservation with respect to *parallel* composition is formalised by
`Stab.RegisterModel`: the sample space of a register of `n` qudits is `Λ ^ n`, where `Λ` is the
sample space of one qudit, and `ξ (f ⊗ g) = ξ f ⊗ ξ g`. (That is, the monoidal structure is
preserved strictly; arXiv:2005.07161 likewise takes `Λ_{AB} = Λ_A × Λ_B`.) The parallel part of
the structure theorem (cited in the paper as Proposition VI.6 of arXiv:2005.07161) then says
that the frame of a register is the tensor product of the frames of its qudits
(`Stab.RegisterModel.existsUnique_frameRep`).

As in the paper, the multi-particle theorem is reduced to the single-particle one
(`Stab.isNonneg_of_pi_isNonneg`). At the level of frames we allow a different frame `R i` for
each qudit; this only makes the uniqueness and no-go statements stronger.
-/

open Matrix

namespace Stab

/-! ### Auxiliary lemmas (tensor products, Hermitian operators, reindexing) -/

namespace MP

set_option linter.unusedSectionVars false


section FinTensor
variable {α : Type*} [Fintype α] {m m' n n' k k' : ℕ}

theorem sum_fin_append (f : (Fin (m + m') → α) → ℂ) :
    ∑ z, f z = ∑ x : Fin m → α, ∑ y : Fin m' → α, f (Fin.append x y) := by
  rw [← (Fin.appendEquiv m m').sum_comp, Fintype.sum_prod_type]
  rfl

theorem finTensor_mul (A : Matrix (Fin n → α) (Fin m → α) ℂ) (B : Matrix (Fin n' → α) (Fin m' → α) ℂ)
    (C : Matrix (Fin m → α) (Fin k → α) ℂ) (D : Matrix (Fin m' → α) (Fin k' → α) ℂ) :
    finTensor A B * finTensor C D = finTensor (A * C) (B * D) := by
  ext x y
  simp only [finTensor, Matrix.mul_apply, of_apply]
  rw [sum_fin_append, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Fin.append_left, Fin.append_right]
  ring

theorem trace_finTensor (A : Matrix (Fin m → α) (Fin m → α) ℂ) (B : Matrix (Fin m' → α) (Fin m' → α) ℂ) :
    (finTensor A B).trace = A.trace * B.trace := by
  simp only [trace, diag_apply, finTensor, of_apply]
  rw [sum_fin_append, Finset.sum_mul_sum]
  simp only [Fin.append_left, Fin.append_right]

theorem finTensor_conjTranspose (A : Matrix (Fin n → α) (Fin m → α) ℂ) (B : Matrix (Fin n' → α) (Fin m' → α) ℂ) :
    (finTensor A B)ᴴ = finTensor Aᴴ Bᴴ := by
  ext x y
  simp [finTensor, conjTranspose_apply]

theorem finTensor_smul_left (c : ℂ) (A : Matrix (Fin n → α) (Fin m → α) ℂ) (B : Matrix (Fin n' → α) (Fin m' → α) ℂ) :
    finTensor (c • A) B = c • finTensor A B := by
  ext x y; simp [finTensor, mul_assoc]

theorem finTensor_smul_right (c : ℂ) (A : Matrix (Fin n → α) (Fin m → α) ℂ) (B : Matrix (Fin n' → α) (Fin m' → α) ℂ) :
    finTensor A (c • B) = c • finTensor A B := by
  ext x y; simp [finTensor]; ring

theorem finTensor_add_left (A A' : Matrix (Fin n → α) (Fin m → α) ℂ) (B : Matrix (Fin n' → α) (Fin m' → α) ℂ) :
    finTensor (A + A') B = finTensor A B + finTensor A' B := by
  ext x y; simp [finTensor, add_mul]

theorem finTensor_add_right (A : Matrix (Fin n → α) (Fin m → α) ℂ) (B B' : Matrix (Fin n' → α) (Fin m' → α) ℂ) :
    finTensor A (B + B') = finTensor A B + finTensor A B' := by
  ext x y; simp [finTensor, mul_add]

/-- `finTensor` as a bilinear map. -/
noncomputable def finTensorₗ : Matrix (Fin m → α) (Fin m → α) ℂ →ₗ[ℂ]
    Matrix (Fin m' → α) (Fin m' → α) ℂ →ₗ[ℂ] Matrix (Fin (m + m') → α) (Fin (m + m') → α) ℂ :=
  LinearMap.mk₂ ℂ finTensor finTensor_add_left finTensor_smul_left finTensor_add_right
    finTensor_smul_right

theorem finTensor_single [DecidableEq α] (x y : Fin (m + m') → α) :
    finTensor (single (fun i => x (Fin.castAdd m' i)) (fun i => y (Fin.castAdd m' i)) (1 : ℂ))
      (single (fun j => x (Fin.natAdd m j)) (fun j => y (Fin.natAdd m j)) (1 : ℂ)) = single x y 1 := by
  ext u v
  simp only [finTensor, of_apply, single_apply]
  have hx : ∀ x u : Fin (m + m') → α, ((fun i => x (Fin.castAdd m' i)) = (fun i => u (Fin.castAdd m' i)) ∧
      (fun j => x (Fin.natAdd m j)) = (fun j => u (Fin.natAdd m j))) ↔ x = u := by
    intro x u
    constructor
    · rintro ⟨h1, h2⟩
      rw [← Fin.append_castAdd_natAdd (f := x), ← Fin.append_castAdd_natAdd (f := u), h1, h2]
    · rintro rfl; exact ⟨rfl, rfl⟩
  rw [ite_zero_mul_ite_zero, one_mul]
  have e1 := hx x u
  have e2 := hx y v
  split_ifs with h h' h' <;> try rfl
  · exact absurd ⟨e1.mp ⟨h.1.1, h.2.1⟩, e2.mp ⟨h.1.2, h.2.2⟩⟩ h'
  · obtain ⟨rfl, rfl⟩ := h'
    exact absurd ⟨⟨rfl, rfl⟩, rfl, rfl⟩ h

end FinTensor

section PiTensor
variable {α : Type*} [Fintype α] {m m' : ℕ}

theorem piTensor_append (N : Fin m → Matrix α α ℂ) (N' : Fin m' → Matrix α α ℂ) :
    finTensor (piTensor N) (piTensor N') = piTensor (Fin.append N N') := by
  ext x y
  simp only [finTensor, piTensor, of_apply]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem piTensor_eq_finTensor (N : Fin (m + m') → Matrix α α ℂ) :
    piTensor N = finTensor (piTensor fun i => N (Fin.castAdd m' i))
      (piTensor fun j => N (Fin.natAdd m j)) := by
  rw [piTensor_append, Fin.append_castAdd_natAdd]

theorem piTensor_fin_zero [DecidableEq α] (N : Fin 0 → Matrix α α ℂ) : piTensor N = 1 := by
  ext x y
  have : x = y := Subsingleton.elim _ _
  subst this
  simp [piTensor]

theorem piTensor_fin_one (N : Fin 1 → Matrix α α ℂ) :
    piTensor N = (N 0).submatrix (Equiv.funUnique (Fin 1) α) (Equiv.funUnique (Fin 1) α) := by
  ext x y
  simp [piTensor]

theorem eq_smul_one_of_fin_zero [DecidableEq α] (M : Matrix (Fin 0 → α) (Fin 0 → α) ℂ) :
    M = M.trace • 1 := by
  ext x y
  have : x = y := Subsingleton.elim _ _
  subst this
  have : M.trace = M x x := by
    simp only [trace, diag_apply]
    rw [Fintype.sum_unique]; congr 1 <;> exact Subsingleton.elim _ _
  simp [this]

end PiTensor

section Herm
variable {H : Type*} [Fintype H] [DecidableEq H]

theorem trace_mul_im_eq_zero {A B : Matrix H H ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star (A * B).trace = _
  rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]

theorem trace_mul_eq_re {A B : Matrix H H ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((A * B).trace.re : ℂ) :=
  Complex.ext rfl (by simp [trace_mul_im_eq_zero hA hB])

theorem re_prod_of_im_eq_zero {ι : Type*} [Fintype ι] (f : ι → ℂ) (hf : ∀ i, (f i).im = 0) :
    (∏ i, f i).re = ∏ i, (f i).re := by
  have : ∏ i, f i = ((∏ i, (f i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => Complex.ext rfl (by simp [hf i])
  rw [this, Complex.ofReal_re]

/-- A Hermitian matrix in the complex span of a set of Hermitian matrices is in its real span. -/
theorem mem_span_real_of_mem_span_complex {T : Set (Matrix H H ℂ)}
    (hT : ∀ t ∈ T, t.IsHermitian) {M : Matrix H H ℂ} (hM : M ∈ Submodule.span ℂ T)
    (hMh : M.IsHermitian) : M ∈ Submodule.span ℝ T := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hM
  have key : M = ∑ i, (f i).re • (g i : Matrix H H ℂ) := by
    have h1 : Mᴴ = ∑ i, star (f i) • (g i : Matrix H H ℂ) := by
      rw [← hfg, conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjTranspose_smul, (hT _ (g i).2).eq]
    have h2 : M = (1 / 2 : ℂ) • (M + Mᴴ) := by
      rw [hMh.eq, ← two_smul ℂ M, smul_smul]; norm_num
    rw [h2, h1]
    conv_lhs => rw [← hfg]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, smul_smul, ← Complex.coe_smul]
    congr 1
    have := Complex.add_conj (f i)
    change f i + star (f i) = _ at this
    rw [this]; push_cast; ring
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (g i).2)

theorem isHermitian_half_add (X : Matrix H H ℂ) : ((1 / 2 : ℂ) • (X + Xᴴ)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  congr 1; simp

theorem isHermitian_half_sub (X : Matrix H H ℂ) :
    ((-Complex.I / 2) • (X - Xᴴ)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have : star (-Complex.I / 2) = -(-Complex.I / 2) := by
    simp [Complex.ext_iff]; norm_num
  rw [this, neg_smul, ← smul_neg, neg_sub]

theorem eq_I_smul_add (X : Matrix H H ℂ) :
    X = (1 / 2 : ℂ) • (X + Xᴴ) + Complex.I • ((-Complex.I / 2) • (X - Xᴴ)) := by
  have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num
  rw [smul_smul, this, ← smul_add, add_add_sub_cancel, ← two_smul ℂ X, smul_smul]
  norm_num

theorem exists_herm_decomp (X : Matrix H H ℂ) :
    ∃ A B : Matrix H H ℂ, A.IsHermitian ∧ B.IsHermitian ∧ X = A + Complex.I • B :=
  ⟨_, _, isHermitian_half_add X, isHermitian_half_sub X, eq_I_smul_add X⟩

theorem mem_span_complex_of_real {S : Set (Matrix H H ℂ)}
    (h : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℝ S) (X : Matrix H H ℂ) :
    X ∈ Submodule.span ℂ S := by
  have h' : ∀ M : Matrix H H ℂ, M.IsHermitian → M ∈ Submodule.span ℂ S :=
    fun M hM => Submodule.span_le_restrictScalars ℝ ℂ S (h M hM)
  obtain ⟨A, B, hA, hB, rfl⟩ := exists_herm_decomp X
  exact Submodule.add_mem _ (h' _ hA) (Submodule.smul_mem _ _ (h' _ hB))

/-- Hermitian operators are determined by their (real) expectation values on a spanning set of
Hermitian operators. -/
theorem eq_of_re_trace_mul_eq {T : Set (Matrix H H ℂ)} (hT : ∀ t ∈ T, t.IsHermitian)
    (hspan : ∀ X, X ∈ Submodule.span ℂ T) {K K' : Matrix H H ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (h : ∀ t ∈ T, (K * t).trace.re = (K' * t).trace.re) : K = K' := by
  rw [ext_iff_trace_mul_right]
  intro X
  have hX := hspan X
  induction hX using Submodule.span_induction with
  | mem t ht => rw [trace_mul_eq_re hK (hT t ht), trace_mul_eq_re hK' (hT t ht), h t ht]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, hx, hy]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, hx]

/-- If `tr (E M)` is real for all Hermitian `M`, then `E` is Hermitian. -/
theorem isHermitian_of_trace_mul_real {E : Matrix H H ℂ}
    (h : ∀ M : Matrix H H ℂ, M.IsHermitian → star (E * M).trace = (E * M).trace) :
    E.IsHermitian := by
  unfold IsHermitian
  rw [ext_iff_trace_mul_right]
  intro X
  have key : ∀ M : Matrix H H ℂ, M.IsHermitian → (Eᴴ * M).trace = (E * M).trace := by
    intro M hM
    rw [← h M hM, ← trace_conjTranspose, conjTranspose_mul, hM.eq, trace_mul_comm]
  obtain ⟨A, B, hA, hB, rfl⟩ := exists_herm_decomp X
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, key A hA, key B hB]

/-- A linear map preserves Hermiticity iff it commutes with taking adjoints. -/
theorem conjTranspose_map_of_isHermitian {K : Type*} [Fintype K]
    (f : Matrix H H ℂ →ₗ[ℂ] Matrix K K ℂ)
    (hf : ∀ M : Matrix H H ℂ, M.IsHermitian → (f M).IsHermitian) (X : Matrix H H ℂ) :
    (f Xᴴ)ᴴ = f X := by
  obtain ⟨A, B, hA, hB, rfl⟩ := exists_herm_decomp X
  have hXh : (A + Complex.I • B)ᴴ = A - Complex.I • B := by
    rw [conjTranspose_add, conjTranspose_smul, hA.eq, hB.eq]
    simp [sub_eq_add_neg]
  rw [hXh, map_sub, map_smul, conjTranspose_sub, conjTranspose_smul, (hf A hA).eq, (hf B hB).eq,
    map_add, map_smul]
  simp [sub_eq_add_neg]

end Herm

theorem trace_submatrix_equiv {A B : Type*} [Fintype A] [Fintype B] (M : Matrix A A ℂ)
    (e : B ≃ A) : (M.submatrix e e).trace = M.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

section Generic
variable {H H' V V' : Type*} [Fintype H] [Fintype H'] [DecidableEq H] [DecidableEq H']
  {W : V → Matrix H H ℂ} {W' : V' → Matrix H' H' ℂ} (e : H' ≃ H)

theorem comp_equiv_eq_iff (u w : H → ℂ) : u ∘ e = w ∘ e ↔ u = w :=
  e.surjective.injective_comp_right.eq_iff

theorem isPureStabilizerState_submatrix (g : V' → V) (hg : Function.Surjective g)
    (hW : ∀ v, W' v = (W (g v)).submatrix e e) {ρ : Matrix H H ℂ}
    (h : IsPureStabilizerState W ρ) : IsPureStabilizerState W' (ρ.submatrix e e) := by
  obtain ⟨ψ, S, c, hn, rfl, hS⟩ := h
  refine ⟨ψ ∘ e, g ⁻¹' S, c ∘ g, ?_, ?_, ?_⟩
  · rw [← hn]
    simp only [dotProduct, Pi.star_apply, Function.comp_apply]
    exact Equiv.sum_comp e (fun i => star (ψ i) * ψ i)
  · ext i j; simp [vecMulVec]
  · intro φ'
    obtain ⟨φ, rfl⟩ : ∃ φ : H → ℂ, φ' = φ ∘ e := ⟨φ' ∘ e.symm, by ext; simp⟩
    have key : ∀ v, (W' v *ᵥ (φ ∘ e) = (c ∘ g) v • (φ ∘ e)) ↔ W (g v) *ᵥ φ = c (g v) • φ := by
      intro v
      rw [hW, submatrix_mulVec_equiv]
      have : φ ∘ ⇑e ∘ ⇑e.symm = φ := by ext; simp
      rw [Function.comp_assoc, this, ← comp_equiv_eq_iff e]
      rfl
    have key2 : (∀ v ∈ g ⁻¹' S, W' v *ᵥ (φ ∘ e) = (c ∘ g) v • (φ ∘ e)) ↔
        ∀ a ∈ S, W a *ᵥ φ = c a • φ := by
      constructor
      · intro h a ha
        obtain ⟨v, rfl⟩ := hg a
        exact (key v).mp (h v ha)
      · intro h v hv
        exact (key v).mpr (h _ hv)
    rw [key2, hS]
    refine exists_congr fun z => ?_
    rw [← comp_equiv_eq_iff e]
    rfl

theorem isClifford_submatrix (g : V' → V) (k : V → V') (hk : ∀ a, g (k a) = a)
    (hW : ∀ v, W' v = (W (g v)).submatrix e e) {U : Matrix H H ℂ}
    (h : IsClifford W U) : IsClifford W' (U.submatrix e e) := by
  obtain ⟨hU, hC⟩ := h
  refine ⟨?_, fun v => ?_⟩
  · rw [mem_unitaryGroup_iff] at hU ⊢
    rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose,
      hU, submatrix_one_equiv]
  · obtain ⟨a', c, hc⟩ := hC (g v)
    refine ⟨k a', c, ?_⟩
    rw [hW, hW, hk, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hc,
      submatrix_smul]; rfl

theorem isEigenProj_submatrix {M P : Matrix H H ℂ} {c : ℂ} (h : IsEigenProj M c P) :
    IsEigenProj (M.submatrix e e) c (P.submatrix e e) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.submatrix e, by rw [submatrix_mul_equiv, h2], fun ψ' => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : H → ℂ, ψ' = φ ∘ e := ⟨ψ' ∘ e.symm, by ext; simp⟩
  have : φ ∘ ⇑e ∘ ⇑e.symm = φ := by ext; simp
  rw [submatrix_mulVec_equiv, submatrix_mulVec_equiv, Function.comp_assoc, this,
    comp_equiv_eq_iff e, h3 φ]
  change _ ↔ (M *ᵥ φ) ∘ e = (c • φ) ∘ e
  rw [comp_equiv_eq_iff e]

/-- Joint eigenprojectors transport along a reindexing `e` and a surjective relabelling `g` of
the operators. -/
theorem isJointEigenProj_submatrix (g : V' → V) (hg : Function.Surjective g)
    (hW : ∀ v, W' v = (W (g v)).submatrix e e) {S : Set V} {c : V → ℂ} {P : Matrix H H ℂ}
    (h : IsJointEigenProj W S c P) :
    IsJointEigenProj W' (g ⁻¹' S) (c ∘ g) (P.submatrix e e) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.submatrix e, by rw [submatrix_mul_equiv, h2], fun ψ' => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : H → ℂ, ψ' = φ ∘ e := ⟨ψ' ∘ e.symm, by ext; simp⟩
  have : φ ∘ ⇑e ∘ ⇑e.symm = φ := by ext; simp
  have key : ∀ v, (W' v *ᵥ (φ ∘ e) = (c ∘ g) v • (φ ∘ e)) ↔ W (g v) *ᵥ φ = c (g v) • φ := by
    intro v
    rw [hW, submatrix_mulVec_equiv, Function.comp_assoc, this, ← comp_equiv_eq_iff e]
    rfl
  rw [submatrix_mulVec_equiv, Function.comp_assoc, this, comp_equiv_eq_iff e, h3 φ]
  constructor
  · intro h v hv
    exact (key v).mpr (h _ hv)
  · intro h a ha
    obtain ⟨v, rfl⟩ := hg a
    exact (key v).mp (h v ha)

/-- Commutation transports along a reindexing. -/
theorem commute_submatrix {A B : Matrix H H ℂ} (h : Commute A B) :
    Commute (A.submatrix e e) (B.submatrix e e) := by
  unfold Commute SemiconjBy
  rw [submatrix_mul_equiv, submatrix_mul_equiv, h.eq]

end Generic

section RegTensor
variable {d : ℕ} [NeZero d]

/-- The identification of a register of one qudit with a qudit. -/
abbrev e1 (d : ℕ) : Reg d 1 ≃ ZMod d := Equiv.funUnique (Fin 1) (ZMod d)

theorem finTensor_one_zero :
    finTensor (1 : Matrix (Reg d 0) (Reg d 0) ℂ) (1 : Matrix (Reg d 0) (Reg d 0) ℂ) =
      (1 : Matrix (Reg d (0 + 0)) (Reg d (0 + 0)) ℂ) := by
  ext x y
  have : x = y := funext fun i => (Nat.not_lt_zero _ i.2).elim
  subst this
  simp [finTensor]

theorem prep_isTensor {n n' : ℕ} (ρ : Matrix (Reg d n) (Reg d n) ℂ)
    (σ : Matrix (Reg d n') (Reg d n') ℂ) :
    IsTensor (d := d) (m := 0) (m' := 0) (prep (finTensor ρ σ)) (prep ρ) (prep σ) := by
  intro A B
  simp only [prep_apply]
  rw [trace_finTensor, finTensor_smul_left, finTensor_smul_right, smul_smul]

theorem meas_isTensor {m m' : ℕ} (E : Matrix (Reg d m) (Reg d m) ℂ)
    (E' : Matrix (Reg d m') (Reg d m') ℂ) :
    IsTensor (d := d) (n := 0) (n' := 0) (meas (finTensor E E')) (meas E) (meas E') := by
  intro A B
  simp only [meas_apply]
  rw [finTensor_mul, trace_finTensor, finTensor_smul_left, finTensor_smul_right, smul_smul,
    finTensor_one_zero]



theorem span_image2_finTensor {m m' : ℕ} (S : Set (Matrix (Reg d m) (Reg d m) ℂ))
    (S' : Set (Matrix (Reg d m') (Reg d m') ℂ)) (hS : ∀ X, X ∈ Submodule.span ℂ S)
    (hS' : ∀ X, X ∈ Submodule.span ℂ S') (X : Matrix (Reg d (m + m')) (Reg d (m + m')) ℂ) :
    X ∈ Submodule.span ℂ (Set.image2 (fun A B => finTensorₗ A B) S S') := by
  have hmem : ∀ A B, finTensorₗ (α := ZMod d) (m := m) (m' := m') A B ∈
      Submodule.span ℂ (Set.image2 (fun A B => finTensorₗ A B) S S') := by
    intro A B
    rw [← Submodule.map₂_span_span]
    exact Submodule.apply_mem_map₂ _ (hS A) (hS' B)
  rw [matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
  rw [show single x y (X x y) = X x y • single x y (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [← finTensor_single]
  exact hmem _ _

end RegTensor


theorem frameRep_exists_transport {H H' Λ Λ' : Type*} [Fintype H] [Fintype H'] [DecidableEq Λ]
    [DecidableEq Λ'] (R : FrameRep H Λ) (e : H' ≃ H) (eΛ : Λ' ≃ Λ) :
    ∃ R' : FrameRep H' Λ', ∀ l, R'.F l = (R.F (eΛ l)).submatrix e e := by
  refine ⟨{ F := fun l => (R.F (eΛ l)).submatrix e e
            D := fun l => (R.D (eΛ l)).submatrix e e
            F_isHermitian := fun l => (R.F_isHermitian _).submatrix e
            D_isHermitian := fun l => (R.D_isHermitian _).submatrix e
            span_F := fun M hM => ?_
            trace_F := fun l => by rw [trace_submatrix_equiv, R.trace_F]
            trace_D_mul_F := fun l l' => by
              rw [submatrix_mul_equiv, trace_submatrix_equiv, R.trace_D_mul_F]
              simp [eΛ.injective.eq_iff] }, fun l => rfl⟩
  let φ : Matrix H H ℂ →ₗ[ℝ] Matrix H' H' ℂ := (reindexLinearEquiv ℝ ℂ e.symm e.symm).toLinearMap
  have hφ : ∀ X, φ X = X.submatrix e e := fun X => by
    simp [φ, reindex_apply]
  have hM' : (M.submatrix e.symm e.symm).IsHermitian := hM.submatrix _
  have := Submodule.apply_mem_span_image_of_mem_span φ (R.span_F _ hM')
  rw [hφ] at this
  have hMM : (M.submatrix e.symm e.symm).submatrix e e = M := by
    ext i j; simp
  rw [hMM] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨eΛ.symm x, by simp [hφ]⟩


end MP

/-! ### Diagram preservation for parallel composition -/

section Registers

variable {d : ℕ} [NeZero d]

/-- A process theory on registers of qudits is *monoidal* if its trivial system is the empty
register and it is closed under parallel composition. -/
structure ProcessTheory.IsMonoidal (T : ProcessTheory (Reg d)) : Prop where
  I_eq : T.I = 0
  tensor_mem : ∀ {m n m' n' : ℕ} {f : Proc (Reg d) m n} {g : Proc (Reg d) m' n'},
    f ∈ T.procs m n → g ∈ T.procs m' n' → ∃ h ∈ T.procs (m + m') (n + n'), IsTensor h f g

/-- A *diagram-preserving quasiprobabilistic model* of a process theory `T` on registers of
qudits, with sample space `Λ` for a single qudit: a quasiprobabilistic model in which the
sample space of a register of `n` qudits is `Λ ^ n`, and which preserves parallel composition
as well as sequential composition. -/
structure RegisterModel (T : ProcessTheory (Reg d)) (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    extends QuasiModel T (fun n => Fin n → Λ) where
  /-- Diagram preservation: parallel composition. -/
  map_tensor : ∀ {m n m' n' : ℕ} {f : Proc (Reg d) m n} {g : Proc (Reg d) m' n'}
    {h : Proc (Reg d) (m + m') (n + n')}, f ∈ T.procs m n → g ∈ T.procs m' n' →
    h ∈ T.procs (m + m') (n + n') → IsTensor h f g → ξ h = finTensor (ξ f) (ξ g)

variable {T : ProcessTheory (Reg d)} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The register model `ξ` *is the frame representation* given by the single-qudit frame `R`:
every process `f` from `m` qudits to `n` qudits is represented by
`ξ f (λ' | λ) = tr (D_λ' f(F_λ))`, where the frame of a register is the tensor product of
copies of `R`. -/
def RegisterModel.IsFrameRep (ξ : RegisterModel T Λ) (R : FrameRep (ZMod d) Λ) : Prop :=
  ∀ ⦃m n : ℕ⦄ ⦃f : Proc (Reg d) m n⦄, f ∈ T.procs m n → ∀ l' l,
    ξ.ξ f l' l =
      ((Frame.pi fun _ : Fin n => R.toFrame).D l' *
        f ((Frame.pi fun _ : Fin m => R.toFrame).F l)).trace.re

namespace MP

set_option linter.unusedSectionVars false

/-- The register-model frames of a monoidal theory factorise. -/
theorem frame_factorise (procs : ∀ s t : ℕ, Set (Proc (Reg d) s t))
    (hT : ProcessTheory.IsGPT ⟨0, procs⟩) (hmon : ProcessTheory.IsMonoidal ⟨0, procs⟩)
    (hfull : ProcessTheory.IsFullDimensional ⟨0, procs⟩)
    (ξ : RegisterModel ⟨0, procs⟩ Λ) (R : ∀ n, FrameRep (Reg d n) (Fin n → Λ))
    (hR : ξ.toQuasiModel.IsFrameRep R) (m m' : ℕ) (l : Fin (m + m') → Λ) :
    (R (m + m')).F l = finTensor ((R m).F fun i => l (Fin.castAdd m' i))
      ((R m').F fun j => l (Fin.natAdd m j)) := by
  -- effects are Hermitian
  have heff : ∀ k (E : Matrix (Reg d k) (Reg d k) ℂ), (meas E : Proc (Reg d) k 0) ∈ procs k 0 →
      E.IsHermitian := by
    intro k E hE
    refine isHermitian_of_trace_mul_real fun M hM => ?_
    have := (hT.isHermitian (s := k) (t := 0) hE M hM).apply
      (fun i => absurd i.2 (Nat.not_lt_zero _)) (fun i => absurd i.2 (Nat.not_lt_zero _))
    simpa using this
  let S := {E : Matrix (Reg d m) (Reg d m) ℂ | (meas E : Proc (Reg d) m 0) ∈ procs m 0}
  let S' := {E : Matrix (Reg d m') (Reg d m') ℂ | (meas E : Proc (Reg d) m' 0) ∈ procs m' 0}
  have hS : ∀ X, X ∈ Submodule.span ℂ S :=
    mem_span_complex_of_real (hfull.span_effects m)
  have hS' : ∀ X, X ∈ Submodule.span ℂ S' :=
    mem_span_complex_of_real (hfull.span_effects m')
  let l0 : Fin 0 → Λ := fun i => absurd i.2 (Nat.not_lt_zero _)
  refine eq_of_re_trace_mul_eq (T := Set.image2 (fun A B => finTensorₗ A B) S S') ?_
    (span_image2_finTensor S S' hS hS') ((R _).F_isHermitian _) ?_ ?_
  · rintro _ ⟨E, hE, E', hE', rfl⟩
    change (finTensor E E').IsHermitian
    unfold IsHermitian
    rw [finTensor_conjTranspose, (heff _ _ hE).eq, (heff _ _ hE').eq]
  · unfold IsHermitian
    rw [finTensor_conjTranspose, ((R _).F_isHermitian _).eq, ((R _).F_isHermitian _).eq]
  · rintro _ ⟨E, hE, E', hE', rfl⟩
    change ((R (m + m')).F l * finTensor E E').trace.re = (finTensor _ _ * finTensor E E').trace.re
    obtain ⟨h, hh, hhT⟩ := hmon.tensor_mem hE hE'
    obtain ⟨k, -, hk⟩ := existsUnique_isTensor (d := d) (meas E : Proc (Reg d) m 0)
      (meas E' : Proc (Reg d) m' 0)
    have hEq : h = meas (finTensor E E') := (hk h hhT).trans (hk _ (meas_isTensor E E')).symm
    subst hEq
    have h1 := ξ.map_tensor hE hE' hh hhT
    have h2 := congrFun (congrFun h1 l0) l
    rw [hR.ξ_meas hT hh] at h2
    change _ = ξ.ξ (meas E) _ _ * ξ.ξ (meas E') _ _ at h2
    rw [hR.ξ_meas hT hE, hR.ξ_meas hT hE'] at h2
    simp only [Frame.effectRep] at h2
    rw [h2, finTensor_mul, trace_finTensor, Complex.mul_re,
      trace_mul_im_eq_zero ((R m).F_isHermitian _) (heff _ _ hE), zero_mul, sub_zero]

/-- The product frame representation on `n` qudits. -/
noncomputable def piRep (R : FrameRep (ZMod d) Λ) (n : ℕ) : FrameRep (Reg d n) (Fin n → Λ) :=
  Classical.choose (FrameRep.exists_pi fun _ : Fin n => R)

theorem piRep_toFrame (R : FrameRep (ZMod d) Λ) (n : ℕ) :
    (piRep R n).toFrame = Frame.pi fun _ : Fin n => R.toFrame :=
  Classical.choose_spec (FrameRep.exists_pi fun _ : Fin n => R)

theorem piRep_F (R : FrameRep (ZMod d) Λ) (n : ℕ) (l : Fin n → Λ) :
    (piRep R n).F l = piTensor fun i => R.F (l i) :=
  congrFun (congrArg Frame.F (piRep_toFrame R n)) l

theorem isFrameRep_iff {T : ProcessTheory (Reg d)} (ξ : RegisterModel T Λ)
    (R : FrameRep (ZMod d) Λ) : ξ.IsFrameRep R ↔ ξ.toQuasiModel.IsFrameRep (piRep R) := by
  have hD : ∀ n, (piRep R n).D = (Frame.pi fun _ : Fin n => R.toFrame).D :=
    fun n => congrArg Frame.D (piRep_toFrame R n)
  have hF : ∀ n, (piRep R n).F = (Frame.pi fun _ : Fin n => R.toFrame).F :=
    fun n => congrArg Frame.F (piRep_toFrame R n)
  constructor
  · intro h m n f hf l' l
    rw [h hf, hD, hF]
  · intro h m n f hf l' l
    rw [h hf, hD, hF]

theorem existsUnique' {T : ProcessTheory (Reg d)} (hT : T.IsGPT) (hmon : T.IsMonoidal)
    (hfull : T.IsFullDimensional) (ξ : RegisterModel T Λ) :
    ∃! R : FrameRep (ZMod d) Λ, ξ.IsFrameRep R := by
  rcases T with ⟨I, procs⟩
  obtain rfl : I = 0 := hmon.I_eq
  obtain ⟨R', hR', huniq⟩ := QuasiModel.existsUnique_frameRep hT hfull ξ.toQuasiModel
  obtain ⟨R1, hR1⟩ := frameRep_exists_transport (R' 1) (e1 d).symm
    (Equiv.funUnique (Fin 1) Λ).symm
  have one : ∀ l : Fin 1 → Λ, (R' 1).F l = piTensor fun i => R1.F (l i) := by
    intro l
    rw [piTensor_fin_one, hR1]
    have : (Equiv.funUnique (Fin 1) Λ).symm (l 0) = l := by
      ext i; rw [Fin.fin_one_eq_zero i]; rfl
    rw [this]
    ext i j; simp only [submatrix_apply, Equiv.symm_apply_apply]
  have claim : ∀ n (l : Fin n → Λ), (R' n).F l = piTensor fun i => R1.F (l i) := by
    intro n
    induction n with
    | zero =>
      intro l
      rw [piTensor_fin_zero, eq_smul_one_of_fin_zero ((R' 0).F l), (R' 0).trace_F, one_smul]
    | succ n ih =>
      intro l
      rw [frame_factorise procs hT hmon hfull ξ R' hR' n 1 l, ih, one,
        piTensor_eq_finTensor (m' := 1) (fun i => R1.F (l i))]
  have hEq : R' = piRep R1 := funext fun n => FrameRep.ext_F (funext fun l => by
    rw [claim, piRep_F])
  refine ⟨R1, (isFrameRep_iff ξ R1).mpr (hEq ▸ hR'), fun R2 hR2 => ?_⟩
  have h2 := (huniq _ ((isFrameRep_iff ξ R2).mp hR2)).trans hEq
  refine FrameRep.ext_F (funext fun x => ?_)
  have h3 := congrArg (fun R => (R 1).F (fun _ => x)) h2
  simp only [piRep_F, piTensor_fin_one] at h3
  have h4 := congrArg (fun M => M.submatrix (e1 d).symm (e1 d).symm) h3
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h4

end MP

/-- **Structure theorem with parallel composition** (arXiv:2005.07161, the structure theorem
together with the proposition on parallel composition, cited in the paper as Proposition VI.6).
Every diagram-preserving quasiprobabilistic model of a full-dimensional monoidal theory on
registers of qudits is an exact frame representation whose frames factorise across qudits: there
is a unique minimal frame `R` for a single qudit such that every process `f` is represented by
`ξ f (λ' | λ) = tr (D_λ' f(F_λ))` with `F_λ = ⨂ i, R.F (λ i)` and `D_λ = ⨂ i, R.D (λ i)`. -/
theorem RegisterModel.existsUnique_frameRep (hT : T.IsGPT) (hmon : T.IsMonoidal)
    (hfull : T.IsFullDimensional) (ξ : RegisterModel T Λ) :
    ∃! R : FrameRep (ZMod d) Λ, ξ.IsFrameRep R :=
  MP.existsUnique' hT hmon hfull ξ

end Registers

/-! ### The multi-qudit stabilizer subtheory -/

section MultiQudit

variable {d : ℕ} [NeZero d] {n : ℕ}

/-- The multi-qudit Weyl operators, `W_a = ⨂ i, W_{a i}`, labelled by points
`a : Fin n → ZMod d × ZMod d` of the `n`-qudit phase space. -/
noncomputable def multiW (a : Fin n → PhaseSpace d) : Matrix (Reg d n) (Reg d n) ℂ :=
  piTensor fun i => W (a i)

variable (d) in
/-- The processes of the multi-qudit stabilizer subtheory, between registers of qudits. They are
generated, under sequential composition, parallel composition and convex mixture, by

* the preparations of pure `n`-qudit stabilizer states (`0 → n`),
* the `n`-qudit Clifford unitary superoperators (`n → n`),
* the effects of the joint measurements of sets of pairwise commuting `n`-qudit Weyl operators:
  the projectors onto their joint eigenspaces (`n → 0`), and
* the deterministic effect (`n → 0`), which is the joint measurement of the empty set.

As in the single-qudit case, measurements are destructive and no state-update rule is assumed.
(Measuring some of the qudits of a register and keeping the others is the parallel composite of
a measurement and an identity.) -/
inductive IsMultiStabilizerProc : ∀ {m n : ℕ}, Proc (Reg d) m n → Prop
  | prep {n : ℕ} {ρ : Matrix (Reg d n) (Reg d n) ℂ}
      (hρ : IsPureStabilizerState (multiW : (Fin n → PhaseSpace d) → _) ρ) :
      IsMultiStabilizerProc (m := 0) (n := n) (prep ρ)
  | clifford {n : ℕ} {U : Matrix (Reg d n) (Reg d n) ℂ}
      (hU : IsClifford (multiW : (Fin n → PhaseSpace d) → _) U) :
      IsMultiStabilizerProc (m := n) (n := n) (superop U)
  | measure {n : ℕ} {S : Set (Fin n → PhaseSpace d)} {c : (Fin n → PhaseSpace d) → ℂ}
      {P : Matrix (Reg d n) (Reg d n) ℂ}
      (hS : ∀ a ∈ S, ∀ b ∈ S, Commute (multiW a) (multiW b))
      (hP : IsJointEigenProj (multiW : (Fin n → PhaseSpace d) → _) S c P) :
      IsMultiStabilizerProc (m := n) (n := 0) (meas P)
  | discard (n : ℕ) : IsMultiStabilizerProc (m := n) (n := 0) discard
  | id (n : ℕ) : IsMultiStabilizerProc (m := n) (n := n) LinearMap.id
  | comp {l m n : ℕ} {g : Proc (Reg d) m n} {f : Proc (Reg d) l m}
      (hg : IsMultiStabilizerProc g) (hf : IsMultiStabilizerProc f) :
      IsMultiStabilizerProc (g ∘ₗ f)
  | mix {m n : ℕ} {f g : Proc (Reg d) m n} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
      (hf : IsMultiStabilizerProc f) (hg : IsMultiStabilizerProc g) :
      IsMultiStabilizerProc (p • f + (1 - p) • g)
  | tensor {m n m' n' : ℕ} {f : Proc (Reg d) m n} {g : Proc (Reg d) m' n'}
      {h : Proc (Reg d) (m + m') (n + n')} (hf : IsMultiStabilizerProc f)
      (hg : IsMultiStabilizerProc g) (hh : IsTensor h f g) : IsMultiStabilizerProc h

variable (d) in
/-- The multi-qudit stabilizer subtheory in dimension `d`, as a process theory on registers of
qudits. -/
def multiStabilizerTheory : ProcessTheory (Reg d) where
  I := 0
  procs _ _ := {f | IsMultiStabilizerProc d f}

variable (d n) in
/-- The states, effects and transformations of a register of `n` qudits in the multi-qudit
stabilizer subtheory. -/
def multiStabilizer : Subtheory (Reg d n) := (multiStabilizerTheory d).subtheory n

namespace MP

set_option linter.unusedSectionVars false

section Transport


/-- Number of qudits of a system of the single-qudit theory. -/
@[reducible] def sysIdx : Sys → ℕ
  | .I => 0
  | .S => 1

/-- Identification of the registers `Reg d (sysIdx s)` with the systems of the single-qudit
theory. -/
@[reducible] def sysEquiv (d : ℕ) : ∀ s : Sys, Reg d (sysIdx s) ≃ Sys.space (ZMod d) s
  | .I => Equiv.equivPUnit _
  | .S => e1 d

/-- Transport of a single-qudit process to a process between registers. -/
noncomputable def transport {s t : Sys} (f : Proc (Sys.space (ZMod d)) s t) :
    Proc (Reg d) (sysIdx s) (sysIdx t) :=
  (reindexLinearEquiv ℂ ℂ (sysEquiv d t).symm (sysEquiv d t).symm).toLinearMap ∘ₗ f ∘ₗ
    (reindexLinearEquiv ℂ ℂ (sysEquiv d s).symm (sysEquiv d s).symm).symm.toLinearMap

theorem transport_apply {s t : Sys} (f : Proc (Sys.space (ZMod d)) s t)
    (M : Matrix (Reg d (sysIdx s)) (Reg d (sysIdx s)) ℂ) :
    transport f M = (f (M.submatrix (sysEquiv d s).symm (sysEquiv d s).symm)).submatrix
      (sysEquiv d t) (sysEquiv d t) := by
  simp [transport, coe_reindexLinearEquiv, reindex_apply]

theorem transport_comp {s t u : Sys} (g : Proc (Sys.space (ZMod d)) t u)
    (f : Proc (Sys.space (ZMod d)) s t) : transport (g ∘ₗ f) = transport g ∘ₗ transport f := by
  ext1 M
  simp [transport_apply]

theorem transport_id (s : Sys) :
    transport (LinearMap.id : Proc (Sys.space (ZMod d)) s s) = LinearMap.id := by
  ext1 M
  simp [transport_apply]

theorem transport_mix {s t : Sys} (f g : Proc (Sys.space (ZMod d)) s t) (p : ℝ) :
    transport (p • f + (1 - p) • g) = p • transport f + (1 - p) • transport g := by
  ext1 M
  simp [transport_apply, submatrix_add, submatrix_smul]

theorem multiW_fin_one (a : Fin 1 → PhaseSpace d) :
    multiW a = (W (a 0)).submatrix (e1 d) (e1 d) := by
  rw [multiW, piTensor_fin_one]

theorem transport_prep (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    transport (s := .I) (t := .S) (prep ρ) = (prep (ρ.submatrix (e1 d) (e1 d)) : Proc (Reg d) 0 1) := by
  ext1 M
  rw [transport_apply, prep_apply, prep_apply, trace_submatrix_equiv, submatrix_smul]
  rfl

theorem transport_meas (E : Matrix (ZMod d) (ZMod d) ℂ) :
    transport (s := .S) (t := .I) (meas E) = (meas (E.submatrix (e1 d) (e1 d)) : Proc (Reg d) 1 0) := by
  ext1 M
  rw [transport_apply, meas_apply, meas_apply]
  have h1 : (E * M.submatrix (sysEquiv d .S).symm (sysEquiv d .S).symm).trace =
      (E.submatrix (e1 d) (e1 d) * M).trace := by
    calc (E * M.submatrix (sysEquiv d .S).symm (sysEquiv d .S).symm).trace
        = ((E * M.submatrix (e1 d).symm (e1 d).symm).submatrix (e1 d) (e1 d)).trace :=
          (trace_submatrix_equiv _ (e1 d)).symm
      _ = (E.submatrix (e1 d) (e1 d) * (M.submatrix (e1 d).symm (e1 d).symm).submatrix (e1 d) (e1 d)).trace := by
          rw [submatrix_mul_equiv]
      _ = _ := by congr 2; ext i j; simp only [submatrix_apply, Equiv.symm_apply_apply]
  rw [h1]
  ext x y
  simp only [submatrix_apply]
  congr 1

theorem transport_superop (K : Matrix (ZMod d) (ZMod d) ℂ) :
    transport (s := .S) (t := .S) (superop K) = superop (K.submatrix (e1 d) (e1 d)) := by
  ext1 M
  rw [transport_apply, superop_apply, superop_apply]
  have hM : M = (M.submatrix (e1 d).symm (e1 d).symm).submatrix (e1 d) (e1 d) := by
    ext i j; simp only [submatrix_apply, Equiv.symm_apply_apply]
  conv_rhs => rw [hM]
  rw [conjTranspose_submatrix, submatrix_mul_equiv (e₂ := e1 d), submatrix_mul_equiv]

theorem isMultiStabilizerProc_transport {s t : Sys} {f : Proc (Sys.space (ZMod d)) s t}
    (hf : IsStabilizerProc (W : PhaseSpace d → QuditOp d) f) :
    IsMultiStabilizerProc d (transport f) := by
  have hW : ∀ v : Fin 1 → PhaseSpace d, multiW v = (W (v 0)).submatrix (e1 d) (e1 d) :=
    multiW_fin_one
  induction hf with
  | prep hρ =>
    rw [transport_prep]
    exact .prep (isPureStabilizerState_submatrix (e1 d) (fun v => v 0)
      (fun a => ⟨fun _ => a, rfl⟩) hW hρ)
  | clifford hU =>
    rw [transport_superop]
    exact .clifford (isClifford_submatrix (e1 d) (fun v => v 0) (fun a _ => a) (fun _ => rfl)
      hW hU)
  | measure hS hP =>
    rename_i S c P
    rw [transport_meas]
    have hJ : IsJointEigenProj (multiW : (Fin 1 → PhaseSpace d) → _)
        ((fun v : Fin 1 → PhaseSpace d => v 0) ⁻¹' S) (c ∘ fun v => v 0)
        (P.submatrix (e1 d) (e1 d)) :=
      isJointEigenProj_submatrix (W := (W : PhaseSpace d → QuditOp d))
        (W' := (multiW : (Fin 1 → PhaseSpace d) → _)) (e1 d)
        (fun v : Fin 1 → PhaseSpace d => v 0) (fun a => ⟨fun _ => a, rfl⟩) hW hP
    have hC : ∀ a ∈ (fun v : Fin 1 → PhaseSpace d => v 0) ⁻¹' S,
        ∀ b ∈ (fun v : Fin 1 → PhaseSpace d => v 0) ⁻¹' S, Commute (multiW a) (multiW b) := by
      intro a ha b hb
      rw [hW, hW]
      exact commute_submatrix (e1 d) (hS _ ha _ hb)
    exact .measure hC hJ
  | discard =>
    rw [transport_meas, submatrix_one_equiv]
    exact .discard 1
  | id s =>
    rw [transport_id]
    exact .id _
  | comp _ _ hg hf =>
    rw [transport_comp]
    exact .comp hg hf
  | mix hp₀ hp₁ _ _ hf hg =>
    rw [transport_mix]
    exact .mix hp₀ hp₁ hf hg

end Transport
section Products

theorem prep_one_zero : (prep (1 : Matrix (Reg d 0) (Reg d 0) ℂ) : Proc (Reg d) 0 0) =
    LinearMap.id := by
  ext1 M
  rw [prep_apply, LinearMap.id_apply, ← eq_smul_one_of_fin_zero]

theorem transport_piTensor (f : Proc (Sys.space (ZMod d)) .S .S)
    (N : Fin 1 → Matrix (ZMod d) (ZMod d) ℂ) :
    transport f (piTensor N) = piTensor fun j => f (N j) := by
  rw [transport_apply, piTensor_fin_one, piTensor_fin_one]
  congr 2

theorem prep_piTensor_mem (n : ℕ) (G : Fin n → Matrix (ZMod d) (ZMod d) ℂ)
    (hG : ∀ j, G j ∈ (quditStabilizer d).states) :
    IsMultiStabilizerProc d (prep (piTensor G) : Proc (Reg d) 0 n) := by
  induction n with
  | zero =>
    rw [piTensor_fin_zero, prep_one_zero]
    exact .id 0
  | succ n ih =>
    rw [piTensor_eq_finTensor (m' := 1)]
    have h1 := ih (fun i => G (Fin.castAdd 1 i)) (fun i => hG _)
    have h2 : IsMultiStabilizerProc d
        (prep (piTensor fun j : Fin 1 => G (Fin.natAdd n j)) : Proc (Reg d) 0 1) := by
      rw [piTensor_fin_one, ← transport_prep]
      exact isMultiStabilizerProc_transport (hG _)
    exact .tensor h1 h2 (prep_isTensor _ _)

theorem meas_piTensor_mem (n : ℕ) (G : Fin n → Matrix (ZMod d) (ZMod d) ℂ)
    (hG : ∀ j, G j ∈ (quditStabilizer d).effects) :
    IsMultiStabilizerProc d (meas (piTensor G) : Proc (Reg d) n 0) := by
  induction n with
  | zero =>
    rw [piTensor_fin_zero]
    exact .discard 0
  | succ n ih =>
    rw [piTensor_eq_finTensor (m' := 1)]
    have h1 := ih (fun i => G (Fin.castAdd 1 i)) (fun i => hG _)
    have h2 : IsMultiStabilizerProc d
        (meas (piTensor fun j : Fin 1 => G (Fin.natAdd n j)) : Proc (Reg d) 1 0) := by
      rw [piTensor_fin_one, ← transport_meas]
      exact isMultiStabilizerProc_transport (hG _)
    exact .tensor h1 h2 (meas_isTensor _ _)

theorem exists_piTensor_trans (n : ℕ) (G : Fin n → Proc (Sys.space (ZMod d)) .S .S)
    (hG : ∀ j, G j ∈ (quditStabilizer d).transformations) :
    ∃ h : Proc (Reg d) n n, IsMultiStabilizerProc d h ∧
      ∀ N : Fin n → Matrix (ZMod d) (ZMod d) ℂ, h (piTensor N) = piTensor fun j => G j (N j) := by
  induction n with
  | zero =>
    refine ⟨LinearMap.id, .id 0, fun N => ?_⟩
    rw [piTensor_fin_zero, piTensor_fin_zero, LinearMap.id_apply]
  | succ n ih =>
    obtain ⟨h, hh, hN⟩ := ih (fun i => G (Fin.castAdd 1 i)) (fun i => hG _)
    have h2 := isMultiStabilizerProc_transport (hG (Fin.natAdd n 0))
    obtain ⟨k, hk, -⟩ := existsUnique_isTensor h (transport (G (Fin.natAdd n 0)))
    refine ⟨k, .tensor hh h2 hk, fun N => ?_⟩
    rw [piTensor_eq_finTensor (m' := 1), hk, hN, transport_piTensor,
      piTensor_eq_finTensor (m' := 1) (fun j => G j (N j))]
    congr 2
    ext1 j
    rw [Fin.fin_one_eq_zero j]

end Products
section GPT

theorem isHermitian_real_smul {H : Type*} {A : Matrix H H ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, star_trivial, hA.eq]

theorem isHermitian_trace_smul {H K : Type*} [Fintype H] {M : Matrix H H ℂ} (hM : M.IsHermitian)
    {A : Matrix K K ℂ} (hA : A.IsHermitian) : (M.trace • A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, ← trace_conjTranspose, hM.eq, hA.eq]

theorem isHermitian_trace_mul_smul {H K : Type*} [Fintype H] {P M : Matrix H H ℂ}
    (hP : P.IsHermitian) (hM : M.IsHermitian) {A : Matrix K K ℂ} (hA : A.IsHermitian) :
    ((P * M).trace • A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, ← trace_conjTranspose, conjTranspose_mul, hP.eq, hM.eq, trace_mul_comm,
    hA.eq]

theorem isHermitian_vecMulVec_star {H : Type*} (ψ : H → ℂ) :
    (vecMulVec ψ (star ψ)).IsHermitian := by
  ext i j
  simp [vecMulVec, mul_comm]

theorem isMultiStabilizerProc_isHermitian {m n : ℕ} {f : Proc (Reg d) m n}
    (hf : IsMultiStabilizerProc d f) : ∀ M, M.IsHermitian → (f M).IsHermitian := by
  induction hf with
  | prep hρ =>
    obtain ⟨ψ, S, c, -, rfl, -⟩ := hρ
    intro M hM
    exact isHermitian_trace_smul hM (isHermitian_vecMulVec_star ψ)
  | clifford hU => exact fun M hM => isHermitian_mul_mul_conjTranspose _ hM
  | measure hS hP =>
    intro M hM
    simp only [meas_apply]
    exact isHermitian_trace_mul_smul hP.isHermitian hM isHermitian_one
  | discard n =>
    intro M hM
    simp only [meas_apply, Matrix.one_mul]
    exact isHermitian_trace_smul hM isHermitian_one
  | id n => exact fun M hM => hM
  | comp _ _ hg hf => exact fun M hM => hg _ (hf M hM)
  | mix hp₀ hp₁ _ _ hf hg =>
    intro M hM
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    exact (isHermitian_real_smul (hf M hM) _).add (isHermitian_real_smul (hg M hM) _)
  | @tensor m n m' n' f g h _ _ hh hf hg =>
    let h' : Proc (Reg d) (m + m') (n + n') :=
      { toFun := fun X => (h Xᴴ)ᴴ
        map_add' := by intro X Y; simp [conjTranspose_add]
        map_smul' := by intro c X; simp [conjTranspose_smul] }
    have hh' : IsTensor h' f g := by
      intro A B
      change (h (finTensor A B)ᴴ)ᴴ = _
      rw [finTensor_conjTranspose, hh, finTensor_conjTranspose,
        conjTranspose_map_of_isHermitian f hf, conjTranspose_map_of_isHermitian g hg]
    obtain ⟨k, -, hk⟩ := existsUnique_isTensor f g
    have : h' = h := (hk h' hh').trans (hk h hh).symm
    intro M hM
    unfold IsHermitian
    conv_lhs => rw [← hM.eq]
    exact congrArg (fun φ : Proc (Reg d) (m + m') (n + n') => φ M) this

theorem isEigenProj_zero (n : ℕ) :
    IsEigenProj (multiW (0 : Fin n → PhaseSpace d)) 0 (0 : Matrix (Reg d n) (Reg d n) ℂ) := by
  have : multiW (0 : Fin n → PhaseSpace d) = 1 := by
    rw [multiW]
    simp only [Pi.zero_apply, W_zero]
    exact piTensor_one
  rw [this]
  refine ⟨isHermitian_zero, by simp, fun ψ => ?_⟩
  simp [eq_comm]

theorem single_mem_states : (Matrix.single (0 : ZMod d) 0 (1 : ℂ)) ∈ (quditStabilizer d).states :=
  (isPureStabilizerState_single 0).mem_states

theorem zero_mem_multi (m n : ℕ) : IsMultiStabilizerProc d (0 : Proc (Reg d) m n) := by
  have h1 := prep_piTensor_mem n (fun _ => Matrix.single (0 : ZMod d) 0 (1 : ℂ))
    (fun _ => single_mem_states)
  have h2 : IsMultiStabilizerProc d (meas (0 : Matrix (Reg d m) (Reg d m) ℂ) : Proc (Reg d) m 0) :=
    .measure (by rintro _ rfl _ rfl; exact Commute.refl _) (isEigenProj_zero m).isJointEigenProj
  have h3 := IsMultiStabilizerProc.comp h1 h2
  convert h3 using 1
  ext1 M
  simp

end GPT
section FullDim

theorem multiGPT : (multiStabilizerTheory d).IsGPT where
  unique_I := ⟨inferInstanceAs (Unique (Fin 0 → ZMod d))⟩
  id_mem s := IsMultiStabilizerProc.id s
  comp_mem hg hf := IsMultiStabilizerProc.comp hg hf
  zero_mem s t := zero_mem_multi s t
  mix_mem hp₀ hp₁ hf hg := IsMultiStabilizerProc.mix hp₀ hp₁ hf hg
  discard_mem s := IsMultiStabilizerProc.discard s
  isHermitian hf := isMultiStabilizerProc_isHermitian hf

/-- The products `⨂ j, G j` with all `G j ∈ S`. -/
def prodSet (n : ℕ) (S : Set (Matrix (ZMod d) (ZMod d) ℂ)) : Set (Matrix (Reg d n) (Reg d n) ℂ) :=
  {Y | ∃ G : Fin n → Matrix (ZMod d) (ZMod d) ℂ, (∀ j, G j ∈ S) ∧ Y = piTensor G}

theorem span_prodSet (S : Set (Matrix (ZMod d) (ZMod d) ℂ))
    (hS : ∀ X, X ∈ Submodule.span ℂ S) (n : ℕ) (X : Matrix (Reg d n) (Reg d n) ℂ) :
    X ∈ Submodule.span ℂ (prodSet n S) := by
  induction n with
  | zero =>
    rw [eq_smul_one_of_fin_zero X]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩)
    rw [piTensor_fin_zero]
  | succ n ih =>
    have h1 : ∀ B : Matrix (Reg d 1) (Reg d 1) ℂ, B ∈ Submodule.span ℂ (prodSet 1 S) := by
      intro B
      have hB : B = (reindexLinearEquiv ℂ ℂ (e1 d).symm (e1 d).symm).toLinearMap
          (B.submatrix (e1 d).symm (e1 d).symm) := by
        rw [LinearEquiv.coe_coe, coe_reindexLinearEquiv, reindex_apply]
        ext i j; simp only [submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      rw [hB]
      refine Submodule.span_mono ?_
        (Submodule.apply_mem_span_image_of_mem_span _ (hS (B.submatrix (e1 d).symm (e1 d).symm)))
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨fun _ => s, fun _ => hs, ?_⟩
      rw [piTensor_fin_one]
      simp [reindex_apply]
    have hsub : Set.image2 (fun A B => finTensorₗ A B) (prodSet n S) (prodSet 1 S) ⊆
        prodSet (n + 1) S := by
      rintro _ ⟨_, ⟨G, hG, rfl⟩, _, ⟨G', hG', rfl⟩, rfl⟩
      refine ⟨Fin.append G G', fun j => ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left]; exact hG i
        · rw [Fin.append_right]; exact hG' i
      · exact piTensor_append G G'
    have hmem : ∀ A B, finTensorₗ (α := ZMod d) (m := n) (m' := 1) A B ∈
        Submodule.span ℂ (prodSet (n + 1) S) := by
      intro A B
      refine Submodule.span_mono hsub ?_
      rw [← Submodule.map₂_span_span]
      exact Submodule.apply_mem_map₂ _ (ih A) (h1 B)
    rw [matrix_eq_sum_single X]
    refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
    rw [show single x y (X x y) = X x y • single x y (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one]]
    refine Submodule.smul_mem _ _ ?_
    rw [← finTensor_single]
    exact hmem _ _

end FullDim
section FullDim2

theorem states_isHermitian {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : ρ ∈ (quditStabilizer d).states) :
    ρ.IsHermitian := by
  have := quditStabilizerTheory_isGPT.isHermitian (s := .I) (t := .S) hρ 1 isHermitian_one
  change (Matrix.trace (1 : Matrix PUnit PUnit ℂ) • ρ).IsHermitian at this
  simpa using this

theorem effects_isHermitian {E : Matrix (ZMod d) (ZMod d) ℂ}
    (hE : E ∈ (quditStabilizer d).effects) : E.IsHermitian := by
  refine isHermitian_of_trace_mul_real fun M hM => ?_
  have := (quditStabilizerTheory_isGPT.isHermitian (s := .S) (t := .I) hE M hM).apply
    PUnit.unit PUnit.unit
  change star (((E * M).trace • (1 : Matrix PUnit PUnit ℂ)) PUnit.unit PUnit.unit) =
    ((E * M).trace • (1 : Matrix PUnit PUnit ℂ)) PUnit.unit PUnit.unit at this
  simpa using this

theorem prodSet_isHermitian {n : ℕ} {S : Set (Matrix (ZMod d) (ZMod d) ℂ)}
    (hS : ∀ s ∈ S, s.IsHermitian) : ∀ t ∈ prodSet n S, t.IsHermitian := by
  rintro _ ⟨G, hG, rfl⟩
  unfold IsHermitian
  rw [piTensor_conjTranspose]
  congr 1
  funext j
  exact (hS _ (hG j)).eq

theorem multiFull : (multiStabilizerTheory d).IsFullDimensional where
  span_states n M hM := by
    have hS := mem_span_complex_of_real (quditStabilizerTheory_isFullDimensional (d := d).span_states .S)
    refine Submodule.span_mono ?_ (mem_span_real_of_mem_span_complex
      (prodSet_isHermitian fun s hs => states_isHermitian hs) (span_prodSet _ hS n M) hM)
    rintro _ ⟨G, hG, rfl⟩
    exact prep_piTensor_mem n G hG
  span_effects n M hM := by
    have hS := mem_span_complex_of_real (quditStabilizerTheory_isFullDimensional (d := d).span_effects .S)
    refine Submodule.span_mono ?_ (mem_span_real_of_mem_span_complex
      (prodSet_isHermitian fun s hs => effects_isHermitian hs) (span_prodSet _ hS n M) hM)
    rintro _ ⟨G, hG, rfl⟩
    exact meas_piTensor_mem n G hG

end FullDim2

end MP

theorem multiStabilizerTheory_isGPT : (multiStabilizerTheory d).IsGPT :=
  MP.multiGPT

theorem multiStabilizerTheory_isMonoidal : (multiStabilizerTheory d).IsMonoidal :=
  ⟨rfl, fun {_ _ _ _ f g} hf hg => by
    obtain ⟨h, hh, -⟩ := existsUnique_isTensor f g
    exact ⟨h, IsMultiStabilizerProc.tensor hf hg hh, hh⟩⟩

/-- The multi-qudit stabilizer subtheory is full-dimensional (tomographically local). -/
theorem multiStabilizerTheory_isFullDimensional :
    (multiStabilizerTheory d).IsFullDimensional :=
  MP.multiFull

namespace MP

set_option linter.unusedSectionVars false

section Reduction

theorem trace_piTensor_mul_piTensor (A B : Fin n → Matrix (ZMod d) (ZMod d) ℂ) :
    (piTensor A * piTensor B).trace = ∏ j, (A j * B j).trace := by
  rw [piTensor_mul, trace_piTensor]

theorem prod_eq_of_ne_one {M : Type*} [CommMonoid M] (f : Fin n → M) (i : Fin n)
    (h : ∀ j, j ≠ i → f j = 1) : ∏ j, f j = f i := by
  rw [Fintype.prod_eq_mul_prod_compl i, Finset.prod_eq_one fun j hj => h j (by simpa using hj),
    mul_one]

variable {Λ : Fin n → Type*} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)]

theorem isNonneg_of_pi (R : ∀ i, FrameRep (ZMod d) (Λ i))
    (hR : (Frame.pi fun i => (R i).toFrame).IsNonneg (multiStabilizer d n)) (i : Fin n) :
    (R i).IsNonneg (quditStabilizer d) := by
  set σ : Matrix (ZMod d) (ZMod d) ℂ := Matrix.single 0 0 1 with hσdef
  have hσ : σ ∈ (quditStabilizer d).states := single_mem_states
  have hpos : ∀ j, ∃ lj, 0 < (R j).stateRep σ lj := by
    intro j
    by_contra h
    push Not at h
    have h1 := (R j).sum_stateRep σ
    have h2 : σ.trace.re = 1 := by simp [hσdef]
    have h3 := Finset.sum_nonpos (s := Finset.univ) (fun l _ => h l)
    linarith
  choose g hg using hpos
  refine ⟨fun ρ hρ l => ?_, fun E hE l => ?_, fun Φ hΦ l' l => ?_⟩
  · let G : Fin n → Matrix (ZMod d) (ZMod d) ℂ := Function.update (fun _ => σ) i ρ
    have hG : ∀ j, G j ∈ (quditStabilizer d).states := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa [G] using hρ
      · simpa [G, hj] using hσ
    have hP := hR.state _ (prep_piTensor_mem n G hG) (Function.update g i l)
    change 0 ≤ (piTensor (fun j => (R j).D (Function.update g i l j)) * piTensor G).trace.re at hP
    rw [trace_piTensor_mul_piTensor, re_prod_of_im_eq_zero _ (fun j =>
      trace_mul_im_eq_zero ((R j).D_isHermitian _) (states_isHermitian (hG j))),
      Fintype.prod_eq_mul_prod_compl i] at hP
    have hprod : 0 < ∏ j ∈ ({i}ᶜ : Finset (Fin n)),
        ((R j).D (Function.update g i l j) * G j).trace.re := by
      refine Finset.prod_pos fun j hj => ?_
      have hj : j ≠ i := by simpa using hj
      simpa [G, Function.update_of_ne hj, Frame.stateRep] using hg j
    have hi : ((R i).D (Function.update g i l i) * G i).trace.re = (R i).stateRep ρ l := by
      simp [G, Frame.stateRep]
    rw [hi] at hP
    exact nonneg_of_mul_nonneg_left hP hprod
  · let G : Fin n → Matrix (ZMod d) (ZMod d) ℂ := Function.update (fun _ => 1) i E
    have hG : ∀ j, G j ∈ (quditStabilizer d).effects := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa [G] using hE
      · simpa [G, hj] using one_mem_effects_stabilizerSubtheory
    have hP := hR.effect _ (meas_piTensor_mem n G hG) (Function.update g i l)
    change 0 ≤ (piTensor (fun j => (R j).F (Function.update g i l j)) * piTensor G).trace.re at hP
    rw [trace_piTensor_mul_piTensor, prod_eq_of_ne_one _ i] at hP
    · simpa [G, Frame.effectRep] using hP
    · intro j hj
      simp [G, Function.update_of_ne hj, (R j).trace_F]
  · let G : Fin n → Proc (Sys.space (ZMod d)) .S .S := Function.update (fun _ => LinearMap.id) i Φ
    have hG : ∀ j, G j ∈ (quditStabilizer d).transformations := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa [G] using hΦ
      · simp only [G, Function.update_of_ne hj]
        exact IsStabilizerProc.id .S
    obtain ⟨h, hh, hN⟩ := exists_piTensor_trans n G hG
    have hP := hR.trans _ hh (Function.update g i l') (Function.update g i l)
    change 0 ≤ (piTensor (fun j => (R j).D (Function.update g i l' j)) *
      h (piTensor fun j => (R j).F (Function.update g i l j))).trace.re at hP
    rw [hN, trace_piTensor_mul_piTensor, prod_eq_of_ne_one _ i] at hP
    · simpa [G, Frame.transRep] using hP
    · intro j hj
      simp [G, Function.update_of_ne hj, (R j).trace_D_mul_F]

end Reduction

end MP

/-! ### The main theorem, for frame representations -/

section FrameLevel

variable {Λ : Fin n → Type*} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)]

/-- The key step of the multi-particle argument: the single-qudit stabilizer subtheory embeds
into the `n`-qudit one (acting on qudit `i`, with stabilizer states, identity transformations
and unit effects on the other qudits), and the product frame restricts along this embedding to
`R i`. Hence if the product frame represents the `n`-qudit stabilizer subtheory nonnegatively,
then every `R i` represents the single-qudit stabilizer subtheory nonnegatively. -/
theorem isNonneg_of_pi_isNonneg (R : ∀ i, FrameRep (ZMod d) (Λ i))
    (hR : (Frame.pi fun i => (R i).toFrame).IsNonneg (multiStabilizer d n)) (i : Fin n) :
    (R i).IsNonneg (quditStabilizer d) :=
  MP.isNonneg_of_pi R hR i

/-- **Theorem 1(a), multi-particle, uniqueness.** In odd dimension, any nonnegative
representation of the `n`-qudit stabilizer subtheory by a product frame is Gross's
representation: the frame of every qudit consists of Gross's phase point operators. -/
theorem multi_eq_gross_of_isNonneg (hd : Odd d) (R : ∀ i, FrameRep (ZMod d) (Λ i))
    (hR : (Frame.pi fun i => (R i).toFrame).IsNonneg (multiStabilizer d n)) (i : Fin n) :
    ∃ e : Λ i ≃ PhaseSpace d, ∀ l, (R i).F l = phasePoint (e l) :=
  eq_gross_of_isNonneg hd (R i) (isNonneg_of_pi_isNonneg R hR i)

/-- **Theorem 1(b), multi-particle.** In even dimension, there is no nonnegative representation
of the `n`-qudit stabilizer subtheory by a product frame, for any `n ≥ 1`. -/
theorem multi_not_isNonneg_of_even (hd : Even d) (hn : 0 < n)
    (R : ∀ i, FrameRep (ZMod d) (Λ i)) :
    ¬ (Frame.pi fun i => (R i).toFrame).IsNonneg (multiStabilizer d n) :=
  fun hR => not_isNonneg_of_even hd (R ⟨0, hn⟩) (isNonneg_of_pi_isNonneg R hR ⟨0, hn⟩)

end FrameLevel

namespace MP

set_option linter.unusedSectionVars false

section PiNonneg
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

theorem pi_F_zero {R : FrameRep (ZMod d) Λ} (l : Fin 0 → Λ) :
    (Frame.pi fun _ : Fin 0 => R.toFrame).F l = 1 :=
  piTensor_fin_zero _

theorem pi_D_zero {R : FrameRep (ZMod d) Λ} (l : Fin 0 → Λ) :
    (Frame.pi fun _ : Fin 0 => R.toFrame).D l = 1 :=
  piTensor_fin_zero _

theorem trace_one_reg_zero : (1 : Matrix (Reg d 0) (Reg d 0) ℂ).trace = 1 := by
  simp

theorem pi_isNonneg {ξ : RegisterModel (multiStabilizerTheory d) Λ}
    (hξ : ξ.IsNonneg) {R : FrameRep (ZMod d) Λ} (hR : ξ.IsFrameRep R) (n : ℕ) :
    (Frame.pi fun _ : Fin n => R.toFrame).IsNonneg (multiStabilizer d n) := by
  have eF : ∀ l0, (Frame.pi fun _ : Fin (multiStabilizerTheory d).I => R.toFrame).F l0 = 1 :=
    fun l0 => piTensor_fin_zero _
  have eD : ∀ l0, (Frame.pi fun _ : Fin (multiStabilizerTheory d).I => R.toFrame).D l0 = 1 :=
    fun l0 => piTensor_fin_zero _
  have etr : (1 : Matrix (Fin (multiStabilizerTheory d).I → ZMod d)
      (Fin (multiStabilizerTheory d).I → ZMod d) ℂ).trace = 1 := trace_one_reg_zero
  let l0 : Fin (multiStabilizerTheory d).I → Λ := fun i => absurd i.2 (Nat.not_lt_zero _)
  refine ⟨fun ρ hρ l => ?_, fun E hE l => ?_, fun Φ hΦ l' l => ?_⟩
  · have h := hR hρ l l0
    rw [prep_apply, eF, etr, one_smul] at h
    rw [Frame.stateRep, ← h]
    exact hξ hρ _ _
  · have h := hR hE l0 l
    rw [meas_apply, eD, Matrix.one_mul, trace_smul, etr, smul_eq_mul,
      mul_one, trace_mul_comm] at h
    rw [Frame.effectRep, ← h]
    exact hξ hE _ _
  · rw [Frame.transRep, ← hR hΦ l' l]
    exact hξ hΦ _ _

end PiNonneg

end MP

/-! ### The main theorem, for diagram-preserving quasiprobability representations -/

section Abstract

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- If a nonnegative register model of the multi-qudit stabilizer subtheory is the frame
representation given by `R`, then the product frame is nonnegative on the states, effects and
transformations of every register. -/
theorem RegisterModel.pi_isNonneg_of_isNonneg {ξ : RegisterModel (multiStabilizerTheory d) Λ}
    (hξ : ξ.IsNonneg) {R : FrameRep (ZMod d) Λ} (hR : ξ.IsFrameRep R) (n : ℕ) :
    (Frame.pi fun _ : Fin n => R.toFrame).IsNonneg (multiStabilizer d n) :=
  MP.pi_isNonneg hξ hR n

/-- **Theorem 1(a), multi-particle, uniqueness.** In odd dimension, every nonnegative and
diagram-preserving quasiprobability representation of the multi-qudit stabilizer subtheory is
Gross's representation: it is the frame representation whose frame, for every register, is the
tensor product of Gross's phase point operators (up to a relabelling `e` of the single-qudit
sample space by phase space points). -/
theorem RegisterModel.eq_gross_of_isNonneg (hd : Odd d)
    (ξ : RegisterModel (multiStabilizerTheory d) Λ) (hξ : ξ.IsNonneg) :
    ∃ R : FrameRep (ZMod d) Λ, ξ.IsFrameRep R ∧
      ∃ e : Λ ≃ PhaseSpace d, ∀ l, R.F l = phasePoint (e l) := by
  obtain ⟨R, hR, -⟩ := ξ.existsUnique_frameRep multiStabilizerTheory_isGPT
    multiStabilizerTheory_isMonoidal multiStabilizerTheory_isFullDimensional
  exact ⟨R, hR, multi_eq_gross_of_isNonneg hd (fun _ : Fin 1 => R) (RegisterModel.pi_isNonneg_of_isNonneg hξ hR 1) 0⟩

/-- **Theorem 1(b), multi-particle.** In even dimension, there is no nonnegative and
diagram-preserving quasiprobability representation of the multi-qudit stabilizer subtheory. -/
theorem RegisterModel.not_isNonneg_of_even (hd : Even d)
    (ξ : RegisterModel (multiStabilizerTheory d) Λ) : ¬ ξ.IsNonneg := by
  intro hξ
  obtain ⟨R, hR, -⟩ := ξ.existsUnique_frameRep multiStabilizerTheory_isGPT
    multiStabilizerTheory_isMonoidal multiStabilizerTheory_isFullDimensional
  exact multi_not_isNonneg_of_even hd Nat.one_pos (fun _ : Fin 1 => R)
    (RegisterModel.pi_isNonneg_of_isNonneg hξ hR 1)

end Abstract

end MultiQudit

end Stab
