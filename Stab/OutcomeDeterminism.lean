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

/-! ### Helpers

The proof avoids any analysis of degenerate Weyl operators. Its two ingredients are:

* every spectral projector `P` (of any rank) of a Weyl operator is a sum `∑ x, P |x⟩⟨x| P` of
  states of the subtheory, so `μ_P ≥ 0`; together with `∑_c P_c = 1` this gives
  `tr D_λ = ∑_c μ_{P_c}(λ) ≥ 0`, and `tr D_λ > 0` since otherwise `tr (D_λ W_a) = 0` for all
  `a`, i.e. `D_λ = 0`;
* `∑_λ ξ_P(λ) μ_P(λ) = tr P = ∑_λ μ_P(λ)` with `0 ≤ ξ_P ≤ 1`, so `ξ_P = 1` on the support of
  `μ_P`.
-/

namespace OutcomeDet

set_option linter.unusedSectionVars false

noncomputable def eP (M : QuditOp d) (c : ℂ) : QuditOp d :=
  (existsUnique_isEigenProj M c).exists.choose

theorem eP_spec (M : QuditOp d) (c : ℂ) : IsEigenProj M c (eP M c) :=
  (existsUnique_isEigenProj M c).exists.choose_spec

theorem eq_eP {M : QuditOp d} {c : ℂ} {P : QuditOp d} (hP : IsEigenProj M c P) :
    P = eP M c :=
  (existsUnique_isEigenProj M c).unique hP (eP_spec M c)

theorem im_trace_mul_eq_zero {A B : QuditOp d} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

theorem stateRep_sum (R : FrameRep (ZMod d) Λ) {ι : Type*} (s : Finset ι)
    (f : ι → QuditOp d) (l : Λ) :
    R.stateRep (∑ i ∈ s, f i) l = ∑ i ∈ s, R.stateRep (f i) l := by
  simp only [Frame.stateRep, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem effectRep_sum (R : FrameRep (ZMod d) Λ) {ι : Type*} (s : Finset ι)
    (f : ι → QuditOp d) (l : Λ) :
    R.effectRep (∑ i ∈ s, f i) l = ∑ i ∈ s, R.effectRep (f i) l := by
  simp only [Frame.effectRep, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem effectRep_one (R : FrameRep (ZMod d) Λ) (l : Λ) : R.effectRep 1 l = 1 := by
  simp [Frame.effectRep, R.trace_F l]

/-- `P ρ P` is a state for a Weyl eigenprojector `P` and a computational basis state. -/
theorem mem_states_lueders {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (x : ZMod d) :
    P * Matrix.single x x 1 * Pᴴ ∈ (quditStabilizer d).states := by
  have h := IsStabilizerProc.comp (IsStabilizerProc.measure (W := (W : PhaseSpace d → QuditOp d))
    hP) (IsStabilizerProc.prep (isPureStabilizerState_single x))
  have heq : (superop P ∘ₗ (prep (Matrix.single x x 1) :
      Proc (Sys.space (ZMod d)) Sys.I Sys.S)) =
      (prep (P * Matrix.single x x 1 * Pᴴ) : Proc (Sys.space (ZMod d)) Sys.I Sys.S) := by
    ext M : 1
    simp only [LinearMap.comp_apply, prep_apply, superop_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [heq] at h
  exact h

theorem stateRep_eigenProj_nonneg (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (l : Λ) : 0 ≤ R.stateRep P l := by
  have hsum : P = ∑ x : ZMod d, P * Matrix.single x x 1 * Pᴴ := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one, Matrix.mul_one,
      hP.isHermitian.eq, hP.mul_self]
  rw [hsum, stateRep_sum]
  exact Finset.sum_nonneg fun x _ => hR.state _ (mem_states_lueders hP x) l

theorem effectRep_eigenProj_nonneg (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (l : Λ) : 0 ≤ R.effectRep P l :=
  hR.effect _ hP.mem_effects l

/-- If `c` is not an eigenvalue, the eigenprojector vanishes. -/
theorem eq_zero_of_not_mem {M P : QuditOp d} {c : ℂ} (hP : IsEigenProj M c P)
    (hc : c ∉ M.charpoly.roots.toFinset) : P = 0 := by
  by_contra hne
  apply hc
  obtain ⟨j, hj⟩ : ∃ j, P *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext i j
    have := congrFun (h j) i
    simpa [Matrix.mulVec_single] using this
  have hψ : M *ᵥ (P *ᵥ Pi.single j 1) = c • (P *ᵥ Pi.single j 1) := by
    rw [← hP.mulVec_eq_iff, Matrix.mulVec_mulVec, hP.mul_self]
  have hev : Module.End.HasEigenvalue (Matrix.toLin' M) c :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (x := P *ᵥ Pi.single j 1) ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hψ, hj⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hev
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]
  exact hev


/-- The eigenvalues of `W a`. -/
noncomputable abbrev evs (a : PhaseSpace d) : Finset ℂ := (W a).charpoly.roots.toFinset

theorem sum_effectRep_eP (R : FrameRep (ZMod d) Λ) (a : PhaseSpace d) (l : Λ) :
    ∑ c ∈ evs a, R.effectRep (eP (W a) c) l = 1 := by
  rw [← effectRep_sum, sum_eigenProj_eq_one (W_mem_unitaryGroup a) (eP_spec (W a)),
    effectRep_one]

theorem sum_stateRep_eP (R : FrameRep (ZMod d) Λ) (a : PhaseSpace d) (l : Λ) :
    ∑ c ∈ evs a, R.stateRep (eP (W a) c) l = (R.D l).trace.re := by
  rw [← stateRep_sum, sum_eigenProj_eq_one (W_mem_unitaryGroup a) (eP_spec (W a))]
  simp [Frame.stateRep]

theorem effectRep_le_one (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (l : Λ) : R.effectRep P l ≤ 1 := by
  by_cases hc : c ∈ evs a
  · rw [eq_eP hP, ← sum_effectRep_eP R a l]
    exact Finset.single_le_sum (f := fun c => R.effectRep (eP (W a) c) l)
      (fun c _ => effectRep_eigenProj_nonneg R hR (eP_spec (W a) c) l) hc
  · rw [eq_zero_of_not_mem hP hc]
    simp [Frame.effectRep]

theorem born_self (R : FrameRep (ZMod d) Λ) {P : QuditOp d} (hPh : P.IsHermitian)
    (hPP : P * P = P) :
    ∑ l, R.effectRep P l * R.stateRep P l = ∑ l, R.stateRep P l := by
  have h := R.born_rule (Φ := LinearMap.id) hPh hPh (fun M hM => hM)
  rw [LinearMap.id_apply, hPP, ← R.sum_stateRep P] at h
  rw [h]
  refine Finset.sum_congr rfl fun l' _ => ?_
  have : ∀ l, R.transRep LinearMap.id l' l = if l = l' then 1 else 0 := by
    intro l
    simp only [Frame.transRep, LinearMap.id_apply, R.trace_D_mul_F]
    split_ifs <;> simp
  simp [this]

theorem effectRep_eq_one_of_stateRep_pos (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) {l : Λ} (hl : 0 < R.stateRep P l) : R.effectRep P l = 1 := by
  have h := born_self R hP.isHermitian hP.mul_self
  have h0 : ∑ l, (1 - R.effectRep P l) * R.stateRep P l = 0 := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h, sub_self]
  have hnn : ∀ l ∈ Finset.univ, 0 ≤ (1 - R.effectRep P l) * R.stateRep P l := fun l _ =>
    mul_nonneg (sub_nonneg.2 (effectRep_le_one R hR hP l)) (stateRep_eigenProj_nonneg R hR hP l)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 l (Finset.mem_univ _)
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

theorem trace_D_pos (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (l : Λ) : 0 < (R.D l).trace.re := by
  by_contra hneg
  push Not at hneg
  have hzero : ∀ a, ∀ c ∈ evs a, (R.D l * eP (W a) c).trace = 0 := by
    intro a c hc
    have hnn : ∀ c ∈ evs a, 0 ≤ R.stateRep (eP (W a) c) l := fun c _ =>
      stateRep_eigenProj_nonneg R hR (eP_spec (W a) c) l
    have hle : ∑ c ∈ evs a, R.stateRep (eP (W a) c) l ≤ 0 := by
      rw [sum_stateRep_eP]; exact hneg
    have hsum0 := le_antisymm hle (Finset.sum_nonneg hnn)
    have hre := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0 c hc
    apply Complex.ext
    · exact hre
    · exact im_trace_mul_eq_zero (R.D_isHermitian l) (eP_spec (W a) c).isHermitian
  have hW : ∀ a, (R.D l * W a).trace = 0 := by
    intro a
    conv_lhs => rw [← sum_smul_eigenProj_eq (W_mem_unitaryGroup a) (eP_spec (W a))]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, hzero a c hc, smul_zero]
  have hD : R.D l = 0 := by
    rw [eq_sum_trace_mul_W (R.D l)]
    simp [hW]
  have := R.trace_D_mul_F l l
  rw [hD] at this
  simp at this

/-- The core of Lemma 3: at every ontic state, exactly one eigenprojector of `W a` has
response `1`, the others have response `0` and are not supported at `l`. -/
theorem exists_outcome (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) :
    ∃ c₀ ∈ evs a, R.effectRep (eP (W a) c₀) l = 1 ∧
      ∀ c ∈ evs a, c ≠ c₀ → R.effectRep (eP (W a) c) l = 0 ∧ R.stateRep (eP (W a) c) l = 0 := by
  have hpos := trace_D_pos R hR l
  rw [← sum_stateRep_eP R a l] at hpos
  obtain ⟨c₀, hc₀, hμ⟩ : ∃ c₀ ∈ evs a, 0 < R.stateRep (eP (W a) c₀) l := by
    by_contra h
    push Not at h
    exact absurd (Finset.sum_nonpos h) (not_le.2 hpos)
  have h1 := effectRep_eq_one_of_stateRep_pos R hR (eP_spec (W a) c₀) hμ
  have hnn : ∀ c ∈ evs a, 0 ≤ R.effectRep (eP (W a) c) l := fun c _ =>
    effectRep_eigenProj_nonneg R hR (eP_spec (W a) c) l
  have hsum := sum_effectRep_eP R a l
  rw [← Finset.add_sum_erase _ _ hc₀, h1, add_eq_left] at hsum
  have hz : ∀ c ∈ evs a, c ≠ c₀ → R.effectRep (eP (W a) c) l = 0 := fun c hc hne =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun c hc => hnn c (Finset.mem_of_mem_erase hc))).1 hsum c
      (Finset.mem_erase.2 ⟨hne, hc⟩)
  refine ⟨c₀, hc₀, h1, fun c hc hne => ⟨hz c hc hne, ?_⟩⟩
  refine le_antisymm ?_ (stateRep_eigenProj_nonneg R hR (eP_spec (W a) c) l)
  by_contra hpos'
  push Not at hpos'
  have := effectRep_eq_one_of_stateRep_pos R hR (eP_spec (W a) c) hpos'
  rw [hz c hc hne] at this
  exact zero_ne_one this

end OutcomeDet

open OutcomeDet


/-- **Lemma 3** (outcome determinism), first part. In a nonnegative representation of the
stabilizer subtheory (i.e. in a noncontextual ontological model), the projectors of a
projective stabilizer measurement are represented by `{0, 1}`-valued response functions. -/
theorem FrameRep.effectRep_eigenProj_eq_zero_or_one (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (l : Λ) : R.effectRep P l = 0 ∨ R.effectRep P l = 1 := by
  by_cases hc : c ∈ evs a
  · obtain ⟨c₀, -, h1, hz⟩ := exists_outcome R hR a l
    rw [eq_eP hP]
    by_cases hcc : c = c₀
    · subst hcc; exact Or.inr h1
    · exact Or.inl (hz c hc hcc).1
  · left
    rw [eq_zero_of_not_mem hP hc]
    simp [Frame.effectRep]

/-- **Lemma 3** (outcome determinism), second part. Every ontic state `λ` assigns exactly one
outcome to the measurement of each Weyl operator `W a`: there is a unique eigenvalue `c` whose
spectral projector has response `1` at `λ`. -/
theorem FrameRep.existsUnique_outcome (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) :
    ∃! c : ℂ, ∀ P : QuditOp d, IsEigenProj (W a) c P → R.effectRep P l = 1 := by
  obtain ⟨c₀, -, h1, hz⟩ := exists_outcome R hR a l
  refine ⟨c₀, fun P hP => by rw [eq_eP hP]; exact h1, fun c hc => ?_⟩
  have h := hc _ (eP_spec (W a) c)
  by_contra hne
  by_cases hmem : c ∈ evs a
  · rw [(hz c hmem hne).1] at h
    exact zero_ne_one h
  · rw [eq_zero_of_not_mem (eP_spec (W a) c) hmem] at h
    simp [Frame.effectRep] at h

/-- **Lemma 3** (outcome determinism), last sentence. For a nondegenerate stabilizer
measurement, an ontic state `λ` is in the support of the representation of an eigenstate `P`
exactly when it assigns the corresponding outcome; hence every ontic state is in the support of
one and only one of the eigenstates. -/
theorem FrameRep.stateRep_eigenProj_pos_iff (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {c : ℂ} {P : QuditOp d}
    (hP : IsEigenProj (W a) c P) (hrank : P.trace = 1) (l : Λ) :
    0 < R.stateRep P l ↔ R.effectRep P l = 1 := by
  -- The rank-one hypothesis is not needed: the argument works for every spectral projector.
  clear hrank
  refine ⟨effectRep_eq_one_of_stateRep_pos R hR hP, fun h => ?_⟩
  have hmem : c ∈ evs a := by
    by_contra hmem
    rw [eq_zero_of_not_mem hP hmem] at h
    simp [Frame.effectRep] at h
  obtain ⟨c₀, hc₀, h1, hz⟩ := exists_outcome R hR a l
  rw [eq_eP hP] at h ⊢
  by_cases hcc : c = c₀
  · subst hcc
    have hpos := trace_D_pos R hR l
    rw [← sum_stateRep_eP R a l, ← Finset.add_sum_erase _ _ hmem,
      Finset.sum_eq_zero (fun c' hc' => (hz c' (Finset.mem_of_mem_erase hc')
        (Finset.ne_of_mem_erase hc')).2), add_zero] at hpos
    exact hpos
  · rw [(hz c hmem hcc).1] at h
    exact absurd h zero_ne_one

end OutcomeDeterminism

end Stab
