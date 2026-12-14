import Stab.Gross
import Stab.QuasiModel
import Stab.OutcomeDeterminism
import Stab.ValueAssignment

/-!
# The main theorem (single-particle case)

This file states Theorem 1 of the paper for the stabilizer subtheory of a single qudit of
dimension `d`, and the intermediate steps of its proof in Appendix C.

In terms of frame representations (the form in which Appendix C proves it):

* `Stab.eq_gross_of_isNonneg`: Theorem 1(a), uniqueness. In odd dimension, the only nonnegative
  frame representation of the stabilizer subtheory is Gross's representation, up to relabelling
  the sample space. (That Gross's representation *is* nonnegative is in `Stab.Existence`.)
* `Stab.not_isNonneg_of_even`: Theorem 1(b). In even dimension there is none.

In terms of diagram-preserving quasiprobability representations (`Stab.QuasiModel`), obtained
from the above via the structure theorem `Stab.QuasiModel.existsUnique_frameRep`:

* `Stab.QuasiModel.eq_gross_of_isNonneg`: Theorem 1(a), uniqueness.
* `Stab.QuasiModel.not_isNonneg_of_even`: Theorem 1(b).

The multi-particle case is in `Stab.MultiParticle`.
-/

open Matrix

namespace Stab

variable {d : ℕ} [NeZero d]

namespace MainHelpers

theorem trace_mul_ofReal_re {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  rw [← Complex.conj_eq_iff_re]
  change star ((A * B).trace) = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

theorem star_trace_mul {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (M : Matrix n n ℂ) : star ((A * M).trace) = (A * Mᴴ).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, Matrix.trace_mul_comm]

theorem conjTranspose_conj_eq {n : Type*} [Fintype n] [DecidableEq n] {U A B : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {c : ℂ} (hc : c ≠ 0) (h : U * A * Uᴴ = c • B) :
    Uᴴ * B * U = c⁻¹ • A := by
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have : Uᴴ * (U * A * Uᴴ) * U = A := by
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [h, Matrix.mul_smul, Matrix.smul_mul] at this
  rw [← this, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem trace_conj_mul {n : Type*} [Fintype n] (U F Y : Matrix n n ℂ) :
    (U * F * Uᴴ * Y).trace = (F * (Uᴴ * Y * U)).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem IsEigenProj.pow_eq_one {n : Type*} [Fintype n] [DecidableEq n] {M P : Matrix n n ℂ}
    {c : ℂ} (hP : IsEigenProj M c P) (hP0 : P ≠ 0) {k : ℕ} (hk : M ^ k = 1) : c ^ k = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, P *ᵥ ψ ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (Matrix.toLin'.injective (LinearMap.ext fun ψ => by simpa using h ψ))
  set φ := P *ᵥ ψ with hφdef
  have hφ : M *ᵥ φ = c • φ :=
    (hP.mulVec_eq_iff φ).mp (by rw [hφdef, Matrix.mulVec_mulVec, hP.mul_self])
  have hpow : ∀ j : ℕ, (M ^ j) *ᵥ φ = c ^ j • φ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have h := hpow k
  rw [hk, Matrix.one_mulVec] at h
  by_contra hne
  apply hψ
  have h2 : (1 - c ^ k) • φ = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

theorem exists_ω_eq_of_pow_eq_one {c : ℂ} (hc : c ^ d = 1) : ∃ x : ZMod d, ω x = c := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [NeZero.ne d] at hc
  have hu : Units.mk0 c hc0 ∈ rootsOfUnity d ℂ := by
    rw [mem_rootsOfUnity']
    simpa using hc
  obtain ⟨i, -, hi⟩ := (Complex.mem_rootsOfUnity d _).mp hu
  refine ⟨((i : ℤ) : ZMod d), ?_⟩
  rw [ω_intCast]
  rw [Units.val_mk0] at hi
  rw [← hi]
  congr 1
  push_cast
  ring

theorem ω_ne_zero (x : ZMod d) : ω x ≠ 0 := by
  intro h
  have := norm_ω x
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem hadamard_conj_W (p q : ZMod d) :
    hadamard d * W (p, q) * (hadamard d)ᴴ = ω (p * q) • W (q, -p) := by
  have := congrArg Matrix.conjTranspose (hadamard_conj_W_conjTranspose p q)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, star_ω, neg_neg, Matrix.mul_assoc] at this
  simpa only [Matrix.mul_assoc] using this

theorem X_conjTranspose_eq : (X d)ᴴ = W ((0, -1) : PhaseSpace d) := by
  rw [← W_zero_one, W_conjTranspose]
  simp

theorem W_zero_neg_one_pow : W ((0, -1) : PhaseSpace d) ^ d = 1 := by
  rw [← X_conjTranspose_eq, ← Matrix.conjTranspose_pow, X_pow_d, Matrix.conjTranspose_one]

theorem W_one_zero_pow : W ((1, 0) : PhaseSpace d) ^ d = 1 := by
  rw [W_one_zero, Z_pow_d]


/-- A chosen spectral projector. -/
noncomputable def eigP (M : QuditOp d) (c : ℂ) : QuditOp d :=
  (existsUnique_isEigenProj M c).exists.choose

theorem isEigenProj_eigP (M : QuditOp d) (c : ℂ) : IsEigenProj M c (eigP M c) :=
  (existsUnique_isEigenProj M c).exists.choose_spec

theorem eq_eigP {M : QuditOp d} {c : ℂ} {P : QuditOp d} (hP : IsEigenProj M c P) :
    P = eigP M c :=
  (existsUnique_isEigenProj M c).unique hP (isEigenProj_eigP M c)

/-- The spectrum of a Weyl operator, as the set of roots of its characteristic polynomial. -/
noncomputable abbrev spec (a : PhaseSpace d) : Finset ℂ := (W a).charpoly.roots.toFinset

theorem isClifford_conjTranspose {U : QuditOp d} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    (h : ∀ b, ∃ a, ∃ c : ℂ, c ≠ 0 ∧ U * W a * Uᴴ = c • W b) :
    IsClifford (W : PhaseSpace d → QuditOp d) Uᴴ := by
  refine ⟨Unitary.star_mem hU, fun b => ?_⟩
  obtain ⟨a, c, hc, h⟩ := h b
  refine ⟨a, c⁻¹, ?_⟩
  rw [Matrix.conjTranspose_conjTranspose]
  exact conjTranspose_conj_eq hU hc h

theorem isClifford_W_conjTranspose (a : PhaseSpace d) :
    IsClifford (W : PhaseSpace d → QuditOp d) (W a)ᴴ := by
  obtain ⟨p, q⟩ := a
  refine isClifford_conjTranspose (W_mem_unitaryGroup _) fun b => ?_
  obtain ⟨p', q'⟩ := b
  exact ⟨(p', q'), _, ω_ne_zero (d := d) _, W_conj_W p q p' q'⟩

theorem isClifford_hadamard_conjTranspose :
    IsClifford (W : PhaseSpace d → QuditOp d) (hadamard d)ᴴ := by
  refine isClifford_conjTranspose hadamard_mem_unitaryGroup fun b =>
    ⟨(-b.2, b.1), ω (-b.2 * b.1), ω_ne_zero (d := d) _, ?_⟩
  rw [hadamard_conj_W, neg_neg]

/-- `W_a† W_b W_a = ω ^ (-[a, b]) W_b`. -/
theorem W_conjTranspose_conj_W (p q p' q' : ZMod d) :
    (W (p, q))ᴴ * W (p', q') * W (p, q) = ω (-(p * q' - q * p')) • W (p', q') := by
  rw [conjTranspose_conj_eq (W_mem_unitaryGroup _) (ω_ne_zero _) (W_conj_W p q p' q'),
    AddChar.map_neg_eq_inv]

theorem commute_conjTranspose_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U M : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (h : Commute U M) : Commute Uᴴ M := by
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  show Uᴴ * M = M * Uᴴ
  calc Uᴴ * M = Uᴴ * M * (U * Uᴴ) := by rw [h2, Matrix.mul_one]
    _ = Uᴴ * (M * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (U * M) * Uᴴ := by rw [h.eq]
    _ = M * Uᴴ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem eigenProj_mul_self_mulVec {n : Type*} [Fintype n] {M P : Matrix n n ℂ} {c : ℂ}
    (hP : IsEigenProj M c P) (ψ : n → ℂ) : P *ᵥ (P *ᵥ ψ) = P *ᵥ ψ := by
  rw [Matrix.mulVec_mulVec, hP.mul_self]

/-- `P N P = N P` if `N` commutes with `M` and `P` is a spectral projector of `M`. -/
theorem eigenProj_mul_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M P N : Matrix n n ℂ} {c : ℂ} (hP : IsEigenProj M c P) (hN : Commute N M) :
    P * N * P = N * P := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun ψ => ?_
  simp only [Matrix.toLin'_apply]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  apply (hP.mulVec_eq_iff _).mpr
  have hφ : M *ᵥ (P *ᵥ ψ) = c • (P *ᵥ ψ) := (hP.mulVec_eq_iff _).mp (eigenProj_mul_self_mulVec hP ψ)
  rw [Matrix.mulVec_mulVec, ← hN.eq, ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul]

/-- A matrix `N` such that `N` and `N†` commute with `M` commutes with the spectral projectors
of `M`. -/
theorem eigenProj_commute {n : Type*} [Fintype n] [DecidableEq n]
    {M P N : Matrix n n ℂ} {c : ℂ} (hP : IsEigenProj M c P) (hN : Commute N M)
    (hN' : Commute Nᴴ M) : Commute N P := by
  have h1 := eigenProj_mul_mul_self hP hN
  have h2 := congrArg Matrix.conjTranspose (eigenProj_mul_mul_self hP hN')
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.isHermitian.eq,
    ← Matrix.mul_assoc] at h2
  show N * P = P * N
  rw [← h1, h2]

end MainHelpers

open MainHelpers

section FrameLevel

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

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

/-! ### Auxiliary lemmas -/

omit [Fintype Λ] in
theorem FrameRep.trace_F_mul_eq (R : FrameRep (ZMod d) Λ) {P : QuditOp d} (hP : P.IsHermitian)
    (l : Λ) : (R.F l * P).trace = (R.effectRep P l : ℂ) :=
  (trace_mul_ofReal_re (R.F_isHermitian l) hP).symm

theorem FrameRep.exists_outcome (R : FrameRep (ZMod d) Λ) (hR : R.IsNonneg (quditStabilizer d))
    (a : PhaseSpace d) (l : Λ) :
    ∃ c ∈ spec a, R.effectRep (eigP (W a) c) l = 1 ∧
      ∀ c' ∈ spec a, c' ≠ c → R.effectRep (eigP (W a) c') l = 0 := by
  have h01 : ∀ c, R.effectRep (eigP (W a) c) l = 0 ∨ R.effectRep (eigP (W a) c) l = 1 :=
    fun c => R.effectRep_eigenProj_eq_zero_or_one hR (isEigenProj_eigP _ _) l
  have hsum : ∑ c ∈ spec a, R.effectRep (eigP (W a) c) l = 1 := by
    have := sum_eigenProj_eq_one (W_mem_unitaryGroup a) (fun c => isEigenProj_eigP (W a) c)
    simp only [Frame.effectRep]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, this, Matrix.mul_one, R.trace_F]
    simp
  have hnn : ∀ c, 0 ≤ R.effectRep (eigP (W a) c) l := fun c => by
    rcases h01 c with h | h <;> simp [h]
  obtain ⟨c, hc, hc1⟩ : ∃ c ∈ spec a, R.effectRep (eigP (W a) c) l = 1 := by
    by_contra h
    push Not at h
    have : ∑ c ∈ spec a, R.effectRep (eigP (W a) c) l = 0 :=
      Finset.sum_eq_zero fun c hc => (h01 c).resolve_right (h c hc)
    linarith
  refine ⟨c, hc, hc1, fun c' hc' hne => (h01 c').resolve_right fun h1 => ?_⟩
  have : ∑ x ∈ {c, c'}, R.effectRep (eigP (W a) x) l ≤
      ∑ x ∈ spec a, R.effectRep (eigP (W a) x) l :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption) (fun x _ _ => hnn x)
  rw [Finset.sum_pair (Ne.symm hne), hc1, h1, hsum] at this
  norm_num at this

theorem FrameRep.weylValue_spec (R : FrameRep (ZMod d) Λ) (hR : R.IsNonneg (quditStabilizer d))
    (a : PhaseSpace d) (l : Λ) :
    R.weylValue a l ∈ spec a ∧ R.effectRep (eigP (W a) (R.weylValue a l)) l = 1 ∧
      ∀ c' ∈ spec a, c' ≠ R.weylValue a l → R.effectRep (eigP (W a) c') l = 0 := by
  obtain ⟨c, hc, hc1, h0⟩ := R.exists_outcome hR a l
  suffices h : R.weylValue a l = c by rw [h]; exact ⟨hc, hc1, h0⟩
  unfold FrameRep.weylValue
  conv_lhs => rw [← sum_smul_eigenProj_eq (W_mem_unitaryGroup a)
    (fun c => isEigenProj_eigP (W a) c)]
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single c]
  · rw [Matrix.mul_smul, Matrix.trace_smul, R.trace_F_mul_eq (isEigenProj_eigP _ _).isHermitian,
      hc1]
    simp
  · intro c' hc' hne
    rw [Matrix.mul_smul, Matrix.trace_smul, R.trace_F_mul_eq (isEigenProj_eigP _ _).isHermitian,
      h0 c' hc' hne]
    simp
  · intro h; exact absurd hc h

theorem FrameRep.weylValue_pow_eq_one (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a : PhaseSpace d} {k : ℕ} (hk : W a ^ k = 1) (l : Λ) :
    R.weylValue a l ^ k = 1 := by
  refine IsEigenProj.pow_eq_one (isEigenProj_eigP _ _) ?_ hk
  intro h
  have := (R.weylValue_spec hR a l).2.1
  rw [h] at this
  simp [Frame.effectRep] at this

theorem FrameRep.exists_conj_F (R : FrameRep (ZMod d) Λ) (hR : R.IsNonneg (quditStabilizer d))
    {U : QuditOp d} (hU : IsClifford (W : PhaseSpace d → QuditOp d) U)
    (hU' : IsClifford (W : PhaseSpace d → QuditOp d) Uᴴ) (l : Λ) :
    ∃ l', U * R.F l * Uᴴ = R.F l' := by
  obtain ⟨σ, hσ⟩ := R.superop_F_eq_F_perm hU.1 (hR.trans _ hU.mem_transformations)
    (hR.trans _ hU'.mem_transformations)
  exact ⟨σ l, hσ l⟩

omit [Fintype Λ] in
theorem FrameRep.effectRep_sum (R : FrameRep (ZMod d) Λ) {ι : Type*} (s : Finset ι)
    (f : ι → QuditOp d) (l : Λ) :
    R.effectRep (∑ i ∈ s, f i) l = ∑ i ∈ s, R.effectRep (f i) l := by
  simp only [Frame.effectRep, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- The Born rule for a measurement effect `E` on a state `ρ`, with the identity
transformation: `∑ λ, ξ_E(λ) μ_ρ(λ) = tr (E ρ)`. -/
theorem FrameRep.sum_effectRep_mul_stateRep (R : FrameRep (ZMod d) Λ) {E ρ : QuditOp d}
    (hE : E.IsHermitian) (hρ : ρ.IsHermitian) :
    ∑ l, R.effectRep E l * R.stateRep ρ l = (E * ρ).trace.re := by
  have h := R.born_rule (Φ := LinearMap.id) hρ hE (fun M hM => hM)
  rw [LinearMap.id_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun l' _ => ?_
  have : ∀ l, R.transRep LinearMap.id l' l = if l = l' then 1 else 0 := by
    intro l
    simp only [Frame.transRep, LinearMap.id_apply, R.trace_D_mul_F]
    split_ifs <;> simp
  simp [this]

/-- Certainty on the support of a state: if `μ_ρ ≥ 0`, the spectral projector `P` of a Weyl
operator fixes `ρ` (`P ρ = ρ`, i.e. the outcome of `P` is certain on `ρ`), and the ontic state
`λ` is in the support of `μ_ρ`, then `ξ_P(λ) = 1`. -/
theorem FrameRep.effectRep_eq_one_of_mul_eq (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {x : PhaseSpace d} {e : ℂ} {P ρ : QuditOp d}
    (hP : IsEigenProj (W x) e P) (hρ : ρ.IsHermitian) (hρ0 : ∀ l, 0 ≤ R.stateRep ρ l)
    (hPρ : P * ρ = ρ) {l : Λ} (hl : 0 < R.stateRep ρ l) : R.effectRep P l = 1 := by
  have h := R.sum_effectRep_mul_stateRep hP.isHermitian hρ
  rw [hPρ, ← R.sum_stateRep ρ] at h
  have h0 : ∑ l, (1 - R.effectRep P l) * R.stateRep ρ l = 0 := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h, sub_self]
  have hnn : ∀ l ∈ Finset.univ, 0 ≤ (1 - R.effectRep P l) * R.stateRep ρ l := fun l _ =>
    mul_nonneg (sub_nonneg.2 (OutcomeDet.effectRep_le_one R hR hP l)) (hρ0 l)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 l (Finset.mem_univ _)
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

/-- A spectral projector of `M` for the eigenvalue `e` fixes every `ρ` with `M ρ = e ρ`. -/
theorem IsEigenProj.mul_eq_of_mul_eq_smul {M P ρ : QuditOp d} {e : ℂ}
    (hP : IsEigenProj M e P) (h : M * ρ = e • ρ) : P * ρ = ρ := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun ψ => ?_
  simp only [Matrix.toLin'_apply]
  rw [← Matrix.mulVec_mulVec]
  apply (hP.mulVec_eq_iff _).mpr
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec]

/-- If the state `ρ` (with `μ_ρ ≥ 0`) is an eigenstate of `W x` with eigenvalue `e`, then
every ontic state in the support of `μ_ρ` assigns the value `e` to `W x`. -/
theorem FrameRep.weylValue_eq_of_mul_eq_smul (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {x : PhaseSpace d} {e : ℂ} {ρ : QuditOp d}
    (hρ : ρ.IsHermitian) (hρ0 : ∀ l, 0 ≤ R.stateRep ρ l) (h : W x * ρ = e • ρ) {l : Λ}
    (hl : 0 < R.stateRep ρ l) : R.weylValue x l = e :=
  (R.existsUnique_outcome hR x l).unique
    (fun _ hP => by rw [eq_eigP hP]; exact (R.weylValue_spec hR x l).2.1)
    (fun _ hP => R.effectRep_eq_one_of_mul_eq hR hP hρ hρ0 (hP.mul_eq_of_mul_eq_smul h) hl)

/-- The value of the product of two commuting Weyl operators is the product of their values
(the core of Eq. (C19)). The argument uses only joint eigenstates, which are states of the
subtheory: some joint eigenstate `ρ` of `W a` and `W b` (eigenvalues `c`, `c'`) has `λ` in the
support of `μ_ρ` (as the joint eigenbasis sums to `1` and `tr D_λ > 0`). Since `ρ` is also an
eigenstate of `W (a + b) ∝ W a W b`, the ontic state `λ` assigns to `W a`, `W b` and
`W (a + b)` the corresponding eigenvalues on `ρ` (certainty on the support of a state). -/
theorem FrameRep.trace_F_mul_W_mul_W (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {a b : PhaseSpace d} (hab : Commute (W a) (W b))
    (l : Λ) : (R.F l * (W a * W b)).trace = R.weylValue a l * R.weylValue b l := by
  obtain ⟨s, hs, hsum⟩ := exists_joint_eigenbasis hab
  have hpos := OutcomeDet.trace_D_pos R hR l
  have hsum' : ∑ ρ ∈ s, R.stateRep ρ l = (R.D l).trace.re := by
    rw [← OutcomeDet.stateRep_sum R s (fun ρ => ρ), hsum]
    simp [Frame.stateRep]
  obtain ⟨ρ, hρs, hl⟩ : ∃ ρ ∈ s, 0 < R.stateRep ρ l := by
    by_contra h
    push Not at h
    rw [← hsum'] at hpos
    exact absurd (Finset.sum_nonpos h) (not_le.2 hpos)
  obtain ⟨hpure, ⟨c, hc⟩, ⟨c', hc'⟩⟩ := hs ρ hρs
  have hρ0 : ∀ l, 0 ≤ R.stateRep ρ l := hR.state _ hpure.mem_states
  have hρh : ρ.IsHermitian := by
    obtain ⟨ψ, -, -, -, rfl, -⟩ := hpure
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  have ha := R.weylValue_eq_of_mul_eq_smul hR hρh hρ0 hc hl
  have hb := R.weylValue_eq_of_mul_eq_smul hR hρh hρ0 hc' hl
  obtain ⟨p, q⟩ := a
  obtain ⟨p', q'⟩ := b
  have hω := ω_ne_zero (d := d) (-(p' * q))
  have hab' : W (p + p', q + q') * ρ = ((ω (-(p' * q)))⁻¹ * c * c') • ρ := by
    have h1 : W (p, q) * W (p', q') * ρ = (c * c') • ρ := by
      rw [Matrix.mul_assoc, hc', Matrix.mul_smul, hc, smul_smul, mul_comm]
    rw [W_mul_W, Matrix.smul_mul] at h1
    rw [mul_assoc, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hω, one_smul]
  have he := R.weylValue_eq_of_mul_eq_smul hR hρh hρ0 hab' hl
  rw [W_mul_W, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  change ω (-(p' * q)) * R.weylValue (p + p', q + q') l = _
  rw [he, ha, hb]
  field_simp

omit [Fintype Λ] in
theorem FrameRep.labels_W_conj (R : FrameRep (ZMod d) Λ) {l l' : Λ} (a : PhaseSpace d)
    (h : W a * R.F l * (W a)ᴴ = R.F l') :
    (R.F l' * (X d)ᴴ).trace = ω a.1 * (R.F l * (X d)ᴴ).trace ∧
      (R.F l' * Z d).trace = ω a.2 * (R.F l * Z d).trace := by
  obtain ⟨p, q⟩ := a
  rw [← h, trace_conj_mul, trace_conj_mul, X_conjTranspose_eq, ← W_one_zero,
    W_conjTranspose_conj_W, W_conjTranspose_conj_W]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  constructor <;> congr 2 <;> ring


/-- Eq. (C7): `tr (F_λ W_a)` is the eigenvalue of `W_a` whose spectral projector has response
`1` on the ontic state `λ`. -/
theorem FrameRep.effectRep_eigenProj_weylValue (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) {P : QuditOp d}
    (hP : IsEigenProj (W a) (R.weylValue a l) P) : R.effectRep P l = 1 := by
  rw [eq_eigP hP]
  exact (R.weylValue_spec hR a l).2.1

/-- The values are eigenvalues of unitaries, hence of unit modulus. -/
theorem FrameRep.norm_weylValue (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) :
    ‖R.weylValue a l‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (R.weylValue_pow_eq_one hR (W_pow_two_mul_d a) l) ?_
  exact mul_ne_zero two_ne_zero (NeZero.ne d)

/-- In odd dimension the values are `d`-th roots of unity, i.e. `v_{p,q} ∈ ℤ_d`. -/
theorem FrameRep.weylValue_pow_of_odd (hd : Odd d) (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) (a : PhaseSpace d) (l : Λ) :
    R.weylValue a l ^ d = 1 := by
  exact R.weylValue_pow_eq_one hR (W_pow_d_of_odd hd a) l

/-- `e` is a *phase space labelling* of the ontic states of `R`: the ontic state labelled
`(p, q)` assigns outcome `p` to the measurement of `X†` and outcome `q` to the measurement
of `Z`. -/
def FrameRep.IsLabelling (R : FrameRep (ZMod d) Λ) (e : Λ ≃ PhaseSpace d) : Prop :=
  ∀ l, (R.F l * (X d)ᴴ).trace = ω (e l).1 ∧ (R.F l * Z d).trace = ω (e l).2

/-- The ontic states are in bijection with phase space: the outcomes of `X†` and of `Z` label
the ontic states uniquely. -/
theorem FrameRep.exists_isLabelling (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) : ∃ e : Λ ≃ PhaseSpace d, R.IsLabelling e := by
  have hX : ∀ l, ∃ x : ZMod d, ω x = (R.F l * (X d)ᴴ).trace := fun l =>
    exists_ω_eq_of_pow_eq_one (by
      rw [X_conjTranspose_eq]; exact R.weylValue_pow_eq_one hR W_zero_neg_one_pow l)
  have hZ : ∀ l, ∃ x : ZMod d, ω x = (R.F l * Z d).trace := fun l =>
    exists_ω_eq_of_pow_eq_one (by
      rw [← W_one_zero]; exact R.weylValue_pow_eq_one hR W_one_zero_pow l)
  choose fx hfx using hX
  choose fz hfz using hZ
  let L : Λ → PhaseSpace d := fun l => (fx l, fz l)
  have hcard : Fintype.card Λ = Fintype.card (PhaseSpace d) := by
    rw [R.card_eq, Fintype.card_prod, ZMod.card, sq]
  have hsurj : Function.Surjective L := by
    have hpos : 0 < Fintype.card Λ := by
      rw [hcard, Fintype.card_prod, ZMod.card]
      exact Nat.mul_pos (NeZero.pos d) (NeZero.pos d)
    obtain ⟨l0⟩ := Fintype.card_pos_iff.mp hpos
    intro b
    obtain ⟨l', hl'⟩ :=
      R.exists_conj_F hR (isClifford_W (b - L l0)) (isClifford_W_conjTranspose _) l0
    obtain ⟨h1, h2⟩ := R.labels_W_conj _ hl'
    refine ⟨l', Prod.ext (ω_injective ?_) (ω_injective ?_)⟩
    · change ω (fx l') = ω b.1
      rw [hfx, h1, ← hfx, ← AddChar.map_add_eq_mul]
      congr 1
      simp [L]
    · change ω (fz l') = ω b.2
      rw [hfz, h2, ← hfz, ← AddChar.map_add_eq_mul]
      congr 1
      simp [L]
  have hbij : Function.Bijective L :=
    (Fintype.bijective_iff_surjective_and_card L).mpr ⟨hsurj, hcard⟩
  exact ⟨Equiv.ofBijective L hbij, fun l => ⟨(hfx l).symm, (hfz l).symm⟩⟩

/-- **Translational covariance.** With respect to a phase space labelling, the Weyl
superoperator `𝒲_a` is represented by the translation `b ↦ b + a`. -/
theorem FrameRep.W_conj_F (R : FrameRep (ZMod d) Λ) (hR : R.IsNonneg (quditStabilizer d))
    {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e) (a b : PhaseSpace d) :
    W a * R.F (e.symm b) * (W a)ᴴ = R.F (e.symm (b + a)) := by
  obtain ⟨l', hl'⟩ :=
    R.exists_conj_F hR (isClifford_W a) (isClifford_W_conjTranspose a) (e.symm b)
  rw [hl']
  congr 1
  rw [Equiv.eq_symm_apply]
  obtain ⟨h1, h2⟩ := R.labels_W_conj a hl'
  obtain ⟨hx, hz⟩ := he l'
  obtain ⟨hx0, hz0⟩ := he (e.symm b)
  rw [Equiv.apply_symm_apply] at hx0 hz0
  rw [hx, hx0, ← AddChar.map_add_eq_mul] at h1
  rw [hz, hz0, ← AddChar.map_add_eq_mul] at h2
  exact Prod.ext ((ω_injective h1).trans (add_comm _ _)) ((ω_injective h2).trans (add_comm _ _))

/-- With respect to a phase space labelling, the Hadamard superoperator is represented by the
permutation `(p, q) ↦ (q, -p)`. In particular it fixes the ontic state `(0, 0)`. -/
theorem FrameRep.hadamard_conj_F (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e)
    (p q : ZMod d) :
    hadamard d * R.F (e.symm (p, q)) * (hadamard d)ᴴ = R.F (e.symm (q, -p)) := by
  obtain ⟨l', hl'⟩ := R.exists_conj_F hR isClifford_hadamard isClifford_hadamard_conjTranspose
    (e.symm (p, q))
  rw [hl']
  congr 1
  rw [Equiv.eq_symm_apply]
  have hZX : (hadamard d)ᴴ * (X d)ᴴ * hadamard d = Z d := by
    have h0 : hadamard d * Z d * (hadamard d)ᴴ = (1 : ℂ) • (X d)ᴴ := by
      rw [one_smul]; exact hadamard_conj_Z
    have := conjTranspose_conj_eq hadamard_mem_unitaryGroup one_ne_zero h0
    rwa [inv_one, one_smul] at this
  have hXZ : (hadamard d)ᴴ * Z d * hadamard d = X d := by
    have h0 : hadamard d * X d * (hadamard d)ᴴ = (1 : ℂ) • Z d := by
      rw [one_smul]; exact hadamard_conj_X
    have := conjTranspose_conj_eq hadamard_mem_unitaryGroup one_ne_zero h0
    rwa [inv_one, one_smul] at this
  obtain ⟨hx, hz⟩ := he l'
  obtain ⟨hx0, hz0⟩ := he (e.symm (p, q))
  rw [Equiv.apply_symm_apply] at hx0 hz0
  have h1 : (R.F l' * (X d)ᴴ).trace = (R.F (e.symm (p, q)) * Z d).trace := by
    rw [← hl', trace_conj_mul, hZX]
  have h2 : (R.F l' * Z d).trace = star (R.F (e.symm (p, q)) * (X d)ᴴ).trace := by
    rw [← hl', trace_conj_mul, hXZ, star_trace_mul (R.F_isHermitian _),
      Matrix.conjTranspose_conjTranspose]
  rw [hx, hz0] at h1
  rw [hz, hx0, star_ω] at h2
  exact Prod.ext (ω_injective h1) (ω_injective h2)

omit [Fintype Λ] in
/-- Eq. (C9): `F_{0,0} = (1/d) ∑ ω ^ v_{p,q} W_{p,q}†`. (This is the expansion
`eq_sum_trace_mul_W` in the Weyl basis.) -/
theorem FrameRep.F_eq_sum_weylValue (R : FrameRep (ZMod d) Λ) (l : Λ) :
    R.F l = (d : ℂ)⁻¹ • ∑ a : PhaseSpace d, R.weylValue a l • (W a)ᴴ :=
  eq_sum_trace_mul_W (R.F l)

/-- The values assigned by the ontic state `(0, 0)` of a nonnegative representation satisfy
the constraints (C13), (C15) and (C19). -/
theorem FrameRep.isWeylValueAssignment (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e) :
    IsWeylValueAssignment fun a => R.weylValue a (e.symm 0) := by
  have hF := R.F_isHermitian (e.symm 0)
  refine ⟨fun a => R.norm_weylValue hR a _, fun p q => ?_, fun p q => ?_,
    fun p q p' q' hc => ?_⟩
  · -- Hermiticity of `F_{0,0}`, Eq. (C13)
    simp only [FrameRep.weylValue]
    rw [star_trace_mul hF, W_conjTranspose, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h1 : ω (p * q) * ω (-(-p * -q)) = 1 := by
      rw [← AddChar.map_add_eq_mul]
      ring_nf
      exact AddChar.map_zero_eq_one _
    simp only [neg_neg]
    linear_combination (-(R.F (e.symm 0) * W (p, q)).trace) * h1
  · -- Hadamard invariance of `F_{0,0}`, Eq. (C15)
    have hH : hadamard d * R.F (e.symm 0) * (hadamard d)ᴴ = R.F (e.symm 0) := by
      have := R.hadamard_conj_F hR he 0 0
      rwa [neg_zero] at this
    have h1 : hadamard d * W (-q, p) * (hadamard d)ᴴ = ω (-q * p) • W (p, q) := by
      rw [hadamard_conj_W, neg_neg]
    have h2 := conjTranspose_conj_eq hadamard_mem_unitaryGroup (ω_ne_zero (d := d) _) h1
    simp only [FrameRep.weylValue]
    conv_lhs => rw [← hH, trace_conj_mul, h2]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← AddChar.map_neg_eq_inv, mul_comm]
    congr 2
    ring
  · -- Commuting Weyl operators, via their joint eigenstates, Eq. (C19)
    have hab : Commute (W (p, q)) (W (p', q')) := (W_commute_iff p q p' q').mpr hc
    have h1 := R.trace_F_mul_W_mul_W hR hab (e.symm 0)
    rw [W_mul_W, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h1
    have h2 : ω (p' * q) * ω (-(p' * q)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel]
      exact AddChar.map_zero_eq_one _
    simp only [FrameRep.weylValue] at h1 ⊢
    linear_combination (-(R.F (e.symm 0) * W (p + p', q + q')).trace) * h2 + ω (p' * q) * h1

/-- Odd `d`: the frame operator of the ontic state `(0, 0)` is Gross's phase point operator
`A_{0,0}`. -/
theorem FrameRep.F_zero_eq_phasePoint (hd : Odd d) (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e) :
    R.F (e.symm 0) = phasePoint 0 := by
  have hf := R.isWeylValueAssignment hR he
  rw [R.F_eq_sum_weylValue, phasePoint_zero]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨p, q⟩ := b
  rw [hf.eq_of_odd hd (fun a => R.weylValue_pow_of_odd hd hR a _) p q]

/-- Odd `d`: with respect to a phase space labelling the frame operators are exactly Gross's
phase point operators, by translational covariance of both. -/
theorem FrameRep.F_eq_phasePoint (hd : Odd d) (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) {e : Λ ≃ PhaseSpace d} (he : R.IsLabelling e)
    (l : Λ) : R.F l = phasePoint (e l) := by
  have h := R.W_conj_F hR he (e l) 0
  rw [zero_add, Equiv.symm_apply_apply, R.F_zero_eq_phasePoint hd hR he, W_conj_phasePoint hd,
    zero_add] at h
  exact h.symm

/-! ## The main theorem, for frame representations -/

/-- **Theorem 1(a), uniqueness.** In odd dimension, every nonnegative and diagram-preserving
quasiprobability representation of the stabilizer subtheory is Gross's representation: there is
a relabelling `e` of the sample space by phase space points under which the frame operators are
exactly Gross's phase point operators. (By `FrameRep.ext_F` the dual frame, and hence the whole
representation, is then determined.) -/
theorem eq_gross_of_isNonneg (hd : Odd d) (R : FrameRep (ZMod d) Λ)
    (hR : R.IsNonneg (quditStabilizer d)) :
    ∃ e : Λ ≃ PhaseSpace d, ∀ l, R.F l = phasePoint (e l) := by
  obtain ⟨e, he⟩ := R.exists_isLabelling hR
  exact ⟨e, R.F_eq_phasePoint hd hR he⟩

/-- **Theorem 1(b).** In even dimension, there is no nonnegative and diagram-preserving
quasiprobability representation of the stabilizer subtheory; i.e. the stabilizer subtheory is
contextual. -/
theorem not_isNonneg_of_even (hd : Even d) (R : FrameRep (ZMod d) Λ) :
    ¬ R.IsNonneg (quditStabilizer d) := by
  intro hR
  obtain ⟨e, he⟩ := R.exists_isLabelling hR
  exact (R.isWeylValueAssignment hR he).false_of_even hd

end FrameLevel

/-! ## The main theorem, for diagram-preserving quasiprobability representations

Combining the frame-level statements with the structure theorem gives Theorem 1 as stated in the
paper: about nonnegative, diagram-preserving quasiprobability representations of the stabilizer
subtheory, with no assumption on the sample space or on the form of the representation. -/

section Abstract

variable {Λ : Sys → Type*} [∀ s, Fintype (Λ s)] [∀ s, DecidableEq (Λ s)]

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
