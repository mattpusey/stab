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

/-- If the frame of `R` is Gross's (up to the relabelling `e`), so is its dual:
`D_λ = A_{e λ} / d`. -/
theorem FrameRep.D_eq_of_F_eq_phasePoint (hd : Odd d) {Λ : Type*} [DecidableEq Λ]
    (R : FrameRep (ZMod d) Λ) (e : Λ ≃ PhaseSpace d) (h : ∀ l, R.F l = phasePoint (e l))
    (l : Λ) : R.D l = (d : ℂ)⁻¹ • phasePoint (e l) := by
  obtain ⟨G, hGF, hGD⟩ := exists_grossRep hd
  let R' : FrameRep (ZMod d) Λ :=
    { F := fun l => G.F (e l)
      D := fun l => G.D (e l)
      F_isHermitian := fun l => G.F_isHermitian (e l)
      D_isHermitian := fun l => G.D_isHermitian (e l)
      span_F := fun M hM => by
        have : Set.range (fun l => G.F (e l)) = Set.range G.F :=
          (e.surjective.range_comp G.F)
        rw [this]; exact G.span_F M hM
      trace_F := fun l => G.trace_F (e l)
      trace_D_mul_F := fun l l' => by
        rw [G.trace_D_mul_F]; simp [e.injective.eq_iff] }
  have hRR : R = R' := FrameRep.ext_F (funext fun l => by simp [R', h, hGF])
  rw [hRR]
  exact hGD (e l)

/-- `piTensor` is multilinear in scalars. -/
theorem piTensor_smul_eq_prod_smul {ι : Type*} [Fintype ι] {H : ι → Type*} (c : ι → ℂ)
    (M : ∀ i, Matrix (H i) (H i) ℂ) :
    piTensor (fun i => c i • M i) = (∏ i, c i) • piTensor M := by
  ext x y
  simp [piTensor, Finset.prod_mul_distrib]

/-- **Theorem 2** (formal core), single qudit. If a state `ρ` has negativity in Gross's
representation, then there is no nonnegative and diagram-preserving quasiprobability
representation (i.e. no generalized noncontextual model) of the stabilizer subtheory together
with `ρ`. -/
theorem not_isNonneg_adjoinState_of_gross_neg (hd : Odd d) {ρ : QuditOp d}
    (hρ : ∃ a : PhaseSpace d, (phasePoint a * ρ).trace.re < 0)
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (R : FrameRep (ZMod d) Λ) :
    ¬ R.IsNonneg ((quditStabilizer d).adjoinState ρ) := by
  intro hR
  have hR' : R.IsNonneg (quditStabilizer d) :=
    ⟨fun ρ' h l => hR.state ρ' (Set.mem_insert_of_mem _ h) l, hR.effect, hR.trans⟩
  obtain ⟨e, he⟩ := eq_gross_of_isNonneg hd R hR'
  obtain ⟨a, ha⟩ := hρ
  have h0 := hR.state ρ (Set.mem_insert _ _) (e.symm a)
  rw [Frame.stateRep, FrameRep.D_eq_of_F_eq_phasePoint hd R e he, Equiv.apply_symm_apply,
    smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul] at h0
  have hdpos : (0 : ℝ) < (d : ℝ)⁻¹ := by
    have := NeZero.pos d
    positivity
  nlinarith

/-- **Theorem 2** (formal core), `n` qudits. If an `n`-qudit state `ρ` has negativity in the
`n`-qudit Gross representation, then there is no nonnegative and diagram-preserving
quasiprobability representation of the `n`-qudit stabilizer subtheory together with `ρ`. -/
theorem multi_not_isNonneg_adjoinState_of_gross_neg (hd : Odd d) {n : ℕ}
    {ρ : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ}
    (hρ : ∃ a : Fin n → PhaseSpace d, (piTensor (fun i => phasePoint (a i)) * ρ).trace.re < 0)
    {Λ : Fin n → Type*} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)]
    (R : ∀ i, FrameRep (ZMod d) (Λ i)) :
    ¬ (Frame.pi fun i => (R i).toFrame).IsNonneg ((multiStabilizer d n).adjoinState ρ) := by
  intro hR
  have hR' : (Frame.pi fun i => (R i).toFrame).IsNonneg (multiStabilizer d n) :=
    ⟨fun ρ' h l => hR.state ρ' (Set.mem_insert_of_mem _ h) l, hR.effect, hR.trans⟩
  choose e he using multi_eq_gross_of_isNonneg hd R hR'
  obtain ⟨a, ha⟩ := hρ
  have h0 := hR.state ρ (Set.mem_insert _ _) (fun i => (e i).symm (a i))
  have hD : (Frame.pi fun i => (R i).toFrame).D (fun i => (e i).symm (a i)) =
      ((d : ℂ)⁻¹ ^ n) • piTensor (fun i => phasePoint (a i)) := by
    change piTensor (fun i => (R i).D ((e i).symm (a i))) = _
    simp_rw [FrameRep.D_eq_of_F_eq_phasePoint hd (R _) (e _) (he _), Equiv.apply_symm_apply]
    rw [piTensor_smul_eq_prod_smul (fun _ => (d : ℂ)⁻¹)]
    simp
  rw [Frame.stateRep, hD, smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h0
  have hdpos : (0 : ℝ) < (d : ℝ)⁻¹ ^ n := by
    have := NeZero.pos d
    positivity
  nlinarith

end Stab
