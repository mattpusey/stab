import Stab.FrameRep

/-!
# Gross's representation

This file defines the phase point operators `A_a` of Gross's discrete Wigner function for a
qudit of odd dimension `d` (the section "Gross's representation" of the paper, Eq. (7)) and
states their standard properties.

**A sign correction.** The main text of the paper relates Gross's Weyl operators to
`W_{p,q} = Z ^ p X ^ q` by `W^G_{p,q} := ω ^ (2⁻¹ p q) W_{p,q}`. With that sign the operators
of Eq. (7) are not Hermitian. The intended relation, used at the end of Appendix C (Eq. (C22)
and the sentence after it, `F_{0,0} = (1/d) ∑ (ω ^ (-2⁻¹ p q) W_{p,q})†`), is
`W^G_{p,q} = ω ^ (-2⁻¹ p q) W_{p,q}`, and that is what is formalised here. With this sign
`(W^G_a)† = W^G_{-a}`, and all the properties below have been checked numerically for
`d = 3, 5, 9`.
-/

open Matrix

namespace Stab

variable {d : ℕ} [NeZero d]

/-- The symplectic form on phase space, `[(p, q), (p', q')] = p q' - q p'`. Two Weyl operators
commute iff the symplectic form of their labels vanishes (`W_commute_iff`). -/
def symp (a b : PhaseSpace d) : ZMod d := a.1 * b.2 - a.2 * b.1

/-- Gross's Weyl operators, `W^G_{p,q} = ω ^ (-2⁻¹ p q) Z ^ p X ^ q`. Only meaningful for odd
`d`, where `2` is invertible in `ZMod d`. (See the module docstring for the sign.) -/
noncomputable def grossW (a : PhaseSpace d) : QuditOp d := ω (-(2⁻¹ * a.1 * a.2)) • W a

/-- The phase point operators of Gross's representation (Eq. (7)),
`A_a = (1/d) ∑ b, ω ^ (-[a, b]) (W^G_b)†`. -/
noncomputable def phasePoint (a : PhaseSpace d) : QuditOp d :=
  (d : ℂ)⁻¹ • ∑ b : PhaseSpace d, ω (-symp a b) • (grossW b)ᴴ

omit [NeZero d] in
/-- For odd `d`, `2` is invertible in `ZMod d`. -/
theorem two_mul_inv_two (hd : Odd d) : (2 : ZMod d) * 2⁻¹ = 1 := by
  have := ZMod.coe_mul_inv_eq_one (n := d) 2 (Nat.coprime_two_left.mpr hd)
  exact_mod_cast this

omit [NeZero d] in
theorem inv_two_add_inv_two (hd : Odd d) (x : ZMod d) : 2⁻¹ * x + 2⁻¹ * x = x := by
  linear_combination x * two_mul_inv_two hd

/-- `(W^G_a)† = W^G_{-a}`. -/
theorem grossW_conjTranspose (hd : Odd d) (a : PhaseSpace d) : (grossW a)ᴴ = grossW (-a) := by
  obtain ⟨p, q⟩ := a
  simp only [grossW, conjTranspose_smul, W_conjTranspose, star_ω, smul_smul,
    ← AddChar.map_add_eq_mul, Prod.neg_mk]
  congr 2
  linear_combination (p * q) * two_mul_inv_two hd

/-- `(W^G_a)† = ω ^ (2⁻¹ p q) W_a†` (any `d`). -/
theorem conjTranspose_grossW (a : PhaseSpace d) :
    (grossW a)ᴴ = ω (2⁻¹ * a.1 * a.2) • (W a)ᴴ := by
  simp [grossW, conjTranspose_smul, star_ω]

/-- The phase point operators in terms of the `W_b†` (any `d`). -/
theorem phasePoint_eq (a : PhaseSpace d) :
    phasePoint a = (d : ℂ)⁻¹ • ∑ b : PhaseSpace d,
      ω (-symp a b + 2⁻¹ * b.1 * b.2) • (W b)ᴴ := by
  simp only [phasePoint, conjTranspose_grossW, smul_smul, ← AddChar.map_add_eq_mul]

/-- The phase point operator at the origin, in terms of the Weyl operators `Z ^ p X ^ q`
(the sentence after Eq. (C22)). -/
theorem phasePoint_zero :
    phasePoint (0 : PhaseSpace d) =
      (d : ℂ)⁻¹ • ∑ b : PhaseSpace d, ω (2⁻¹ * b.1 * b.2) • (W b)ᴴ := by
  simp [phasePoint_eq, symp]

theorem trace_W_conjTranspose_mul_W (a b : PhaseSpace d) :
    ((W a)ᴴ * W b).trace = if a = b then (d : ℂ) else 0 := by
  rw [Matrix.trace_mul_comm, trace_W_mul_W_conjTranspose]
  by_cases h : a = b <;> simp [h, eq_comm]

/-- `tr (A_a W_b) = ω ^ (-[a, b] + 2⁻¹ p q)`, valid in any dimension. -/
theorem trace_phasePoint_mul_W' (a b : PhaseSpace d) :
    (phasePoint a * W b).trace = ω (-symp a b + 2⁻¹ * b.1 * b.2) := by
  rw [phasePoint_eq, Matrix.smul_mul, Matrix.sum_mul, trace_smul, trace_sum]
  simp only [Matrix.smul_mul, trace_smul, trace_W_conjTranspose_mul_W, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp



/-- The characteristic function of a phase point operator,
`tr (A_a W_b) = ω ^ (-[a, b] + 2⁻¹ p q)` for `b = (p, q)`. In particular the measurement of
`W_{p,q}` on the ontic state `(0, 0)` has outcome `v_{p,q} = 2⁻¹ p q` (Eq. (C22)). -/
theorem trace_phasePoint_mul_W (hd : Odd d) (a b : PhaseSpace d) :
    (phasePoint a * W b).trace = ω (-symp a b + 2⁻¹ * b.1 * b.2) := by
  clear hd
  exact trace_phasePoint_mul_W' a b

theorem phasePoint_isHermitian (hd : Odd d) (a : PhaseSpace d) : (phasePoint a).IsHermitian := by
  unfold phasePoint
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sum]
  have hs : star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by simp
  rw [hs]
  refine congrArg _ ?_
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun b => ?_)
  simp only [conjTranspose_smul, star_ω, Equiv.neg_apply,
    grossW_conjTranspose hd, neg_neg]
  have : -symp a (-b) = - -symp a b := by simp only [symp, Prod.fst_neg, Prod.snd_neg]; ring
  rw [this, neg_neg]

theorem trace_phasePoint (hd : Odd d) (a : PhaseSpace d) : (phasePoint a).trace = 1 := by
  clear hd
  have := trace_phasePoint_mul_W' a 0
  simpa [symp] using this

theorem sum_ω_mul (e : ZMod d) : ∑ x : ZMod d, ω (x * e) = if e = 0 then (d : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d)]
  simp

/-- Character sum over phase space, `∑ c, ω ([e, c]) = d² δ_{e,0}`. -/
theorem sum_ω_symp (e : PhaseSpace d) :
    ∑ c : PhaseSpace d, ω (symp e c) = if e = 0 then (d : ℂ) ^ 2 else 0 := by
  obtain ⟨e1, e2⟩ := e
  have h1 : ∀ c : PhaseSpace d, ω (symp (e1, e2) c) = ω (c.1 * (-e2)) * ω (c.2 * e1) := by
    intro c; rw [← AddChar.map_add_eq_mul]; simp only [symp]; ring_nf
  simp only [h1, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, sum_ω_mul,
    neg_eq_zero, Prod.mk_eq_zero]
  by_cases h1 : e1 = 0 <;> by_cases h2 : e2 = 0 <;> simp [h1, h2, sq]


/-- The phase point operators in terms of the `W_c` (odd `d`). -/
theorem phasePoint_eq_sum_W (hd : Odd d) (a : PhaseSpace d) :
    phasePoint a = (d : ℂ)⁻¹ • ∑ c : PhaseSpace d,
      ω (symp a c - 2⁻¹ * c.1 * c.2) • W c := by
  conv_lhs => rw [← (phasePoint_isHermitian hd a).eq, phasePoint_eq]
  simp only [conjTranspose_smul, conjTranspose_sum, conjTranspose_conjTranspose, star_ω,
    star_inv₀, star_natCast]
  refine congrArg _ (Finset.sum_congr rfl (fun c _ => ?_))
  have : -(-symp a c + 2⁻¹ * c.1 * c.2) = symp a c - 2⁻¹ * c.1 * c.2 := by ring
  rw [this]

/-- The phase point operators are orthogonal, `tr (A_a A_b) = d δ_{a,b}`. -/
theorem trace_phasePoint_mul_phasePoint (hd : Odd d) (a b : PhaseSpace d) :
    (phasePoint a * phasePoint b).trace = if a = b then (d : ℂ) else 0 := by
  rw [phasePoint_eq_sum_W hd b, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, trace_phasePoint_mul_W', smul_eq_mul,
    ← AddChar.map_add_eq_mul]
  have h : ∀ c : PhaseSpace d,
      symp b c - 2⁻¹ * c.1 * c.2 + (-symp a c + 2⁻¹ * c.1 * c.2) = symp (b - a) c := by
    intro c; simp only [symp, Prod.fst_sub, Prod.snd_sub]; ring
  simp only [h, sum_ω_symp, sub_eq_zero]
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  by_cases hab : a = b
  · subst hab; simp; field_simp
  · simp [hab, Ne.symm hab]

/-- **Translational covariance** of Gross's representation (Eq. (8)),
`W_b A_a W_b† = A_{a+b}`. -/
theorem W_conj_phasePoint (hd : Odd d) (a b : PhaseSpace d) :
    W b * phasePoint a * (W b)ᴴ = phasePoint (a + b) := by
  clear hd
  rw [phasePoint_eq, phasePoint_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hc : W b * (W c)ᴴ * (W b)ᴴ = ω (-symp b c) • (W c)ᴴ := by
    obtain ⟨p, q⟩ := b; obtain ⟨p', q'⟩ := c
    have := congrArg conjTranspose (W_conj_W p q p' q')
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, star_ω,
      Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc, this, symp]
  rw [Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [symp, Prod.fst_add, Prod.snd_add]; ring

/-- Covariance of Gross's representation under the Hadamard gate, `H A_{p,q} H† = A_{q,-p}`. -/
theorem hadamard_conj_phasePoint (hd : Odd d) (p q : ZMod d) :
    hadamard d * phasePoint (p, q) * (hadamard d)ᴴ = phasePoint (q, -p) := by
  rw [phasePoint_eq, phasePoint_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  let e : PhaseSpace d ≃ PhaseSpace d :=
    { toFun := fun c => (c.2, -c.1), invFun := fun c => (-c.2, c.1),
      left_inv := fun c => by simp, right_inv := fun c => by simp }
  refine Fintype.sum_equiv e _ _ (fun c => ?_)
  obtain ⟨c1, c2⟩ := c
  rw [Matrix.mul_smul, Matrix.smul_mul, hadamard_conj_W_conjTranspose, smul_smul,
    ← AddChar.map_add_eq_mul]
  simp only [e, Equiv.coe_fn_mk, symp]
  congr 2
  linear_combination (c1 * c2) * two_mul_inv_two hd


theorem linearIndependent_phasePoint (hd : Odd d) :
    LinearIndependent ℂ (phasePoint : PhaseSpace d → QuditOp d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have := congrArg (fun M => (M * phasePoint j).trace) hg
  simp only [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    trace_phasePoint_mul_phasePoint hd, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.zero_mul, trace_zero] at this
  exact (mul_eq_zero.mp this).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne d))

theorem span_phasePoint_eq_top (hd : Odd d) :
    Submodule.span ℂ (Set.range (phasePoint : PhaseSpace d → QuditOp d)) = ⊤ := by
  refine (linearIndependent_phasePoint hd).span_eq_top_of_card_eq_finrank' ?_
  simp [Module.finrank_matrix, ZMod.card]

/-- The phase point operators span the Hermitian operators. -/
theorem mem_span_phasePoint (hd : Odd d) (M : QuditOp d) (hM : M.IsHermitian) :
    M ∈ Submodule.span ℝ (Set.range (phasePoint : PhaseSpace d → QuditOp d)) := by
  have hmem : M ∈ Submodule.span ℂ (Set.range (phasePoint : PhaseSpace d → QuditOp d)) := by
    rw [span_phasePoint_eq_top hd]; trivial
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hz' : ∑ a, star (z a) • phasePoint a = M := by
    conv_rhs => rw [← hM.eq, ← hz]
    rw [conjTranspose_sum]
    simp only [conjTranspose_smul, (phasePoint_isHermitian hd _).eq]
  have key : M = ∑ a, (z a).re • phasePoint a := by
    calc M = (2⁻¹ : ℂ) • (M + M) := by rw [← two_smul ℂ M, smul_smul]; norm_num
      _ = (2⁻¹ : ℂ) • (∑ a, z a • phasePoint a + ∑ a, star (z a) • phasePoint a) := by
          rw [hz, hz']
      _ = ∑ a, (z a).re • phasePoint a := by
          rw [← Finset.sum_add_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← add_smul, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
          congr 1
          apply Complex.ext <;> simp; ring
  rw [key]
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-- **Gross's representation** is a minimal frame representation on the phase space
`ZMod d × ZMod d`: the phase point operators `A_a` form a unit-trace basis of the Hermitian
operators, and the basis is self-dual up to normalisation, `D_a = A_a / d`. -/
theorem exists_grossRep (hd : Odd d) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d),
      (∀ a, R.F a = phasePoint a) ∧ ∀ a, R.D a = (d : ℂ)⁻¹ • phasePoint a := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine ⟨{ F := phasePoint
            D := fun a => (d : ℂ)⁻¹ • phasePoint a
            F_isHermitian := phasePoint_isHermitian hd
            D_isHermitian := fun a => ?_
            span_F := mem_span_phasePoint hd
            trace_F := trace_phasePoint hd
            trace_D_mul_F := fun l l' => ?_ }, fun _ => rfl, fun _ => rfl⟩
  · rw [IsHermitian, conjTranspose_smul, (phasePoint_isHermitian hd a).eq]
    simp
  · rw [Matrix.smul_mul, trace_smul, trace_phasePoint_mul_phasePoint hd]
    by_cases h : l = l'
    · subst h; simp [hd0]
    · simp [h, Ne.symm h]

end Stab
