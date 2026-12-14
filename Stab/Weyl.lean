/-
Formalisation of
  D. Schmid, H. Du, J. H. Selby, M. F. Pusey,
  "Uniqueness of noncontextual models for stabilizer subtheories",
  Phys. Rev. Lett. 129, 120403 (2022), arXiv:2101.06263.
-/
import Mathlib

/-!
# Weyl operators

This file sets up the single-qudit objects from Appendix A of the paper ("The stabilizer
subtheory"): the root of unity `ω`, the shift and boost operators `X` and `Z`, the Weyl
operators `W (p, q) = Z ^ p * X ^ q` and the generalised Hadamard gate, together with the
*statements* of their basic properties.

Conventions:

* The Hilbert space of a single qudit of dimension `d` is `ℂ ^ d` with computational basis
  indexed by `ZMod d`, so operators are `Matrix (ZMod d) (ZMod d) ℂ`. The matrix entry
  `M x' x` is `⟨x'| M |x⟩`.
* `ω x` denotes `ω ^ x = exp (2πi x / d)` for `x : ZMod d`. It is bundled as an additive
  character, so that `ω (x + y) = ω x * ω y`.
* Phase space is `ZMod d × ZMod d`, with points written `a = (p, q)`.

All arithmetic in exponents and labels is in `ZMod d`, as in the paper.
-/

open Matrix

namespace Stab

variable {d : ℕ} [NeZero d]

/-- `ω x` is `ω ^ x`, where `ω = exp (2πi / d)` is the standard primitive `d`-th root of unity
and `x : ZMod d`. This is Mathlib's standard additive character of `ZMod d`. -/
noncomputable abbrev ω : AddChar (ZMod d) ℂ := ZMod.stdAddChar

/-- `ω x` really is `exp (2πi x / d)`. -/
theorem ω_intCast (j : ℤ) :
    ω (j : ZMod d) = Complex.exp (2 * Real.pi * Complex.I * j / d) :=
  ZMod.stdAddChar_coe j

/-- `ω` is injective, i.e. `ω = exp (2πi / d)` is a *primitive* `d`-th root of unity. -/
theorem ω_injective : Function.Injective (ω : ZMod d → ℂ) := ZMod.injective_stdAddChar

theorem ω_eq_one_iff (x : ZMod d) : ω x = 1 ↔ x = 0 := by
  rw [← (ω (d := d)).map_zero_eq_one, ω_injective.eq_iff]

theorem norm_ω (x : ZMod d) : ‖ω x‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

theorem star_ω (x : ZMod d) : star (ω x) = ω (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_ω x)]; rfl

/-- Character sum: `∑ x, ω (x b) = d δ_{b,0}`. -/
theorem sum_ω_mul (b : ZMod d) : ∑ x : ZMod d, ω (x * b) = if b = 0 then (d : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar d)]
  simp

/-- Phase space of a single qudit. Points are written `a = (p, q)`. -/
abbrev PhaseSpace (d : ℕ) : Type := ZMod d × ZMod d

/-- Linear operators on the `d`-dimensional Hilbert space of one qudit. -/
abbrev QuditOp (d : ℕ) : Type := Matrix (ZMod d) (ZMod d) ℂ

variable (d) in
/-- The translation (shift) operator, `X |x⟩ = |x + 1⟩`. -/
def X : QuditOp d := Matrix.of fun x' x => if x' = x + 1 then 1 else 0

variable (d) in
/-- The boost (clock) operator, `Z |x⟩ = ω ^ x |x⟩`. -/
noncomputable def Z : QuditOp d := Matrix.diagonal fun x => ω x

/-- The Weyl operators `W_{p,q} = Z ^ p X ^ q` (the paper sets the optional phase `γ_{p,q}` to
zero). The exponents are taken via `ZMod.val`; this is harmless since `X ^ d = Z ^ d = 1`, see
`X_pow_d` and `Z_pow_d`. -/
noncomputable def W (a : PhaseSpace d) : QuditOp d := Z d ^ a.1.val * X d ^ a.2.val

variable (d) in
/-- The generalised Hadamard gate (discrete Fourier transform),
`H |x⟩ = d ^ (-1/2) ∑ k, ω ^ (x k) |k⟩` (Eq. (A8) of the paper). -/
noncomputable def hadamard : QuditOp d :=
  Matrix.of fun k x => ω (x * k) / (Real.sqrt d : ℂ)

/-! ### Basic properties of `X` and `Z` -/

theorem Z_pow_eq_diagonal (k : ℕ) : Z d ^ k = Matrix.diagonal fun x => ω ((k : ZMod d) * x) := by
  rw [Z, Matrix.diagonal_pow]
  congr 1; ext x
  simp [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem X_pow_apply (k : ℕ) (x' x : ZMod d) :
    (X d ^ k) x' x = if x' = x + k then 1 else 0 := by
  induction k generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (x + 1)]
    · rw [ih]; simp only [X, Matrix.of_apply, ite_true]; push_cast
      simp only [add_assoc, add_comm (1 : ZMod d), mul_one]
    · intro y _ hy; simp only [X, Matrix.of_apply, hy, ↓reduceIte, mul_zero]
    · simp

theorem Z_pow_apply (k : ℕ) (x' x : ZMod d) :
    (Z d ^ k) x' x = if x' = x then ω ((k : ZMod d) * x) else 0 := by
  rw [Z_pow_eq_diagonal, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

theorem X_pow_d : X d ^ d = 1 := by
  ext x' x; simp [X_pow_apply, Matrix.one_apply]

theorem Z_pow_d : Z d ^ d = 1 := by
  rw [Z_pow_eq_diagonal]; simp

/-- Matrix entries of the Weyl operators: `W_{p,q} |x⟩ = ω ^ (p (x + q)) |x + q⟩`. -/
theorem W_apply (p q x' x : ZMod d) :
    W (p, q) x' x = if x' = x + q then ω (p * x') else 0 := by
  simp only [W, Z_pow_eq_diagonal, Matrix.diagonal_mul, X_pow_apply, ZMod.natCast_zmod_val]
  split_ifs <;> simp

theorem W_mul_W (p q p' q' : ZMod d) :
    W (p, q) * W (p', q') = ω (-(p' * q)) • W (p + p', q + q') := by
  ext x' x
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + q')]
  · simp only [W_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : x' = x + q' + q
    · subst h
      simp only [ite_true, add_assoc, add_comm q' q]
      simp only [← AddChar.map_add_eq_mul]
      congr 1; ring
    · have h' : ¬ x' = x + (q + q') := by rwa [add_comm q q', ← add_assoc]
      simp [h, h']
  · intro y _ hy; simp [W_apply, hy]
  · simp

/-- Adjoint of a Weyl operator, `W_{p,q}† = ω ^ (-p q) W_{-p,-q}` (Eq. (C10)). -/
theorem W_conjTranspose (p q : ZMod d) : (W (p, q))ᴴ = ω (-(p * q)) • W (-p, -q) := by
  ext x' x
  simp only [Matrix.conjTranspose_apply, W_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x' = x + -q
  · subst h
    simp only [neg_add_cancel_right, ite_true, star_ω, ← AddChar.map_add_eq_mul]
    congr 1; ring
  · have h' : ¬ x = x' + q := by rintro rfl; simp at h
    simp [h, h']

/-! ### Basic properties of the Weyl operators -/

@[simp] theorem W_zero : W (0 : PhaseSpace d) = 1 := by
  simp [W]

@[simp] theorem W_zero_zero : W ((0, 0) : PhaseSpace d) = 1 := W_zero

theorem W_mul_W_conjTranspose (a : PhaseSpace d) : W a * (W a)ᴴ = 1 := by
  obtain ⟨p, q⟩ := a
  rw [W_conjTranspose, mul_smul_comm, W_mul_W, smul_smul, ← AddChar.map_add_eq_mul]
  simp only [neg_mul, neg_neg, neg_add_cancel, AddChar.map_zero_eq_one, add_neg_cancel,
    one_smul]
  exact W_zero

theorem W_mem_unitaryGroup (a : PhaseSpace d) : W a ∈ unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; exact W_mul_W_conjTranspose a

theorem W_one_zero : W ((1, 0) : PhaseSpace d) = Z d := by
  ext x' x; rw [W_apply, Z, Matrix.diagonal_apply]; simp

theorem W_zero_one : W ((0, 1) : PhaseSpace d) = X d := by
  ext x' x; rw [W_apply, X]; simp

/-- `X Z = ω⁻¹ Z X`. -/
theorem X_mul_Z : X d * Z d = ω (-1 : ZMod d) • (Z d * X d) := by
  rw [← W_one_zero, ← W_zero_one, W_mul_W, W_mul_W]
  simp [add_comm]

theorem X_mem_unitaryGroup : X d ∈ unitaryGroup (ZMod d) ℂ := by
  rw [← W_zero_one]; exact W_mem_unitaryGroup _

theorem Z_mem_unitaryGroup : Z d ∈ unitaryGroup (ZMod d) ℂ := by
  rw [← W_one_zero]; exact W_mem_unitaryGroup _

/-- Weyl operators commute up to the symplectic phase:
`W_{p,q} W_{p',q'} W_{p,q}† = ω ^ (p q' - q p') W_{p',q'}`. -/
theorem W_conj_W (p q p' q' : ZMod d) :
    W (p, q) * W (p', q') * (W (p, q))ᴴ = ω (p * q' - q * p') • W (p', q') := by
  rw [W_conjTranspose, mul_smul_comm, W_mul_W, smul_mul_assoc, W_mul_W, smul_smul, smul_smul]
  have h1 : p + p' + -p = p' := by ring
  have h2 : q + q' + -q = q' := by ring
  rw [h1, h2]
  congr 1
  simp only [← AddChar.map_add_eq_mul]
  congr 1; ring

theorem W_ne_zero (a : PhaseSpace d) : W a ≠ 0 := by
  intro h
  have := W_mul_W_conjTranspose a
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- Two Weyl operators commute iff `p q' - q p' = 0`. -/
theorem W_commute_iff (p q p' q' : ZMod d) :
    Commute (W (p, q)) (W (p', q')) ↔ p * q' - q * p' = 0 := by
  rw [Commute, SemiconjBy, W_mul_W, W_mul_W, add_comm p' p, add_comm q' q]
  rw [(smul_left_injective ℂ (W_ne_zero (p + p', q + q'))).eq_iff, ω_injective.eq_iff]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem trace_W (p q : ZMod d) :
    (W (p, q)).trace = if p = 0 ∧ q = 0 then (d : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, W_apply]
  by_cases hq : q = 0
  · subst hq
    simp only [add_zero, ite_true]
    simp_rw [mul_comm p]
    rw [sum_ω_mul]; simp
  · have : ∀ x : ZMod d, ¬ x = x + q := fun x h => hq (by simpa using h.symm)
    simp [this, hq]

/-- The Weyl operators are orthonormal with respect to the rescaled Hilbert–Schmidt inner
product, `(1/d) tr (W_a W_b†) = δ_{a,b}` (Eq. (A6)). -/
theorem trace_W_mul_W_conjTranspose (a b : PhaseSpace d) :
    (W a * (W b)ᴴ).trace = if a = b then (d : ℂ) else 0 := by
  obtain ⟨p, q⟩ := a
  obtain ⟨p', q'⟩ := b
  rw [W_conjTranspose, mul_smul_comm, W_mul_W, smul_smul, Matrix.trace_smul, trace_W]
  by_cases h : p = p' ∧ q = q'
  · obtain ⟨rfl, rfl⟩ := h
    simp only [add_neg_cancel, and_self, ite_true, smul_eq_mul,
      ← AddChar.map_add_eq_mul]
    simp
  · have h' : ¬ (p + -p' = 0 ∧ q + -q' = 0) := by
      rintro ⟨h1, h2⟩; exact h ⟨by linear_combination h1, by linear_combination h2⟩
    simp [h, h']

theorem linearIndependent_W : LinearIndependent ℂ (W : PhaseSpace d → QuditOp d) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have := congrArg (fun M => (M * (W b)ᴴ).trace) hc
  simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul,
    trace_W_mul_W_conjTranspose, zero_mul, Matrix.trace_zero, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_ne_zero.2 (NeZero.ne d))

theorem trace_mul_W (M : QuditOp d) (p q : ZMod d) :
    (M * W (p, q)).trace = ∑ y, M y (y + q) * ω (p * (y + q)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, W_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem conjTranspose_W_apply (p q x' x : ZMod d) :
    (W (p, q))ᴴ x' x = if x = x' + q then ω (-(p * x)) else 0 := by
  rw [Matrix.conjTranspose_apply, W_apply]
  split_ifs <;> simp [star_ω]

/-- The Weyl operators span the complex vector space of all operators: every operator `M` has
the expansion `M = (1/d) ∑ a, tr (M W_a) W_a†` (cf. Eqs. (C6) and (C9)). -/
theorem eq_sum_trace_mul_W (M : QuditOp d) :
    M = (d : ℂ)⁻¹ • ∑ a : PhaseSpace d, (M * W a).trace • (W a)ᴴ := by
  ext x' x
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fintype.sum_prod_type,
    trace_mul_W, conjTranspose_W_apply, mul_ite, mul_zero]
  have hq : ∀ p : ZMod d, (∑ q : ZMod d, if x = x' + q then
      (∑ y, M y (y + q) * ω (p * (y + q))) * ω (-(p * x)) else 0) =
      ∑ y, M y (y + (x - x')) * ω (p * (y - x')) := by
    intro p
    rw [Finset.sum_eq_single (x - x')]
    · simp only [add_sub_cancel, ite_true, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 2; ring
    · intro q _ hq'
      split_ifs with h
      · exact absurd (by rw [h]; ring) hq'
      · rfl
    · simp
  simp only [hq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ω_mul, mul_ite, mul_zero, sub_eq_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show x' + (x - x') = x by ring]
  field_simp [Nat.cast_ne_zero.2 (NeZero.ne d)]

/-- Powers of a Weyl operator: `W_{p,q} ^ k = ω ^ (-p q (k choose 2)) W_{kp,kq}`. -/
theorem W_pow (p q : ZMod d) (k : ℕ) :
    W (p, q) ^ k =
      ω (-(p * q * ((k.choose 2 : ℕ) : ZMod d))) • W ((k : ZMod d) * p, (k : ZMod d) * q) := by
  induction k with
  | zero => simp [W_zero_zero]
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, W_mul_W, smul_smul, ← AddChar.map_add_eq_mul,
      Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    congr 2 <;> ring_nf

/-- In odd dimension `W_a ^ d = 1`, so the eigenvalues of every Weyl operator are `d`-th roots
of unity. -/
theorem W_pow_d_of_odd (hd : Odd d) (a : PhaseSpace d) : W a ^ d = 1 := by
  obtain ⟨p, q⟩ := a
  obtain ⟨m, hm⟩ := hd
  have hc : ((d.choose 2 : ℕ) : ZMod d) = 0 := by
    rw [Nat.choose_two_right, ZMod.natCast_eq_zero_iff]
    refine ⟨m, ?_⟩
    rw [hm, Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [W_pow, hc, ZMod.natCast_self]
  simp

/-- In any dimension `W_a ^ (2d) = 1`, so the eigenvalues are `2d`-th roots of unity. -/
theorem W_pow_two_mul_d (a : PhaseSpace d) : W a ^ (2 * d) = 1 := by
  obtain ⟨p, q⟩ := a
  have hc : (((2 * d).choose 2 : ℕ) : ZMod d) = 0 := by
    rw [Nat.choose_two_right, ZMod.natCast_eq_zero_iff]
    refine ⟨2 * d - 1, ?_⟩
    rw [show 2 * d * (2 * d - 1) = 2 * (d * (2 * d - 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [W_pow, hc]
  push_cast
  simp

/-! ### The Hadamard gate -/

theorem sqrt_d_ne_zero : (Real.sqrt d : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))

theorem hadamard_mem_unitaryGroup : hadamard d ∈ unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext k k'
  simp only [Matrix.mul_apply, Matrix.star_apply, hadamard, Matrix.of_apply, star_div₀,
    star_ω, Complex.star_def, Complex.conj_ofReal]
  have : ∀ x : ZMod d, ω (x * k) / (Real.sqrt d : ℂ) * (ω (-(x * k')) / (Real.sqrt d : ℂ)) =
      ω (x * (k - k')) / d := by
    intro x
    rw [div_mul_div_comm, ← AddChar.map_add_eq_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; congr 2; ring
  simp_rw [this, ← Finset.sum_div, sum_ω_mul, sub_eq_zero, Matrix.one_apply]
  split_ifs <;> simp [Nat.cast_ne_zero.2 (NeZero.ne d)]

/-- `H W_{p,q} = ω ^ (p q) W_{q,-p} H`. -/
theorem hadamard_mul_W (p q : ZMod d) :
    hadamard d * W (p, q) = ω (p * q) • (W (q, -p) * hadamard d) := by
  ext k x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single (x + q),
    Finset.sum_eq_single (k + p)]
  · simp only [W_apply, hadamard, Matrix.of_apply, add_neg_cancel_right, ite_true, smul_eq_mul]
    rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc', div_left_inj₀ sqrt_d_ne_zero]
    simp only [← AddChar.map_add_eq_mul]
    congr 1; ring
  · intro y _ hy
    rw [W_apply]; split_ifs with h
    · subst h; exact absurd (by ring) hy
    · simp
  · simp
  · intro y _ hy
    rw [W_apply]; split_ifs with h
    · exact absurd h hy
    · simp
  · simp

theorem hadamard_conjTranspose_mul_self : hadamard d * (hadamard d)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 hadamard_mem_unitaryGroup

theorem hadamard_conj_W (p q : ZMod d) :
    hadamard d * W (p, q) * (hadamard d)ᴴ = ω (p * q) • W (q, -p) := by
  rw [hadamard_mul_W, smul_mul_assoc, Matrix.mul_assoc, hadamard_conjTranspose_mul_self,
    Matrix.mul_one]

/-- `H X H† = Z`. -/
theorem hadamard_conj_X : hadamard d * X d * (hadamard d)ᴴ = Z d := by
  rw [← W_zero_one, hadamard_conj_W, ← W_one_zero]; simp

/-- `H Z H† = X†`. -/
theorem hadamard_conj_Z : hadamard d * Z d * (hadamard d)ᴴ = (X d)ᴴ := by
  rw [← W_one_zero, hadamard_conj_W, ← W_zero_one, W_conjTranspose]; simp

/-- `H W_{p,q}† H† = ω ^ (-p q) W_{q,-p}†` (Eq. (C14)). -/
theorem hadamard_conj_W_conjTranspose (p q : ZMod d) :
    hadamard d * (W (p, q))ᴴ * (hadamard d)ᴴ = ω (-(p * q)) • (W (q, -p))ᴴ := by
  have := congrArg Matrix.conjTranspose (hadamard_conj_W p q)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, star_ω, ← Matrix.mul_assoc] at this
  exact this

end Stab
