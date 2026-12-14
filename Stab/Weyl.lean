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
theorem ω_injective : Function.Injective (ω : ZMod d → ℂ) := by
  sorry

theorem ω_eq_one_iff (x : ZMod d) : ω x = 1 ↔ x = 0 := by
  sorry

theorem norm_ω (x : ZMod d) : ‖ω x‖ = 1 := by
  sorry

theorem star_ω (x : ZMod d) : star (ω x) = ω (-x) := by
  sorry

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

theorem X_pow_d : X d ^ d = 1 := by
  sorry

theorem Z_pow_d : Z d ^ d = 1 := by
  sorry

theorem X_pow_apply (k : ℕ) (x' x : ZMod d) :
    (X d ^ k) x' x = if x' = x + k then 1 else 0 := by
  sorry

theorem Z_pow_apply (k : ℕ) (x' x : ZMod d) :
    (Z d ^ k) x' x = if x' = x then ω ((k : ZMod d) * x) else 0 := by
  sorry

/-- `X Z = ω⁻¹ Z X`. -/
theorem X_mul_Z : X d * Z d = ω (-1 : ZMod d) • (Z d * X d) := by
  sorry

theorem X_mem_unitaryGroup : X d ∈ unitaryGroup (ZMod d) ℂ := by
  sorry

theorem Z_mem_unitaryGroup : Z d ∈ unitaryGroup (ZMod d) ℂ := by
  sorry

/-! ### Basic properties of the Weyl operators -/

/-- Matrix entries of the Weyl operators: `W_{p,q} |x⟩ = ω ^ (p (x + q)) |x + q⟩`. -/
theorem W_apply (p q x' x : ZMod d) :
    W (p, q) x' x = if x' = x + q then ω (p * x') else 0 := by
  sorry

@[simp] theorem W_zero : W (0 : PhaseSpace d) = 1 := by
  simp [W]

theorem W_one_zero : W ((1, 0) : PhaseSpace d) = Z d := by
  sorry

theorem W_zero_one : W ((0, 1) : PhaseSpace d) = X d := by
  sorry

theorem W_mem_unitaryGroup (a : PhaseSpace d) : W a ∈ unitaryGroup (ZMod d) ℂ := by
  sorry

/-- Product of Weyl operators, `W_{p,q} W_{p',q'} = ω ^ (-p' q) W_{p+p',q+q'}`
(Eq. (C18)). -/
theorem W_mul_W (p q p' q' : ZMod d) :
    W (p, q) * W (p', q') = ω (-(p' * q)) • W (p + p', q + q') := by
  sorry

/-- Adjoint of a Weyl operator, `W_{p,q}† = ω ^ (-p q) W_{-p,-q}` (Eq. (C10)). -/
theorem W_conjTranspose (p q : ZMod d) : (W (p, q))ᴴ = ω (-(p * q)) • W (-p, -q) := by
  sorry

/-- Weyl operators commute up to the symplectic phase:
`W_{p,q} W_{p',q'} W_{p,q}† = ω ^ (p q' - q p') W_{p',q'}`. -/
theorem W_conj_W (p q p' q' : ZMod d) :
    W (p, q) * W (p', q') * (W (p, q))ᴴ = ω (p * q' - q * p') • W (p', q') := by
  sorry

/-- Two Weyl operators commute iff `p q' - q p' = 0`. -/
theorem W_commute_iff (p q p' q' : ZMod d) :
    Commute (W (p, q)) (W (p', q')) ↔ p * q' - q * p' = 0 := by
  sorry

/-- The Weyl operators are orthonormal with respect to the rescaled Hilbert–Schmidt inner
product, `(1/d) tr (W_a W_b†) = δ_{a,b}` (Eq. (A6)). -/
theorem trace_W_mul_W_conjTranspose (a b : PhaseSpace d) :
    (W a * (W b)ᴴ).trace = if a = b then (d : ℂ) else 0 := by
  sorry

/-- The Weyl operators span the complex vector space of all operators: every operator `M` has
the expansion `M = (1/d) ∑ a, tr (M W_a) W_a†` (cf. Eqs. (C6) and (C9)). -/
theorem eq_sum_trace_mul_W (M : QuditOp d) :
    M = (d : ℂ)⁻¹ • ∑ a : PhaseSpace d, (M * W a).trace • (W a)ᴴ := by
  sorry

theorem linearIndependent_W : LinearIndependent ℂ (W : PhaseSpace d → QuditOp d) := by
  sorry

/-- In odd dimension `W_a ^ d = 1`, so the eigenvalues of every Weyl operator are `d`-th roots
of unity. -/
theorem W_pow_d_of_odd (hd : Odd d) (a : PhaseSpace d) : W a ^ d = 1 := by
  sorry

/-- In any dimension `W_a ^ (2d) = 1`, so the eigenvalues are `2d`-th roots of unity. -/
theorem W_pow_two_mul_d (a : PhaseSpace d) : W a ^ (2 * d) = 1 := by
  sorry

/-! ### The Hadamard gate -/

theorem hadamard_mem_unitaryGroup : hadamard d ∈ unitaryGroup (ZMod d) ℂ := by
  sorry

/-- `H X H† = Z`. -/
theorem hadamard_conj_X : hadamard d * X d * (hadamard d)ᴴ = Z d := by
  sorry

/-- `H Z H† = X†`. -/
theorem hadamard_conj_Z : hadamard d * Z d * (hadamard d)ᴴ = (X d)ᴴ := by
  sorry

/-- `H W_{p,q}† H† = ω ^ (-p q) W_{q,-p}†` (Eq. (C14)). -/
theorem hadamard_conj_W_conjTranspose (p q : ZMod d) :
    hadamard d * (W (p, q))ᴴ * (hadamard d)ᴴ = ω (-(p * q)) • (W (q, -p))ᴴ := by
  sorry

end Stab
