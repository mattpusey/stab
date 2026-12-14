import Stab.FrameRep

/-!
# Tensor products

Tensor products of operators and of frames, registers of qudits, and the parallel composition
of processes between registers. Used for the multi-particle case in `Stab.MultiParticle`.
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

/-- The product of frame representations is a frame representation of the composite system. -/
theorem FrameRep.exists_pi [DecidableEq ι] [∀ i, DecidableEq (Λ i)]
    (R : ∀ i, FrameRep (H i) (Λ i)) :
    ∃ R' : FrameRep (∀ i, H i) (∀ i, Λ i), R'.toFrame = Frame.pi fun i => (R i).toFrame := by
  sorry

end Tensor

/-! ### Registers of qudits and parallel composition -/

section Registers

/-- The Hilbert space labels (computational basis) of a register of `n` qudits of dimension
`d`. The empty register `Reg d 0` is the trivial system. -/
abbrev Reg (d n : ℕ) : Type := Fin n → ZMod d

/-- The tensor product `A ⊗ B` of a matrix on (labels of) registers of sizes `m`, `n` and a
matrix on registers of sizes `m'`, `n'`, as a matrix on registers of sizes `m + m'`, `n + n'`:
the first tensor factor acts on the first qudits. This is used both for operators on Hilbert
space (`α = β = ZMod d`, complex entries) and for quasistochastic maps between sample spaces
(`α = β = Λ`, real entries). -/
def finTensor {α β R : Type*} [Mul R] {m n m' n' : ℕ} (A : Matrix (Fin n → α) (Fin m → β) R)
    (B : Matrix (Fin n' → α) (Fin m' → β) R) : Matrix (Fin (n + n') → α) (Fin (m + m') → β) R :=
  Matrix.of fun x y =>
    A (fun i => x (Fin.castAdd n' i)) (fun i => y (Fin.castAdd m' i)) *
      B (fun j => x (Fin.natAdd n j)) (fun j => y (Fin.natAdd m j))

variable {d : ℕ} [NeZero d]

/-- `IsTensor h f g` says that the process `h` is the parallel composite `f ⊗ g` of the
processes `f` and `g`: it acts on product operators as `h (A ⊗ B) = f A ⊗ g B`. (Since product
operators span, this determines `h`.) -/
def IsTensor {m n m' n' : ℕ} (h : Proc (Reg d) (m + m') (n + n')) (f : Proc (Reg d) m n)
    (g : Proc (Reg d) m' n') : Prop :=
  ∀ (A : Matrix (Reg d m) (Reg d m) ℂ) (B : Matrix (Reg d m') (Reg d m') ℂ),
    h (finTensor A B) = finTensor (f A) (g B)

/-- The parallel composite of two processes exists and is unique. -/
theorem existsUnique_isTensor {m n m' n' : ℕ} (f : Proc (Reg d) m n) (g : Proc (Reg d) m' n') :
    ∃! h : Proc (Reg d) (m + m') (n + n'), IsTensor h f g := by
  sorry

end Registers

end Stab
