import Stab.MainTheorem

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

/-- **Structure theorem with parallel composition** (arXiv:2005.07161, the structure theorem
together with the proposition on parallel composition, cited in the paper as Proposition VI.6).
Every diagram-preserving quasiprobabilistic model of a full-dimensional monoidal theory on
registers of qudits is an exact frame representation whose frames factorise across qudits: there
is a unique minimal frame `R` for a single qudit such that every process `f` is represented by
`ξ f (λ' | λ) = tr (D_λ' f(F_λ))` with `F_λ = ⨂ i, R.F (λ i)` and `D_λ = ⨂ i, R.D (λ i)`. -/
theorem RegisterModel.existsUnique_frameRep (hT : T.IsGPT) (hmon : T.IsMonoidal)
    (hfull : T.IsFullDimensional) (ξ : RegisterModel T Λ) :
    ∃! R : FrameRep (ZMod d) Λ, ξ.IsFrameRep R := by
  sorry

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
* the Lüders updates `ρ ↦ P ρ P` for the spectral projectors `P` of the `n`-qudit Weyl
  operators (`n → n`), and
* the deterministic effect (`n → 0`). -/
inductive IsMultiStabilizerProc : ∀ {m n : ℕ}, Proc (Reg d) m n → Prop
  | prep {n : ℕ} {ρ : Matrix (Reg d n) (Reg d n) ℂ}
      (hρ : IsPureStabilizerState (multiW : (Fin n → PhaseSpace d) → _) ρ) :
      IsMultiStabilizerProc (m := 0) (n := n) (prep ρ)
  | clifford {n : ℕ} {U : Matrix (Reg d n) (Reg d n) ℂ}
      (hU : IsClifford (multiW : (Fin n → PhaseSpace d) → _) U) :
      IsMultiStabilizerProc (m := n) (n := n) (superop U)
  | measure {n : ℕ} {a : Fin n → PhaseSpace d} {c : ℂ} {P : Matrix (Reg d n) (Reg d n) ℂ}
      (hP : IsEigenProj (multiW a) c P) : IsMultiStabilizerProc (m := n) (n := n) (superop P)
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

theorem multiStabilizerTheory_isGPT : (multiStabilizerTheory d).IsGPT := by
  sorry

theorem multiStabilizerTheory_isMonoidal : (multiStabilizerTheory d).IsMonoidal :=
  ⟨rfl, fun {_ _ _ _ f g} hf hg => by
    obtain ⟨h, hh, -⟩ := existsUnique_isTensor f g
    exact ⟨h, IsMultiStabilizerProc.tensor hf hg hh, hh⟩⟩

/-- The multi-qudit stabilizer subtheory is full-dimensional (tomographically local). -/
theorem multiStabilizerTheory_isFullDimensional :
    (multiStabilizerTheory d).IsFullDimensional := by
  sorry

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
    (R i).IsNonneg (quditStabilizer d) := by
  sorry

/-- **Theorem 1(a), multi-particle, existence.** In odd dimension, the `n`-qudit Gross
representation (the product of single-qudit Gross representations) is a nonnegative
quasiprobability representation of the `n`-qudit stabilizer subtheory. -/
theorem multi_gross_isNonneg (hd : Odd d) (n : ℕ) :
    ∃ R : FrameRep (ZMod d) (PhaseSpace d), (∀ a, R.F a = phasePoint a) ∧
      (Frame.pi fun _ : Fin n => R.toFrame).IsNonneg (multiStabilizer d n) := by
  sorry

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

/-! ### The main theorem, for diagram-preserving quasiprobability representations -/

section Abstract

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- If a nonnegative register model of the multi-qudit stabilizer subtheory is the frame
representation given by `R`, then the product frame is nonnegative on the states, effects and
transformations of every register. -/
theorem RegisterModel.pi_isNonneg_of_isNonneg {ξ : RegisterModel (multiStabilizerTheory d) Λ}
    (hξ : ξ.IsNonneg) {R : FrameRep (ZMod d) Λ} (hR : ξ.IsFrameRep R) (n : ℕ) :
    (Frame.pi fun _ : Fin n => R.toFrame).IsNonneg (multiStabilizer d n) := by
  sorry

/-- **Theorem 1(a), multi-particle, existence.** In odd dimension, Gross's representation is a
nonnegative and diagram-preserving quasiprobability representation of the multi-qudit
stabilizer subtheory. -/
theorem RegisterModel.exists_gross (hd : Odd d) :
    ∃ ξ : RegisterModel (multiStabilizerTheory d) (PhaseSpace d), ξ.IsNonneg ∧
      ∃ R : FrameRep (ZMod d) (PhaseSpace d), ξ.IsFrameRep R ∧ ∀ a, R.F a = phasePoint a := by
  sorry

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
