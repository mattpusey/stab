import Stab.FrameRep

/-!
# Tensor products

Tensor products of operators and of frames, registers of qudits, and the parallel composition
of processes between registers. Used for the multi-particle case in `Stab.MultiParticle`.
-/

open Matrix

namespace Stab

/-! ### Completeness relation of a frame -/

/-- Completeness relation of a frame. -/
def Frame.IsComplete {H Λ : Type*} [Fintype Λ] [DecidableEq H] (𝓕 : Frame H Λ) : Prop :=
  ∀ a b u v : H, ∑ l, 𝓕.D l b a * 𝓕.F l u v = (if u = a then 1 else 0) * (if v = b then 1 else 0)

theorem FrameRep.isComplete {H Λ : Type*} [Fintype H] [DecidableEq H] [DecidableEq Λ] [Fintype Λ]
    (R : FrameRep H Λ) : R.toFrame.IsComplete := by
  intro a b u v
  have h := congrFun (congrFun (R.eq_sum_trace_D_mul_smul_F (Matrix.single a b 1)) u) v
  rw [Matrix.sum_apply] at h
  simp only [trace_mul_single, Matrix.smul_apply, smul_eq_mul, MulOpposite.op_one, one_smul] at h
  rw [← h, Matrix.single_apply]
  clear h
  split_ifs <;> simp_all

theorem Frame.eq_sum_of_isComplete {H Λ : Type*} [Fintype H] [DecidableEq H] [Fintype Λ]
    (𝓕 : Frame H Λ) (h𝓕 : 𝓕.IsComplete) (M : Matrix H H ℂ) :
    M = ∑ l, (𝓕.D l * M).trace • 𝓕.F l := by
  ext u v
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, trace, diag, Matrix.mul_apply, Finset.sum_mul]
  have hc : ∀ y : H, ∑ l, ∑ x, 𝓕.D l y x * M x y * 𝓕.F l u v =
      ∑ x, ∑ l, 𝓕.D l y x * M x y * 𝓕.F l u v := fun y => Finset.sum_comm
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => hc y]
  have : ∀ x y : H, ∑ l, 𝓕.D l y x * M x y * 𝓕.F l u v =
      M x y * ((if u = x then 1 else 0) * (if v = y then 1 else 0)) := by
    intro x y
    rw [← h𝓕 x y u v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [this]
  simp [mul_ite, Finset.sum_ite_eq]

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
  ext x y
  simp [piTensor, conjTranspose_apply, star_prod]

variable [∀ i, Fintype (H i)]

theorem piTensor_mul [DecidableEq ι] (M N : ∀ i, Matrix (H i) (H i) ℂ) :
    piTensor M * piTensor N = piTensor fun i => M i * N i := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [piTensor, of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

theorem trace_piTensor [DecidableEq ι] (M : ∀ i, Matrix (H i) (H i) ℂ) :
    (piTensor M).trace = ∏ i, (M i).trace := by
  simp only [trace, diag, piTensor, of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem piTensor_one [DecidableEq ι] [∀ i, DecidableEq (H i)] :
    piTensor (fun i => (1 : Matrix (H i) (H i) ℂ)) = 1 := by
  ext x y
  simp only [piTensor, of_apply]
  rw [Matrix.one_apply]
  simp only [Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [∀ i, Fintype (H i)] in
/-- The product of complete frames is complete. -/
theorem Frame.pi_isComplete [DecidableEq ι] [∀ i, DecidableEq (H i)] [∀ i, Fintype (Λ i)]
    (𝓕 : ∀ i, Frame (H i) (Λ i)) (h : ∀ i, (𝓕 i).IsComplete) : (Frame.pi 𝓕).IsComplete := by
  intro a b u v
  simp only [Frame.pi, piTensor, of_apply]
  have : ∀ l : (∀ i, Λ i), (∏ i, (𝓕 i).D (l i) (b i) (a i)) * ∏ i, (𝓕 i).F (l i) (u i) (v i) =
      ∏ i, ((𝓕 i).D (l i) (b i) (a i) * (𝓕 i).F (l i) (u i) (v i)) :=
    fun l => (Finset.prod_mul_distrib).symm
  rw [Finset.sum_congr rfl fun l _ => this l]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun i (k : Λ i) => (𝓕 i).D k (b i) (a i) * (𝓕 i).F k (u i) (v i))]
  rw [Finset.prod_congr rfl fun i _ => h i (a i) (b i) (u i) (v i), Finset.prod_mul_distrib,
    Finset.prod_boole, Finset.prod_boole]
  simp only [Finset.mem_univ, forall_const, ← funext_iff]


/-- The product of frame representations is a frame representation of the composite system. -/
theorem FrameRep.exists_pi [DecidableEq ι] [∀ i, DecidableEq (Λ i)]
    (R : ∀ i, FrameRep (H i) (Λ i)) :
    ∃ R' : FrameRep (∀ i, H i) (∀ i, Λ i), R'.toFrame = Frame.pi fun i => (R i).toFrame := by
  classical
  let _ : ∀ i, Fintype (Λ i) := fun i =>
    have : Finite (Λ i) := (R i).linearIndependent_F.finite
    Fintype.ofFinite _
  have hc : (Frame.pi fun i => (R i).toFrame).IsComplete :=
    Frame.pi_isComplete _ fun i => (R i).isComplete
  refine ⟨{ toFrame := Frame.pi fun i => (R i).toFrame,
            F_isHermitian := ?_, D_isHermitian := ?_, span_F := ?_, trace_F := ?_,
            trace_D_mul_F := ?_ }, rfl⟩
  · intro l
    change (piTensor _)ᴴ = piTensor _
    rw [piTensor_conjTranspose]
    exact congrArg piTensor (funext fun i => (R i).F_isHermitian (l i))
  · intro l
    change (piTensor _)ᴴ = piTensor _
    rw [piTensor_conjTranspose]
    exact congrArg piTensor (funext fun i => (R i).D_isHermitian (l i))
  · intro M hM
    have hD : ∀ l, ((Frame.pi fun i => (R i).toFrame).D l).IsHermitian := by
      intro l
      change (piTensor _)ᴴ = piTensor _
      rw [piTensor_conjTranspose]
      exact congrArg piTensor (funext fun i => (R i).D_isHermitian (l i))
    have hre : ∀ l, ((Frame.pi fun i => (R i).toFrame).D l * M).trace =
        ((((Frame.pi fun i => (R i).toFrame).D l * M).trace.re : ℝ) : ℂ) := by
      intro l
      rw [eq_comm, ← Complex.conj_eq_iff_re]
      have := Matrix.trace_conjTranspose ((Frame.pi fun i => (R i).toFrame).D l * M)
      rw [conjTranspose_mul, hM.eq, (hD l).eq, trace_mul_comm] at this
      exact this.symm
    rw [Frame.eq_sum_of_isComplete _ hc M]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [hre l, Complex.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · intro l
    change (piTensor _).trace = 1
    rw [trace_piTensor]
    exact Finset.prod_eq_one fun i _ => (R i).trace_F (l i)
  · intro l l'
    change Matrix.trace (piTensor (fun i => (R i).D (l' i)) * piTensor (fun i => (R i).F (l i))) = _
    rw [piTensor_mul, trace_piTensor,
      Finset.prod_congr rfl fun i _ => (R i).trace_D_mul_F (l i) (l' i), Finset.prod_boole]
    simp only [Finset.mem_univ, forall_const, ← funext_iff]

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

section FinTensorLemmas

variable {α β R : Type*} {m n m' n' : ℕ}

theorem finTensor_apply [Mul R] (A : Matrix (Fin n → α) (Fin m → β) R)
    (B : Matrix (Fin n' → α) (Fin m' → β) R) (x y) :
    finTensor A B x y = A (fun i => x (Fin.castAdd n' i)) (fun i => y (Fin.castAdd m' i)) *
      B (fun j => x (Fin.natAdd n j)) (fun j => y (Fin.natAdd m j)) := rfl

variable [CommSemiring R]

theorem finTensor_add_left (A A' : Matrix (Fin n → α) (Fin m → β) R)
    (B : Matrix (Fin n' → α) (Fin m' → β) R) :
    finTensor (A + A') B = finTensor A B + finTensor A' B := by
  ext x y; simp [finTensor_apply, add_mul]

theorem finTensor_add_right (A : Matrix (Fin n → α) (Fin m → β) R)
    (B B' : Matrix (Fin n' → α) (Fin m' → β) R) :
    finTensor A (B + B') = finTensor A B + finTensor A B' := by
  ext x y; simp [finTensor_apply, mul_add]

theorem finTensor_smul_left (c : R) (A : Matrix (Fin n → α) (Fin m → β) R)
    (B : Matrix (Fin n' → α) (Fin m' → β) R) :
    finTensor (c • A) B = c • finTensor A B := by
  ext x y; simp [finTensor_apply, mul_assoc]

theorem finTensor_smul_right (c : R) (A : Matrix (Fin n → α) (Fin m → β) R)
    (B : Matrix (Fin n' → α) (Fin m' → β) R) :
    finTensor A (c • B) = c • finTensor A B := by
  ext x y; simp [finTensor_apply, mul_left_comm]

theorem finTensor_zero_left (B : Matrix (Fin n' → α) (Fin m' → β) R) :
    finTensor (0 : Matrix (Fin n → α) (Fin m → β) R) B = 0 := by
  ext x y; simp [finTensor_apply]

theorem finTensor_zero_right (A : Matrix (Fin n → α) (Fin m → β) R) :
    finTensor A (0 : Matrix (Fin n' → α) (Fin m' → β) R) = 0 := by
  ext x y; simp [finTensor_apply]

theorem finTensor_sum_left {κ : Type*} (s : Finset κ) (A : κ → Matrix (Fin n → α) (Fin m → β) R)
    (B : Matrix (Fin n' → α) (Fin m' → β) R) :
    finTensor (∑ k ∈ s, A k) B = ∑ k ∈ s, finTensor (A k) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finTensor_zero_left]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, finTensor_add_left, ih]

theorem finTensor_sum_right {κ : Type*} (s : Finset κ) (A : Matrix (Fin n → α) (Fin m → β) R)
    (B : κ → Matrix (Fin n' → α) (Fin m' → β) R) :
    finTensor A (∑ k ∈ s, B k) = ∑ k ∈ s, finTensor A (B k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finTensor_zero_right]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, finTensor_add_right, ih]

/-- A matrix unit on a composite register is the tensor product of matrix units. -/
theorem single_eq_finTensor [DecidableEq α] [DecidableEq β] (x : Fin (n + n') → α)
    (y : Fin (m + m') → β) (c c' : R) :
    single x y (c * c') = finTensor (single (fun i => x (Fin.castAdd n' i))
      (fun i => y (Fin.castAdd m' i)) c) (single (fun j => x (Fin.natAdd n j))
      (fun j => y (Fin.natAdd m j)) c') := by
  ext u v
  have hx : ∀ {k k' : ℕ} (x u : Fin (k + k') → α), x = u ↔
      ((fun i => x (Fin.castAdd k' i)) = fun i => u (Fin.castAdd k' i)) ∧
      ((fun j => x (Fin.natAdd k j)) = fun j => u (Fin.natAdd k j)) := by
    intro k k' x u
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← Fin.append_castAdd_natAdd (f := x), ← Fin.append_castAdd_natAdd (f := u), h1, h2]
  have hy : ∀ {k k' : ℕ} (x u : Fin (k + k') → β), x = u ↔
      ((fun i => x (Fin.castAdd k' i)) = fun i => u (Fin.castAdd k' i)) ∧
      ((fun j => x (Fin.natAdd k j)) = fun j => u (Fin.natAdd k j)) := by
    intro k k' x u
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← Fin.append_castAdd_natAdd (f := x), ← Fin.append_castAdd_natAdd (f := u), h1, h2]
  rw [finTensor_apply, single_apply, single_apply, single_apply]
  simp only [hx x u, hy y v]
  split_ifs <;> simp_all

end FinTensorLemmas

variable {d : ℕ} [NeZero d]

/-- `IsTensor h f g` says that the process `h` is the parallel composite `f ⊗ g` of the
processes `f` and `g`: it acts on product operators as `h (A ⊗ B) = f A ⊗ g B`. (Since product
operators span, this determines `h`.) -/
def IsTensor {m n m' n' : ℕ} (h : Proc (Reg d) (m + m') (n + n')) (f : Proc (Reg d) m n)
    (g : Proc (Reg d) m' n') : Prop :=
  ∀ (A : Matrix (Reg d m) (Reg d m) ℂ) (B : Matrix (Reg d m') (Reg d m') ℂ),
    h (finTensor A B) = finTensor (f A) (g B)

theorem IsTensor.eq {m n m' n' : ℕ} {f : Proc (Reg d) m n} {g : Proc (Reg d) m' n'}
    {h h' : Proc (Reg d) (m + m') (n + n')} (hh : IsTensor h f g) (hh' : IsTensor h' f g) :
    h = h' := by
  apply LinearMap.ext
  intro M
  rw [matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_one (M x y), single_eq_finTensor, hh, hh']

theorem exists_isTensor {m n m' n' : ℕ} (f : Proc (Reg d) m n) (g : Proc (Reg d) m' n') :
    ∃ h : Proc (Reg d) (m + m') (n + n'), IsTensor h f g := by
  refine ⟨∑ a : Reg d m, ∑ b : Reg d m, ∑ a' : Reg d m', ∑ b' : Reg d m',
    (entryLinearMap ℂ ℂ (Fin.append a a') (Fin.append b b')).smulRight
      (finTensor (f (single a b 1)) (g (single a' b' 1))), ?_⟩
  intro A B
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply,
    entryLinearMap_apply, finTensor_apply, Fin.append_left, Fin.append_right]
  conv_rhs => rw [matrix_eq_sum_single A, matrix_eq_sum_single B]
  simp only [map_sum, finTensor_sum_left, finTensor_sum_right]
  have hs : ∀ {k : ℕ} (a b : Reg d k) (c : ℂ), single a b c = c • single a b 1 := by
    intro k a b c; rw [smul_single, smul_eq_mul, mul_one]
  simp only [hs _ _ (A _ _), hs _ _ (B _ _), map_smul, finTensor_smul_left,
    finTensor_smul_right, smul_smul]
  have key : ∀ F : Reg d m → Reg d m → Reg d m' → Reg d m' → Matrix (Reg d (n + n'))
      (Reg d (n + n')) ℂ, ∑ a', ∑ b', ∑ a, ∑ b, F a b a' b' = ∑ a, ∑ b, ∑ a', ∑ b', F a b a' b' := by
    intro F
    calc ∑ a', ∑ b', ∑ a, ∑ b, F a b a' b' = ∑ a', ∑ a, ∑ b', ∑ b, F a b a' b' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a', ∑ a, ∑ b, ∑ b', F a b a' b' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ a', ∑ b, ∑ b', F a b a' b' := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ a', ∑ b', F a b a' b' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [key fun a b a' b' => (B a' b' * A a b) • finTensor (f (single a b 1)) (g (single a' b' 1))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [mul_comm]

/-- The parallel composite of two processes exists and is unique. -/
theorem existsUnique_isTensor {m n m' n' : ℕ} (f : Proc (Reg d) m n) (g : Proc (Reg d) m' n') :
    ∃! h : Proc (Reg d) (m + m') (n + n'), IsTensor h f g := by
  obtain ⟨h, hh⟩ := exists_isTensor f g
  exact ⟨h, hh, fun h' hh' => hh'.eq hh⟩

end Registers

end Stab
