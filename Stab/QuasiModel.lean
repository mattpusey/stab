import Stab.FrameRep

/-!
# Diagram-preserving quasiprobability representations and the structure theorem

This file formalises, for subtheories of quantum theory, the notion of a *diagram-preserving
quasiprobabilistic model* of a GPT (the definition "Quasiprobabilistic models of GPTs" of
Schmid, Selby, Pusey and Spekkens, arXiv:2005.07161) and states the *structure theorem* (the
theorem of the section "Structure theorem" there, with its corollary on the dimension and the
proposition "Diagram-preserving quasiprobabilistic models are exact frame representations"):
every such model of a full-dimensional theory is an exact (minimal) frame representation. The
paper being formalised cites these as Corollary VI.2 of arXiv:2005.07161.

A quasiprobabilistic model `ξ` of a process theory `T` assigns to every system `s` a finite
sample space `Λ s`, and to every process `f : s → t` a real matrix `ξ f` (a "quasisubstochastic
map" from `Λ s` to `Λ t`), such that:

* **diagram preservation** (sequential): `ξ id = 1` and `ξ (g ∘ f) = ξ g * ξ f`; the trivial
  system is represented by the one-point sample space;
* **deterministic effect preservation**: discarding is represented by marginalisation;
* **empirical adequacy**: closed diagrams (processes `I → I`) are represented by their
  probability;
* **convex-linearity**: mixtures and coarse-grainings are preserved.

States `ρ` are the processes `prep ρ : I → s`, so `ξ (prep ρ)` is a column vector, a
quasiprobability distribution on `Λ s`; effects `E` are the processes `meas E : s → I`, so
`ξ (meas E)` is a row vector, a response function. Diagram preservation with respect to
*parallel* composition is treated in `Stab.MultiParticle`.

The model is *nonnegative* if all these matrices have nonnegative entries. By the results of
the section "Three equivalent notions of classicality" of arXiv:2005.07161 (not formalised), nonnegative quasiprobabilistic models of the
GPT are the same thing as ontological models of the GPT, and correspond one-to-one to
generalised-noncontextual ontological models of the operational theory.
-/

open Matrix

namespace Stab

/-! ### Auxiliary linear algebra on Hermitian operators -/

section Aux

open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace QMAux
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem trace_mul_real {X M : Matrix K K ℂ} (hX : X.IsHermitian) (hM : M.IsHermitian) :
    (((X * M).trace.re : ℝ) : ℂ) = (X * M).trace := by
  have h : star (X * M).trace = (X * M).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hX.eq, hM.eq, trace_mul_comm]
  apply Complex.ext <;> simp
  have := congrArg Complex.im h
  simp at this
  linarith

theorem eq_zero_of_trace_mul_herm {Y : Matrix K K ℂ}
    (h : ∀ M : Matrix K K ℂ, M.IsHermitian → (Y * M).trace = 0) : Y = 0 := by
  have h1 := h (Y + Yᴴ) (by simp [IsHermitian, add_comm])
  have h2 := h (Complex.I • (Y - Yᴴ)) (by
    simp only [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I]
    rw [neg_smul, ← smul_neg, neg_sub])
  rw [Matrix.mul_add, trace_add] at h1
  rw [Matrix.mul_smul, trace_smul, Matrix.mul_sub, trace_sub, smul_eq_mul,
    mul_eq_zero] at h2
  have h3 : (Y * Yᴴ).trace = 0 := by
    rcases h2 with h2 | h2
    · simp at h2
    · linear_combination (h1 - h2) / 2
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp h3

theorem herm_induction {S : Set (Matrix K K ℂ)}
    (hS : ∀ M : Matrix K K ℂ, M.IsHermitian → M ∈ Submodule.span ℝ S)
    {p : Matrix K K ℂ → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (a : ℝ) x, p x → p (a • x)) (hmem : ∀ x ∈ S, p x) :
    ∀ M : Matrix K K ℂ, M.IsHermitian → p M := fun M hM =>
  Submodule.span_induction (p := fun x _ => p x) hmem h0 (fun x y _ _ => hadd x y)
    (fun a x _ => hsmul a x) (hS M hM)

/-- Nondegeneracy of the trace form on Hermitian operators, tested on a spanning set. -/
theorem eq_zero_of_re_trace {S : Set (Matrix K K ℂ)}
    (hS : ∀ M : Matrix K K ℂ, M.IsHermitian → M ∈ Submodule.span ℝ S)
    {X : Matrix K K ℂ} (hX : X.IsHermitian) (h : ∀ x ∈ S, (X * x).trace.re = 0) : X = 0 := by
  have h' : ∀ M : Matrix K K ℂ, M.IsHermitian → (X * M).trace.re = 0 :=
    herm_induction hS (p := fun M => (X * M).trace.re = 0) (by simp)
      (fun x y hx hy => by simp [Matrix.mul_add, hx, hy])
      (fun a x hx => by simp [hx]) h
  apply eq_zero_of_trace_mul_herm
  intro M hM
  rw [← trace_mul_real hX hM, h' M hM]
  simp

theorem eq_of_re_trace {S : Set (Matrix K K ℂ)}
    (hS : ∀ M : Matrix K K ℂ, M.IsHermitian → M ∈ Submodule.span ℝ S)
    {X Y : Matrix K K ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : ∀ x ∈ S, (X * x).trace.re = (Y * x).trace.re) : X = Y := by
  have := eq_zero_of_re_trace hS (hX.sub hY) (fun x hx => by
    simp [Matrix.sub_mul, h x hx])
  exact sub_eq_zero.mp this

theorem linmap_ext_herm {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f g : Matrix K K ℂ →ₗ[ℂ] W} (h : ∀ M : Matrix K K ℂ, M.IsHermitian → f M = g M) :
    f = g := by
  ext M
  have hA : ((1/2 : ℂ) • (M + Mᴴ)).IsHermitian := by
    simp [IsHermitian, conjTranspose_smul, add_comm]
  have hB : ((-Complex.I/2) • (M - Mᴴ)).IsHermitian := by
    simp only [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [← neg_sub, smul_neg, ← neg_smul]
    congr 1
    simp [Complex.ext_iff]; norm_num
  have hM : M = (1/2 : ℂ) • (M + Mᴴ) + Complex.I • ((-Complex.I/2) • (M - Mᴴ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  set A := (1/2 : ℂ) • (M + Mᴴ)
  set B := (-Complex.I/2) • (M - Mᴴ)
  have e1 : f M = f A + Complex.I • f B := by
    conv_lhs => rw [hM]
    rw [map_add, map_smul f Complex.I]
  have e2 : g M = g A + Complex.I • g B := by
    conv_lhs => rw [hM]
    rw [map_add, map_smul g Complex.I]
  rw [e1, e2, h _ hA, h _ hB]

theorem isHermitian_sum_smul {α : Type*} (s : Finset α) (c : α → ℝ) (A : α → Matrix K K ℂ)
    (hA : ∀ i, (A i).IsHermitian) : (∑ i ∈ s, c i • A i).IsHermitian := by
  simp [IsHermitian, conjTranspose_sum, (hA _).eq]

theorem re_trace_mul_sum_smul {α : Type*} (s : Finset α) (c : α → ℝ) (X : Matrix K K ℂ)
    (A : α → Matrix K K ℂ) :
    (X * ∑ i ∈ s, c i • A i).trace.re = ∑ i ∈ s, c i * (X * A i).trace.re := by
  simp [Matrix.mul_sum, trace_sum]

theorem re_trace_sum_smul_mul {α : Type*} (s : Finset α) (c : α → ℝ) (X : Matrix K K ℂ)
    (A : α → Matrix K K ℂ) :
    ((∑ i ∈ s, c i • A i) * X).trace.re = ∑ i ∈ s, c i * (A i * X).trace.re := by
  simp [Matrix.sum_mul, trace_sum]

/-- A spanning set of Hermitian operators contains a finite spanning family with a dual
family, giving two expansions of every Hermitian operator. -/
theorem exists_dual {S : Set (Matrix K K ℂ)} (hSH : ∀ x ∈ S, x.IsHermitian)
    (hS : ∀ M : Matrix K K ℂ, M.IsHermitian → M ∈ Submodule.span ℝ S) :
    ∃ (n : ℕ) (e G : Fin n → Matrix K K ℂ), (∀ i, e i ∈ S) ∧ (∀ i, (G i).IsHermitian) ∧
      (∀ M : Matrix K K ℂ, M.IsHermitian → M = ∑ i, (G i * M).trace.re • e i) ∧
      (∀ M : Matrix K K ℂ, M.IsHermitian → M = ∑ i, (e i * M).trace.re • G i) := by
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ S
  have hfin : b.Finite := hbli.set_finite_of_isNoetherian
  let := hfin.fintype
  let eqv := Fintype.equivFin b
  let e : Fin (Fintype.card b) → Matrix K K ℂ := fun i => (eqv.symm i : Matrix K K ℂ)
  have hli : LinearIndependent ℝ e := hbli.comp eqv.symm eqv.symm.injective
  have hrange : Set.range e = b := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (eqv.symm i).2
    · intro hx; exact ⟨eqv ⟨x, hx⟩, by simp [e]⟩
  have heS : ∀ i, e i ∈ S := fun i => hbS (eqv.symm i).2
  have heH : ∀ i, (e i).IsHermitian := fun i => hSH _ (heS i)
  have hspan : ∀ M : Matrix K K ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range e) := by
    intro M hM; rw [hrange, hbspan]; exact hS M hM
  obtain ⟨G, ⟨hG, hdual⟩, -⟩ := FrameRep.existsUnique_dual e heH hli hspan
  have h1 : ∀ M : Matrix K K ℂ, M.IsHermitian → M = ∑ i, (G i * M).trace.re • e i := by
    intro M hM
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan M hM)
    have hck : ∀ k, (G k * M).trace.re = c k := by
      intro k
      rw [← hc, re_trace_mul_sum_smul]
      simp [hdual, apply_ite Complex.re]
    simp_rw [hck]; exact hc.symm
  refine ⟨_, e, G, heS, hG, h1, ?_⟩
  intro M hM
  have hrS : ∀ M : Matrix K K ℂ, M.IsHermitian → M ∈ Submodule.span ℝ (Set.range e) := hspan
  refine eq_of_re_trace hrS hM (isHermitian_sum_smul _ _ _ hG) ?_
  rintro _ ⟨k, rfl⟩
  rw [re_trace_sum_smul_mul]
  simp [hdual, trace_mul_comm M, apply_ite Complex.re]

/-- A function on a spanning set of Hermitian operators which respects all real linear
relations is of the form `x ↦ re tr (X x)` for a Hermitian `X`. -/
theorem exists_rep {S : Set (Matrix K K ℂ)} (hSH : ∀ x ∈ S, x.IsHermitian)
    (hS : ∀ M : Matrix K K ℂ, M.IsHermitian → M ∈ Submodule.span ℝ S)
    (φ : Matrix K K ℂ → ℝ)
    (hφ : ∀ (n : ℕ) (x : Fin n → Matrix K K ℂ) (c : Fin n → ℝ), (∀ i, x i ∈ S) →
      ∑ i, c i • x i = 0 → ∑ i, c i * φ (x i) = 0) :
    ∃ X : Matrix K K ℂ, X.IsHermitian ∧ ∀ x ∈ S, φ x = (X * x).trace.re := by
  obtain ⟨n, e, G, heS, hG, h1, -⟩ := exists_dual hSH hS
  refine ⟨∑ i, φ (e i) • G i, isHermitian_sum_smul _ _ _ hG, fun x hx => ?_⟩
  have := hφ (n + 1) (Fin.cons x e) (Fin.cons 1 (fun i => -(G i * x).trace.re))
    (fun i => Fin.cases hx heS i) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, Finset.sum_neg_distrib]
      rw [← h1 x (hSH x hx)]
      exact add_neg_cancel x)
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib] at this
  rw [re_trace_sum_smul_mul]
  linarith [this, show ∑ i, φ (e i) * (G i * x).trace.re = ∑ i, (G i * x).trace.re * φ (e i)
    from Finset.sum_congr rfl fun i _ => mul_comm _ _]

section Maps
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

theorem prep_sum_smul {α : Type*} (u : Finset α) (c : α → ℝ) (x : α → Matrix B B ℂ) :
    (prep (∑ i ∈ u, c i • x i) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) =
      ∑ i ∈ u, c i • (prep (x i) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) := by
  ext M : 1
  simp [Finset.smul_sum, smul_comm (M.trace)]

theorem meas_sum_smul {α : Type*} (u : Finset α) (c : α → ℝ) (x : α → Matrix A A ℂ) :
    (meas (∑ i ∈ u, c i • x i) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) =
      ∑ i ∈ u, c i • (meas (x i) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) := by
  ext M : 1
  simp [Finset.sum_mul, trace_sum, Finset.sum_smul, mul_smul, Complex.coe_smul]

@[simp] theorem prep_zero' : (prep (0 : Matrix B B ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) = 0 := by
  ext M : 1; simp

@[simp] theorem meas_zero' : (meas (0 : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) = 0 := by
  ext M : 1; simp

end Maps

end QMAux

end Aux

variable {ι : Type*} {H : ι → Type*} [∀ s, Fintype (H s)] [∀ s, DecidableEq (H s)]

/-- A *diagram-preserving quasiprobabilistic model* of the process theory `T`, with sample space
`Λ s` for the system `s` (the definition "Quasiprobabilistic models of GPTs" of
arXiv:2005.07161).

`ξ` is a function on all linear maps, but only its values on the processes of `T` are
constrained (or meaningful). -/
structure QuasiModel (T : ProcessTheory H) (Λ : ι → Type*) [∀ s, Fintype (Λ s)]
    [∀ s, DecidableEq (Λ s)] where
  /-- The quasistochastic matrix `ξ f (λ' | λ)` representing a process `f : s → t`. -/
  ξ : ∀ {s t : ι}, Proc H s t → Matrix (Λ t) (Λ s) ℝ
  /-- Diagram preservation: the trivial system has a one-point sample space. -/
  unique_I : Nonempty (Unique (Λ T.I))
  /-- Diagram preservation: identities. -/
  map_id : ∀ s, ξ (LinearMap.id : Proc H s s) = 1
  /-- Diagram preservation: sequential composition. -/
  map_comp : ∀ {s t u} {g : Proc H t u} {f : Proc H s t},
    g ∈ T.procs t u → f ∈ T.procs s t → ξ (g ∘ₗ f) = ξ g * ξ f
  /-- The deterministic effect is represented by marginalisation over the sample space. -/
  map_discard : ∀ (s) (l' : Λ T.I) (l : Λ s), ξ (discard : Proc H s T.I) l' l = 1
  /-- Empirical adequacy: a closed diagram is represented by its probability. -/
  map_scalar : ∀ {c : Proc H T.I T.I}, c ∈ T.procs T.I T.I →
    ∀ l' l : Λ T.I, ξ c l' l = (c 1).trace.re
  /-- Convex-linearity: mixtures are preserved. -/
  map_mix : ∀ {s t} {f g : Proc H s t} {p : ℝ}, 0 ≤ p → p ≤ 1 →
    f ∈ T.procs s t → g ∈ T.procs s t → ξ (p • f + (1 - p) • g) = p • ξ f + (1 - p) • ξ g
  /-- Convex-linearity: coarse-grainings are preserved. -/
  map_add : ∀ {s t} {f g : Proc H s t}, f ∈ T.procs s t → g ∈ T.procs s t →
    f + g ∈ T.procs s t → ξ (f + g) = ξ f + ξ g

namespace QuasiModel

variable {T : ProcessTheory H} {Λ : ι → Type*} [∀ s, Fintype (Λ s)] [∀ s, DecidableEq (Λ s)]

/-- A quasiprobabilistic model is *nonnegative* (a positive quasiprobabilistic model) if every
process of the theory is represented by a matrix with nonnegative entries, i.e. by a
substochastic map. Such a model is an ontological model of the GPT, equivalently a
generalised-noncontextual ontological model of the operational theory. -/
def IsNonneg (ξ : QuasiModel T Λ) : Prop :=
  ∀ ⦃s t⦄ ⦃f : Proc H s t⦄, f ∈ T.procs s t → ∀ l' l, 0 ≤ ξ.ξ f l' l

/-- The model `ξ` *is the frame representation* given by the minimal frames `R s`: every process
`f : s → t` of the theory is represented by `ξ f (λ' | λ) = tr (D_λ' f(F_λ))`
(Eq. (4) of the paper). -/
def IsFrameRep (ξ : QuasiModel T Λ) (R : ∀ s, FrameRep (H s) (Λ s)) : Prop :=
  ∀ ⦃s t⦄ ⦃f : Proc H s t⦄, f ∈ T.procs s t →
    ∀ l' l, ξ.ξ f l' l = ((R t).D l' * f ((R s).F l)).trace.re

/-! ### Auxiliary results for the structure theorem -/

open QMAux


theorem map_zero (hT : T.IsGPT) (ξ : QuasiModel T Λ) {s t : ι} :
    ξ.ξ (0 : Proc H s t) = 0 := by
  have h := ξ.map_add (hT.zero_mem s t) (hT.zero_mem s t) (by rw [add_zero]; exact hT.zero_mem s t)
  rw [add_zero] at h
  have : ξ.ξ (0 : Proc H s t) + ξ.ξ 0 = ξ.ξ 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

/-- Subconvex combinations of processes are processes, and are preserved by `ξ`. -/
theorem sum_smul_mem (hT : T.IsGPT) (ξ : QuasiModel T Λ) {s t : ι} {α : Type*} (u : Finset α)
    (g : α → Proc H s t) (a : α → ℝ) (hg : ∀ i ∈ u, g i ∈ T.procs s t)
    (ha : ∀ i ∈ u, 0 ≤ a i) (h1 : ∑ i ∈ u, a i ≤ 1) :
    (∑ i ∈ u, a i • g i) ∈ T.procs s t ∧
      ξ.ξ (∑ i ∈ u, a i • g i) = ∑ i ∈ u, a i • ξ.ξ (g i) := by
  classical
  induction u using Finset.induction_on generalizing a with
  | empty => simp [map_zero hT, hT.zero_mem]
  | insert j u hj ih =>
    rw [Finset.sum_insert hj] at h1 ⊢
    rw [Finset.sum_insert hj]
    have haj := ha j (Finset.mem_insert_self _ _)
    have hau : ∀ i ∈ u, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hgj := hg j (Finset.mem_insert_self _ _)
    have hgu : ∀ i ∈ u, g i ∈ T.procs s t := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ u, a i := Finset.sum_nonneg hau
    rcases eq_or_lt_of_le (show a j ≤ 1 by linarith) with h | h
    · have hz : ∀ i ∈ u, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hau).mp (by linarith)
      have e1 : ∑ i ∈ u, a i • g i = 0 := Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      have e2 : ∑ i ∈ u, a i • ξ.ξ (g i) = 0 := Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      rw [e1, e2, h]
      simp [hgj]
    · have hq : 0 < 1 - a j := by linarith
      obtain ⟨hm, hξ⟩ := ih (fun i => a i / (1 - a j)) hgu
        (fun i hi => div_nonneg (hau i hi) hq.le)
        (by rw [← Finset.sum_div, div_le_one hq]; linarith)
      have e1 : ∑ i ∈ u, a i • g i = (1 - a j) • ∑ i ∈ u, (a i / (1 - a j)) • g i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hq.ne']
      have e2 : ∑ i ∈ u, a i • ξ.ξ (g i) =
          (1 - a j) • ∑ i ∈ u, (a i / (1 - a j)) • ξ.ξ (g i) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hq.ne']
      rw [e1, e2]
      exact ⟨hT.mix_mem haj h.le hgj hm, by rw [ξ.map_mix haj h.le hgj hm, hξ]⟩

/-- `ξ` respects every real linear relation among processes of the theory. -/
theorem sum_smul_map_eq_zero (hT : T.IsGPT) (ξ : QuasiModel T Λ) {s t : ι} {α : Type*}
    [Fintype α] (g : α → Proc H s t) (c : α → ℝ) (hg : ∀ i, g i ∈ T.procs s t)
    (h : ∑ i, c i • g i = 0) : ∑ i, c i • ξ.ξ (g i) = 0 := by
  set a : α → ℝ := fun i => max (c i) 0
  set b : α → ℝ := fun i => max (-c i) 0
  have hc : ∀ i, c i = a i - b i := fun i => (max_zero_sub_eq_self (c i)).symm
  have ha : ∀ i, 0 ≤ a i := fun i => le_max_right _ _
  have hb : ∀ i, 0 ≤ b i := fun i => le_max_right _ _
  have hsa : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hsb : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
  set N := ∑ i, a i + ∑ i, b i + 1
  have hN : 0 < N := by positivity
  set ε := 1 / N
  have hε : 0 < ε := by positivity
  have hεa : ∑ i, ε * a i ≤ 1 := by
    rw [← Finset.mul_sum, div_mul_eq_mul_div, one_mul, div_le_one hN]; linarith
  have hεb : ∑ i, ε * b i ≤ 1 := by
    rw [← Finset.mul_sum, div_mul_eq_mul_div, one_mul, div_le_one hN]; linarith
  have hab : ∑ i, a i • g i = ∑ i, b i • g i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]; exact (sub_smul _ _ _).symm
  obtain ⟨-, h1⟩ := sum_smul_mem hT ξ Finset.univ g (fun i => ε * a i) (fun i _ => hg i)
    (fun i _ => by have := ha i; positivity) hεa
  obtain ⟨-, h2⟩ := sum_smul_mem hT ξ Finset.univ g (fun i => ε * b i) (fun i _ => hg i)
    (fun i _ => by have := hb i; positivity) hεb
  simp only [← smul_smul, ← Finset.smul_sum] at h1 h2
  rw [hab, h2] at h1
  have h3 := smul_right_injective _ hε.ne' h1
  rw [← sub_eq_zero.mpr h3.symm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hc i, sub_smul]

theorem map_sum_smul (hT : T.IsGPT) (ξ : QuasiModel T Λ) {s t : ι} {α : Type*}
    [Fintype α] {f : Proc H s t} (hf : f ∈ T.procs s t) (g : α → Proc H s t) (c : α → ℝ)
    (hg : ∀ i, g i ∈ T.procs s t) (h : f = ∑ i, c i • g i) :
    ξ.ξ f = ∑ i, c i • ξ.ξ (g i) := by
  have := sum_smul_map_eq_zero hT ξ (fun o : Option α => o.elim f g)
    (fun o => o.elim 1 fun i => -c i) (fun o => by cases o <;> simp [hf, hg])
    (by
      rw [Fintype.sum_option]
      simp only [Option.elim, one_smul]
      rw [h, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← add_smul, add_neg_cancel, zero_smul])
  simp only [Fintype.sum_option, Option.elim, one_smul, neg_smul, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.mp this

/-! ### The trivial system -/

theorem trace_one_I (hT : T.IsGPT) : (1 : Matrix (H T.I) (H T.I) ℂ).trace = 1 := by
  obtain ⟨u⟩ := hT.unique_I
  simp [trace_one, Fintype.card_unique]

theorem eq_trace_smul_one_I (hT : T.IsGPT) (M : Matrix (H T.I) (H T.I) ℂ) :
    M = M.trace • (1 : Matrix (H T.I) (H T.I) ℂ) := by
  obtain ⟨u⟩ := hT.unique_I
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simp [trace]

theorem frameRep_F_I (hT : T.IsGPT) {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ']
    (R : FrameRep (H T.I) Λ') (l : Λ') : R.F l = 1 := by
  rw [eq_trace_smul_one_I hT (R.F l), R.trace_F, one_smul]

theorem frameRep_trace_D_I (hT : T.IsGPT) {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ']
    (R : FrameRep (H T.I) Λ') (l : Λ') : (R.D l).trace = 1 := by
  have := R.trace_D_mul_F l l
  rw [frameRep_F_I hT, Matrix.mul_one] at this
  simpa using this

theorem frameRep_D_I (hT : T.IsGPT) {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ']
    (R : FrameRep (H T.I) Λ') (l : Λ') : R.D l = 1 := by
  rw [eq_trace_smul_one_I hT (R.D l), frameRep_trace_D_I hT, one_smul]

theorem states_isHermitian (hT : T.IsGPT) {s : ι} {ρ : Matrix (H s) (H s) ℂ}
    (hρ : ρ ∈ (T.subtheory s).states) : ρ.IsHermitian := by
  have := hT.isHermitian hρ 1 isHermitian_one
  rwa [prep_apply, trace_one_I hT, one_smul] at this

theorem effects_isHermitian (hT : T.IsGPT) {s : ι} {E : Matrix (H s) (H s) ℂ}
    (hE : E ∈ (T.subtheory s).effects) : E.IsHermitian := by
  obtain ⟨u⟩ := hT.unique_I
  have hreal : ∀ M : Matrix (H s) (H s) ℂ, M.IsHermitian → star (E * M).trace = (E * M).trace := by
    intro M hM
    have h := (hT.isHermitian hE M hM).eq
    have := congrFun (congrFun h default) default
    simpa [meas_apply] using this
  have : Eᴴ - E = 0 := by
    apply eq_zero_of_trace_mul_herm
    intro M hM
    rw [Matrix.sub_mul, trace_sub, ← hreal M hM, ← trace_conjTranspose, conjTranspose_mul,
      hM.eq, trace_mul_comm, sub_self]
  exact sub_eq_zero.mp this

theorem meas_comp_prep_one (hT : T.IsGPT) {s : ι} (ρ E : Matrix (H s) (H s) ℂ) :
    (((meas E : Proc H s T.I) ∘ₗ (prep ρ : Proc H T.I s)) 1).trace = (E * ρ).trace := by
  simp [trace_one_I hT]

theorem prep_comp_meas_apply (hT : T.IsGPT) {s t : ι} (ρ : Matrix (H t) (H t) ℂ)
    (E M : Matrix (H s) (H s) ℂ) :
    ((prep ρ : Proc H T.I t) ∘ₗ (meas E : Proc H s T.I)) M = (E * M).trace • ρ := by
  simp [trace_one_I hT]

/-! ### Existence -/

theorem exists_isFrameRep (hT : T.IsGPT) (hfull : T.IsFullDimensional) (ξ : QuasiModel T Λ) :
    ∃ R : ∀ s, FrameRep (H s) (Λ s), ξ.IsFrameRep R := by
  obtain ⟨u⟩ := ξ.unique_I
  -- the representation of effects
  have hFex : ∀ s (l : Λ s), ∃ X : Matrix (H s) (H s) ℂ, X.IsHermitian ∧
      ∀ E ∈ (T.subtheory s).effects,
        ξ.ξ (meas E : Proc H s T.I) default l = (X * E).trace.re := by
    intro s l
    refine exists_rep (fun _ hx => effects_isHermitian hT hx) (hfull.span_effects s)
      (fun E => ξ.ξ (meas E : Proc H s T.I) default l) ?_
    intro n x c hx hsum
    have := sum_smul_map_eq_zero hT ξ (fun i => (meas (x i) : Proc H s T.I)) c hx (by
      rw [← meas_sum_smul, hsum, meas_zero'])
    have := congrFun (congrFun this default) l
    simpa [Matrix.sum_apply] using this
  -- the representation of states
  have hDex : ∀ s (l : Λ s), ∃ X : Matrix (H s) (H s) ℂ, X.IsHermitian ∧
      ∀ ρ ∈ (T.subtheory s).states,
        ξ.ξ (prep ρ : Proc H T.I s) l default = (X * ρ).trace.re := by
    intro s l
    refine exists_rep (fun _ hx => states_isHermitian hT hx) (hfull.span_states s)
      (fun ρ => ξ.ξ (prep ρ : Proc H T.I s) l default) ?_
    intro n x c hx hsum
    have := sum_smul_map_eq_zero hT ξ (fun i => (prep (x i) : Proc H T.I s)) c hx (by
      rw [← prep_sum_smul, hsum, prep_zero'])
    have := congrFun (congrFun this l) default
    simpa [Matrix.sum_apply] using this
  choose F hFH hFE using hFex
  choose D hDH hDρ using hDex
  -- normalisation
  have htrF : ∀ s l, (F s l).trace = 1 := by
    intro s l
    have h := hFE s l 1 (hT.discard_mem s)
    rw [ξ.map_discard] at h
    rw [← Matrix.mul_one (F s l), ← trace_mul_real (hFH s l) isHermitian_one, ← h]
    simp
  -- empirical adequacy
  have hadeq : ∀ s, ∀ ρ ∈ (T.subtheory s).states, ∀ E ∈ (T.subtheory s).effects,
      (E * ρ).trace.re = ∑ l, (F s l * E).trace.re * (D s l * ρ).trace.re := by
    intro s ρ hρ E hE
    have h1 := ξ.map_scalar (hT.comp_mem hE hρ) default default
    rw [ξ.map_comp hE hρ, Matrix.mul_apply, meas_comp_prep_one hT] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun l _ => by rw [hFE s l E hE, hDρ s l ρ hρ]
  -- the `F` span
  have hρF : ∀ s, ∀ ρ ∈ (T.subtheory s).states, ρ = ∑ l, (D s l * ρ).trace.re • F s l := by
    intro s ρ hρ
    refine eq_of_re_trace (hfull.span_effects s) (states_isHermitian hT hρ)
      (isHermitian_sum_smul _ _ _ (hFH s)) fun E hE => ?_
    rw [re_trace_sum_smul_mul, trace_mul_comm ρ, hadeq s ρ hρ E hE]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hspanF : ∀ s (M : Matrix (H s) (H s) ℂ), M.IsHermitian →
      M ∈ Submodule.span ℝ (Set.range (F s)) := by
    intro s M hM
    have : Submodule.span ℝ (T.subtheory s).states ≤ Submodule.span ℝ (Set.range (F s)) :=
      Submodule.span_le.mpr fun ρ hρ => by
        rw [SetLike.mem_coe, hρF s ρ hρ]
        exact Submodule.sum_mem _ fun l _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    exact this (hfull.span_states s M hM)
  -- every process is represented by `tr (D_λ' f(F_λ))`
  have hkey : ∀ s t (f : Proc H s t), f ∈ T.procs s t → ∀ l' l,
      ξ.ξ f l' l = (D t l' * f (F s l)).trace.re := by
    intro s t f hf l' l
    obtain ⟨n, ρ, G', hρS, -, hρexp, -⟩ :=
      exists_dual (fun _ hx => states_isHermitian hT hx) (hfull.span_states t)
    obtain ⟨m, E, G, hES, hGH, -, hEexp⟩ :=
      exists_dual (fun _ hx => effects_isHermitian hT hx) (hfull.span_effects s)
    let r : Fin n × Fin m → ℝ := fun p => (G' p.1 * f (G p.2)).trace.re
    have hdec : ∀ M : Matrix (H s) (H s) ℂ, M.IsHermitian →
        f M = ∑ p : Fin n × Fin m, (r p * (E p.2 * M).trace.re) • ρ p.1 := by
      intro M hM
      conv_lhs => rw [hEexp M hM]
      rw [map_sum, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul_of_tower, hρexp (f (G j)) (hT.isHermitian hf _ (hGH j)), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    have hfeq : f = ∑ p : Fin n × Fin m,
        r p • ((prep (ρ p.1) : Proc H T.I t) ∘ₗ (meas (E p.2) : Proc H s T.I)) := by
      apply linmap_ext_herm
      intro M hM
      rw [hdec M hM, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [LinearMap.smul_apply, prep_comp_meas_apply hT,
        ← trace_mul_real (effects_isHermitian hT (hES p.2)) hM, mul_smul, Complex.coe_smul, Complex.ofReal_re]
    have hξ := map_sum_smul hT ξ hf _ r (fun p => hT.comp_mem (hρS p.1) (hES p.2)) hfeq
    rw [hξ, hdec (F s l) (hFH s l), re_trace_mul_sum_smul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_apply, ξ.map_comp (hρS p.1) (hES p.2), Matrix.mul_apply,
      Fintype.sum_unique, hDρ t l' _ (hρS p.1), hFE s l _ (hES p.2), trace_mul_comm (E p.2),
      smul_eq_mul]
    ring
  -- duality
  have hdual : ∀ s (l l' : Λ s), (D s l' * F s l).trace = if l = l' then 1 else 0 := by
    intro s l l'
    have h := hkey s s LinearMap.id (hT.id_mem s) l' l
    rw [ξ.map_id, LinearMap.id_apply] at h
    rw [← trace_mul_real (hDH s l') (hFH s l), ← h, Matrix.one_apply]
    by_cases hl : l = l' <;> simp [hl, eq_comm]
  exact ⟨fun s => ⟨⟨F s, D s⟩, hFH s, hDH s, hspanF s, htrF s, hdual s⟩,
    fun s t f hf l' l => hkey s t f hf l' l⟩

/-! ### Uniqueness -/

theorem frameRep_ext' {K Λ' : Type*} [Fintype K] [DecidableEq Λ'] {R R' : FrameRep K Λ'}
    (hF : R.F = R'.F) (hD : R.D = R'.D) : R = R' := by
  rcases R with ⟨⟨F, D⟩, _⟩
  rcases R' with ⟨⟨F', D'⟩, _⟩
  simp only at hF hD
  subst hF hD
  rfl

theorem isFrameRep_meas (hT : T.IsGPT) {ξ : QuasiModel T Λ} {R : ∀ s, FrameRep (H s) (Λ s)}
    (hR : ξ.IsFrameRep R) {s : ι} {E : Matrix (H s) (H s) ℂ}
    (hE : E ∈ (T.subtheory s).effects) (l₀ : Λ T.I) (l : Λ s) :
    ξ.ξ (meas E : Proc H s T.I) l₀ l = ((R s).F l * E).trace.re := by
  rw [hR hE, meas_apply, Matrix.mul_smul, Matrix.mul_one, trace_smul, frameRep_trace_D_I hT,
    smul_eq_mul, mul_one, trace_mul_comm]

theorem isFrameRep_unique (hT : T.IsGPT) (hfull : T.IsFullDimensional) (ξ : QuasiModel T Λ)
    {R R' : ∀ s, FrameRep (H s) (Λ s)} (hR : ξ.IsFrameRep R) (hR' : ξ.IsFrameRep R') :
    R = R' := by
  obtain ⟨u⟩ := ξ.unique_I
  funext s
  have hF : (R s).F = (R' s).F := by
    funext l
    refine eq_of_re_trace (hfull.span_effects s) ((R s).F_isHermitian l)
      ((R' s).F_isHermitian l) fun E hE => ?_
    rw [← isFrameRep_meas hT hR hE default l, ← isFrameRep_meas hT hR' hE default l]
  have hD : (R s).D = (R' s).D := by
    funext l
    refine eq_of_re_trace (hfull.span_states s) ((R s).D_isHermitian l)
      ((R' s).D_isHermitian l) fun ρ hρ => ?_
    have h1 := hR hρ l default
    have h2 := hR' hρ l default
    rw [h1, prep_apply, (R T.I).trace_F, one_smul, prep_apply, (R' T.I).trace_F, one_smul] at h2
    exact h2
  exact frameRep_ext' hF hD

/-! ### Converse -/

theorem exists_of_frameRep_aux (hT : T.IsGPT) (hΛ : Nonempty (Unique (Λ T.I)))
    (R : ∀ s, FrameRep (H s) (Λ s)) : ∃ ξ : QuasiModel T Λ, ξ.IsFrameRep R := by
  refine ⟨{ ξ := fun {s t} f l' l => ((R t).D l' * f ((R s).F l)).trace.re
            unique_I := hΛ
            map_id := ?_
            map_comp := ?_
            map_discard := ?_
            map_scalar := ?_
            map_mix := ?_
            map_add := ?_ }, fun s t f _ l' l => rfl⟩
  · intro s
    ext l' l
    rw [LinearMap.id_apply, (R s).trace_D_mul_F, Matrix.one_apply]
    by_cases hl : l = l'
    · subst hl; simp
    · simp [hl, Ne.symm hl]
  · intro s t u g f hg hf
    ext l'' l
    simp only [LinearMap.comp_apply]
    conv_lhs => rw [(R t).eq_sum_trace_D_mul_smul_F (f ((R s).F l))]
    rw [map_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      ← trace_mul_real ((R t).D_isHermitian l') (hT.isHermitian hf _ ((R s).F_isHermitian l)),
      Complex.re_ofReal_mul, mul_comm]
  · intro s l' l
    rw [meas_apply, frameRep_D_I hT, Matrix.one_mul, Matrix.one_mul, trace_smul, (R s).trace_F,
      trace_one_I hT]
    simp
  · intro c _ l' l
    rw [frameRep_D_I hT, frameRep_F_I hT, Matrix.one_mul]
  · intro s t f g p _ _ _ _
    ext l' l
    simp [Matrix.mul_add, trace_add]
    rfl
  · intro s t f g _ _ _
    ext l' l
    simp [Matrix.mul_add, trace_add]
    rfl


/-! ### The structure theorem -/

/-- **Structure theorem** (arXiv:2005.07161, for subtheories of quantum theory). Every diagram-preserving quasiprobabilistic model of a full-dimensional
theory is an exact frame representation: for each system `s` there is a basis `F` of the
Hermitian operators with `tr F_λ = 1`, with dual basis `D`, such that every process `f` of the
theory is represented by `ξ f (λ' | λ) = tr (D_λ' f(F_λ))`. Moreover these frames are uniquely
determined by the model. -/
theorem existsUnique_frameRep (hT : T.IsGPT) (hfull : T.IsFullDimensional)
    (ξ : QuasiModel T Λ) : ∃! R : ∀ s, FrameRep (H s) (Λ s), ξ.IsFrameRep R := by
  obtain ⟨R, hR⟩ := exists_isFrameRep hT hfull ξ
  exact ⟨R, hR, fun R' hR' => isFrameRep_unique hT hfull ξ hR' hR⟩

/-- **Dimension corollary** of the structure theorem: the sample space of a system in a diagram-preserving
quasiprobabilistic model has as many elements as the dimension of the GPT state space; for a
quantum system of dimension `d` this is `d ^ 2`. -/
theorem card_eq (hT : T.IsGPT) (hfull : T.IsFullDimensional) (ξ : QuasiModel T Λ) (s : ι) :
    Fintype.card (Λ s) = Fintype.card (H s) ^ 2 := by
  obtain ⟨R, -, -⟩ := ξ.existsUnique_frameRep hT hfull
  exact (R s).card_eq

/-! ### States, effects and transformations in a frame representation -/

/-- In a frame representation, a state is represented by `ξ_ρ(λ) = tr (D_λ ρ)` (Eq. (5)). -/
theorem IsFrameRep.ξ_prep {ξ : QuasiModel T Λ} {R : ∀ s, FrameRep (H s) (Λ s)}
    (hR : ξ.IsFrameRep R) {s : ι} {ρ : Matrix (H s) (H s) ℂ} (hρ : ρ ∈ (T.subtheory s).states)
    (l : Λ s) (l₀ : Λ T.I) : ξ.ξ (prep ρ : Proc H T.I s) l l₀ = (R s).stateRep ρ l := by
  rw [hR hρ, prep_apply, (R T.I).trace_F, one_smul]
  rfl

/-- In a frame representation, an effect is represented by `ξ_E(λ) = tr (F_λ E)` (Eq. (5)). -/
theorem IsFrameRep.ξ_meas (hT : T.IsGPT) {ξ : QuasiModel T Λ} {R : ∀ s, FrameRep (H s) (Λ s)}
    (hR : ξ.IsFrameRep R) {s : ι} {E : Matrix (H s) (H s) ℂ} (hE : E ∈ (T.subtheory s).effects)
    (l₀ : Λ T.I) (l : Λ s) : ξ.ξ (meas E : Proc H s T.I) l₀ l = (R s).effectRep E l :=
  isFrameRep_meas hT hR hE l₀ l

/-- In a frame representation, a transformation is represented by
`ξ_ℰ(λ'|λ) = tr (D_λ' ℰ(F_λ))` (Eq. (4)). -/
theorem IsFrameRep.ξ_trans {ξ : QuasiModel T Λ} {R : ∀ s, FrameRep (H s) (Λ s)}
    (hR : ξ.IsFrameRep R) {s : ι} {Φ : Proc H s s} (hΦ : Φ ∈ (T.subtheory s).transformations)
    (l' l : Λ s) : ξ.ξ Φ l' l = (R s).transRep Φ l' l :=
  hR hΦ l' l

/-- If a nonnegative quasiprobabilistic model is the frame representation given by `R`, then for
each system `s` the frame `R s` is nonnegative on the states, effects and transformations of
`s`. -/
theorem IsNonneg.frameRep (hT : T.IsGPT) {ξ : QuasiModel T Λ} (hξ : ξ.IsNonneg)
    {R : ∀ s, FrameRep (H s) (Λ s)} (hR : ξ.IsFrameRep R) (s : ι) :
    (R s).IsNonneg (T.subtheory s) := by
  obtain ⟨u⟩ := ξ.unique_I
  refine ⟨fun ρ hρ l => ?_, fun E hE l => ?_, fun Φ hΦ l' l => ?_⟩
  · rw [← hR.ξ_prep hρ l u.default]
    exact hξ hρ _ _
  · rw [← hR.ξ_meas hT hE u.default l]
    exact hξ hE _ _
  · rw [← hR.ξ_trans hΦ l' l]
    exact hξ hΦ _ _

/-! ### Converse -/

/-- **Converse to the structure theorem** (arXiv:2005.07161, "Converses to structure
theorems"): any choice of a
minimal frame for each system defines a diagram-preserving quasiprobabilistic model. -/
theorem exists_of_frameRep (hT : T.IsGPT) (hΛ : Nonempty (Unique (Λ T.I)))
    (R : ∀ s, FrameRep (H s) (Λ s)) : ∃ ξ : QuasiModel T Λ, ξ.IsFrameRep R :=
  exists_of_frameRep_aux hT hΛ R

end QuasiModel

end Stab
